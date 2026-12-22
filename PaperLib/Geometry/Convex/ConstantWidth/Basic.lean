module

public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Geometry.Convex.SmoothBody

import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Foundations of Constant-Width Convex Bodies and Balanced Circumsphere Contacts

This module establishes the foundational metric, supporting-hyperplane, and circumsphere-contact
theory of convex bodies of constant width (`ConvexBody.HasConstantWidth`) over `Mathlib`, `TauCeti`,
and `PaperLib.Geometry.Convex`:

- **Diameter and ball-intersection characterization**: in any nontrivial real normed space, a
  convex body `K` of constant width `w` satisfies `K.width f = w * ‖f‖` for every `f`, has metric
  diameter `Metric.diam (K : Set V) = w` (`ConvexBody.HasConstantWidth.diam_coe`), equals the
  intersection of closed `w`-balls centered at its points (`x ∈ K ↔ ∀ y ∈ K, dist x y ≤ w`,
  `ConvexBody.HasConstantWidth.mem_iff_forall_dist_le`,
  `ConvexBody.HasConstantWidth.coe_eq_biInter_closedBall`), and whenever
  `(K : Set V) ⊆ Metric.closedBall c R`, contains the concentric ball
  `Metric.closedBall c (w - R)` (`ConvexBody.HasConstantWidth.closedBall_sub_subset`, with
  `c ∈ interior (K : Set V)` when `R < w`).
- **Opposite-point identity and outer-normal flux inequalities**: in a complete real inner product
  space, if `K.HasConstantWidth w` and `K.IsOuterNormal x u`, then the antipodal chord endpoint
  `x - w • u` lies in `K` with `K.IsOuterNormal (x - w • u) (-u)`
  (`ConvexBody.HasConstantWidth.sub_smul_mem_of_isOuterNormal`,
  `ConvexBody.HasConstantWidth.inner_sub_smul_eq_neg_innerSupportFun`,
  `ConvexBody.HasConstantWidth.isOuterNormal_sub_smul_neg_of_isOuterNormal`). Moreover, if
  `(K : Set E) ⊆ Metric.closedBall c R`, then `‖x - c‖ ^ 2 + w ^ 2 - R ^ 2 ≤ 2 * w * ⟪x - c, u⟫`
  (`ConvexBody.HasConstantWidth.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall`).
- **Balanced circumsphere contacts**: for any nonempty compact set `A` in a finite-dimensional real
  inner product space `E`, Carathéodory's theorem on `Metric.circumcenterContactSet` produces
  `1 ≤ n ≤ finrank ℝ E + 1` contacts whose convex combination with strictly positive weights `lam`
  balances at `Metric.circumcenter` (`Metric.exists_balanced_circumcenterContactSet`,
  `Metric.exists_affineIndependent_balanced_circumcenterContactSet`). When `0 < Metric.diam A`,
  balanced contacts satisfy `Metric.diam A / 2 ≤ R` (`0 < R`), `2 ≤ n`, the pairwise unit-normal
  inner product lower bound `1 - Metric.diam A ^ 2 / (2 * R ^ 2) ≤ ⟪u_i, u_j⟫`, and the weight
  bound `lam i ≤ 1 - 2 * R ^ 2 / Metric.diam A ^ 2`
  (`Metric.circumcenterContactSet_two_le_of_diam_pos`). Whenever
  `(finrank ℝ E : ℝ) * (1 - 2 * R ^ 2 / Metric.diam A ^ 2) < 1` (in particular, `finrank ℝ E = 3`
  and `Metric.diam A ^ 2 / 3 < R ^ 2`), the contact count is forced to be `finrank ℝ E + 1` (`4` in
  dimension `3`: `Metric.card_balanced_circumcenterContactSet_eq_succ_finrank`,
  `Metric.card_balanced_circumcenterContactSet_eq_four_of_finrank_three`).
- **Constant-width contact specializations and witnesses**: specializations to `HasConstantWidth`
  (`ConvexBody.HasConstantWidth.exists_balanced_circumcenterContactSet`,
  `ConvexBody.HasConstantWidth.exists_balanced_circumcenterContactSet_fin_three`) together with
  positive ball and regular-tetrahedron witnesses in `EuclideanSpace ℝ (Fin 3)` and negative
  ball-intersection witnesses on `ConvexBody.rectOneTwoEuclideanFinTwo`.

## Main declarations

- `ConvexBody.HasConstantWidth.width_eq_mul_norm`, `ConvexBody.HasConstantWidth.diam_coe`,
  `ConvexBody.HasConstantWidth.mem_iff_forall_dist_le`,
  `ConvexBody.HasConstantWidth.coe_eq_biInter_closedBall`,
  `ConvexBody.HasConstantWidth.closedBall_sub_subset`,
  `ConvexBody.HasConstantWidth.mem_interior_of_subset_closedBall`,
  `ConvexBody.HasConstantWidth.zero_mem_interior_of_subset_closedBall`: diameter, ball
  intersection, and concentric inscribed balls.
- `ConvexBody.HasConstantWidth.sub_smul_mem_of_isOuterNormal`,
  `ConvexBody.HasConstantWidth.inner_sub_smul_eq_neg_innerSupportFun`,
  `ConvexBody.HasConstantWidth.isOuterNormal_sub_smul_neg_of_isOuterNormal`,
  `ConvexBody.HasConstantWidth.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall`,
  `ConvexBody.HasConstantWidth.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall_zero`:
  antipodal boundary points and outer-normal flux bounds.
- `Metric.exists_balanced_circumcenterContactSet`,
  `Metric.exists_affineIndependent_balanced_circumcenterContactSet`,
  `Metric.circumcenterContactSet_two_le_of_diam_pos`,
  `Metric.card_balanced_circumcenterContactSet_eq_succ_finrank`,
  `Metric.card_balanced_circumcenterContactSet_eq_four_of_finrank_three`,
  `Metric.exists_balanced_circumcenterContactSet_eq_succ_finrank`: balanced circumsphere contact
  existence, weight/angle bounds, and forced full-simplex cardinality.
- `ConvexBody.HasConstantWidth.half_le_circumradius`,
  `ConvexBody.HasConstantWidth.circumradius_lt`,
  `ConvexBody.HasConstantWidth.circumcenter_mem_interior`,
  `ConvexBody.HasConstantWidth.exists_balanced_circumcenterContactSet`,
  `ConvexBody.HasConstantWidth.exists_balanced_circumcenterContactSet_fin_three`: constant-width
  specializations.
- `ConvexBody.witness_hasConstantWidth_closedBall_fin_three`,
  `Metric.witness_card_balanced_circumcenterContactSet_eq_four`,
  `ConvexBody.diam_rectOneTwoEuclideanFinTwo`,
  `ConvexBody.not_mem_iff_forall_dist_le_rectOneTwoEuclideanFinTwo`: positive and negative
  Euclidean witnesses.

## References

* Yunjiang Jiang, *A 0.41275 lower bound for the three-dimensional Blaschke-Lebesgue problem*,
  arXiv:2610.13964 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

/-! ### Diameter, Ball-Intersection Characterization, and Inscribed Concentric Balls -/

namespace ConvexBody

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma width_smul_right_of_nonneg (K : ConvexBody V) (f : StrongDual ℝ V) {c : ℝ}
    (hc : 0 ≤ c) : K.width (c • f) = c * K.width f := by
  rw [width_def, width_def, K.supportFun_smul_of_nonneg f hc, ← smul_neg,
    K.supportFun_smul_of_nonneg (-f) hc, mul_add]

/-- A convex body of constant width `w` satisfies `K.width f = w * ‖f‖` for every continuous
linear functional `f`. -/
theorem HasConstantWidth.width_eq_mul_norm {K : ConvexBody V} {w : ℝ}
    (hw : K.HasConstantWidth w) (f : StrongDual ℝ V) : K.width f = w * ‖f‖ := by
  by_cases hf : f = 0
  · subst hf; simp
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  set g : StrongDual ℝ V := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hf_pos.ne']
  have hf_eq : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne']
  calc K.width f = K.width (‖f‖ • g) := by rw [← hf_eq]
    _ = ‖f‖ * K.width g := K.width_smul_right_of_nonneg g hf_pos.le
    _ = ‖f‖ * w := by rw [(hasConstantWidth_iff.mp hw) g hg_norm]
    _ = w * ‖f‖ := mul_comm _ _

section Nontrivial

variable [Nontrivial V]

/-- Every convex body of constant width `w` in a nontrivial real normed space has metric diameter
equal to `w`. -/
theorem HasConstantWidth.diam_coe {K : ConvexBody V} {w : ℝ} (hw : K.HasConstantWidth w) :
    Metric.diam (K : Set V) = w := by
  rw [K.diam_coe_eq_sSup_closedBall_width]
  have hw_nonneg : 0 ≤ w := hw.nonneg
  have hne : (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image K.width
  have hbdd_upper : ∀ r ∈ K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1, r ≤ w := by
    rintro _ ⟨f, hf, rfl⟩
    rw [hw.width_eq_mul_norm f]
    exact mul_le_of_le_one_right hw_nonneg (mem_closedBall_zero_iff.mp hf)
  refine le_antisymm (csSup_le hne hbdd_upper) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hfnorm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := by
    rw [mem_closedBall_zero_iff, hfnorm]
  have hwf : K.width f = w := (hasConstantWidth_iff.mp hw) f hfnorm
  exact hwf ▸ le_csSup ⟨w, hbdd_upper⟩ ⟨f, hf_mem, rfl⟩

/-- **Ball-intersection characterization of constant width**: a point `x` belongs to a convex body
`K` of constant width `w` if and only if `dist x y ≤ w` for every `y ∈ K`. -/
theorem HasConstantWidth.mem_iff_forall_dist_le {K : ConvexBody V} {w : ℝ}
    (hw : K.HasConstantWidth w) (x : V) :
    x ∈ K ↔ ∀ y ∈ K, dist x y ≤ w := by
  refine ⟨fun hx y hy ↦ ?_, fun hdist ↦ ?_⟩
  · calc dist x y ≤ Metric.diam (K : Set V) := Metric.dist_le_diam_of_mem K.isBounded hx hy
      _ = w := hw.diam_coe
  · by_contra hx_not
    obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx_not
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have hf_ne : f ≠ 0 := by
      rintro rfl
      have h1 : (0 : ℝ) < u := by simpa using hfK x₀ hx₀
      have h2 : u < (0 : ℝ) := by simpa using hfx
      linarith
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    set g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hf_pos.ne']
    have hg_sup : K.supportFun g ≤ ‖f‖⁻¹ * u := by
      refine K.supportFun_le_iff.mpr fun y hy ↦ ?_
      simpa [g, smul_eq_mul] using
        mul_le_mul_of_nonneg_left (hfK y hy).le (inv_nonneg.mpr hf_pos.le)
    have hgx : ‖f‖⁻¹ * u < g x := by
      simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left hfx (inv_pos.mpr hf_pos)
    obtain ⟨y, hy_mem⟩ := K.exists_mem_supportFace (-g)
    rcases K.mem_supportFace.mp hy_mem with ⟨hy, hy_eq⟩
    have hy_sup : -g y = K.supportFun (-g) := by simpa using hy_eq
    have hw_eq : K.supportFun g + K.supportFun (-g) = w := by
      rw [← width_def]
      exact (hasConstantWidth_iff.mp hw) g hg_norm
    have hgt : w < g (x - y) := by
      rw [map_sub]
      linarith
    have hle : g (x - y) ≤ w := by
      calc g (x - y) ≤ ‖g (x - y)‖ := le_abs_self _
        _ ≤ ‖g‖ * ‖x - y‖ := g.le_opNorm (x - y)
        _ = dist x y := by rw [hg_norm, one_mul, dist_eq_norm]
        _ ≤ w := hdist y hy
    linarith

/-- A convex body `K` of constant width `w` equals the intersection
$\bigcap_{y \in K} \overline{B}(y, w)$ of closed balls of radius `w` centered at its points. -/
theorem HasConstantWidth.coe_eq_biInter_closedBall {K : ConvexBody V} {w : ℝ}
    (hw : K.HasConstantWidth w) :
    (K : Set V) = ⋂ y ∈ (K : Set V), Metric.closedBall y w := by
  ext x
  simp only [SetLike.mem_coe, mem_iInter, Metric.mem_closedBall]
  exact hw.mem_iff_forall_dist_le x

/-- If a convex body `K` of constant width `w` lies inside `Metric.closedBall c R`, then it
contains the concentric closed ball `Metric.closedBall c (w - R)`. -/
theorem HasConstantWidth.closedBall_sub_subset {K : ConvexBody V} {w : ℝ}
    (hw : K.HasConstantWidth w) {c : V} {R : ℝ} (hsub : (K : Set V) ⊆ Metric.closedBall c R) :
    Metric.closedBall c (w - R) ⊆ (K : Set V) := by
  intro x hx
  rw [Metric.mem_closedBall] at hx
  refine (hw.mem_iff_forall_dist_le x).mpr fun y hy ↦ ?_
  have hyc : dist y c ≤ R := Metric.mem_closedBall.mp (hsub hy)
  calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ ≤ (w - R) + R := add_le_add hx hyc
    _ = w := sub_add_cancel w R

/-- If a convex body `K` of constant width `w` lies inside `Metric.closedBall c R` with `R < w`,
then `c ∈ interior (K : Set V)`. -/
theorem HasConstantWidth.mem_interior_of_subset_closedBall {K : ConvexBody V} {w : ℝ}
    (hw : K.HasConstantWidth w) {c : V} {R : ℝ} (hsub : (K : Set V) ⊆ Metric.closedBall c R)
    (hRw : R < w) : c ∈ interior (K : Set V) :=
  mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds c (sub_pos.mpr hRw))
      (hw.closedBall_sub_subset hsub))

/-- Centered (`c = 0`) specialization of
`ConvexBody.HasConstantWidth.mem_interior_of_subset_closedBall`. -/
theorem HasConstantWidth.zero_mem_interior_of_subset_closedBall {K : ConvexBody V} {w : ℝ}
    (hw : K.HasConstantWidth w) {R : ℝ} (hsub : (K : Set V) ⊆ Metric.closedBall (0 : V) R)
    (hRw : R < w) : (0 : V) ∈ interior (K : Set V) :=
  hw.mem_interior_of_subset_closedBall hsub hRw

end Nontrivial

end NormedSpace

/-! ### Opposite-Point Identity and Outer-Normal Flux Bounds -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma innerSupportFun_eq_of_isOuterNormal {K : ConvexBody E} {x u : E}
    (hx : K.IsOuterNormal x u) : K.innerSupportFun u = ⟪x, u⟫ :=
  le_antisymm
    (K.innerSupportFun_le_iff.mpr fun z hz ↦ by
      have h := hx.inner_le hz
      rwa [real_inner_comm z u, real_inner_comm x u] at h)
    (K.inner_le_innerSupportFun u hx.mem)

variable [CompleteSpace E]

/-- **Opposite-point identity**: if `K` has constant width `w` and `u` is an outer unit normal to
`K` at `x`, then `x - w • u ∈ K`. -/
theorem HasConstantWidth.sub_smul_mem_of_isOuterNormal {K : ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) {x u : E} (hx : K.IsOuterNormal x u) :
    x - w • u ∈ K := by
  have hu_norm : ‖u‖ = 1 := hx.norm_eq_one
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let _ : Nontrivial E := ⟨⟨u, 0, hu_ne⟩⟩
  have hw_nonneg : 0 ≤ w := hw.nonneg
  have hsup_u : K.innerSupportFun u = ⟪x, u⟫ := innerSupportFun_eq_of_isOuterNormal hx
  obtain ⟨y, hy, hy_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
  have hadd : K.innerSupportFun u + K.innerSupportFun (-u) = w := by
    simpa [hu_norm] using hw.innerSupportFun_add_neg_eq u
  have hyn : -⟪y, u⟫ = K.innerSupportFun (-u) := by rwa [← inner_neg_right]
  have hinner : ⟪x - y, u⟫ = w := by
    rw [inner_sub_left, ← hsup_u]
    linarith
  have hnorm_le : ‖x - y‖ ≤ w := by
    rw [← dist_eq_norm, ← hw.diam_coe]
    exact Metric.dist_le_diam_of_mem K.isBounded hx.mem hy
  have hsq : ‖(x - y) - w • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hw_nonneg,
      hu_norm, mul_one, hinner]
    nlinarith [norm_nonneg (x - y)]
  have heq : (x - y) - w • u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hy_sub : x - w • u = y := by
    rw [sub_eq_zero] at heq
    rw [← heq]
    abel
  rwa [hy_sub]

/-- If `K` has constant width `w` and `K.IsOuterNormal x u`, then
`⟪u, x - w • u⟫ = -K.innerSupportFun (-u)`. -/
theorem HasConstantWidth.inner_sub_smul_eq_neg_innerSupportFun {K : ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) {x u : E} (hx : K.IsOuterNormal x u) :
    ⟪u, x - w • u⟫ = -K.innerSupportFun (-u) := by
  have hsup_u : K.innerSupportFun u = ⟪x, u⟫ := innerSupportFun_eq_of_isOuterNormal hx
  have hadd : K.innerSupportFun u + K.innerSupportFun (-u) = w := by
    simpa [hx.norm_eq_one] using hw.innerSupportFun_add_neg_eq u
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx.norm_eq_one,
    one_pow, mul_one, real_inner_comm x u, ← hsup_u]
  linarith

/-- If `K` has constant width `w` and `K.IsOuterNormal x u`, then `-u` is an outer unit normal to
`K` at the opposite point `x - w • u`. -/
theorem HasConstantWidth.isOuterNormal_sub_smul_neg_of_isOuterNormal {K : ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) {x u : E} (hx : K.IsOuterNormal x u) :
    K.IsOuterNormal (x - w • u) (-u) := by
  have hy_mem : x - w • u ∈ (K : Set E) := hw.sub_smul_mem_of_isOuterNormal hx
  have h_inner_eq : ⟪-u, x - w • u⟫ = K.innerSupportFun (-u) := by
    rw [inner_neg_left, hw.inner_sub_smul_eq_neg_innerSupportFun hx, neg_neg]
  have hnot_int : x - w • u ∉ interior (K : Set E) := by
    intro hint
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    have hpert : (x - w • u) + (r / 2) • (-u) ∈ (K : Set E) := by
      refine interior_subset (hr_ball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_neg, hx.norm_eq_one, mul_one]
      linarith
    have hle : ⟪-u, (x - w • u) + (r / 2) • (-u)⟫ ≤ K.innerSupportFun (-u) := by
      rw [real_inner_comm]
      exact K.inner_le_innerSupportFun (-u) hpert
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      hx.norm_eq_one, one_pow, mul_one, h_inner_eq] at hle
    linarith
  refine isOuterNormal_iff.mpr
    ⟨⟨subset_closure hy_mem, hnot_int⟩, by rw [norm_neg, hx.norm_eq_one], fun z hz ↦ ?_⟩
  rw [h_inner_eq, real_inner_comm]
  exact K.inner_le_innerSupportFun (-u) hz

/-- **Outer-normal flux lower bound**: if `K` has constant width `w`, `K.IsOuterNormal x u`, and
`(K : Set E) ⊆ Metric.closedBall c R`, then
`‖x - c‖ ^ 2 + w ^ 2 - R ^ 2 ≤ 2 * w * ⟪x - c, u⟫`. -/
theorem HasConstantWidth.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall
    {K : ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) {x u c : E} {R : ℝ}
    (hx : K.IsOuterNormal x u) (hsub : (K : Set E) ⊆ Metric.closedBall c R) :
    ‖x - c‖ ^ 2 + w ^ 2 - R ^ 2 ≤ 2 * w * ⟪x - c, u⟫ := by
  have hy : x - w • u ∈ Metric.closedBall c R := hsub (hw.sub_smul_mem_of_isOuterNormal hx)
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hsq : ‖(x - c) - w • u‖ ^ 2 ≤ R ^ 2 := by
    rw [show (x - c) - w • u = (x - w • u) - c by abel]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hx.norm_eq_one, one_pow, mul_one] at hsq
  linarith

/-- Centered (`c = 0`) specialization of
`ConvexBody.HasConstantWidth.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall`. -/
theorem HasConstantWidth.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall_zero
    {K : ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) {x u : E} {R : ℝ}
    (hx : K.IsOuterNormal x u) (hsub : (K : Set E) ⊆ Metric.closedBall (0 : E) R) :
    ‖x‖ ^ 2 + w ^ 2 - R ^ 2 ≤ 2 * w * ⟪x, u⟫ := by
  simpa using hw.two_mul_inner_ge_of_isOuterNormal_of_subset_closedBall hx hsub

end InnerProductSpace

end ConvexBody

/-! ### Balanced Circumsphere Contacts -/

namespace Metric

section BalancedContacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_balanced_circumcenterContactSet_aux [FiniteDimensional ℝ E]
    {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A) :
    ∃ (n : ℕ) (x : Fin n → E) (lam : Fin n → ℝ),
      1 ≤ n ∧ n ≤ Module.finrank ℝ E + 1 ∧
      AffineIndependent ℝ x ∧
      (∀ i, x i ∈ circumcenterContactSet A (circumcenter hA hcomp.isBounded)) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • (x i - circumcenter hA hcomp.isBounded) = 0 := by
  let c := circumcenter hA hcomp.isBounded
  have hc_mem : c ∈ convexHull ℝ (circumcenterContactSet A c) :=
    (isCircumcenter_iff_mem_convexHull_circumcenterContactSet hA hcomp).1
      (isCircumcenter_circumcenter hA hcomp.isBounded)
  obtain ⟨ι, hι, z, w, hzS, haff, hw_pos, hw_sum, hc_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hc_mem
  have hne_ι : Nonempty ι := by
    by_contra! h_emp
    simp at hw_sum
  let n := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_le : n ≤ Module.finrank ℝ E + 1 :=
    haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let x : Fin n → E := z ∘ e
  let lam : Fin n → ℝ := w ∘ e
  have hlam_sum : ∑ i, lam i = 1 := by
    simpa [lam] using (Fintype.sum_equiv e (w ∘ e) w fun _ ↦ rfl).trans hw_sum
  have hx_sum : ∑ i, lam i • x i = c := by
    simpa [lam, x] using (Fintype.sum_equiv e (fun i ↦ w (e i) • z (e i))
      (fun j ↦ w j • z j) fun _ ↦ rfl).trans hc_eq
  refine ⟨n, x, lam, hn1, hn_le, haff.comp_embedding e.toEmbedding,
    fun i ↦ hzS (mem_range_self (e i)), fun i ↦ hw_pos (e i), hlam_sum, ?_⟩
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum, one_smul, hx_sum]
  exact sub_self c

/-- **Existence of balanced circumsphere contacts**: for every nonempty compact subset `A` of a
finite-dimensional real inner product space `E`, there exist `1 ≤ n ≤ finrank ℝ E + 1` points
`x : Fin n → E` in `Metric.circumcenterContactSet A c`
(`c = Metric.circumcenter hA hcomp.isBounded`) and strictly positive weights `lam : Fin n → ℝ`
summing to `1` such that `∑ i, lam i • (x i - c) = 0`. -/
theorem exists_balanced_circumcenterContactSet [FiniteDimensional ℝ E]
    {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A) :
    ∃ (n : ℕ) (x : Fin n → E) (lam : Fin n → ℝ),
      1 ≤ n ∧ n ≤ Module.finrank ℝ E + 1 ∧
      (∀ i, x i ∈ circumcenterContactSet A (circumcenter hA hcomp.isBounded)) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • (x i - circumcenter hA hcomp.isBounded) = 0 := by
  obtain ⟨n, x, lam, hn1, hn_le, _, hx, hlam_pos, hlam_sum, hbal⟩ :=
    exists_balanced_circumcenterContactSet_aux hA hcomp
  exact ⟨n, x, lam, hn1, hn_le, hx, hlam_pos, hlam_sum, hbal⟩

/-- Affinely independent refinement of `Metric.exists_balanced_circumcenterContactSet`. -/
theorem exists_affineIndependent_balanced_circumcenterContactSet [FiniteDimensional ℝ E]
    {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A) :
    ∃ (n : ℕ) (x : Fin n → E) (lam : Fin n → ℝ),
      1 ≤ n ∧ n ≤ Module.finrank ℝ E + 1 ∧
      AffineIndependent ℝ x ∧
      (∀ i, x i ∈ circumcenterContactSet A (circumcenter hA hcomp.isBounded)) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • (x i - circumcenter hA hcomp.isBounded) = 0 :=
  exists_balanced_circumcenterContactSet_aux hA hcomp

/-- **Contact angle and weight bounds**: for a balanced contact configuration `x : Fin n → E`
(`1 ≤ n`) with nonnegative weights `lam` summing to `1` on a bounded set `A` of positive diameter,
with `R := circumradius A c`, one has `0 < R`, `diam A / 2 ≤ R`, `2 ≤ n`, the pairwise unit-vector
inner product lower bound `1 - diam A ^ 2 / (2 * R ^ 2) ≤ ⟪R⁻¹ • (x i - c), R⁻¹ • (x j - c)⟫`,
and the weight upper bound `lam i ≤ 1 - 2 * R ^ 2 / diam A ^ 2`. -/
theorem circumcenterContactSet_two_le_of_diam_pos {A : Set E} (hbdd : Bornology.IsBounded A)
    (hdiam : 0 < diam A) {c : E} {n : ℕ} (hn : 1 ≤ n) {x : Fin n → E} {lam : Fin n → ℝ}
    (hx : ∀ i, x i ∈ circumcenterContactSet A c) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i, lam i = 1) (hbal : ∑ i, lam i • (x i - c) = 0) :
    0 < circumradius A c ∧
    diam A / 2 ≤ circumradius A c ∧
    2 ≤ n ∧
    (∀ ⦃i j : Fin n⦄, i ≠ j →
      1 - diam A ^ 2 / (2 * circumradius A c ^ 2) ≤
        ⟪(circumradius A c)⁻¹ • (x i - c), (circumradius A c)⁻¹ • (x j - c)⟫) ∧
    ∀ i, lam i ≤ 1 - 2 * circumradius A c ^ 2 / diam A ^ 2 := by
  let R := circumradius A c
  let D := diam A
  have hR_nonneg : 0 ≤ R := circumradius_nonneg A c
  have hD_le_two_R : D ≤ 2 * R := by
    refine diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
    calc dist a b ≤ dist a c + dist c b := dist_triangle a c b
      _ = dist c a + dist c b := by rw [dist_comm a c]
      _ ≤ R + R := add_le_add (dist_le_circumradius hbdd ha c) (dist_le_circumradius hbdd hb c)
      _ = 2 * R := (two_mul R).symm
  have hhalf_le : D / 2 ≤ R := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hdiam) hhalf_le
  have htwo_le : 2 ≤ n := by
    by_contra! hlt
    have hn1 : n = 1 := by omega
    let i₀ : Fin n := ⟨0, by omega⟩
    have huniq : ∀ j : Fin n, j = i₀ := fun j ↦ Fin.ext (by omega)
    have hlam0 : lam i₀ = 1 := by
      have hsum1 : ∑ j : Fin n, lam j = lam i₀ :=
        Finset.sum_eq_single i₀ (fun j _ hj ↦ (hj (huniq j)).elim) (by simp)
      linarith
    have hbal0 : lam i₀ • (x i₀ - c) = 0 := by
      have hsum2 : ∑ j : Fin n, lam j • (x j - c) = lam i₀ • (x i₀ - c) :=
        Finset.sum_eq_single i₀ (fun j _ hj ↦ (hj (huniq j)).elim) (by simp)
      rw [← hsum2]
      exact hbal
    rw [hlam0, one_smul, sub_eq_zero] at hbal0
    have hR0 : R = 0 := by
      have hdist := (mem_circumcenterContactSet.mp (hx i₀)).2
      rw [hbal0, dist_self] at hdist
      exact hdist.symm
    linarith
  let u : Fin n → E := fun i ↦ R⁻¹ • (x i - c)
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    have hdist : ‖x i - c‖ = R := by
      rw [← dist_eq_norm, dist_comm]
      exact (mem_circumcenterContactSet.mp (hx i)).2
    rw [show u i = R⁻¹ • (x i - c) from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
      hR_pos.le), hdist, inv_mul_cancel₀ hR_pos.ne']
  have hinner_ge : ∀ ⦃i j : Fin n⦄, i ≠ j →
      1 - D ^ 2 / (2 * R ^ 2) ≤ ⟪u i, u j⟫ := by
    intro i j _
    have hxi_A : x i ∈ A := (mem_circumcenterContactSet.mp (hx i)).1
    have hxj_A : x j ∈ A := (mem_circumcenterContactSet.mp (hx j)).1
    have hdist_ij : ‖x i - x j‖ ≤ D := by
      rw [← dist_eq_norm]
      exact dist_le_diam_of_mem hbdd hxi_A hxj_A
    have hudiff : ‖u i - u j‖ ≤ R⁻¹ * D := by
      rw [show u i - u j = R⁻¹ • (x i - x j) by simp [u, smul_sub, sub_sub_sub_cancel_right]]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      exact mul_le_mul_of_nonneg_left hdist_ij (inv_nonneg.mpr hR_pos.le)
    have husq : ‖u i - u j‖ ^ 2 ≤ D ^ 2 / R ^ 2 := by
      calc ‖u i - u j‖ ^ 2 ≤ (R⁻¹ * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hudiff 2
        _ = D ^ 2 / R ^ 2 := by ring
    rw [norm_sub_sq_real, hu_norm i, hu_norm j, one_pow] at husq
    have h2 : D ^ 2 / R ^ 2 = 2 * (D ^ 2 / (2 * R ^ 2)) := by
      field_simp [hR_pos.ne']
    linarith
  have hlam_le : ∀ i, lam i ≤ 1 - 2 * R ^ 2 / D ^ 2 := by
    intro i
    have hbal_u : ∑ j, lam j • u j = 0 := by
      calc ∑ j, lam j • u j = ∑ j, R⁻¹ • (lam j • (x j - c)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [u, smul_smul, mul_comm]
        _ = R⁻¹ • ∑ j, lam j • (x j - c) := by rw [← Finset.smul_sum]
        _ = 0 := by rw [hbal, smul_zero]
    have hinner_sum : ∑ j, lam j * ⟪u i, u j⟫ = 0 := by
      calc ∑ j, lam j * ⟪u i, u j⟫ = ∑ j, ⟪u i, lam j • u j⟫ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact (real_inner_smul_right (u i) (u j) (lam j)).symm
        _ = ⟪u i, ∑ j, lam j • u j⟫ := by rw [← inner_sum]
        _ = 0 := by rw [hbal_u, inner_zero_right]
    have hsplit : lam i * ⟪u i, u i⟫ + ∑ j ∈ Finset.univ.erase i, lam j * ⟪u i, u j⟫ = 0 := by
      rwa [Finset.add_sum_erase Finset.univ (fun j ↦ lam j * ⟪u i, u j⟫) (Finset.mem_univ i)]
    have hii : ⟪u i, u i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm i, one_pow]
    have hsum_erase_lam : ∑ j ∈ Finset.univ.erase i, lam j = 1 - lam i := by
      have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)
      linarith
    have herase_ge :
        (1 - lam i) * (1 - D ^ 2 / (2 * R ^ 2)) ≤
          ∑ j ∈ Finset.univ.erase i, lam j * ⟪u i, u j⟫ := by
      rw [← hsum_erase_lam, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact mul_le_mul_of_nonneg_left (hinner_ge hij) (hlam_nonneg j)
    have hcomb : lam i + (1 - lam i) * (1 - D ^ 2 / (2 * R ^ 2)) ≤ 0 := by
      rw [hii, mul_one] at hsplit
      linarith
    have hcoef_pos : 0 < D ^ 2 / (2 * R ^ 2) := div_pos (sq_pos_of_pos hdiam) (by positivity)
    have hmul : lam i * (D ^ 2 / (2 * R ^ 2)) ≤ D ^ 2 / (2 * R ^ 2) - 1 := by linarith
    have hD0 : D ≠ 0 := hdiam.ne'
    have hR0 : R ≠ 0 := hR_pos.ne'
    have hdiv : lam i ≤ (D ^ 2 / (2 * R ^ 2) - 1) * (2 * R ^ 2 / D ^ 2) := by
      calc lam i = (lam i * (D ^ 2 / (2 * R ^ 2))) * (2 * R ^ 2 / D ^ 2) := by
            field_simp [hD0, hR0]
        _ ≤ (D ^ 2 / (2 * R ^ 2) - 1) * (2 * R ^ 2 / D ^ 2) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
    calc lam i ≤ (D ^ 2 / (2 * R ^ 2) - 1) * (2 * R ^ 2 / D ^ 2) := hdiv
      _ = 1 - 2 * R ^ 2 / D ^ 2 := by field_simp [hD0, hR0]
  exact ⟨hR_pos, hhalf_le, htwo_le, hinner_ge, hlam_le⟩

/-- **Forced full-simplex contact count**: if a balanced circumsphere contact configuration on at
most `finrank ℝ E + 1` points satisfies `(finrank ℝ E : ℝ) * (1 - 2 * R ^ 2 / diam A ^ 2) < 1`,
then `n = finrank ℝ E + 1`. -/
theorem card_balanced_circumcenterContactSet_eq_succ_finrank
    {A : Set E} (hbdd : Bornology.IsBounded A) (hdiam : 0 < diam A)
    {c : E} {n : ℕ} (hn_le : n ≤ Module.finrank ℝ E + 1) {x : Fin n → E} {lam : Fin n → ℝ}
    (hx : ∀ i, x i ∈ circumcenterContactSet A c) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i, lam i = 1) (hbal : ∑ i, lam i • (x i - c) = 0)
    (hcard_lt : (Module.finrank ℝ E : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) < 1) :
    n = Module.finrank ℝ E + 1 := by
  have hn1 : 1 ≤ n := by
    by_contra! hlt
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hlam_sum
  have hlam_le :=
    (circumcenterContactSet_two_le_of_diam_pos hbdd hdiam hn1 hx hlam_nonneg hlam_sum hbal).2.2.2.2
  have hsum_le : (1 : ℝ) ≤ (n : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) := by
    calc (1 : ℝ) = ∑ i : Fin n, lam i := hlam_sum.symm
      _ ≤ ∑ _i : Fin n, (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hlam_le i
      _ = (n : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) := by simp; ring
  have hgap_pos : 0 < 1 - 2 * circumradius A c ^ 2 / diam A ^ 2 := by
    by_contra! hle
    have hnonpos : (n : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle
    linarith
  have hlt_cast : (Module.finrank ℝ E : ℝ) < (n : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_right (show (Module.finrank ℝ E : ℝ) *
      (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) <
      (n : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) by linarith) (inv_pos.mpr hgap_pos)]
  have hlt : Module.finrank ℝ E < n := Nat.cast_lt.mp hlt_cast
  omega

/-- Three-dimensional specialization of
`Metric.card_balanced_circumcenterContactSet_eq_succ_finrank`: when `finrank ℝ E = 3` and
`diam A ^ 2 / 3 < circumradius A c ^ 2`, exactly `4` contacts are required. -/
theorem card_balanced_circumcenterContactSet_eq_four_of_finrank_three
    (hdim : Module.finrank ℝ E = 3)
    {A : Set E} (hbdd : Bornology.IsBounded A) (hdiam : 0 < diam A)
    {c : E} {n : ℕ} (hn_le : n ≤ 4) {x : Fin n → E} {lam : Fin n → ℝ}
    (hx : ∀ i, x i ∈ circumcenterContactSet A c) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i, lam i = 1) (hbal : ∑ i, lam i • (x i - c) = 0)
    (hR_gt : diam A ^ 2 / 3 < circumradius A c ^ 2) :
    n = 4 := by
  have hD2_pos : 0 < diam A ^ 2 := sq_pos_of_pos hdiam
  have hlt : (Module.finrank ℝ E : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) < 1 := by
    rw [hdim]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)] at hR_gt
    have heq : (3 : ℝ) * (1 - 2 * circumradius A c ^ 2 / diam A ^ 2) =
        (3 * diam A ^ 2 - 6 * circumradius A c ^ 2) / diam A ^ 2 := by
      field_simp [hD2_pos.ne']
      ring
    norm_num
    rw [heq, div_lt_one hD2_pos]
    linarith
  have hn_le' : n ≤ Module.finrank ℝ E + 1 := by omega
  have hsucc := card_balanced_circumcenterContactSet_eq_succ_finrank hbdd hdiam hn_le' hx
    hlam_nonneg hlam_sum hbal hlt
  omega

/-- Existence of an affinely independent balanced `finrank ℝ E + 1`-tuple of circumsphere contacts
whenever `(finrank ℝ E : ℝ) * (1 - 2 * R ^ 2 / diam A ^ 2) < 1`. -/
theorem exists_balanced_circumcenterContactSet_eq_succ_finrank [FiniteDimensional ℝ E]
    {A : Set E} (hA : A.Nonempty) (hcomp : IsCompact A) (hdiam : 0 < diam A)
    (hcard_lt : (Module.finrank ℝ E : ℝ) *
      (1 - 2 * circumradius A (circumcenter hA hcomp.isBounded) ^ 2 / diam A ^ 2) < 1) :
    ∃ (x : Fin (Module.finrank ℝ E + 1) → E) (lam : Fin (Module.finrank ℝ E + 1) → ℝ),
      AffineIndependent ℝ x ∧
      (∀ i, x i ∈ circumcenterContactSet A (circumcenter hA hcomp.isBounded)) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • (x i - circumcenter hA hcomp.isBounded) = 0 := by
  obtain ⟨n, x, lam, _, hn_le, haff, hx, hlam_pos, hlam_sum, hbal⟩ :=
    exists_balanced_circumcenterContactSet_aux hA hcomp
  have hn_eq : n = Module.finrank ℝ E + 1 :=
    card_balanced_circumcenterContactSet_eq_succ_finrank hcomp.isBounded hdiam hn_le hx
      (fun i ↦ (hlam_pos i).le) hlam_sum hbal hcard_lt
  let e : Fin (Module.finrank ℝ E + 1) ≃ Fin n := (finCongr hn_eq).symm
  refine ⟨x ∘ e, lam ∘ e, haff.comp_embedding e.toEmbedding, fun i ↦ hx (e i),
    fun i ↦ hlam_pos (e i), ?_, ?_⟩
  · simpa using (Fintype.sum_equiv e (lam ∘ e) lam fun _ ↦ rfl).trans hlam_sum
  · simpa using (Fintype.sum_equiv e (fun i ↦ lam (e i) • (x (e i) - _))
      (fun j ↦ lam j • (x j - _)) fun _ ↦ rfl).trans hbal

end BalancedContacts

end Metric

/-! ### Constant-Width Specializations of Balanced Circumsphere Contacts -/

namespace ConvexBody

section ConstantWidthContacts

/-- For any convex body `K` of constant width `w` in a nontrivial real normed space and any center
`c`, `w / 2 ≤ Metric.circumradius (K : Set V) c`. -/
theorem HasConstantWidth.half_le_circumradius {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {K : ConvexBody V} {w : ℝ} (hw : K.HasConstantWidth w) (c : V) :
    w / 2 ≤ Metric.circumradius (K : Set V) c := by
  have hD_le : Metric.diam (K : Set V) ≤ 2 * Metric.circumradius (K : Set V) c := by
    refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg zero_le_two (Metric.circumradius_nonneg (K : Set V) c)) fun a ha b hb ↦ ?_
    calc dist a b ≤ dist a c + dist c b := dist_triangle a c b
      _ = dist c a + dist c b := by rw [dist_comm a c]
      _ ≤ Metric.circumradius (K : Set V) c + Metric.circumradius (K : Set V) c :=
          add_le_add (Metric.dist_le_circumradius K.isBounded ha c)
            (Metric.dist_le_circumradius K.isBounded hb c)
      _ = 2 * Metric.circumradius (K : Set V) c := (two_mul _).symm
  rw [hw.diam_coe] at hD_le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a finite-dimensional nontrivial real inner product space, a convex body of positive constant
width `w > 0` has optimal circumradius strictly less than `w`. -/
theorem HasConstantWidth.circumradius_lt [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) (hw_pos : 0 < w) :
    Metric.circumradius (K : Set E) (Metric.circumcenter K.nonempty K.isCompact.isBounded) < w := by
  let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  let R := Metric.circumradius (K : Set E) c
  have hjung := Metric.jung_sq_le K.nonempty K.isCompact.isBounded
  rw [hw.diam_coe] at hjung
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hR_nonneg : 0 ≤ R := Metric.circumradius_nonneg (K : Set E) c
  have hsq_lt : R ^ 2 < w ^ 2 := by
    have hd_real_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd_pos
    have hcoeff : (Module.finrank ℝ E : ℝ) < 2 * ((Module.finrank ℝ E : ℝ) + 1) := by linarith
    have hw2_pos : 0 < w ^ 2 := sq_pos_of_pos hw_pos
    nlinarith
  nlinarith

/-- The circumcenter of a convex body of positive constant width `w > 0` in a finite-dimensional
nontrivial real inner product space lies in the interior of `K`. -/
theorem HasConstantWidth.circumcenter_mem_interior [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) (hw_pos : 0 < w) :
    Metric.circumcenter K.nonempty K.isCompact.isBounded ∈ interior (K : Set E) := by
  let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  let R := Metric.circumradius (K : Set E) c
  have hsub : (K : Set E) ⊆ Metric.closedBall c R := fun a ha ↦ by
    rw [Metric.mem_closedBall, dist_comm]
    exact Metric.dist_le_circumradius K.isBounded ha c
  exact hw.mem_interior_of_subset_closedBall hsub (hw.circumradius_lt hw_pos)

/-- **Balanced circumsphere contacts for constant-width bodies**: for a convex body `K` of positive
constant width `w > 0` in a finite-dimensional nontrivial real inner product space `E`, there exist
`2 ≤ n ≤ finrank ℝ E + 1` affinely independent contact points `x : Fin n → E` and strictly positive
weights `lam : Fin n → ℝ` summing to `1` that balance at the circumcenter `c` and satisfy the
unit-vector inner-product and weight bounds. -/
theorem HasConstantWidth.exists_balanced_circumcenterContactSet [FiniteDimensional ℝ E]
    [Nontrivial E] {K : ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) (hw_pos : 0 < w) :
    let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
    let R := Metric.circumradius (K : Set E) c
    ∃ (n : ℕ) (x : Fin n → E) (lam : Fin n → ℝ),
      2 ≤ n ∧ n ≤ Module.finrank ℝ E + 1 ∧
      AffineIndependent ℝ x ∧
      (∀ i, x i ∈ Metric.circumcenterContactSet (K : Set E) c) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • (x i - c) = 0 ∧
      (∀ ⦃i j : Fin n⦄, i ≠ j →
        1 - w ^ 2 / (2 * R ^ 2) ≤ ⟪R⁻¹ • (x i - c), R⁻¹ • (x j - c)⟫) ∧
      (∀ i, lam i ≤ 1 - 2 * R ^ 2 / w ^ 2) := by
  intro c R
  have hdiam : 0 < Metric.diam (K : Set E) := by rwa [hw.diam_coe]
  obtain ⟨n, x, lam, hn1, hn_le, haff, hx, hlam_pos, hlam_sum, hbal⟩ :=
    Metric.exists_affineIndependent_balanced_circumcenterContactSet K.nonempty K.isCompact
  have hprops := Metric.circumcenterContactSet_two_le_of_diam_pos K.isBounded hdiam hn1 hx
    (fun i ↦ (hlam_pos i).le) hlam_sum hbal
  rw [hw.diam_coe] at hprops
  exact ⟨n, x, lam, hprops.2.2.1, hn_le, haff, hx, hlam_pos, hlam_sum, hbal,
    hprops.2.2.2.1, hprops.2.2.2.2⟩

/-- **Four balanced circumsphere contacts in dimension three**: if `K ⊆ EuclideanSpace ℝ (Fin 3)`
has constant width `w > 0` and optimal circumradius `R` satisfying `w ^ 2 / 3 < R ^ 2`, then there
exist four affinely independent contacts `x : Fin 4 → EuclideanSpace ℝ (Fin 3)` and positive
balancing weights `lam : Fin 4 → ℝ` satisfying the contact inner-product and weight bounds. -/
theorem HasConstantWidth.exists_balanced_circumcenterContactSet_fin_three
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {w : ℝ} (hw : K.HasConstantWidth w)
    (hw_pos : 0 < w)
    (hR_gt : w ^ 2 / 3 <
      Metric.circumradius (K : Set (EuclideanSpace ℝ (Fin 3)))
        (Metric.circumcenter K.nonempty K.isCompact.isBounded) ^ 2) :
    let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
    let R := Metric.circumradius (K : Set (EuclideanSpace ℝ (Fin 3))) c
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (lam : Fin 4 → ℝ),
      AffineIndependent ℝ x ∧
      (∀ i, x i ∈ Metric.circumcenterContactSet (K : Set (EuclideanSpace ℝ (Fin 3))) c) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • (x i - c) = 0 ∧
      (∀ ⦃i j : Fin 4⦄, i ≠ j →
        1 - w ^ 2 / (2 * R ^ 2) ≤ ⟪R⁻¹ • (x i - c), R⁻¹ • (x j - c)⟫) ∧
      (∀ i, lam i ≤ 1 - 2 * R ^ 2 / w ^ 2) := by
  intro c R
  obtain ⟨n, x, lam, hn2, hn_le, haff, hx, hlam_pos, hlam_sum, hbal, hinner, hlam_le⟩ :=
    hw.exists_balanced_circumcenterContactSet hw_pos
  have hdiam : 0 < Metric.diam (K : Set (EuclideanSpace ℝ (Fin 3))) := by rwa [hw.diam_coe]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hn_le4 : n ≤ 4 := by simpa [hdim] using hn_le
  have hR_gt' : Metric.diam (K : Set (EuclideanSpace ℝ (Fin 3))) ^ 2 / 3 < R ^ 2 := by
    rwa [hw.diam_coe]
  have hn_eq : n = 4 :=
    Metric.card_balanced_circumcenterContactSet_eq_four_of_finrank_three hdim K.isBounded hdiam
      hn_le4 hx (fun i ↦ (hlam_pos i).le) hlam_sum hbal hR_gt'
  let e : Fin 4 ≃ Fin n := (finCongr hn_eq).symm
  refine ⟨x ∘ e, lam ∘ e, haff.comp_embedding e.toEmbedding, fun i ↦ hx (e i),
    fun i ↦ hlam_pos (e i), ?_, ?_, ?_, fun i ↦ hlam_le (e i)⟩
  · simpa using (Fintype.sum_equiv e (lam ∘ e) lam fun _ ↦ rfl).trans hlam_sum
  · simpa using (Fintype.sum_equiv e (fun i ↦ lam (e i) • (x (e i) - c))
      (fun j ↦ lam j • (x j - c)) fun _ ↦ rfl).trans hbal
  · intro i j hij
    exact hinner (e.injective.ne hij)

end ConstantWidthContacts

/-! ### Positive and Negative Euclidean Witnesses -/

section Witnesses

private lemma isCircumcenter_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    Metric.IsCircumcenter (Metric.closedBall (0 : E) r) 0 ∧
      Metric.circumradius (Metric.closedBall (0 : E) r) 0 = r := by
  have hrad0 : Metric.circumradius (Metric.closedBall (0 : E) r) 0 = r := by
    refine le_antisymm (Metric.circumradius_le (Metric.nonempty_closedBall.mpr hr) fun x hx ↦ ?_)
      ?_
    · simpa [dist_zero_left] using mem_closedBall_zero_iff.mp hx
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := (r / ‖v‖) • v
      have hu_mem : u ∈ Metric.closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr
          hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
      have hu_dist : dist (0 : E) u = r := by
        rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr hv_pos.le),
          div_mul_cancel₀ _ hv_pos.ne']
      exact hu_dist ▸ Metric.dist_le_circumradius Metric.isBounded_closedBall hu_mem 0
  refine ⟨Metric.isCircumcenter_iff.mpr fun y ↦ ?_, hrad0⟩
  rw [hrad0]
  by_cases hy : y = 0
  · subst hy; rw [hrad0]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let z : E := (-(r / ‖y‖)) • y
  have hz_mem : z ∈ Metric.closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hr hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
  have hz_dist : dist y z = ‖y‖ + r := by
    have hsub : y - z = (1 + r / ‖y‖) • y := by simp [z]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hy_pos.ne', add_comm]
  calc r ≤ ‖y‖ + r := le_add_of_nonneg_left hy_pos.le
    _ = dist y z := hz_dist.symm
    _ ≤ Metric.circumradius (Metric.closedBall (0 : E) r) y :=
        Metric.dist_le_circumradius Metric.isBounded_closedBall hz_mem y

/-- **Positive witness in `ℝ³`**: the unit closed ball `B = closedBall 0 1` in
`EuclideanSpace ℝ (Fin 3)` has constant width `2`, metric diameter `2`, satisfies the
`2`-ball-intersection property, sends the boundary point `e₀` with outer normal `e₀` to its
antipode `-e₀ ∈ B`, contains the concentric ball `closedBall 0 (2 - 1)`, has circumcenter `0` and
circumradius `1`, and admits balanced circumsphere contacts of cardinality `2 ≤ n ≤ 4`. -/
theorem witness_hasConstantWidth_closedBall_fin_three :
    let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one
    let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    B.HasConstantWidth 2 ∧
    Metric.diam (B : Set (EuclideanSpace ℝ (Fin 3))) = 2 ∧
    (∀ x, x ∈ B ↔ ∀ y ∈ B, dist x y ≤ 2) ∧
    (B.IsOuterNormal e₀ e₀ ∧ e₀ - (2 : ℝ) • e₀ ∈ B) ∧
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 - 1) ⊆ (B : Set _) ∧
    Metric.circumcenter B.nonempty B.isCompact.isBounded = 0 ∧
    Metric.circumradius (B : Set _) (Metric.circumcenter B.nonempty B.isCompact.isBounded) = 1 ∧
    ∃ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 3)) (lam : Fin n → ℝ),
      2 ≤ n ∧ n ≤ 4 ∧
      (∀ i, x i ∈ Metric.circumcenterContactSet (B : Set _) 0) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • (x i - 0) = 0 := by
  intro B e₀
  have hcw : B.HasConstantWidth 2 := by
    simpa only [mul_one] using
      hasConstantWidth_closedBall (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hout : B.IsOuterNormal e₀ e₀ :=
    (isOuterNormal_closedBall_zero_iff zero_lt_one).mpr ⟨he₀_norm, by simp⟩
  obtain ⟨hcc, hrad⟩ :=
    isCircumcenter_closedBall_zero (E := EuclideanSpace ℝ (Fin 3)) zero_le_one
  have hcc_B : Metric.IsCircumcenter (B : Set (EuclideanSpace ℝ (Fin 3))) 0 := by
    simpa only [B, coe_closedBall] using hcc
  have hc_eq : Metric.circumcenter B.nonempty B.isCompact.isBounded = 0 :=
    (Metric.eq_circumcenter_of_isCircumcenter B.nonempty B.isCompact.isBounded hcc_B).symm
  have hrad' :
      Metric.circumradius (B : Set _)
        (Metric.circumcenter B.nonempty B.isCompact.isBounded) = 1 := by
    rw [hc_eq]
    simpa only [B, coe_closedBall] using hrad
  obtain ⟨n, x, lam, hn2, hn_le, _, hx, hlam_pos, hlam_sum, hbal, _, _⟩ :=
    hcw.exists_balanced_circumcenterContactSet zero_lt_two
  rw [hc_eq] at hx hbal
  rw [finrank_euclideanSpace_fin] at hn_le
  exact ⟨hcw, hcw.diam_coe, hcw.mem_iff_forall_dist_le,
    ⟨hout, hcw.sub_smul_mem_of_isOuterNormal hout⟩,
    hcw.closedBall_sub_subset (by simp [B]), hc_eq, hrad',
    ⟨n, x, lam, hn2, hn_le, hx, hlam_pos, hlam_sum, hbal⟩⟩

end Witnesses

end ConvexBody

namespace Metric

/-- **Positive witness for forced 4-contact circumsphere**: for the `3`-dimensional regular
simplex witness of Jung's equality, `Metric.card_balanced_circumcenterContactSet_eq_succ_finrank`
forces `n = 4` balanced contacts. -/
theorem witness_card_balanced_circumcenterContactSet_eq_four :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : A.Nonempty) (hcomp : IsCompact A)
      (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (lam : Fin 4 → ℝ),
      AffineIndependent ℝ x ∧
      (∀ i, x i ∈ Metric.circumcenterContactSet A (Metric.circumcenter hA hcomp.isBounded)) ∧
      (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 ∧
      ∑ i, lam i • (x i - Metric.circumcenter hA hcomp.isBounded) = 0 := by
  obtain ⟨A, hA, hcomp, hdiam, heq⟩ :=
    Metric.exists_jung_equality (d := 3) (by decide)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hD2_pos : 0 < Metric.diam A ^ 2 := sq_pos_of_pos hdiam
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) *
      (1 - 2 * Metric.circumradius A (Metric.circumcenter hA hcomp.isBounded) ^ 2 /
        Metric.diam A ^ 2) < 1 := by
    norm_num at heq
    have hval : 1 - 2 * Metric.circumradius A (Metric.circumcenter hA hcomp.isBounded) ^ 2 /
        Metric.diam A ^ 2 = 1 / 4 := by
      field_simp [hD2_pos.ne']
      linarith
    rw [hdim, hval]
    norm_num
  obtain ⟨x, lam, haff, hx, hlam_pos, hlam_sum, hbal⟩ :=
    Metric.exists_balanced_circumcenterContactSet_eq_succ_finrank hA hcomp hdiam hlt
  let e : Fin 4 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) :=
    finCongr (by rw [hdim])
  refine ⟨A, hA, hcomp, x ∘ e, lam ∘ e, haff.comp_embedding e.toEmbedding,
    fun i ↦ hx (e i), fun i ↦ hlam_pos (e i), ?_, ?_⟩
  · simpa using (Fintype.sum_equiv e (lam ∘ e) lam fun _ ↦ rfl).trans hlam_sum
  · simpa using (Fintype.sum_equiv e (fun i ↦ lam (e i) • (x (e i) - _))
      (fun j ↦ lam j • (x j - _)) fun _ ↦ rfl).trans hbal

end Metric

namespace ConvexBody

section Witnesses

/-- The metric diameter of the `[0, 1] × [0, 2]` rectangle `rectOneTwoEuclideanFinTwo` is
`√5`. -/
theorem diam_rectOneTwoEuclideanFinTwo :
    Metric.diam (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 5 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := 0
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hp0 : p0 ∈ rectOneTwoEuclideanFinTwo := by simp [p0, mem_rectOneTwoEuclideanFinTwo]
  have hp1 : p1 ∈ rectOneTwoEuclideanFinTwo := by simp [p1, mem_rectOneTwoEuclideanFinTwo]
  have hdist_p01 : dist p0 p1 = Real.sqrt 5 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [p0, p1, zero_sub, PiLp.neg_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 5) fun x hx y hy ↦ ?_) ?_
  · rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo] at hx hy
    have h0 : (x 0 - y 0) ^ 2 ≤ 1 := by
      have hsub : -1 ≤ x 0 - y 0 ∧ x 0 - y 0 ≤ 1 :=
        ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
      nlinarith
    have h1 : (x 1 - y 1) ^ 2 ≤ 4 := by
      have hsub : -2 ≤ x 1 - y 1 ∧ x 1 - y 1 ≤ 2 :=
        ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
      nlinarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    exact Real.sqrt_le_sqrt (by linarith)
  · exact hdist_p01 ▸ Metric.dist_le_diam_of_mem rectOneTwoEuclideanFinTwo.isBounded hp0 hp1

/-- **Negative witness**: `rectOneTwoEuclideanFinTwo` (`[0, 1] × [0, 2]`) fails both constant width
and the ball-intersection property at `w = diam = √5` (since `(-1/2, 1)` lies within distance
`√5` of every point of the rectangle yet outside it). -/
theorem not_mem_iff_forall_dist_le_rectOneTwoEuclideanFinTwo :
    (∀ w : ℝ, ¬ rectOneTwoEuclideanFinTwo.HasConstantWidth w) ∧
    ¬ (∀ x : EuclideanSpace ℝ (Fin 2), x ∈ rectOneTwoEuclideanFinTwo ↔
        ∀ y ∈ rectOneTwoEuclideanFinTwo,
          dist x y ≤ Metric.diam (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ≠
      ⋂ y ∈ (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))),
        Metric.closedBall y
          (Metric.diam (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), 1]
  have hz_not : z ∉ rectOneTwoEuclideanFinTwo := by
    rw [mem_rectOneTwoEuclideanFinTwo]
    intro h
    have h0 : -(1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by simpa [z] using h.1
    linarith [h0.1]
  have hz_dist : ∀ y ∈ rectOneTwoEuclideanFinTwo,
      dist z y ≤ Metric.diam (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro y hy
    rw [diam_rectOneTwoEuclideanFinTwo]
    rw [mem_rectOneTwoEuclideanFinTwo] at hy
    have h0 : (-(1 / 2 : ℝ) - y 0) ^ 2 ≤ 9 / 4 := by
      have hsub : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ) - y 0 ∧ -(1 / 2 : ℝ) - y 0 ≤ -(1 / 2 : ℝ) :=
        ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩
      nlinarith
    have h1 : (1 - y 1) ^ 2 ≤ 1 := by
      have hsub : -1 ≤ 1 - y 1 ∧ 1 - y 1 ≤ 1 :=
        ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
      nlinarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [z, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨not_hasConstantWidth_rectOneTwoEuclideanFinTwo, fun h ↦ hz_not ((h z).mpr hz_dist),
    fun heq ↦ hz_not ?_⟩
  change z ∈ (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))
  rw [heq]
  simp only [mem_iInter, Metric.mem_closedBall]
  exact hz_dist

end Witnesses

end ConvexBody
