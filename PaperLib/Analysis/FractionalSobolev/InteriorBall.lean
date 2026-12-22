module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Euclidean Domain Distance, Interior/Exterior Sphere Conditions, and Quadratic Ball Barriers

This module develops reusable Euclidean domain and sphere-touching geometry for nonlocal PDEs
and fractional Orlicz–Sobolev boundary regularity:

1. **Boundary distance `PaperLib.Metric.domainDist`**: `domainDist Ω x = infDist x Ωᶜ` with
   nonnegativity, boundary/exterior vanishing, openness positivity, `1`-Lipschitz continuity,
   uniform boundedness for bounded domains, exact ball formula `max 0 (R - ‖x - c‖)`, affine
   scaling/translation invariance, quadratic unit-ball lower bound, and maximal inscribed ball
   inclusion `ball x (domainDist Ω x) ⊆ Ω`.
2. **Interior and exterior sphere conditions**: `PaperLib.Metric.HasInteriorBallAt`,
   `PaperLib.Metric.HasInteriorSphereCondition`,
   `PaperLib.Metric.HasUniformInteriorSphereCondition`, and
   `PaperLib.Metric.HasUniformExteriorBall`, with unit inward normal
   (`HasInteriorBallAt.unitNormal`), shrunk tangent ball containment
   (`HasInteriorBallAt.shrunkBall`), closest frontier point realization
   (`exists_closest_frontier_mem`), exterior-ball collinearity
   (`norm_sub_exterior_ball_center`), and conical annulus approach
   (`HasInteriorBallAt.mem_annulus_of_cone`).
3. **Quadratic ball barrier `PaperLib.Metric.quadBallBarrier`**: `max 0 (R ^ 2 - ‖x - c‖ ^ 2)`
   with Lipschitz regularity, two-sided equivalence with `domainDist (ball c R)`, and affine
   scaling.
4. **Concrete positive and negative witnesses**: uniform interior and exterior sphere conditions
   on Euclidean balls (`hasUniformInteriorSphereCondition_ball`, `hasUniformExteriorBall_ball`),
   empty-frontier exclusion of interior balls on `Set.univ` (`not_hasInteriorBallAt_univ`),
   exterior-sphere failure on punctured balls (`not_hasUniformExteriorBall_puncturedBall`),
   and failure of the interior sphere condition at a corner of the planar open unit square
   `openUnitSquare2D` in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `PaperLib.Metric.domainDist`, `PaperLib.Metric.domainDist_def`,
  `PaperLib.Metric.domainDist_apply`, `PaperLib.Metric.domainDist_nonneg`,
  `PaperLib.Metric.domainDist_eq_zero_of_notMem`, `PaperLib.Metric.domainDist_pos_of_mem_isOpen`,
  `PaperLib.Metric.lipschitzWith_domainDist`, `PaperLib.Metric.continuous_domainDist`,
  `PaperLib.Metric.bounded_domainDist_of_isBounded`, `PaperLib.Metric.domainDist_mono`,
  `PaperLib.Metric.domainDist_ball`, `PaperLib.Metric.domainDist_smul_add`,
  `PaperLib.Metric.domainDist_ball_unit_ge`, `PaperLib.Metric.ball_domainDist_subset`.
* `PaperLib.Metric.HasInteriorBallAt`, `PaperLib.Metric.HasInteriorSphereCondition`,
  `PaperLib.Metric.HasUniformInteriorSphereCondition`, `PaperLib.Metric.HasUniformExteriorBall`,
  `PaperLib.Metric.HasInteriorBallAt.unitNormal`,
  `PaperLib.Metric.HasInteriorBallAt.domainDist_segment_eq`,
  `PaperLib.Metric.HasInteriorBallAt.shrunkBall`, `PaperLib.Metric.exists_closest_frontier_mem`,
  `PaperLib.Metric.norm_sub_exterior_ball_center`,
  `PaperLib.Metric.HasInteriorBallAt.mem_annulus_of_cone`.
* `PaperLib.Metric.quadBallBarrier`, `PaperLib.Metric.quadBallBarrier_def`,
  `PaperLib.Metric.quadBallBarrier_apply`, `PaperLib.Metric.quadBallBarrier_nonneg`,
  `PaperLib.Metric.quadBallBarrier_eq_zero_of_notMem`,
  `PaperLib.Metric.lipschitzWith_quadBallBarrier`, `PaperLib.Metric.quadBallBarrier_le_const`,
  `PaperLib.Metric.domainDist_le_quadBallBarrier`,
  `PaperLib.Metric.quadBallBarrier_le_mul_domainDist`, `PaperLib.Metric.quadBallBarrier_smul_add`.
* `PaperLib.Metric.hasUniformInteriorSphereCondition_ball`,
  `PaperLib.Metric.hasUniformExteriorBall_ball`, `PaperLib.Metric.not_hasInteriorBallAt_univ`,
  `PaperLib.Metric.not_hasUniformExteriorBall_puncturedBall`, `PaperLib.Metric.openUnitSquare2D`,
  `PaperLib.Metric.not_hasInteriorSphereCondition_openUnitSquare2D`,
  `PaperLib.Metric.not_hasUniformInteriorSphereCondition_openUnitSquare2D`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, DOI `10.1007/978-3-642-61798-0`.
* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics, Vol. 2236, Springer, Cham, 2019, DOI `10.1007/978-3-030-15100-3`.
* X. Ros-Oton and J. Serra, *The Dirichlet problem for the fractional Laplacian: Regularity up to
  the boundary*, J. Math. Pures Appl. (2013), DOI `10.1016/j.matpur.2013.06.003`.
* J. Fernández Bonder and A. M. Salort, *Fractional order Orlicz-Sobolev spaces*, J. Funct. Anal.
  277 (2019), 333–367, DOI `10.1016/j.jfa.2019.04.003`.
* Pablo Ochoa, Ariel Salort, *Hopf's lemmas and boundary behaviour of solutions to the
  fractional Laplacian in Orlicz-Sobolev spaces*, arXiv:2411.13498 (2024) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology _root_.Metric
open scoped InnerProductSpace NNReal

namespace PaperLib.Metric

/-! ### 1. Distance to the complement (`domainDist`) -/

section DomainDist

variable {E : Type*} [PseudoMetricSpace E]

/-- Distance `d_Ω(x) = dist(x, Ωᶜ)` from a point `x` to the complement of a set `Ω`
(equal to `0` when `Ωᶜ = ∅`). -/
@[expose] def domainDist (Ω : Set E) (x : E) : ℝ :=
  _root_.Metric.infDist x Ωᶜ

/-- Function-level unfolding identity for `PaperLib.Metric.domainDist`. -/
theorem domainDist_def (Ω : Set E) : domainDist Ω = fun x ↦ _root_.Metric.infDist x Ωᶜ := by
  ext x; rfl

/-- Pointwise evaluation of `PaperLib.Metric.domainDist`. -/
@[simp, grind =]
theorem domainDist_apply (Ω : Set E) (x : E) :
    domainDist Ω x = _root_.Metric.infDist x Ωᶜ := rfl

/-- `domainDist Ω x` is always nonnegative. -/
theorem domainDist_nonneg (Ω : Set E) (x : E) : 0 ≤ domainDist Ω x :=
  infDist_nonneg

/-- Outside `Ω`, `domainDist Ω x` vanishes. -/
theorem domainDist_eq_zero_of_notMem {Ω : Set E} {x : E} (hx : x ∉ Ω) :
    domainDist Ω x = 0 :=
  infDist_zero_of_mem hx

/-- On the closure of `Ωᶜ`, `domainDist Ω x` vanishes. -/
theorem domainDist_eq_zero_of_mem_closure_compl {Ω : Set E} {x : E} (hx : x ∈ closure Ωᶜ) :
    domainDist Ω x = 0 :=
  infDist_zero_of_mem_closure hx

/-- On an open set `Ω` with nonempty complement, `domainDist Ω x` is strictly positive at every
point `x ∈ Ω`. -/
theorem domainDist_pos_of_mem_isOpen {Ω : Set E} {x : E} (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
    (hx : x ∈ Ω) : 0 < domainDist Ω x :=
  (hΩ.isClosed_compl.notMem_iff_infDist_pos hc).1 (not_not_intro hx)

/-- Characterization of positivity of `domainDist Ω x` for an open set `Ω` with nonempty
complement: `0 < domainDist Ω x ↔ x ∈ Ω`. -/
theorem domainDist_pos_iff_of_isOpen {Ω : Set E} {x : E} (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) :
    0 < domainDist Ω x ↔ x ∈ Ω := by
  rw [domainDist_apply, ← hΩ.isClosed_compl.notMem_iff_infDist_pos hc, mem_compl_iff, not_not]

/-- The distance to the complement of `Set.univ` is identically `0`. -/
theorem domainDist_univ (x : E) : domainDist (Set.univ : Set E) x = 0 := by
  simp [domainDist_apply]

/-- The distance to the complement of `∅` is identically `0`. -/
theorem domainDist_empty (x : E) : domainDist (∅ : Set E) x = 0 := by
  rw [domainDist_apply, compl_empty, infDist_zero_of_mem (mem_univ x)]

/-- `domainDist Ω` is `1`-Lipschitz on `E`. -/
theorem lipschitzWith_domainDist (Ω : Set E) : LipschitzWith 1 (domainDist Ω) := by
  simpa only [domainDist_def] using lipschitz_infDist_pt Ωᶜ

/-- `domainDist Ω` is continuous on `E`. -/
@[continuity, fun_prop]
theorem continuous_domainDist (Ω : Set E) : Continuous (domainDist Ω) :=
  (lipschitzWith_domainDist Ω).continuous

/-- Upper bound on `domainDist Ω x` by the distance to any exterior point `y ∉ Ω`. -/
theorem domainDist_le_dist_of_notMem {Ω : Set E} {x y : E} (hy : y ∉ Ω) :
    domainDist Ω x ≤ dist x y :=
  infDist_le_dist_of_mem hy

/-- `domainDist` is monotone under set inclusion whenever the larger set has nonempty
complement. -/
theorem domainDist_mono {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) (hc : Ω₂ᶜ.Nonempty) (x : E) :
    domainDist Ω₁ x ≤ domainDist Ω₂ x :=
  infDist_le_infDist_of_subset (compl_subset_compl.mpr hsub) hc

/-- The open ball of radius `domainDist Ω x` centered at `x` is contained in `Ω`. -/
theorem ball_domainDist_subset (Ω : Set E) (x : E) : ball x (domainDist Ω x) ⊆ Ω :=
  ball_infDist_compl_subset

/-- If `Ω` is bounded, then `domainDist Ω` is uniformly bounded above on all of `E`. -/
theorem bounded_domainDist_of_isBounded {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, domainDist Ω x ≤ C := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨a, _⟩
  · exact ⟨0, le_rfl, fun x ↦ by rw [domainDist_empty]⟩
  rcases Ωᶜ.eq_empty_or_nonempty with hcompl | ⟨b, hb⟩
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    rw [domainDist_apply, hcompl, infDist_empty]
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall a
  refine ⟨max R 0 + dist a b, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · have hxa : dist x a ≤ max R 0 := (mem_closedBall.mp (hR hx)).trans (le_max_left _ _)
    exact (domainDist_le_dist_of_notMem hb).trans ((dist_triangle x a b).trans (by linarith))
  · rw [domainDist_eq_zero_of_notMem hx]
    positivity

/-- If `Ω` is bounded, then `Set.range (domainDist Ω)` is a bounded subset of `ℝ`. -/
theorem isBounded_range_domainDist_of_isBounded {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (Set.range (domainDist Ω)) := by
  obtain ⟨C, _, hC⟩ := bounded_domainDist_of_isBounded hΩ
  refine isBounded_iff_subset_closedBall 0 |>.2 ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (domainDist_nonneg Ω x)]
  exact hC x

end DomainDist

section DomainDistNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a nontrivial real normed space, the distance to the complement of `ball c R` equals
`max 0 (R - ‖x - c‖)`. -/
theorem domainDist_ball [Nontrivial E] (c x : E) (R : ℝ) :
    domainDist (ball c R) x = max 0 (R - ‖x - c‖) := by
  by_cases hx : x ∈ ball c R
  · have hx_lt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    have hR : 0 < R := (norm_nonneg (x - c)).trans_lt hx_lt
    have hmax : max 0 (R - ‖x - c‖) = R - ‖x - c‖ := max_eq_right (sub_nonneg.mpr hx_lt.le)
    rw [hmax, domainDist_apply]
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hcompl_ne : (ball c R)ᶜ.Nonempty := by
      refine ⟨c + (R * ‖v‖⁻¹) • v, ?_⟩
      rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_norm, mul_one]
      exact lt_irrefl R
    refine le_antisymm ?_ ((le_infDist hcompl_ne).2 fun y hy ↦ ?_)
    · by_cases hxc : x = c
      · subst hxc
        let w : E := x + (R * ‖v‖⁻¹) • v
        have hw : w ∈ (ball x R)ᶜ := by
          rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_norm, mul_one]
          exact lt_irrefl R
        refine (infDist_le_dist_of_mem hw).trans_eq ?_
        rw [dist_eq_norm, sub_self, norm_zero, sub_zero, norm_sub_rev, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_norm,
          mul_one]
      · have hxc_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
        let w : E := c + (R * ‖x - c‖⁻¹) • (x - c)
        have hw : w ∈ (ball c R)ᶜ := by
          rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hxc_pos.ne', mul_one]
          exact lt_irrefl R
        refine (infDist_le_dist_of_mem hw).trans_eq ?_
        have hwx : w - x = (R * ‖x - c‖⁻¹ - 1) • (x - c) := by
          dsimp only [w]
          rw [sub_smul, one_smul]
          abel
        have hcoef : 0 ≤ R * ‖x - c‖⁻¹ - 1 := by
          rw [sub_nonneg, ← div_eq_mul_inv, one_le_div hxc_pos]
          exact hx_lt.le
        rw [dist_eq_norm, norm_sub_rev, hwx, norm_smul, Real.norm_of_nonneg hcoef, sub_mul,
          mul_assoc, inv_mul_cancel₀ hxc_pos.ne', mul_one, one_mul]
    · rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hy
      rw [dist_eq_norm]
      have htri : ‖y - c‖ ≤ ‖x - y‖ + ‖x - c‖ := by
        calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
          _ = ‖x - y‖ + ‖x - c‖ := by rw [norm_sub_rev]
      linarith
  · have hle : R ≤ ‖x - c‖ := by simpa [mem_ball, dist_eq_norm] using hx
    rw [domainDist_eq_zero_of_notMem hx, max_eq_left (sub_nonpos.mpr hle)]

/-- `domainDist` scales linearly under positive dilation and translation `z ↦ c + r • z`. -/
theorem domainDist_image_add_smul (Ω : Set E) (c x : E) {r : ℝ} (hr : 0 < r) :
    domainDist ((fun z ↦ c + r • z) '' Ω) (c + r • x) = r * domainDist Ω x := by
  let T : E ≃ E :=
    { toFun := fun z ↦ c + r • z
      invFun := fun w ↦ r⁻¹ • (w - c)
      left_inv := fun z ↦ by
        dsimp only
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := fun w ↦ by
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel] }
  have hcompl : ((fun z ↦ c + r • z) '' Ω)ᶜ = T '' Ωᶜ := by
    change (T '' Ω)ᶜ = T '' Ωᶜ
    exact (T.image_compl Ω).symm
  rw [domainDist_apply, domainDist_apply, hcompl]
  rcases Ωᶜ.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  have hne' : (T '' Ωᶜ).Nonempty := hne.image T
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hr]
    refine (le_infDist hne).2 fun y hy ↦ ?_
    rw [div_le_iff₀' hr]
    have hmem : T y ∈ T '' Ωᶜ := mem_image_of_mem T hy
    refine (infDist_le_dist_of_mem hmem).trans_eq ?_
    dsimp only [T]
    change dist (c + r • x) (c + r • y) = r * dist x y
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr.le]
  · refine (le_infDist hne').2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle : infDist x Ωᶜ ≤ dist x y := infDist_le_dist_of_mem hy
    calc r * infDist x Ωᶜ ≤ r * dist x y := mul_le_mul_of_nonneg_left hle hr.le
      _ = dist (c + r • x) (T y) := by
        change r * dist x y = dist (c + r • x) (c + r • y)
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg hr.le]

/-- Scaling and translation invariance of `domainDist` on balls:
`domainDist (ball (c + r • y) (r * R)) (c + r • x) = r * domainDist (ball y R) x` for `0 < r`. -/
theorem domainDist_smul_add (c y x : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    domainDist (ball (c + r • y) (r * R)) (c + r • x) = r * domainDist (ball y R) x := by
  have himg : (fun z : E ↦ c + r • z) '' ball y R = ball (c + r • y) (r * R) := by
    ext w
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hz) hr
    · intro hw
      refine ⟨y + r⁻¹ • (w - (c + r • y)), ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
        simpa [mem_ball, dist_eq_norm] using hw
      · rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
  rw [← himg, domainDist_image_add_smul (ball y R) c x hr]

/-- Quadratic lower bound on the distance to the boundary of the unit ball in any nontrivial
real normed space: `(1 / 2) * (1 - ‖x‖ ^ 2) ≤ domainDist (ball 0 1) x`. -/
theorem domainDist_ball_unit_ge [Nontrivial E] (x : E) :
    (1 / 2 : ℝ) * (1 - ‖x‖ ^ 2) ≤ domainDist (ball (0 : E) 1) x := by
  rw [domainDist_ball, sub_zero]
  have hsq : (1 / 2 : ℝ) * (1 - ‖x‖ ^ 2) ≤ 1 - ‖x‖ := by
    have hnn : 0 ≤ (1 - ‖x‖) ^ 2 := sq_nonneg _
    linarith
  exact hsq.trans (le_max_right 0 (1 - ‖x‖))

end DomainDistNormed

/-! ### 2. Interior and exterior sphere conditions -/

section SphereConditions

variable {E : Type*} [PseudoMetricSpace E]

/-- `Ω` satisfies an **interior ball condition** at `x₀` with center `y₀` and radius `r₀` if
`0 < r₀`, `ball y₀ r₀ ⊆ Ω`, and `x₀ ∈ frontier Ω ∩ sphere y₀ r₀`. -/
@[expose] def HasInteriorBallAt (Ω : Set E) (x₀ y₀ : E) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ball y₀ r₀ ⊆ Ω ∧ x₀ ∈ frontier Ω ∩ sphere y₀ r₀

/-- Unfolding identity for `PaperLib.Metric.HasInteriorBallAt`. -/
theorem hasInteriorBallAt_def (Ω : Set E) (x₀ y₀ : E) (r₀ : ℝ) :
    HasInteriorBallAt Ω x₀ y₀ r₀ =
      (0 < r₀ ∧ ball y₀ r₀ ⊆ Ω ∧ x₀ ∈ frontier Ω ∩ sphere y₀ r₀) := rfl

/-- Characterization of `PaperLib.Metric.HasInteriorBallAt`. -/
@[grind =]
theorem hasInteriorBallAt_iff {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ} :
    HasInteriorBallAt Ω x₀ y₀ r₀ ↔
      0 < r₀ ∧ ball y₀ r₀ ⊆ Ω ∧ x₀ ∈ frontier Ω ∧ x₀ ∈ sphere y₀ r₀ := by
  simp only [HasInteriorBallAt, mem_inter_iff]

/-- The radius of an interior ball is strictly positive. -/
theorem HasInteriorBallAt.pos {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : 0 < r₀ := h.1

/-- The open interior ball is contained in `Ω`. -/
theorem HasInteriorBallAt.ball_subset {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : ball y₀ r₀ ⊆ Ω := h.2.1

/-- The touching point `x₀` belongs to `frontier Ω`. -/
theorem HasInteriorBallAt.mem_frontier {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : x₀ ∈ frontier Ω := h.2.2.1

/-- The touching point `x₀` lies on the sphere `sphere y₀ r₀`. -/
theorem HasInteriorBallAt.mem_sphere {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : x₀ ∈ sphere y₀ r₀ := h.2.2.2

/-- Distance from the touching point `x₀` to the interior ball center `y₀` equals `r₀`. -/
theorem HasInteriorBallAt.dist_eq {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : dist x₀ y₀ = r₀ :=
  _root_.Metric.mem_sphere.mp h.mem_sphere

/-- `Ω` satisfies the **interior sphere condition** if every frontier point admits an interior
ball. -/
@[expose] def HasInteriorSphereCondition (Ω : Set E) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ y₀ r₀, HasInteriorBallAt Ω x₀ y₀ r₀

/-- Unfolding identity for `PaperLib.Metric.HasInteriorSphereCondition`. -/
theorem hasInteriorSphereCondition_def (Ω : Set E) :
    HasInteriorSphereCondition Ω =
      (∀ x₀ ∈ frontier Ω, ∃ y₀ r₀, HasInteriorBallAt Ω x₀ y₀ r₀) := rfl

/-- Characterization of `PaperLib.Metric.HasInteriorSphereCondition`. -/
@[grind =]
theorem hasInteriorSphereCondition_iff {Ω : Set E} :
    HasInteriorSphereCondition Ω ↔
      ∀ x₀ ∈ frontier Ω, ∃ y₀ r₀,
        0 < r₀ ∧ ball y₀ r₀ ⊆ Ω ∧ x₀ ∈ frontier Ω ∧ x₀ ∈ sphere y₀ r₀ := by
  simp only [HasInteriorSphereCondition, hasInteriorBallAt_iff]

/-- `Ω` satisfies the **uniform interior sphere condition** of radius `r₀ > 0` if every frontier
point admits an interior ball of fixed radius `r₀`. -/
@[expose] def HasUniformInteriorSphereCondition (Ω : Set E) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀, HasInteriorBallAt Ω x₀ y₀ r₀

/-- Unfolding identity for `PaperLib.Metric.HasUniformInteriorSphereCondition`. -/
theorem hasUniformInteriorSphereCondition_def (Ω : Set E) (r₀ : ℝ) :
    HasUniformInteriorSphereCondition Ω r₀ =
      (0 < r₀ ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀, HasInteriorBallAt Ω x₀ y₀ r₀) := rfl

/-- Characterization of `PaperLib.Metric.HasUniformInteriorSphereCondition`. -/
@[grind =]
theorem hasUniformInteriorSphereCondition_iff {Ω : Set E} {r₀ : ℝ} :
    HasUniformInteriorSphereCondition Ω r₀ ↔
      0 < r₀ ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀,
        0 < r₀ ∧ ball y₀ r₀ ⊆ Ω ∧ x₀ ∈ frontier Ω ∧ x₀ ∈ sphere y₀ r₀ := by
  simp only [HasUniformInteriorSphereCondition, hasInteriorBallAt_iff]

/-- The uniform interior sphere radius is strictly positive. -/
theorem HasUniformInteriorSphereCondition.pos {Ω : Set E} {r₀ : ℝ}
    (h : HasUniformInteriorSphereCondition Ω r₀) : 0 < r₀ := h.1

/-- A uniform interior sphere condition implies the pointwise interior sphere condition. -/
theorem HasUniformInteriorSphereCondition.hasInteriorSphereCondition {Ω : Set E} {r₀ : ℝ}
    (h : HasUniformInteriorSphereCondition Ω r₀) : HasInteriorSphereCondition Ω :=
  fun x₀ hx₀ ↦ let ⟨y₀, hy₀⟩ := h.2 x₀ hx₀; ⟨y₀, r₀, hy₀⟩

/-- `Ω` satisfies the **uniform exterior ball condition** of radius `r₀ > 0` if every frontier
point is touched by an exterior open ball `ball y₀ r₀ ⊆ Ωᶜ` of radius `r₀`. -/
@[expose] def HasUniformExteriorBall (Ω : Set E) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀, ball y₀ r₀ ⊆ Ωᶜ ∧ x₀ ∈ sphere y₀ r₀

/-- Unfolding identity for `PaperLib.Metric.HasUniformExteriorBall`. -/
theorem hasUniformExteriorBall_def (Ω : Set E) (r₀ : ℝ) :
    HasUniformExteriorBall Ω r₀ =
      (0 < r₀ ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀, ball y₀ r₀ ⊆ Ωᶜ ∧ x₀ ∈ sphere y₀ r₀) := rfl

/-- Characterization of `PaperLib.Metric.HasUniformExteriorBall`. -/
@[grind =]
theorem hasUniformExteriorBall_iff {Ω : Set E} {r₀ : ℝ} :
    HasUniformExteriorBall Ω r₀ ↔
      0 < r₀ ∧ ∀ x₀ ∈ frontier Ω, ∃ y₀, ball y₀ r₀ ⊆ Ωᶜ ∧ x₀ ∈ sphere y₀ r₀ := Iff.rfl

/-- The uniform exterior ball radius is strictly positive. -/
theorem HasUniformExteriorBall.pos {Ω : Set E} {r₀ : ℝ}
    (h : HasUniformExteriorBall Ω r₀) : 0 < r₀ := h.1

end SphereConditions

section InteriorBallGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Norm form of `HasInteriorBallAt.dist_eq`: `‖y₀ - x₀‖ = r₀`. -/
theorem HasInteriorBallAt.norm_sub_eq {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : ‖y₀ - x₀‖ = r₀ := by
  rw [norm_sub_rev, ← dist_eq_norm]
  exact h.dist_eq

end InteriorBallGroup

section InteriorBallNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inward unit normal `η := r₀⁻¹ • (y₀ - x₀)` of an interior ball has unit norm. -/
theorem HasInteriorBallAt.unitNormal {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) : ‖r₀⁻¹ • (y₀ - x₀)‖ = 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.pos.le, h.norm_sub_eq, inv_mul_cancel₀ h.pos.ne']

/-- Any shrunk open ball `ball (x₀ + r • η) r` with `r ≤ r₀` lies inside `ball y₀ r₀`. -/
theorem HasInteriorBallAt.ball_shrunk_subset {Ω : Set E} {x₀ y₀ : E} {r₀ r : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (hrr₀ : r ≤ r₀) :
    ball (x₀ + r • (r₀⁻¹ • (y₀ - x₀))) r ⊆ ball y₀ r₀ := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have _hr_pos : 0 < r := (norm_nonneg _).trans_lt hz
  let η : E := r₀⁻¹ • (y₀ - x₀)
  have hη : ‖η‖ = 1 := h.unitNormal
  have hdiff : (x₀ + r • η) - y₀ = (r - r₀) • η := by
    have hr₀ : r₀ • η = y₀ - x₀ := by
      dsimp only [η]
      rw [smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]
    calc (x₀ + r • η) - y₀ = r • η - (y₀ - x₀) := by abel
      _ = r • η - r₀ • η := by rw [hr₀]
      _ = (r - r₀) • η := (sub_smul r r₀ η).symm
  have hcenter : ‖(x₀ + r • η) - y₀‖ = r₀ - r := by
    rw [hdiff, norm_smul, hη, mul_one, Real.norm_of_nonpos (sub_nonpos.mpr hrr₀), neg_sub]
  calc ‖z - y₀‖ = ‖(z - (x₀ + r • η)) + ((x₀ + r • η) - y₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - (x₀ + r • η)‖ + ‖(x₀ + r • η) - y₀‖ := norm_add_le _ _
    _ < r + (r₀ - r) := by linarith
    _ = r₀ := by ring

/-- The boundary point `x₀` lies on the sphere of any shrunk ball `sphere (x₀ + r • η) r` with
`0 ≤ r`. -/
theorem HasInteriorBallAt.mem_sphere_shrunk {Ω : Set E} {x₀ y₀ : E} {r₀ r : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (hr : 0 ≤ r) :
    x₀ ∈ sphere (x₀ + r • (r₀⁻¹ • (y₀ - x₀))) r := by
  rw [_root_.Metric.mem_sphere, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hr, h.unitNormal, mul_one]

/-- Along the inward normal ray `t ↦ x₀ + t • η` for `0 ≤ t ≤ r₀`, the distance to `Ωᶜ`
equals `t`. -/
theorem HasInteriorBallAt.domainDist_segment_eq {Ω : Set E} {x₀ y₀ : E} {r₀ t : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (ht₀ : 0 ≤ t) (htr₀ : t ≤ r₀) :
    domainDist Ω (x₀ + t • (r₀⁻¹ • (y₀ - x₀))) = t := by
  let η : E := r₀⁻¹ • (y₀ - x₀)
  let z : E := x₀ + t • η
  change domainDist Ω z = t
  have hη : ‖η‖ = 1 := h.unitNormal
  have hzx₀ : dist z x₀ = t := by
    dsimp only [z]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀, hη, mul_one]
  have hx₀_cl : x₀ ∈ closure Ωᶜ := by
    rw [closure_compl, mem_compl_iff]
    exact h.mem_frontier.2
  have hcompl_ne : Ωᶜ.Nonempty := by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty] at hnot
    have hΩ : Ω = Set.univ := compl_empty_iff.mp hnot
    have hfr := h.mem_frontier
    rw [hΩ, frontier_univ] at hfr
    exact hfr
  refine le_antisymm ?_ ?_
  · rw [domainDist_apply, ← infDist_closure]
    exact (infDist_le_dist_of_mem hx₀_cl).trans_eq hzx₀
  · rw [domainDist_apply, le_infDist hcompl_ne]
    intro w hw
    refine le_of_not_gt fun hlt ↦ hw (h.ball_subset (h.ball_shrunk_subset htr₀ ?_))
    simpa [mem_ball, dist_comm] using hlt

/-- Collinearity of the closest frontier point with an exterior touching ball: if `0 < r₀`, `x ∈ Ω`,
`‖x - x₀‖ = domainDist Ω x`, `ball y₀ r₀ ⊆ Ωᶜ`, and `x₀ ∈ sphere y₀ r₀`, then
`‖x - y₀‖ - r₀ = domainDist Ω x`. -/
theorem norm_sub_exterior_ball_center {Ω : Set E} {x x₀ y₀ : E} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hx : x ∈ Ω) (hx₀ : ‖x - x₀‖ = domainDist Ω x)
    (hball : ball y₀ r₀ ⊆ Ωᶜ) (hsphere : x₀ ∈ sphere y₀ r₀) :
    ‖x - y₀‖ - r₀ = domainDist Ω x := by
  have hy₀_not : y₀ ∉ Ω := hball (mem_ball_self hr₀)
  have hxy₀_ne : x ≠ y₀ := fun h ↦ hy₀_not (h ▸ hx)
  have hxy₀_pos : 0 < ‖x - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀_ne)
  have hx_not_ball : x ∉ ball y₀ r₀ := fun hmem ↦ hball hmem hx
  have hr₀_le : r₀ ≤ ‖x - y₀‖ := by simpa [mem_ball, dist_eq_norm] using hx_not_ball
  have hx₀y₀ : ‖x₀ - y₀‖ = r₀ := by simpa [mem_sphere, dist_eq_norm] using hsphere
  have hupper : ‖x - y₀‖ - r₀ ≤ domainDist Ω x := by
    have htri : ‖x - y₀‖ ≤ ‖x - x₀‖ + ‖x₀ - y₀‖ := by
      calc ‖x - y₀‖ = ‖(x - x₀) + (x₀ - y₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀ - y₀‖ := norm_add_le _ _
    linarith
  have hlower : domainDist Ω x ≤ ‖x - y₀‖ - r₀ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (r₀ / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₀) (half_pos hε)
    have hδ_lt_r₀ : δ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    let r' : ℝ := r₀ - δ
    have _hr'_pos : 0 < r' := sub_pos.mpr hδ_lt_r₀
    have hr'_lt : r' < r₀ := sub_lt_self r₀ hδ_pos
    let w : E := y₀ + (r' * ‖x - y₀‖⁻¹) • (x - y₀)
    have hw_mem : w ∈ Ωᶜ := by
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hxy₀_pos.ne', mul_one]
      exact hr'_lt
    have hxw_eq : x - w = (1 - r' * ‖x - y₀‖⁻¹) • (x - y₀) := by
      dsimp only [w]
      rw [sub_smul, one_smul]
      abel
    have hcoef_nn : 0 ≤ 1 - r' * ‖x - y₀‖⁻¹ := by
      rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hxy₀_pos]
      exact hr'_lt.le.trans hr₀_le
    have hdist_xw : dist x w = ‖x - y₀‖ - r' := by
      rw [dist_eq_norm, hxw_eq, norm_smul, Real.norm_of_nonneg hcoef_nn, sub_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hxy₀_pos.ne', mul_one]
    have hle := (domainDist_le_dist_of_notMem hw_mem).trans_eq hdist_xw
    linarith
  exact le_antisymm hupper hlower

end InteriorBallNormed

section InteriorBallProper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- In a proper real normed space (in particular, any finite-dimensional real inner product space),
every point `x ∈ Ω` of a set with nonempty complement has a closest frontier point
`x₀ ∈ frontier Ω` realizing `‖x - x₀‖ = domainDist Ω x`. -/
theorem exists_closest_frontier_mem {Ω : Set E} {x : E} (hx : x ∈ Ω) (hc : Ωᶜ.Nonempty) :
    ∃ x₀ ∈ frontier Ω, ‖x - x₀‖ = domainDist Ω x := by
  obtain ⟨x₀, hx₀_cl, hdist⟩ := exists_mem_closure_infDist_eq_dist hc x
  have hx₀_not_int : x₀ ∉ interior Ω := by
    rwa [closure_compl, mem_compl_iff] at hx₀_cl
  have hx₀_clΩ : x₀ ∈ closure Ω := by
    by_cases hd0 : domainDist Ω x = 0
    · have hxx₀ : x = x₀ := dist_eq_zero.mp (by rw [← hdist, ← domainDist_apply, hd0])
      exact hxx₀ ▸ subset_closure hx
    · have hd_pos : 0 < domainDist Ω x := (domainDist_nonneg Ω x).lt_of_ne' hd0
      have hxx₀_pos : 0 < ‖x - x₀‖ := by
        rwa [← dist_eq_norm, ← hdist, ← domainDist_apply]
      rw [_root_.Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (1 / 2) (ε / (2 * ‖x - x₀‖))
      have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
      have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let t : ℝ := 1 - δ
      have ht_pos : 0 < t := sub_pos.mpr hδ_lt_one
      have ht_lt_one : t < 1 := sub_lt_self 1 hδ_pos
      let z : E := x + t • (x₀ - x)
      refine ⟨z, ball_domainDist_subset Ω x ?_, ?_⟩
      · dsimp only [z]
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le, norm_sub_rev, ← dist_eq_norm, ← hdist, ← domainDist_apply]
        exact mul_lt_of_lt_one_left hd_pos ht_lt_one
      · have hzx₀ : z - x₀ = -δ • (x₀ - x) := by
          dsimp only [z, t]
          rw [sub_smul, one_smul]
          module
        rw [dist_comm, dist_eq_norm, hzx₀, norm_smul, norm_neg, Real.norm_of_nonneg hδ_pos.le,
          norm_sub_rev]
        have hδ_le : δ ≤ ε / (2 * ‖x - x₀‖) := min_le_right _ _
        calc δ * ‖x - x₀‖ ≤ (ε / (2 * ‖x - x₀‖)) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
          _ = ε / 2 := by field_simp [hxx₀_pos.ne']
          _ < ε := half_lt_self hε
  refine ⟨x₀, ⟨hx₀_clΩ, hx₀_not_int⟩, ?_⟩
  rw [← dist_eq_norm, ← hdist, domainDist_apply]

end InteriorBallProper

section InteriorBallInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `r ∈ (0, r₀)`, the punctured closed shrunk ball `closedBall (x₀ + r • η) r \ {x₀}`
is strictly contained in the original interior ball `ball y₀ r₀`. -/
theorem HasInteriorBallAt.closedBall_sdiff_subset {Ω : Set E} {x₀ y₀ : E} {r₀ r : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (hr : r ∈ Ioo 0 r₀) :
    closedBall (x₀ + r • (r₀⁻¹ • (y₀ - x₀))) r \ {x₀} ⊆ ball y₀ r₀ := by
  let η : E := r₀⁻¹ • (y₀ - x₀)
  let x_r : E := x₀ + r • η
  change closedBall x_r r \ {x₀} ⊆ ball y₀ r₀
  intro z ⟨hz_ball, hz_ne⟩
  rw [mem_closedBall, dist_eq_norm] at hz_ball
  rw [mem_ball, dist_eq_norm]
  have hη : ‖η‖ = 1 := h.unitNormal
  have hdiff : x_r - y₀ = -(r₀ - r) • η := by
    have hr₀ : r₀ • η = y₀ - x₀ := by
      dsimp only [η]
      rw [smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]
    dsimp only [x_r]
    calc (x₀ + r • η) - y₀ = r • η - (y₀ - x₀) := by abel
      _ = r • η - r₀ • η := by rw [hr₀]
      _ = -(r₀ - r) • η := by rw [neg_sub, sub_smul]
  have hcenter : ‖x_r - y₀‖ = r₀ - r := by
    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le), hη, mul_one]
  have htri_norm : ‖z - y₀‖ ≤ ‖z - x_r‖ + (r₀ - r) := by
    calc ‖z - y₀‖ = ‖(z - x_r) + (x_r - y₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - x_r‖ + ‖x_r - y₀‖ := norm_add_le _ _
      _ = ‖z - x_r‖ + (r₀ - r) := by rw [hcenter]
  have htri : ‖z - y₀‖ ≤ r₀ := by linarith
  refine lt_of_le_of_ne htri fun heq ↦ hz_ne ?_
  rw [mem_singleton_iff]
  have hzx_r_norm : ‖z - x_r‖ = r := by linarith
  have hsq : ‖z - y₀‖ ^ 2 =
      ‖z - x_r‖ ^ 2 + 2 * ⟪z - x_r, x_r - y₀⟫_ℝ + ‖x_r - y₀‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (z - x_r) (x_r - y₀)
  have hinner : ⟪z - x_r, x_r - y₀⟫_ℝ = r * (r₀ - r) := by
    rw [heq, hzx_r_norm, hcenter] at hsq
    linarith
  have hcol_sq : ‖(r₀ - r) • (z - x_r) - r • (x_r - y₀)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le), Real.norm_of_nonneg hr.1.le,
      hzx_r_norm, hcenter, hinner]
    ring
  have hcol : (r₀ - r) • (z - x_r) = r • (x_r - y₀) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol_sq))
  have hcancel : z - x_r = -r • η := by
    have hdiff_r : r₀ - r ≠ 0 := (sub_pos.mpr hr.2).ne'
    calc z - x_r = (r₀ - r)⁻¹ • ((r₀ - r) • (z - x_r)) := by
          rw [smul_smul, inv_mul_cancel₀ hdiff_r, one_smul]
      _ = (r₀ - r)⁻¹ • (r • (x_r - y₀)) := by rw [hcol]
      _ = (r₀ - r)⁻¹ • (r • (-(r₀ - r) • η)) := by rw [hdiff]
      _ = -((r₀ - r)⁻¹ * (r * (r₀ - r))) • η := by module
      _ = -r • η := by
          have : (r₀ - r)⁻¹ * (r * (r₀ - r)) = r := by field_simp [hdiff_r]
          rw [this]
  calc z = x_r + (z - x_r) := (add_sub_cancel _ _).symm
    _ = (x₀ + r • η) + (-r • η) := by rw [hcancel]
    _ = x₀ := by module

/-- The closed shrunk ball `closedBall (x₀ + r • η) r` meets `frontier Ω` exclusively at
`{x₀}` when `r ∈ (0, r₀)`. -/
theorem HasInteriorBallAt.frontier_inter_closedBall_shrunk {Ω : Set E} {x₀ y₀ : E} {r₀ r : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (hr : r ∈ Ioo 0 r₀) :
    frontier Ω ∩ closedBall (x₀ + r • (r₀⁻¹ • (y₀ - x₀))) r = {x₀} := by
  let x_r : E := x₀ + r • (r₀⁻¹ • (y₀ - x₀))
  change frontier Ω ∩ closedBall x_r r = {x₀}
  refine Subset.antisymm (fun z ⟨hz_fr, hz_cb⟩ ↦ ?_) ?_
  · by_contra hzne
    have hz_ball : z ∈ ball y₀ r₀ := h.closedBall_sdiff_subset hr ⟨hz_cb, hzne⟩
    have hz_int : z ∈ interior Ω := (interior_maximal h.ball_subset isOpen_ball) hz_ball
    exact hz_fr.2 hz_int
  · rw [singleton_subset_iff, mem_inter_iff]
    exact ⟨h.mem_frontier, sphere_subset_closedBall (h.mem_sphere_shrunk hr.1.le)⟩

/-- Combined shrunk-ball package for an interior ball at `x₀`: for `r ∈ (0, r₀)`, setting
`x_r := x₀ + r • (r₀⁻¹ • (y₀ - x₀))`, we obtain `closedBall x_r r \ {x₀} ⊆ ball y₀ r₀`,
`ball y₀ r₀ ⊆ Ω`, `x₀ ∈ sphere x_r r`, `frontier Ω ∩ closedBall x_r r = {x₀}`, and
`ball x_r r ⊆ Ω`. -/
theorem HasInteriorBallAt.shrunkBall {Ω : Set E} {x₀ y₀ : E} {r₀ r : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (hr : r ∈ Ioo 0 r₀) :
    let x_r := x₀ + r • (r₀⁻¹ • (y₀ - x₀))
    closedBall x_r r \ {x₀} ⊆ ball y₀ r₀ ∧ ball y₀ r₀ ⊆ Ω ∧ x₀ ∈ sphere x_r r ∧
      frontier Ω ∩ closedBall x_r r = {x₀} ∧ ball x_r r ⊆ Ω :=
  ⟨h.closedBall_sdiff_subset hr, h.ball_subset, h.mem_sphere_shrunk hr.1.le,
    h.frontier_inter_closedBall_shrunk hr, (h.ball_shrunk_subset hr.2.le).trans h.ball_subset⟩

/-- Exact Euclidean collinearity with an exterior touching ball: if `0 < r₀`, `x ∈ Ω`,
`‖x - x₀‖ = domainDist Ω x`, `ball y₀ r₀ ⊆ Ωᶜ`, and `x₀ ∈ sphere y₀ r₀`, then
`r₀ • (x - x₀) = domainDist Ω x • (x₀ - y₀)`. -/
theorem smul_sub_eq_domainDist_smul_sub_of_exterior_ball {Ω : Set E} {x x₀ y₀ : E} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hx : x ∈ Ω) (hx₀ : ‖x - x₀‖ = domainDist Ω x)
    (hball : ball y₀ r₀ ⊆ Ωᶜ) (hsphere : x₀ ∈ sphere y₀ r₀) :
    r₀ • (x - x₀) = domainDist Ω x • (x₀ - y₀) := by
  have hnorm_eq : ‖x - y₀‖ = domainDist Ω x + r₀ := by
    linarith [norm_sub_exterior_ball_center hr₀ hx hx₀ hball hsphere]
  have hx₀y₀ : ‖x₀ - y₀‖ = r₀ := by simpa [mem_sphere, dist_eq_norm] using hsphere
  have hsq : ‖x - y₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x - x₀, x₀ - y₀⟫_ℝ + ‖x₀ - y₀‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (x - x₀) (x₀ - y₀)
  have hinner : ⟪x - x₀, x₀ - y₀⟫_ℝ = domainDist Ω x * r₀ := by
    rw [hnorm_eq, hx₀, hx₀y₀] at hsq
    linarith
  have hdiff_sq : ‖r₀ • (x - x₀) - domainDist Ω x • (x₀ - y₀)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hr₀.le, Real.norm_of_nonneg (domainDist_nonneg Ω x),
      hx₀, hx₀y₀, hinner]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Conical annulus membership and quadratic depth estimate for Hopf's boundary point lemma:
for `0 < r`, any point `x` in the inward cone `⟪x - x₀, η⟫_ℝ > c_β * ‖x - x₀‖` with
`0 < ‖x - x₀‖ < r * min c_β ρ` lies in the annulus `ball x_r r \ closedBall x_r (r * (1 - ρ))`
and satisfies `2 * r * c_β * ‖x - x₀‖ - ‖x - x₀‖ ^ 2 ≤ r ^ 2 - ‖x - x_r‖ ^ 2`. -/
theorem HasInteriorBallAt.mem_annulus_of_cone {Ω : Set E} {x₀ y₀ x : E} {r₀ r ρ c_β : ℝ}
    (h : HasInteriorBallAt Ω x₀ y₀ r₀) (hr : 0 < r) (hx_pos : 0 < ‖x - x₀‖)
    (hx_lt : ‖x - x₀‖ < r * min c_β ρ)
    (hcone : c_β * ‖x - x₀‖ < ⟪x - x₀, r₀⁻¹ • (y₀ - x₀)⟫_ℝ) :
    let η := r₀⁻¹ • (y₀ - x₀)
    let x_r := x₀ + r • η
    x ∈ ball x_r r \ closedBall x_r (r * (1 - ρ)) ∧
      2 * r * c_β * ‖x - x₀‖ - ‖x - x₀‖ ^ 2 ≤ r ^ 2 - ‖x - x_r‖ ^ 2 := by
  intro η x_r
  have hη : ‖η‖ = 1 := h.unitNormal
  have hexp : ‖x - x_r‖ ^ 2 = ‖x - x₀‖ ^ 2 + r ^ 2 - 2 * r * ⟪x - x₀, η⟫_ℝ := by
    have hsub : x - x_r = (x - x₀) - r • η := by dsimp only [x_r]; abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hη, mul_one,
      inner_smul_right]
    ring
  have hquad : 2 * r * c_β * ‖x - x₀‖ - ‖x - x₀‖ ^ 2 ≤ r ^ 2 - ‖x - x_r‖ ^ 2 := by
    have hmul : 2 * r * (c_β * ‖x - x₀‖) < 2 * r * ⟪x - x₀, η⟫_ℝ :=
      mul_lt_mul_of_pos_left hcone (by positivity)
    linarith
  have hx_lt_cβ : ‖x - x₀‖ < r * c_β :=
    hx_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le)
  have hx_lt_ρ : ‖x - x₀‖ < r * ρ :=
    hx_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le)
  have hpos_diff : 0 < 2 * r * c_β * ‖x - x₀‖ - ‖x - x₀‖ ^ 2 := by
    have _hcβ_pos : 0 < c_β := by
      have : 0 < r * c_β := hx_pos.trans hx_lt_cβ
      exact pos_of_mul_pos_right this hr.le
    have h1 : ‖x - x₀‖ < 2 * r * c_β := by nlinarith
    have h2 : 0 < ‖x - x₀‖ * (2 * r * c_β - ‖x - x₀‖) := mul_pos hx_pos (sub_pos.mpr h1)
    linarith
  have hnorm_lt_r : ‖x - x_r‖ < r := by
    have hsq_lt : ‖x - x_r‖ ^ 2 < r ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq_lt
  have hnorm_gt_inner : r * (1 - ρ) < ‖x - x_r‖ := by
    have hxr_x₀ : ‖x_r - x₀‖ = r := by
      dsimp only [x_r]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hη, mul_one]
    have htri : ‖x_r - x₀‖ ≤ ‖x - x_r‖ + ‖x - x₀‖ := by
      calc ‖x_r - x₀‖ = ‖(x_r - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x_r - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ = ‖x - x_r‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
    linarith
  refine ⟨⟨?_, ?_⟩, hquad⟩
  · simpa [mem_ball, dist_eq_norm] using hnorm_lt_r
  · simpa [mem_closedBall, dist_eq_norm, not_le] using hnorm_gt_inner

end InteriorBallInnerProduct

/-! ### 3. Quadratic ball barrier (`quadBallBarrier`) -/

section QuadBallBarrier

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic ball barrier `q_{c,R}(x) = max 0 (R ^ 2 - ‖x - c‖ ^ 2)`. -/
@[expose] def quadBallBarrier (c : E) (R : ℝ) (x : E) : ℝ :=
  max 0 (R ^ 2 - ‖x - c‖ ^ 2)

/-- Function-level unfolding identity for `PaperLib.Metric.quadBallBarrier`. -/
theorem quadBallBarrier_def (c : E) (R : ℝ) :
    quadBallBarrier c R = fun x ↦ max 0 (R ^ 2 - ‖x - c‖ ^ 2) := by
  ext x; rfl

/-- Pointwise evaluation of `PaperLib.Metric.quadBallBarrier`. -/
@[simp, grind =]
theorem quadBallBarrier_apply (c : E) (R : ℝ) (x : E) :
    quadBallBarrier c R x = max 0 (R ^ 2 - ‖x - c‖ ^ 2) := rfl

/-- `quadBallBarrier` is always nonnegative. -/
theorem quadBallBarrier_nonneg (c : E) (R : ℝ) (x : E) : 0 ≤ quadBallBarrier c R x :=
  le_max_left 0 _

/-- Outside `ball c R` (for `0 ≤ R`), `quadBallBarrier c R x` vanishes. -/
theorem quadBallBarrier_eq_zero_of_notMem {c x : E} {R : ℝ} (hR : 0 ≤ R) (hx : x ∉ ball c R) :
    quadBallBarrier c R x = 0 := by
  have hle : R ≤ ‖x - c‖ := by simpa [mem_ball, dist_eq_norm] using hx
  have hsq : R ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ hR hle 2
  rw [quadBallBarrier_apply, max_eq_left (sub_nonpos.mpr hsq)]

/-- Inside `ball c R`, `quadBallBarrier c R x` is strictly positive. -/
theorem quadBallBarrier_pos_of_mem {c x : E} {R : ℝ} (hx : x ∈ ball c R) :
    0 < quadBallBarrier c R x := by
  have hlt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have hsq : ‖x - c‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [quadBallBarrier_apply]
  exact lt_max_of_lt_right (sub_pos.mpr hsq)

/-- Global upper bound `quadBallBarrier c R x ≤ R ^ 2`. -/
theorem quadBallBarrier_le_const (c : E) (R : ℝ) (x : E) : quadBallBarrier c R x ≤ R ^ 2 :=
  max_le (sq_nonneg R) (sub_le_self _ (sq_nonneg _))

/-- `quadBallBarrier c R` is globally `(2 * R)`-Lipschitz when `0 ≤ R`. -/
theorem lipschitzWith_quadBallBarrier (c : E) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (⟨2 * R, mul_nonneg zero_le_two hR⟩ : ℝ≥0) (quadBallBarrier c R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change |quadBallBarrier c R x - quadBallBarrier c R y| ≤ 2 * R * dist x y
  rw [dist_eq_norm]
  suffices h : ∀ a b : E, quadBallBarrier c R a - quadBallBarrier c R b ≤ 2 * R * ‖a - b‖ by
    exact abs_sub_le_iff.mpr ⟨h x y, by rw [norm_sub_rev]; exact h y x⟩
  intro a b
  by_cases ha : ‖a - c‖ ≤ R
  · by_cases hb : ‖b - c‖ ≤ R
    · rw [quadBallBarrier_apply, quadBallBarrier_apply,
        max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ha 2)),
        max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb 2))]
      have hfac : R ^ 2 - ‖a - c‖ ^ 2 - (R ^ 2 - ‖b - c‖ ^ 2) =
          (‖b - c‖ + ‖a - c‖) * (‖b - c‖ - ‖a - c‖) := by ring
      rw [hfac]
      have htri : ‖b - c‖ - ‖a - c‖ ≤ ‖a - b‖ := by
        rw [norm_sub_rev a b]
        have hsum : ‖b - c‖ ≤ ‖b - a‖ + ‖a - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (b - a) (a - c)
        exact sub_le_iff_le_add.mpr hsum
      calc (‖b - c‖ + ‖a - c‖) * (‖b - c‖ - ‖a - c‖)
          ≤ (‖b - c‖ + ‖a - c‖) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_left htri (add_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (2 * R) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · push Not at hb
      rw [quadBallBarrier_apply, quadBallBarrier_apply,
        max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ha 2)),
        max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hR hb.le 2)), sub_zero]
      have hfac : R ^ 2 - ‖a - c‖ ^ 2 = (R + ‖a - c‖) * (R - ‖a - c‖) := by ring
      rw [hfac]
      have htri : R - ‖a - c‖ ≤ ‖a - b‖ := by
        have h1 : ‖b - c‖ - ‖a - c‖ ≤ ‖a - b‖ := by
          rw [norm_sub_rev a b]
          have hsum : ‖b - c‖ ≤ ‖b - a‖ + ‖a - c‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (b - a) (a - c)
          exact sub_le_iff_le_add.mpr hsum
        linarith
      calc (R + ‖a - c‖) * (R - ‖a - c‖)
          ≤ (R + ‖a - c‖) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_left htri (add_nonneg hR (norm_nonneg _))
        _ ≤ (2 * R) * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · push Not at ha
    rw [quadBallBarrier_apply, max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hR ha.le 2)),
      zero_sub, neg_le]
    have hnn : 0 ≤ quadBallBarrier c R b := quadBallBarrier_nonneg c R b
    linarith [mul_nonneg (mul_nonneg zero_le_two hR) (norm_nonneg (a - b))]

section QuadBallNormedSpace

variable [NormedSpace ℝ E]

/-- Lower bound comparing `domainDist (ball c R)` with `quadBallBarrier c R`:
for `0 ≤ R`, `R * domainDist (ball c R) x ≤ quadBallBarrier c R x`. -/
theorem mul_domainDist_le_quadBallBarrier (c x : E) {R : ℝ} (hR : 0 ≤ R) :
    R * domainDist (ball c R) x ≤ quadBallBarrier c R x := by
  by_cases hx : x ∈ ball c R
  · have hx_lt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    have hdist : domainDist (ball c R) x ≤ R - ‖x - c‖ := by
      by_cases hxc : x = c
      · subst hxc
        rw [sub_self, norm_zero, sub_zero]
        have hR_pos : 0 < R := by simpa [mem_ball, dist_self] using hx
        by_cases hsubsing : Subsingleton E
        · have hcompl : (ball x R)ᶜ = ∅ := by
            ext z
            simp [Subsingleton.elim z x, hR_pos]
          rw [domainDist_apply, hcompl, infDist_empty]
          exact hR
        · rw [not_subsingleton_iff_nontrivial] at hsubsing
          obtain ⟨v, hv⟩ := exists_ne (0 : E)
          have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
          have hw : x + (R * ‖v‖⁻¹) • v ∉ ball x R := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_norm, mul_one]
            exact lt_irrefl R
          refine (domainDist_le_dist_of_notMem hw).trans_eq ?_
          rw [dist_eq_norm, norm_sub_rev, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hv_norm, mul_one]
      · have hxc_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
        have hmem : c + (R * ‖x - c‖⁻¹) • (x - c) ∉ ball c R := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hxc_pos.ne', mul_one]
          exact lt_irrefl R
        have hle : domainDist (ball c R) x ≤ dist x (c + (R * ‖x - c‖⁻¹) • (x - c)) :=
          domainDist_le_dist_of_notMem hmem
        have hwx : (c + (R * ‖x - c‖⁻¹) • (x - c)) - x = (R * ‖x - c‖⁻¹ - 1) • (x - c) := by
          rw [sub_smul, one_smul]; abel
        have hcoef : 0 ≤ R * ‖x - c‖⁻¹ - 1 := by
          rw [sub_nonneg, ← div_eq_mul_inv, one_le_div hxc_pos]
          exact hx_lt.le
        rw [dist_eq_norm, norm_sub_rev, hwx, norm_smul, Real.norm_of_nonneg hcoef, sub_mul,
          mul_assoc, inv_mul_cancel₀ hxc_pos.ne', mul_one, one_mul] at hle
        exact hle
    have hmul : R * domainDist (ball c R) x ≤ R * (R - ‖x - c‖) :=
      mul_le_mul_of_nonneg_left hdist hR
    have hq : R * (R - ‖x - c‖) ≤ R ^ 2 - ‖x - c‖ ^ 2 := by
      have : R ^ 2 - ‖x - c‖ ^ 2 - R * (R - ‖x - c‖) = ‖x - c‖ * (R - ‖x - c‖) := by ring
      nlinarith [norm_nonneg (x - c)]
    exact hmul.trans (hq.trans (le_max_right 0 _))
  · rw [domainDist_eq_zero_of_notMem hx, mul_zero]
    exact quadBallBarrier_nonneg c R x

/-- For `1 ≤ R`, `domainDist (ball c R) x ≤ quadBallBarrier c R x` everywhere on `E`. -/
theorem domainDist_le_quadBallBarrier (c x : E) {R : ℝ} (hR : 1 ≤ R) :
    domainDist (ball c R) x ≤ quadBallBarrier c R x := by
  have h1 : domainDist (ball c R) x ≤ R * domainDist (ball c R) x :=
    le_mul_of_one_le_left (domainDist_nonneg _ _) hR
  exact h1.trans (mul_domainDist_le_quadBallBarrier c x (zero_le_one.trans hR))

/-- On a nontrivial real normed space, `quadBallBarrier c R x ≤ 2 * R * domainDist (ball c R) x`
whenever `0 ≤ R`. -/
theorem quadBallBarrier_le_mul_domainDist [Nontrivial E] (c x : E) {R : ℝ} (hR : 0 ≤ R) :
    quadBallBarrier c R x ≤ 2 * R * domainDist (ball c R) x := by
  by_cases hx : x ∈ ball c R
  · have hx_lt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    rw [domainDist_ball, max_eq_right (sub_nonneg.mpr hx_lt.le), quadBallBarrier_apply,
      max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx_lt.le 2))]
    have hfac : R ^ 2 - ‖x - c‖ ^ 2 = (R + ‖x - c‖) * (R - ‖x - c‖) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hx_lt.le)
  · rw [quadBallBarrier_eq_zero_of_notMem hR hx]
    exact mul_nonneg (mul_nonneg zero_le_two hR) (domainDist_nonneg _ _)

/-- Affine scaling and translation law for `PaperLib.Metric.quadBallBarrier`:
`quadBallBarrier (c + r • y) (r * R) (c + r • x) = r ^ 2 * quadBallBarrier y R x`. -/
theorem quadBallBarrier_smul_add (c y x : E) (r R : ℝ) :
    quadBallBarrier (c + r • y) (r * R) (c + r • x) = r ^ 2 * quadBallBarrier y R x := by
  rw [quadBallBarrier_apply, quadBallBarrier_apply, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_sub,
    mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero]

end QuadBallNormedSpace

end QuadBallBarrier

/-! ### 4. Positive and negative geometric witnesses -/

section Witnesses

/-- Every open ball `ball c R` (`0 < R`) in a pseudometric space satisfies the uniform interior
sphere condition of radius `R`. -/
theorem hasUniformInteriorSphereCondition_ball {E : Type*} [PseudoMetricSpace E]
    (c : E) {R : ℝ} (hR : 0 < R) :
    HasUniformInteriorSphereCondition (ball c R) R :=
  ⟨hR, fun _ hx₀ ↦ ⟨c, hR, Subset.rfl, hx₀, frontier_ball_subset_sphere hx₀⟩⟩

/-- Every open ball `ball c R` (`0 < R`) in a real normed space satisfies the uniform exterior ball
condition of arbitrary prescribed radius `r₀ > 0`. -/
theorem hasUniformExteriorBall_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) :
    HasUniformExteriorBall (ball c R) r₀ := by
  refine ⟨hr₀, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_sph : ‖x₀ - c‖ = R := by
    simpa [mem_sphere, dist_eq_norm] using frontier_ball_subset_sphere hx₀
  let y₀ : E := x₀ + (r₀ / R) • (x₀ - c)
  refine ⟨y₀, fun z hz ↦ ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm] at hz
    rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
    have hy₀c : y₀ - c = (1 + r₀ / R) • (x₀ - c) := by
      dsimp only [y₀]
      rw [add_smul, one_smul]
      abel
    have hy₀c_norm : ‖y₀ - c‖ = R + r₀ := by
      rw [hy₀c, norm_smul, Real.norm_of_nonneg (by positivity), hx₀_sph, add_mul, one_mul,
        div_mul_cancel₀ _ hR.ne']
    have htri : ‖y₀ - c‖ ≤ ‖z - y₀‖ + ‖z - c‖ := by
      calc ‖y₀ - c‖ = ‖(y₀ - z) + (z - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y₀ - z‖ + ‖z - c‖ := norm_add_le _ _
        _ = ‖z - y₀‖ + ‖z - c‖ := by rw [norm_sub_rev]
    linarith
  · rw [mem_sphere, dist_eq_norm, norm_sub_rev]
    dsimp only [y₀]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hx₀_sph,
      div_mul_cancel₀ _ hR.ne']

/-- `Set.univ` admits no interior ball at any point `x₀`, since `frontier Set.univ = ∅`. -/
theorem not_hasInteriorBallAt_univ {E : Type*} [PseudoMetricSpace E] (x₀ y₀ : E) (r₀ : ℝ) :
    ¬ HasInteriorBallAt (Set.univ : Set E) x₀ y₀ r₀ := by
  intro h
  have := h.mem_frontier
  simp at this

/-- Punctured balls `ball c R \ {c}` in any nontrivial real normed space fail the uniform exterior
ball condition for every `r₀ > 0` (at the puncture `c ∈ frontier (ball c R \ {c})`). -/
theorem not_hasUniformExteriorBall_puncturedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (c : E) {R r₀ : ℝ} (hR : 0 < R) :
    ¬ HasUniformExteriorBall (ball c R \ {c}) r₀ := by
  intro ⟨hr₀, hex⟩
  have hc_cl : c ∈ closure (ball c R \ {c}) := by
    rw [_root_.Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let t : ℝ := min (R / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (half_pos hR) (half_pos hε)
    let z : E := c + (t * ‖v‖⁻¹) • v
    have hzc : ‖z - c‖ = t := by
      dsimp only [z]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hv_norm, mul_one]
    have hz_ne : z ≠ c := fun h ↦ by
      rw [h, sub_self, norm_zero] at hzc
      exact ht_pos.ne' hzc.symm
    refine ⟨z, ⟨?_, hz_ne⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, hzc]
      exact (min_le_left _ _).trans_lt (half_lt_self hR)
    · rw [dist_comm, dist_eq_norm, hzc]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hc_not_int : c ∉ interior (ball c R \ {c}) := fun hc_int ↦
    (interior_subset hc_int).2 rfl
  obtain ⟨y₀, hy₀_sub, hc_sph⟩ := hex c ⟨hc_cl, hc_not_int⟩
  have hcy₀ : ‖c - y₀‖ = r₀ := by simpa [mem_sphere, dist_eq_norm] using hc_sph
  have _hy₀_ne : y₀ ≠ c := fun h ↦ by
    rw [h, sub_self, norm_zero] at hcy₀
    exact hr₀.ne' hcy₀.symm
  let t : ℝ := min (r₀ / 2) (R / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr₀) (half_pos hR)
  let w : E := c + (t * r₀⁻¹) • (y₀ - c)
  have hw_ball : w ∈ ball y₀ r₀ := by
    rw [mem_ball, dist_eq_norm]
    have hwy₀ : w - y₀ = (1 - t * r₀⁻¹) • (c - y₀) := by
      dsimp only [w]
      rw [sub_smul, one_smul]
      module
    have hcoef : 0 ≤ 1 - t * r₀⁻¹ := by
      rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hr₀]
      exact (min_le_left _ _).trans (half_le_self hr₀.le)
    rw [hwy₀, norm_smul, Real.norm_of_nonneg hcoef, hcy₀, sub_mul, one_mul,
      mul_assoc, inv_mul_cancel₀ hr₀.ne', mul_one]
    linarith
  have hw_not : w ∉ ball c R \ {c} := hy₀_sub hw_ball
  have hwc : ‖w - c‖ = t := by
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, hcy₀,
      mul_assoc, inv_mul_cancel₀ hr₀.ne', mul_one]
  have hw_in : w ∈ ball c R \ {c} := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [mem_ball, dist_eq_norm, hwc]
      exact (min_le_right _ _).trans_lt (half_lt_self hR)
    · rw [h, sub_self, norm_zero] at hwc
      exact ht_pos.ne' hwc.symm
  exact hw_not hw_in

/-- The planar open unit square `(-1, 1)²` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| < 1 ∧ |x 1| < 1}

/-- Membership characterization for `PaperLib.Metric.openUnitSquare2D`. -/
@[simp, grind =]
theorem mem_openUnitSquare2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openUnitSquare2D ↔ |x 0| < 1 ∧ |x 1| < 1 := Iff.rfl

/-- `openUnitSquare2D` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openUnitSquare2D : IsOpen openUnitSquare2D := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| :=
    (PiLp.continuous_apply 2 _ 0).abs
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| :=
    (PiLp.continuous_apply 2 _ 1).abs
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

/-- `openUnitSquare2D` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_openUnitSquare2D : Bornology.IsBounded openUnitSquare2D := by
  refine isBounded_iff_subset_ball 0 |>.2 ⟨2, fun x hx ↦ ?_⟩
  rw [mem_ball, dist_zero_right]
  rw [mem_openUnitSquare2D_iff] at hx
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hx0 : x 0 ^ 2 < 1 := by nlinarith [abs_lt.mp hx.1]
    have hx1 : x 1 ^ 2 < 1 := by nlinarith [abs_lt.mp hx.2]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- Positive planar witness on `EuclideanSpace ℝ (Fin 2)`: the open unit disk `ball 0 1` has
nonempty frontier, satisfies the uniform interior sphere condition of radius `1`, and satisfies
the uniform exterior ball condition of radius `1`. -/
theorem unitDisk2D_sphere_conditions :
    (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty ∧
      HasUniformInteriorSphereCondition (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 ∧
      HasUniformExteriorBall (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 := by
  refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩,
    hasUniformInteriorSphereCondition_ball 0 zero_lt_one,
    hasUniformExteriorBall_ball 0 zero_lt_one zero_lt_one⟩
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, _root_.Metric.mem_sphere,
    dist_zero_right, PiLp.norm_single, norm_one]

/-- The corner `(1, 1)` belongs to `frontier openUnitSquare2D`. -/
theorem corner_mem_frontier_openUnitSquare2D :
    (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) ∈
      frontier openUnitSquare2D := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hc_not : c ∉ openUnitSquare2D := by
    rw [mem_openUnitSquare2D_iff]
    simp [c]
  have hc_cl : c ∈ closure openUnitSquare2D := by
    rw [_root_.Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hε)
    have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ 1 - δ)
    refine ⟨z, ?_, ?_⟩
    · rw [mem_openUnitSquare2D_iff]
      have habs : |1 - δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ⟨habs, habs⟩
    · rw [dist_eq_norm]
      have hsq : ‖c - z‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, c, z, sub_sub_cancel]
        have hδ_le : δ ≤ ε / 2 := min_le_right _ _
        nlinarith [sq_nonneg (ε / 2 - δ)]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  rw [frontier, isOpen_openUnitSquare2D.interior_eq]
  exact ⟨hc_cl, hc_not⟩

/-- Negative corner witness on `EuclideanSpace ℝ (Fin 2)`: `openUnitSquare2D` fails the interior
sphere condition at the corner `(1, 1)` (and therefore fails `HasUniformInteriorSphereCondition`
for every radius `r₀ > 0`). -/
theorem not_hasInteriorSphereCondition_openUnitSquare2D :
    ¬ HasInteriorSphereCondition openUnitSquare2D := by
  intro h
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  obtain ⟨y₀, r₀, hy₀⟩ := h c corner_mem_frontier_openUnitSquare2D
  have hr₀ : 0 < r₀ := hy₀.pos
  have hy₀_mem : y₀ ∈ openUnitSquare2D := hy₀.ball_subset (mem_ball_self hr₀)
  rw [mem_openUnitSquare2D_iff] at hy₀_mem
  have hcoord : ∀ i : Fin 2, r₀ ≤ 1 - y₀ i := fun i ↦ by
    by_contra hnot
    have hlt : 1 - y₀ i < r₀ := lt_of_not_ge hnot
    have hi_lt : y₀ i < 1 := (abs_lt.mp (by fin_cases i <;> [exact hy₀_mem.1; exact hy₀_mem.2])).2
    let t : ℝ := (1 - y₀ i + r₀) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht_lt : t < r₀ := by dsimp only [t]; linarith
    let w : EuclideanSpace ℝ (Fin 2) := y₀ + EuclideanSpace.single i t
    have hw_ball : w ∈ ball y₀ r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg ht_pos.le]
      exact ht_lt
    have hw_sq := mem_openUnitSquare2D_iff.mp (hy₀.ball_subset hw_ball)
    have hwi : w i < 1 := by
      fin_cases i
      · exact (abs_lt.mp hw_sq.1).2
      · exact (abs_lt.mp hw_sq.2).2
    have hwi_eq : w i = y₀ i + t := by
      dsimp only [w]
      simp
    dsimp only [t] at hwi_eq
    linarith
  have hc_sph : ‖c - y₀‖ = r₀ := by
    simpa [_root_.Metric.mem_sphere, dist_eq_norm] using hy₀.mem_sphere
  have hsq : ‖c - y₀‖ ^ 2 = (1 - y₀ 0) ^ 2 + (1 - y₀ 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [c]
  have hr₀_0 : r₀ ^ 2 ≤ (1 - y₀ 0) ^ 2 := pow_le_pow_left₀ hr₀.le (hcoord 0) 2
  have hr₀_1 : r₀ ^ 2 ≤ (1 - y₀ 1) ^ 2 := pow_le_pow_left₀ hr₀.le (hcoord 1) 2
  have hr₀_sq_pos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  nlinarith

/-- `openUnitSquare2D` fails `HasUniformInteriorSphereCondition` for every radius `r₀ : ℝ`. -/
theorem not_hasUniformInteriorSphereCondition_openUnitSquare2D (r₀ : ℝ) :
    ¬ HasUniformInteriorSphereCondition openUnitSquare2D r₀ :=
  fun h ↦ not_hasInteriorSphereCondition_openUnitSquare2D h.hasInteriorSphereCondition

end Witnesses

end PaperLib.Metric

end
