module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Strongly Convex and Strongly Starlike Univalent Functions

Develops the theory of strongly convex functions of order $\alpha$
(`Complex.IsStronglyConvexOfOrder`, $\mathcal{K}_\alpha$) and strongly starlike functions of order
$\alpha$ (`Complex.IsStronglyStarlikeOfOrder`, $\mathcal{S}^*_\alpha$) on `Metric.ball (0 : ℂ) 1`
(Stankiewicz 1966; Brannan–Kirwan 1969):
(1) angular sector definitions guarding `Complex.arg 0 = 0`, punctured-disc equivalence for
$\mathcal{S}^*_\alpha$, order positivity, monotonicity, rotational conjugation invariance, and
specialization at $\alpha = 1$ to `Complex.IsConvexAnalytic` and `Complex.IsStarlikeOfOrder 0`;
(2) global univalence (`Complex.IsSchlicht`) and geometric convexity / star-convexity of the image
domain $f(B(0, 1))$ for $\alpha \le 1$;
(3) Carathéodory power representations $1 + z f''(z)/f'(z) = p(z)^\alpha$ and
$z f'(z)/f(z) = p(z)^\alpha$ for $0 < \alpha \le 1$, differential-equation realization for every
$p \in \mathcal{P}$, and closed-form formulas for the initial Taylor coefficients $a_2, a_3, a_4$.

## Main declarations

- `Complex.IsStronglyConvexOfOrder`, `Complex.isStronglyConvexOfOrder_one_iff_isConvexAnalytic`,
  `Complex.IsStronglyConvexOfOrder.isConvexAnalytic`
- `Complex.IsStronglyStarlikeOfOrder`, `Complex.isStronglyStarlikeOfOrder_iff_punctured`,
  `Complex.isStronglyStarlikeOfOrder_one_iff_isStarlikeOfOrder_zero`,
  `Complex.IsStronglyStarlikeOfOrder.isStarlikeOfOrder_zero`
- `Complex.IsStronglyConvexOfOrder.isSchlicht`,
  `Complex.IsStronglyConvexOfOrder.convex_image_ball`,
  `Complex.IsStronglyStarlikeOfOrder.isSchlicht`,
  `Complex.IsStronglyStarlikeOfOrder.starConvex_zero_image_ball`
- `Complex.isStronglyConvexOfOrder_iff_exists_caratheodory_cpow`,
  `Complex.exists_isStronglyConvexOfOrder_eq_cpow`,
  `Complex.taylorCoeffZero_two_three_four_of_stronglyConvex_cpow`,
  `Complex.isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow`,
  `Complex.exists_isStronglyStarlikeOfOrder_eq_cpow`,
  `Complex.taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow`

## References

* Vasudevarao Allu, Amal Shaji, *Second Hankel determinant for logarithmic inverse coefficients
  of strongly convex and strongly starlike functions*, arXiv:2309.11760 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private angular and differential helpers -/

private lemma ne_zero_and_abs_arg_lt_pi_div_two_iff {w : ℂ} :
    w ≠ 0 ∧ |Complex.arg w| < Real.pi / 2 ↔ 0 < w.re := by
  rw [Complex.abs_arg_lt_pi_div_two_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun hre ↦ ⟨?_, Or.inl hre⟩⟩
  intro h0
  rw [h0, zero_re] at hre
  exact lt_irrefl 0 hre

private lemma deriv_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma dslope_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma conj_unit_mem_ball {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    u * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma isNormalizedAnalytic_conj_unit_and_deriv {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    let g := fun z ↦ u⁻¹ * f (u * z)
    IsNormalizedAnalytic g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = deriv f (u * z)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv g) z = deriv (deriv f) (u * z) * u := by
  intro g
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hhd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (deriv f (u * z)) z := fun z hz ↦ by
    have h1 := (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (conj_unit_mem_ball hu hz))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
    exact ((h1.comp z h2).const_mul u⁻¹).congr_deriv (by field_simp [hu_ne])
  have hdg : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = deriv f (u * z) :=
    fun z hz ↦ (hhd z hz).deriv
  have hg_norm : IsNormalizedAnalytic g := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hhd z hz).differentiableAt.differentiableWithinAt,
      by simp [g, hf.map_zero],
      by rw [hdg 0 (mem_ball_self one_pos), mul_zero, hf.deriv_zero]⟩
  refine ⟨hg_norm, hdg, fun z hz ↦ ?_⟩
  have hev : deriv g =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdg
  have hf' := hf.differentiableOn.deriv isOpen_ball
  have h1 := (hf'.differentiableAt (isOpen_ball.mem_nhds (conj_unit_mem_ball hu hz))).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
  exact hev.deriv_eq.trans (h1.comp z h2).deriv

/-! ### Part 1: Strongly convex and strongly starlike classes -/

section StronglyConvexAndStarlike

/-- The class $\mathcal{K}_\alpha$ of strongly convex functions of order `α` on
`Metric.ball (0 : ℂ) 1`: normalized analytic functions with nonvanishing derivative such that
`1 + z * f''(z) / f'(z)` is nonzero and has principal argument strictly bounded in modulus by
`π * α / 2`. -/
def IsStronglyConvexOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z ≠ 0 ∧
      |Complex.arg (1 + z * deriv (deriv f) z / deriv f z)| < Real.pi * α / 2

/-- Definitional expansion of `Complex.IsStronglyConvexOfOrder`. -/
theorem isStronglyConvexOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsStronglyConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          1 + z * deriv (deriv f) z / deriv f z ≠ 0 ∧
          |Complex.arg (1 + z * deriv (deriv f) z / deriv f z)| < Real.pi * α / 2 := Iff.rfl

/-- Simp/grind characterization of `Complex.IsStronglyConvexOfOrder`. -/
@[simp, grind =]
theorem isStronglyConvexOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsStronglyConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          1 + z * deriv (deriv f) z / deriv f z ≠ 0 ∧
          |Complex.arg (1 + z * deriv (deriv f) z / deriv f z)| < Real.pi * α / 2 := Iff.rfl

/-- Every function in `Complex.IsStronglyConvexOfOrder α` belongs to `Complex.IsNormalizedAnalytic`.
-/
theorem IsStronglyConvexOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f) : IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsStronglyConvexOfOrder α` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyConvexOfOrder.deriv_ne_zero {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsStronglyConvexOfOrder α` forces `0 < α` via evaluation at `0`. -/
theorem IsStronglyConvexOfOrder.pos {α : ℝ} {f : ℂ → ℂ} (hf : IsStronglyConvexOfOrder α f) :
    0 < α := by
  have h0 := (hf.2.2 0 (mem_ball_self one_pos)).2
  simp only [zero_mul, zero_div, add_zero, arg_one, abs_zero] at h0
  nlinarith [Real.pi_pos]

/-- Monotonicity of `Complex.IsStronglyConvexOfOrder` in the order `α`. -/
theorem IsStronglyConvexOfOrder.mono {α β : ℝ} {f : ℂ → ℂ} (hle : α ≤ β)
    (hf : IsStronglyConvexOfOrder α f) : IsStronglyConvexOfOrder β f :=
  ⟨hf.1, hf.2.1, fun z hz ↦ ⟨(hf.2.2 z hz).1, (hf.2.2 z hz).2.trans_le (by
    nlinarith [Real.pi_pos])⟩⟩

/-- Membership in `Complex.IsStronglyConvexOfOrder α` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyConvexOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsStronglyConvexOfOrder α f₂ := by
  have hd1 := deriv_eqOn_ball heq
  have hd2 := deriv_eqOn_ball hd1
  exact ⟨hf.1.congr heq, fun z hz ↦ by rw [← hd1 hz]; exact hf.2.1 z hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.2.2 z hz⟩

/-- Rotational conjugation invariance of `Complex.IsStronglyConvexOfOrder α` for `‖u‖ = 1`. -/
theorem IsStronglyConvexOfOrder.conj_unit {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsStronglyConvexOfOrder α (fun z ↦ u⁻¹ * f (u * z)) := by
  obtain ⟨hg_norm, hdg, hddg⟩ := isNormalizedAnalytic_conj_unit_and_deriv hf.1 hu
  refine ⟨hg_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hdg z hz]; exact hf.2.1 _ (conj_unit_mem_ball hu hz)
  · rw [hdg z hz, hddg z hz, show z * (deriv (deriv f) (u * z) * u) =
      (u * z) * deriv (deriv f) (u * z) by ring]
    exact hf.2.2 _ (conj_unit_mem_ball hu hz)

/-- At order `α = 1`, `Complex.IsStronglyConvexOfOrder 1` coincides with `Complex.IsConvexAnalytic`.
-/
theorem isStronglyConvexOfOrder_one_iff_isConvexAnalytic {f : ℂ → ℂ} :
    IsStronglyConvexOfOrder 1 f ↔ IsConvexAnalytic f := by
  rw [isStronglyConvexOfOrder_iff, isConvexAnalytic_iff, mul_one]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ ne_zero_and_abs_arg_lt_pi_div_two_iff

/-- Every function in `Complex.IsStronglyConvexOfOrder α` with `α ≤ 1` belongs to
`Complex.IsConvexAnalytic`. -/
theorem IsStronglyConvexOfOrder.isConvexAnalytic {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f) : IsConvexAnalytic f :=
  isStronglyConvexOfOrder_one_iff_isConvexAnalytic.mp (hf.mono hα)

/-- For every `0 < α`, the identity map belongs to `Complex.IsStronglyConvexOfOrder α`. -/
theorem isStronglyConvexOfOrder_id {α : ℝ} (hα : 0 < α) : IsStronglyConvexOfOrder α id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  refine ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero, fun _ _ ↦ ?_⟩
  rw [hd, deriv_const]
  simp only [mul_zero, zero_div, add_zero, ne_eq, one_ne_zero, not_false_eq_true, arg_one,
    abs_zero, true_and]
  exact div_pos (mul_pos Real.pi_pos hα) two_pos

/-- No constant function belongs to `Complex.IsStronglyConvexOfOrder α`. -/
theorem not_isStronglyConvexOfOrder_const (α : ℝ) (c : ℂ) :
    ¬ IsStronglyConvexOfOrder α (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `Complex.IsStronglyConvexOfOrder`. -/
theorem exists_isStronglyConvexOfOrder : ∃ (α : ℝ) (f : ℂ → ℂ), IsStronglyConvexOfOrder α f :=
  ⟨1, id, isStronglyConvexOfOrder_id one_pos⟩

/-- Negative non-tautology witness for `Complex.IsStronglyConvexOfOrder`. -/
theorem exists_not_isStronglyConvexOfOrder :
    ∃ (α : ℝ) (f : ℂ → ℂ), ¬ IsStronglyConvexOfOrder α f :=
  ⟨1, fun _ ↦ 0, not_isStronglyConvexOfOrder_const 1 0⟩

/-- The class $\mathcal{S}^*_\alpha$ of strongly starlike functions of order `α` on
`Metric.ball (0 : ℂ) 1`: normalized analytic functions with nonvanishing difference quotient
`dslope f 0` such that `logDerivNormalized f z` is nonzero and has principal argument strictly
bounded in modulus by `π * α / 2`. -/
def IsStronglyStarlikeOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z ≠ 0 ∧
      |Complex.arg (logDerivNormalized f z)| < Real.pi * α / 2

/-- Definitional expansion of `Complex.IsStronglyStarlikeOfOrder`. -/
theorem isStronglyStarlikeOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsStronglyStarlikeOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          logDerivNormalized f z ≠ 0 ∧
          |Complex.arg (logDerivNormalized f z)| < Real.pi * α / 2 := Iff.rfl

/-- Simp/grind characterization of `Complex.IsStronglyStarlikeOfOrder`. -/
@[simp, grind =]
theorem isStronglyStarlikeOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsStronglyStarlikeOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          logDerivNormalized f z ≠ 0 ∧
          |Complex.arg (logDerivNormalized f z)| < Real.pi * α / 2 := Iff.rfl

/-- Punctured-disc characterization of `Complex.IsStronglyStarlikeOfOrder α` for `0 < α` in terms
of `z * deriv f z / f z` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem isStronglyStarlikeOfOrder_iff_punctured {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ} :
    IsStronglyStarlikeOfOrder α f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          f z ≠ 0 ∧ z * deriv f z / f z ≠ 0 ∧
            |Complex.arg (z * deriv f z / f z)| < Real.pi * α / 2 := by
  refine ⟨fun ⟨hf, hd, hsec⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_⟩, fun ⟨hf, hpunc⟩ ↦ ⟨hf, ?_, ?_⟩⟩
  · have hfz : f z ≠ 0 := by rw [hf.eq_mul_dslope z]; exact mul_ne_zero hz0 (hd z hz)
    have hlog := logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz
    rw [← hlog]
    exact ⟨hfz, hsec z hz⟩
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hf.dslope_zero]; exact one_ne_zero
    · rw [hf.dslope_eq_div hz0]; exact div_ne_zero (hpunc z hz hz0).1 hz0
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [logDerivNormalized_zero, arg_one, abs_zero]
      exact ⟨one_ne_zero, div_pos (mul_pos Real.pi_pos hα) two_pos⟩
    · obtain ⟨hfz, hne, harg⟩ := hpunc z hz hz0
      rw [logDerivNormalized_eq_mul_deriv_div
        (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.map_zero hz0 hfz]
      exact ⟨hne, harg⟩

/-- Every function in `Complex.IsStronglyStarlikeOfOrder α` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsStronglyStarlikeOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) : IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsStronglyStarlikeOfOrder α` has nonvanishing `dslope f 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyStarlikeOfOrder.dslope_ne_zero {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsStronglyStarlikeOfOrder α` forces `0 < α` via evaluation at `0`.
-/
theorem IsStronglyStarlikeOfOrder.pos {α : ℝ} {f : ℂ → ℂ} (hf : IsStronglyStarlikeOfOrder α f) :
    0 < α := by
  have h0 := (hf.2.2 0 (mem_ball_self one_pos)).2
  rw [logDerivNormalized_zero, arg_one, abs_zero] at h0
  nlinarith [Real.pi_pos]

/-- Monotonicity of `Complex.IsStronglyStarlikeOfOrder` in the order `α`. -/
theorem IsStronglyStarlikeOfOrder.mono {α β : ℝ} {f : ℂ → ℂ} (hle : α ≤ β)
    (hf : IsStronglyStarlikeOfOrder α f) : IsStronglyStarlikeOfOrder β f :=
  ⟨hf.1, hf.2.1, fun z hz ↦ ⟨(hf.2.2 z hz).1, (hf.2.2 z hz).2.trans_le (by
    nlinarith [Real.pi_pos])⟩⟩

/-- Membership in `Complex.IsStronglyStarlikeOfOrder α` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyStarlikeOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsStronglyStarlikeOfOrder α f₂ := by
  have hd := dslope_eqOn_ball heq
  have hdd := deriv_eqOn_ball hd
  refine ⟨hf.1.congr heq, fun z hz ↦ by rw [← hd hz]; exact hf.2.1 z hz, fun z hz ↦ ?_⟩
  rw [logDerivNormalized_def, ← hd hz, ← hdd hz, ← logDerivNormalized_def]
  exact hf.2.2 z hz

/-- Rotational conjugation invariance of `Complex.IsStronglyStarlikeOfOrder α` for `‖u‖ = 1`. -/
theorem IsStronglyStarlikeOfOrder.conj_unit {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsStronglyStarlikeOfOrder α (fun z ↦ u⁻¹ * f (u * z)) := by
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  obtain ⟨hg_norm, _, _⟩ := isNormalizedAnalytic_conj_unit_and_deriv hf.1 hu
  have hds : ∀ z : ℂ, dslope g 0 z = dslope f 0 (u * z) := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [mul_zero, hg_norm.dslope_zero, hf.1.dslope_zero]
    · rw [hg_norm.dslope_eq_div hz0, hf.1.dslope_eq_div (mul_ne_zero hu_ne hz0)]
      field_simp [hu_ne, hz0]
  have hdds : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (dslope g 0) z = deriv (dslope f 0) (u * z) * u := fun z hz ↦ by
    have h1 := (hf.1.differentiableOn_dslope.differentiableAt
      (isOpen_ball.mem_nhds (conj_unit_mem_ball hu hz))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ u * w) u z := by simpa using (hasDerivAt_id z).const_mul u
    rw [funext hds]; exact (h1.comp z h2).deriv
  refine ⟨hg_norm, fun z hz ↦ by rw [hds z]; exact hf.2.1 _ (conj_unit_mem_ball hu hz),
    fun z hz ↦ ?_⟩
  rw [logDerivNormalized_def, hds z, hdds z hz,
    show z * (deriv (dslope f 0) (u * z) * u) = (u * z) * deriv (dslope f 0) (u * z) by ring,
    ← logDerivNormalized_def]
  exact hf.2.2 _ (conj_unit_mem_ball hu hz)

/-- At order `α = 1`, `Complex.IsStronglyStarlikeOfOrder 1` coincides with
`Complex.IsStarlikeOfOrder 0`. -/
theorem isStronglyStarlikeOfOrder_one_iff_isStarlikeOfOrder_zero {f : ℂ → ℂ} :
    IsStronglyStarlikeOfOrder 1 f ↔ IsStarlikeOfOrder 0 f := by
  rw [isStronglyStarlikeOfOrder_iff, isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff,
    mul_one]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ ne_zero_and_abs_arg_lt_pi_div_two_iff

/-- Every function in `Complex.IsStronglyStarlikeOfOrder α` with `α ≤ 1` belongs to
`Complex.IsStarlikeOfOrder 0`. -/
theorem IsStronglyStarlikeOfOrder.isStarlikeOfOrder_zero {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) : IsStarlikeOfOrder 0 f :=
  isStronglyStarlikeOfOrder_one_iff_isStarlikeOfOrder_zero.mp (hf.mono hα)

/-- For every `0 < α`, the identity map belongs to `Complex.IsStronglyStarlikeOfOrder α`. -/
theorem isStronglyStarlikeOfOrder_id {α : ℝ} (hα : 0 < α) : IsStronglyStarlikeOfOrder α id := by
  have hd : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [dslope_same]
    · simp [dslope_of_ne _ hz, slope_def_field, hz]
  refine ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero, fun _ _ ↦ ?_⟩
  rw [logDerivNormalized_def, hd, deriv_const]
  simp only [mul_zero, zero_div, add_zero, ne_eq, one_ne_zero, not_false_eq_true, arg_one,
    abs_zero, true_and]
  exact div_pos (mul_pos Real.pi_pos hα) two_pos

/-- No constant function belongs to `Complex.IsStronglyStarlikeOfOrder α`. -/
theorem not_isStronglyStarlikeOfOrder_const (α : ℝ) (c : ℂ) :
    ¬ IsStronglyStarlikeOfOrder α (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `Complex.IsStronglyStarlikeOfOrder`. -/
theorem exists_isStronglyStarlikeOfOrder :
    ∃ (α : ℝ) (f : ℂ → ℂ), IsStronglyStarlikeOfOrder α f :=
  ⟨1, id, isStronglyStarlikeOfOrder_id one_pos⟩

/-- Negative non-tautology witness for `Complex.IsStronglyStarlikeOfOrder`. -/
theorem exists_not_isStronglyStarlikeOfOrder :
    ∃ (α : ℝ) (f : ℂ → ℂ), ¬ IsStronglyStarlikeOfOrder α f :=
  ⟨1, fun _ ↦ 0, not_isStronglyStarlikeOfOrder_const 1 0⟩

end StronglyConvexAndStarlike

/-! ### Part 2: Univalence and geometric convexity / star-convexity -/

section UnivalenceAndGeometry

/-- **Univalence of strongly convex functions.** Every function in
`Complex.IsStronglyConvexOfOrder α` with `α ≤ 1` belongs to `Complex.IsSchlicht`. -/
theorem IsStronglyConvexOfOrder.isSchlicht {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f) : IsSchlicht f :=
  (hf.isConvexAnalytic hα).isSchlicht

/-- **Convex image theorem for $\mathcal{K}_\alpha$.** Every function in
`Complex.IsStronglyConvexOfOrder α` with `α ≤ 1` maps `Metric.ball (0 : ℂ) 1` onto a real-convex
subset of `ℂ`. -/
theorem IsStronglyConvexOfOrder.convex_image_ball {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyConvexOfOrder α f) : Convex ℝ (f '' Metric.ball 0 1) :=
  (hf.isConvexAnalytic hα).convex_image_ball

/-- **Univalence of strongly starlike functions.** Every function in
`Complex.IsStronglyStarlikeOfOrder α` with `α ≤ 1` belongs to `Complex.IsSchlicht`. -/
theorem IsStronglyStarlikeOfOrder.isSchlicht {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) : IsSchlicht f :=
  (PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (hf.isStarlikeOfOrder_zero hα)).isSchlicht

/-- **Star-convex image theorem for $\mathcal{S}^*_\alpha$.** Every function in
`Complex.IsStronglyStarlikeOfOrder α` with `α ≤ 1` maps `Metric.ball (0 : ℂ) 1` onto a subset of
`ℂ` that is star-convex with respect to `0`. -/
theorem IsStronglyStarlikeOfOrder.starConvex_zero_image_ball {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : IsStronglyStarlikeOfOrder α f) : StarConvex ℝ (0 : ℂ) (f '' Metric.ball 0 1) :=
  (PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
    (hf.isStarlikeOfOrder_zero hα)).starConvex_image_ball

end UnivalenceAndGeometry

/-! ### Part 3: Carathéodory power representation, realization, and Taylor coefficients -/

section CaratheodoryPowerAndCoeffs

private lemma cpow_ne_zero_and_abs_arg_lt_of_re_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w : ℂ} (hw : 0 < w.re) :
    w ^ (α : ℂ) ≠ 0 ∧ |Complex.arg (w ^ (α : ℂ))| < Real.pi * α / 2 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw; exact lt_irrefl 0 hw
  have harg_w : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have him_eq : (Complex.log w * (α : ℂ)).im = w.arg * α := by
    simp [Complex.mul_im, Complex.log_im]
  have him_abs : |(Complex.log w * (α : ℂ)).im| < Real.pi * α / 2 := by
    rw [him_eq, abs_mul, abs_of_pos hα₀]
    nlinarith [Real.pi_pos]
  have him_lt_pi : |(Complex.log w * (α : ℂ)).im| < Real.pi :=
    him_abs.trans_le (by nlinarith [Real.pi_pos])
  have hlog : Complex.log (w ^ (α : ℂ)) = Complex.log w * (α : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne,
      Complex.log_exp (abs_lt.mp him_lt_pi).1 (abs_lt.mp him_lt_pi).2.le]
  refine ⟨Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne), ?_⟩
  rw [← Complex.log_im, hlog]
  exact him_abs

private lemma exists_caratheodory_cpow_iff_sector {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {U : ℂ → ℂ} (hU_diff : DifferentiableOn ℂ U (Metric.ball 0 1)) (hU0 : U 0 = 1) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, U z ≠ 0 ∧ |Complex.arg (U z)| < Real.pi * α / 2) ↔
      ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, U z = p z ^ (α : ℂ) := by
  refine ⟨fun hsec ↦ ?_, fun ⟨p, hp, heq⟩ z hz ↦ ?_⟩
  · let p : ℂ → ℂ := fun z ↦ U z ^ ((α⁻¹ : ℝ) : ℂ)
    have hU_slit : ∀ z ∈ Metric.ball (0 : ℂ) 1, U z ∈ Complex.slitPlane := fun z hz ↦ by
      obtain ⟨hne, harg⟩ := hsec z hz
      have hre : 0 < (U z).re := ne_zero_and_abs_arg_lt_pi_div_two_iff.mp
        ⟨hne, harg.trans_le (by nlinarith [Real.pi_pos])⟩
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := hU_diff.cpow_const hU_slit
    have hp_re_and_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (p z).re ∧ p z ^ (α : ℂ) = U z := fun z hz ↦ by
      obtain ⟨hne, harg⟩ := hsec z hz
      have him_eq : (Complex.log (U z) * ((α⁻¹ : ℝ) : ℂ)).im = (U z).arg * α⁻¹ := by
        simp [Complex.mul_im, Complex.log_im]
      have him_abs : |(Complex.log (U z) * ((α⁻¹ : ℝ) : ℂ)).im| < Real.pi / 2 := by
        rw [him_eq, abs_mul, abs_of_pos (inv_pos.mpr hα₀)]
        calc |(U z).arg| * α⁻¹ < (Real.pi * α / 2) * α⁻¹ :=
              mul_lt_mul_of_pos_right harg (inv_pos.mpr hα₀)
          _ = Real.pi / 2 := by field_simp [hα₀.ne']
      have him_lt_pi : |(Complex.log (U z) * ((α⁻¹ : ℝ) : ℂ)).im| < Real.pi :=
        him_abs.trans (by linarith [Real.pi_pos])
      have hp_ne : p z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
      have hlog_p : Complex.log (p z) = Complex.log (U z) * ((α⁻¹ : ℝ) : ℂ) := by
        dsimp only [p]
        rw [Complex.cpow_def_of_ne_zero hne,
          Complex.log_exp (abs_lt.mp him_lt_pi).1 (abs_lt.mp him_lt_pi).2.le]
      have hp_re : 0 < (p z).re := ne_zero_and_abs_arg_lt_pi_div_two_iff.mp
        ⟨hp_ne, by rw [← Complex.log_im, hlog_p]; exact him_abs⟩
      have hpow : p z ^ (α : ℂ) = U z := by
        dsimp only [p]
        rw [← Complex.cpow_mul (α : ℂ) (abs_lt.mp him_lt_pi).1 (abs_lt.mp him_lt_pi).2.le,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hα₀.ne', Complex.ofReal_one, Complex.cpow_one]
      exact ⟨hp_re, hpow⟩
    refine ⟨p, isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun z hz ↦ (hp_re_and_pow z hz).1.le⟩,
        by simp [p, hU0]⟩, fun z hz ↦ (hp_re_and_pow z hz).2.symm⟩
  · rw [heq z hz]
    exact cpow_ne_zero_and_abs_arg_lt_of_re_pos hα₀ hα₁ (hp.re_pos hz)

/-- **Carathéodory power characterization of $\mathcal{K}_\alpha$.** For `0 < α ≤ 1`, a function
`f` belongs to `Complex.IsStronglyConvexOfOrder α` if and only if `f ∈ IsNormalizedAnalytic`,
`deriv f` is nonvanishing on `Metric.ball (0 : ℂ) 1`, and `1 + z * f''(z) / f'(z) = p(z) ^ α` on
`Metric.ball (0 : ℂ) 1` for some `p ∈ IsNormalizedCaratheodory`. -/
theorem isStronglyConvexOfOrder_iff_exists_caratheodory_cpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℂ → ℂ} :
    IsStronglyConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            1 + z * deriv (deriv f) z / deriv f z = p z ^ (α : ℂ) := by
  rw [isStronglyConvexOfOrder_iff]
  refine and_congr_right fun hf ↦ and_congr_right fun hf' ↦ ?_
  have hf1 := hf.differentiableOn.deriv isOpen_ball
  have hU_diff : DifferentiableOn ℂ (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z)
      (Metric.ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_id.mul (hf1.deriv isOpen_ball)).div hf1 hf')
  exact exists_caratheodory_cpow_iff_sector hα₀ hα₁ hU_diff (by simp)

/-- **ODE realization for $\mathcal{K}_\alpha$.** Given `0 < α ≤ 1` and
`p ∈ IsNormalizedCaratheodory`, there exists `f ∈ IsStronglyConvexOfOrder α` realizing
`1 + z * f''(z) / f'(z) = p(z) ^ α` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_isStronglyConvexOfOrder_eq_cpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ∃ f : ℂ → ℂ, IsStronglyConvexOfOrder α f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = p z ^ (α : ℂ) := by
  let Φ : ℂ → ℂ := fun w ↦ cayleyCaratheodoryKernel w ^ (α : ℂ)
  have hK := isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hK_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hK).1).1
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    hK_diff.cpow_const fun w hw ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hK.re_pos hw))
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  obtain ⟨f, hf_mm, hode⟩ := exists_isMaMindaConvex_eq_comp_cayleySchwarzMap hΦ_diff hΦ0 hp
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = p z ^ (α : ℂ) := fun z hz ↦ by
    rw [hode z hz]
    dsimp only [Φ]
    rw [cayleyCaratheodoryKernel_apply, ← hp.cayleySchwarzMap_spec.2.2.2 z hz]
  exact ⟨f, (isStronglyConvexOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mpr
    ⟨hf_mm.isNormalizedAnalytic, fun _ hz ↦ hf_mm.deriv_ne_zero hz, p, hp, heq⟩, heq⟩

/-- **Initial Taylor coefficients $a_2, a_3, a_4$ under the strongly convex Carathéodory power
representation.** If `f ∈ IsNormalizedAnalytic` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1` and satisfies `1 + z * f''(z) / f'(z) = p(z) ^ α` on
`Metric.ball (0 : ℂ) 1` for `p ∈ IsNormalizedCaratheodory`, expresses `taylorCoeffZero f k` for
`k = 2, 3, 4` explicitly in terms of `α` and `taylorCoeffZero p` up to order `3`. -/
theorem taylorCoeffZero_two_three_four_of_stronglyConvex_cpow {α : ℝ} {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = p z ^ (α : ℂ)) :
    taylorCoeffZero f 2 = ((α : ℂ) / 2) * taylorCoeffZero p 1 ∧
      taylorCoeffZero f 3 =
        ((α : ℂ) / 12) *
          (2 * taylorCoeffZero p 2 + (3 * (α : ℂ) - 1) * (taylorCoeffZero p 1) ^ 2) ∧
      taylorCoeffZero f 4 =
        ((α : ℂ) / 144) *
          (12 * taylorCoeffZero p 3 +
            6 * (5 * (α : ℂ) - 2) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
            (17 * (α : ℂ) ^ 2 - 15 * (α : ℂ) + 4) * (taylorCoeffZero p 1) ^ 3) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : ∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (deriv G z) z :=
    fun hG _ hz ↦ (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hp0_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0_val : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  let u : ℂ → ℂ := fun z ↦ p z ^ (α : ℂ)
  have hu0_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    hp0_diff.cpow_const fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hp.re_pos hz))
  have hu0_val : u 0 = 1 := by simp [u, hp0_val]
  have hp1_diff := hp0_diff.deriv isOpen_ball
  have hp2_diff := hp1_diff.deriv isOpen_ball
  have hp3_diff := hp2_diff.deriv isOpen_ball
  have hu1_diff := hu0_diff.deriv isOpen_ball
  have hu2_diff := hu1_diff.deriv isOpen_ball
  have hu3_diff := hu2_diff.deriv isOpen_ball
  have hpu0 : (fun z ↦ p z * deriv u z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (α : ℂ) * deriv p z * u z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hdu := ((hd hp0_diff z hz).cpow_const (c := (α : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hp.re_pos hz)))).deriv
    dsimp only [u] at hdu ⊢
    rw [hdu]
    have hpow : p z * p z ^ ((α : ℂ) - 1) = p z ^ (α : ℂ) := by
      calc p z * p z ^ ((α : ℂ) - 1)
          = p z ^ (1 : ℂ) * p z ^ ((α : ℂ) - 1) := by rw [Complex.cpow_one]
        _ = p z ^ ((1 : ℂ) + ((α : ℂ) - 1)) := (Complex.cpow_add _ _ (hp.ne_zero hz)).symm
        _ = p z ^ (α : ℂ) := by ring_nf
    linear_combination (α : ℂ) * deriv p z * hpow
  have hpu1 : (fun z ↦ deriv p z * deriv u z + p z * deriv (deriv u) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (α : ℂ) * deriv (deriv p) z * u z + (α : ℂ) * deriv p z * deriv u z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hpu0.eventuallyEq_nhds] with z hz hev
    have hL := (hd hp0_diff z hz).fun_mul (hd hu1_diff z hz)
    have hR := ((hd hp1_diff z hz).const_mul (α : ℂ)).fun_mul (hd hu0_diff z hz)
    linear_combination hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
  have hu1_val : deriv u 0 = (α : ℂ) * deriv p 0 := by
    have h1 := hpu0.self_of_nhds; dsimp only at h1; rw [hp0_val, hu0_val] at h1
    linear_combination h1
  have hu2_val : deriv (deriv u) 0 =
      (α : ℂ) * deriv (deriv p) 0 + ((α : ℂ) - 1) * deriv p 0 * deriv u 0 := by
    have h1 := hpu1.self_of_nhds; dsimp only at h1; rw [hp0_val, hu0_val] at h1
    linear_combination h1
  have hu3_val : deriv (deriv (deriv u)) 0 =
      (α : ℂ) * deriv (deriv (deriv p)) 0 +
        (2 * (α : ℂ) - 1) * deriv (deriv p) 0 * deriv u 0 +
        ((α : ℂ) - 2) * deriv p 0 * deriv (deriv u) 0 := by
    have hL := ((hd hp1_diff 0 h0).fun_mul (hd hu1_diff 0 h0)).fun_add
      ((hd hp0_diff 0 h0).fun_mul (hd hu2_diff 0 h0))
    have hR := (((hd hp2_diff 0 h0).const_mul (α : ℂ)).fun_mul (hd hu0_diff 0 h0)).fun_add
      (((hd hp1_diff 0 h0).const_mul (α : ℂ)).fun_mul (hd hu1_diff 0 h0))
    have hEq := hL.deriv.symm.trans (hpu1.deriv_eq.trans hR.deriv)
    rw [hp0_val, hu0_val] at hEq
    linear_combination hEq
  have hf1_diff := hf.differentiableOn.deriv isOpen_ball
  have hf2_diff := hf1_diff.deriv isOpen_ball
  have hf3_diff := hf2_diff.deriv isOpen_ball
  have hf4_diff := hf3_diff.deriv isOpen_ball
  have hfu0 : (fun z ↦ z * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (u z - 1) * deriv f z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hsub : z * deriv (deriv f) z / deriv f z = u z - 1 := by
      dsimp only [u]; linear_combination heq z hz
    rw [← hsub, div_mul_cancel₀ _ (hf' z hz)]
  have hfu1 : (fun z ↦ deriv (deriv f) z + z * deriv (deriv (deriv f)) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv u z * deriv f z + (u z - 1) * deriv (deriv f) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hfu0.eventuallyEq_nhds] with z hz hev
    have hL := (hasDerivAt_id' z).fun_mul (hd hf2_diff z hz)
    have hR := ((hd hu0_diff z hz).sub_const 1).fun_mul (hd hf1_diff z hz)
    simpa [one_mul] using hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
  have hfu2 : (fun z ↦ 2 * deriv (deriv (deriv f)) z +
        z * deriv (deriv (deriv (deriv f))) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv (deriv u) z * deriv f z + 2 * deriv u z * deriv (deriv f) z +
        (u z - 1) * deriv (deriv (deriv f)) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hfu1.eventuallyEq_nhds] with z hz hev
    have hL := (hd hf2_diff z hz).fun_add ((hasDerivAt_id' z).fun_mul (hd hf3_diff z hz))
    have hR := ((hd hu1_diff z hz).fun_mul (hd hf1_diff z hz)).fun_add
      (((hd hu0_diff z hz).sub_const 1).fun_mul (hd hf2_diff z hz))
    have hEq := hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
    simp only [one_mul] at hEq
    linear_combination hEq
  have hf2_val : deriv (deriv f) 0 = deriv u 0 := by
    have h1 := hfu1.self_of_nhds
    simp only [zero_mul, add_zero, hf.deriv_zero, mul_one, hu0_val, sub_self] at h1
    exact h1
  have hf3_val : deriv (deriv (deriv f)) 0 =
      (deriv (deriv u) 0 + 2 * deriv u 0 * deriv (deriv f) 0) / 2 := by
    have h1 := hfu2.self_of_nhds
    simp only [zero_mul, add_zero, hf.deriv_zero, mul_one, hu0_val, sub_self] at h1
    linear_combination h1 / 2
  have hf4_val : deriv (deriv (deriv (deriv f))) 0 =
      (deriv (deriv (deriv u)) 0 + 3 * deriv (deriv u) 0 * deriv (deriv f) 0 +
        3 * deriv u 0 * deriv (deriv (deriv f)) 0) / 3 := by
    have hL := ((hd hf3_diff 0 h0).const_mul 2).fun_add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hf4_diff 0 h0))
    have hR := (((hd hu2_diff 0 h0).fun_mul (hd hf1_diff 0 h0)).fun_add
      (((hd hu1_diff 0 h0).const_mul 2).fun_mul (hd hf2_diff 0 h0))).fun_add
      (((hd hu0_diff 0 h0).sub_const 1).fun_mul (hd hf3_diff 0 h0))
    have hEq := hL.deriv.symm.trans (hfu2.deriv_eq.trans hR.deriv)
    simp only [one_mul, zero_mul, add_zero, hf.deriv_zero, mul_one, hu0_val, sub_self] at hEq
    linear_combination hEq / 3
  have hp1_tc : deriv p 0 = taylorCoeffZero p 1 := (taylorCoeffZero_one p).symm
  have hp2_tc : deriv (deriv p) 0 = 2 * taylorCoeffZero p 2 := by
    rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one]
    ring
  have hp3_tc : deriv (deriv (deriv p)) 0 = 6 * taylorCoeffZero p 3 := by
    rw [taylorCoeffZero_def,
      show iteratedDeriv 3 p 0 = deriv (deriv (deriv p)) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one, hf2_val, hu1_val, hp1_tc]
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one]
    ring
  · rw [taylorCoeffZero_def,
      show iteratedDeriv 3 f 0 = deriv (deriv (deriv f)) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero],
      hf3_val, hf2_val, hu2_val, hu1_val, hp2_tc, hp1_tc]
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one]
    ring
  · rw [taylorCoeffZero_def,
      show iteratedDeriv 4 f 0 = deriv (deriv (deriv (deriv f))) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero],
      hf4_val, hf3_val, hf2_val, hu3_val, hu2_val, hu1_val, hp3_tc, hp2_tc, hp1_tc]
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one]
    ring

/-- **Carathéodory power characterization of $\mathcal{S}^*_\alpha$.** For `0 < α ≤ 1`, a function
`f` belongs to `Complex.IsStronglyStarlikeOfOrder α` if and only if `f ∈ IsNormalizedAnalytic`,
`dslope f 0` is nonvanishing on `Metric.ball (0 : ℂ) 1`, and
`logDerivNormalized f z = p(z) ^ α` on `Metric.ball (0 : ℂ) 1` for some
`p ∈ IsNormalizedCaratheodory`. -/
theorem isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : ℂ → ℂ} :
    IsStronglyStarlikeOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ) := by
  rw [isStronglyStarlikeOfOrder_iff]
  exact and_congr_right fun hf ↦ and_congr_right fun hd ↦
    exists_caratheodory_cpow_iff_sector hα₀ hα₁
      (differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hf.differentiableOn hd) (logDerivNormalized_zero f)

/-- **ODE realization for $\mathcal{S}^*_\alpha$.** Given `0 < α ≤ 1` and
`p ∈ IsNormalizedCaratheodory`, there exists `f ∈ IsStronglyStarlikeOfOrder α` realizing
`logDerivNormalized f z = p(z) ^ α` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_isStronglyStarlikeOfOrder_eq_cpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ∃ f : ℂ → ℂ, IsStronglyStarlikeOfOrder α f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ) := by
  obtain ⟨F, hF_sc, hF_eq⟩ := exists_isStronglyConvexOfOrder_eq_cpow hα₀ hα₁ hp
  let f : ℂ → ℂ := fun z ↦ z * deriv F z
  have hF' : DifferentiableOn ℂ (deriv F) (Metric.ball 0 1) :=
    hF_sc.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_id.mul hF'
  have hdf0 : deriv f 0 = 1 := by
    have hd : HasDerivAt f (1 * deriv F 0 + 0 * deriv (deriv F) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul
        (hF'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    rw [hd.deriv, hF_sc.isNormalizedAnalytic.deriv_zero]; ring
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hdf0⟩
  have hds : Set.EqOn (dslope f 0) (deriv F) (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hf_norm.dslope_zero, hF_sc.isNormalizedAnalytic.deriv_zero]
    · rw [hf_norm.dslope_eq_div hz0]; dsimp only [f]; exact mul_div_cancel_left₀ _ hz0
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ) := fun z hz ↦ by
    rw [logDerivNormalized_def, hds hz, (deriv_eqOn_ball hds) hz]
    exact hF_eq z hz
  exact ⟨f, (isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hα₀ hα₁).mpr
    ⟨hf_norm, fun z hz ↦ by rw [hds hz]; exact hF_sc.deriv_ne_zero hz, p, hp, hlog⟩, hlog⟩

/-- **Initial Taylor coefficients $a_2, a_3, a_4$ under the strongly starlike Carathéodory power
representation.** If `f ∈ IsNormalizedAnalytic` has nonvanishing `dslope f 0` on
`Metric.ball (0 : ℂ) 1` and satisfies `logDerivNormalized f z = p(z) ^ α` on
`Metric.ball (0 : ℂ) 1` for `p ∈ IsNormalizedCaratheodory`, expresses `taylorCoeffZero f k` for
`k = 2, 3, 4` explicitly in terms of `α` and `taylorCoeffZero p` up to order `3`. -/
theorem taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow {α : ℝ} {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z ^ (α : ℂ)) :
    taylorCoeffZero f 2 = (α : ℂ) * taylorCoeffZero p 1 ∧
      taylorCoeffZero f 3 =
        ((α : ℂ) / 4) *
          (2 * taylorCoeffZero p 2 + (3 * (α : ℂ) - 1) * (taylorCoeffZero p 1) ^ 2) ∧
      taylorCoeffZero f 4 =
        ((α : ℂ) / 36) *
          (12 * taylorCoeffZero p 3 +
            6 * (5 * (α : ℂ) - 2) * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
            (17 * (α : ℂ) ^ 2 - 15 * (α : ℂ) + 4) * (taylorCoeffZero p 1) ^ 3) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨F₀, hF₀⟩ := hf.differentiableOn_dslope.isExactOn_ball
  let F : ℂ → ℂ := fun z ↦ F₀ z - F₀ 0
  have hF_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (dslope f 0 z) z :=
    fun z hz ↦ (hF₀ z hz).sub_const (F₀ 0)
  have hdF_eq : Set.EqOn (deriv F) (dslope f 0) (Metric.ball 0 1) :=
    fun z hz ↦ (hF_deriv z hz).deriv
  have hF_norm : IsNormalizedAnalytic F := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt, sub_self _,
      (hdF_eq h0).trans hf.dslope_zero⟩
  have hF_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv F) z / deriv F z = p z ^ (α : ℂ) := fun z hz ↦ by
    rw [hdF_eq hz, (deriv_eqOn_ball hdF_eq) hz, ← logDerivNormalized_def]
    exact heq z hz
  obtain ⟨hF2, hF3, hF4⟩ := taylorCoeffZero_two_three_four_of_stronglyConvex_cpow hF_norm
    (fun z hz ↦ by rw [hdF_eq hz]; exact hd z hz) hp hF_ode
  have hh : ∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (deriv G z) z :=
    fun hG _ hz ↦ (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg0 := hF_norm.differentiableOn.deriv isOpen_ball
  have hg1 := hg0.deriv isOpen_ball
  have hg2 := hg1.deriv isOpen_ball
  have hg3 := hg2.deriv isOpen_ball
  have hf_ev0 : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * deriv F z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    rw [hf.eq_mul_dslope z, hdF_eq hz]
  have hf_ev1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv F z + z * deriv (deriv F) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hf_ev0.eventuallyEq_nhds] with z hz hev
    simpa [one_mul] using hev.deriv_eq.trans ((hasDerivAt_id' z).fun_mul (hh hg0 z hz)).deriv
  have hf_ev2 : deriv (deriv f) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv (deriv F) z + z * deriv (deriv (deriv F)) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hf_ev1.eventuallyEq_nhds] with z hz hev
    have hR := (hh hg0 z hz).fun_add ((hasDerivAt_id' z).fun_mul (hh hg1 z hz))
    have hEq := hev.deriv_eq.trans hR.deriv
    simp only [one_mul] at hEq
    linear_combination hEq
  have hf_ev3 : deriv (deriv (deriv f)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 3 * deriv (deriv (deriv F)) z + z * deriv (deriv (deriv (deriv F))) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hf_ev2.eventuallyEq_nhds] with z hz hev
    have hR := ((hh hg1 z hz).const_mul 2).fun_add ((hasDerivAt_id' z).fun_mul (hh hg2 z hz))
    have hEq := hev.deriv_eq.trans hR.deriv
    simp only [one_mul] at hEq
    linear_combination hEq
  have htc2 : taylorCoeffZero f 2 = 2 * taylorCoeffZero F 2 := by
    have h1 := hf_ev2.self_of_nhds; simp only [zero_mul, add_zero] at h1
    rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, h1]
    ring
  have htc3 : taylorCoeffZero f 3 = 3 * taylorCoeffZero F 3 := by
    have h1 := hf_ev3.self_of_nhds; simp only [zero_mul, add_zero] at h1
    rw [taylorCoeffZero_def, taylorCoeffZero_def,
      show iteratedDeriv 3 f 0 = deriv (deriv (deriv f)) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero],
      show iteratedDeriv 3 F 0 = deriv (deriv (deriv F)) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero], h1]
    ring
  have htc4 : taylorCoeffZero f 4 = 4 * taylorCoeffZero F 4 := by
    have hR := ((hh hg2 0 h0).const_mul 3).fun_add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (hh hg3 0 h0))
    have h1 := hf_ev3.deriv_eq.trans hR.deriv
    simp only [one_mul, zero_mul, add_zero] at h1
    rw [taylorCoeffZero_def, taylorCoeffZero_def,
      show iteratedDeriv 4 f 0 = deriv (deriv (deriv (deriv f))) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero],
      show iteratedDeriv 4 F 0 = deriv (deriv (deriv (deriv F))) 0 by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero], h1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [htc2, hF2]; ring
  · rw [htc3, hF3]; ring
  · rw [htc4, hF4]; ring

end CaratheodoryPowerAndCoeffs

end Complex
