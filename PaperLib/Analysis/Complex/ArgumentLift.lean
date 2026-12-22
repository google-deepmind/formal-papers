module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Complex.Conformal.ArgumentPrinciple
public import TauCeti.Analysis.Contour.Winding.Number.Degree

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.NullHomologous
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam

/-!
# Continuous Argument Lifts, Ray-Crossing Winding Bounds, and Disk Boundary Stability

This module develops continuous real-valued argument lifts for plane curves, circle-degree and
ray-crossing bounds, and the disk-boundary argument-principle bridge:

1. **Continuous argument lifts and winding degree (`Complex.IsArgLift`, `Complex.windingDeg`)**:
   real-valued lifts `θ : ℝ → ℝ` satisfying `f t = ‖f t‖ * exp (θ t * I)` on `[a, b]`, existence
   for continuous nonvanishing curves, invariance up to integer multiples of $2\pi$, reversal, ray
   avoidance, and the sharp ray-crossing bound `Complex.abs_windingDeg_le_card_ray_hits` showing
   that a closed curve hitting a ray $\{s u : s > 0\}$ at most $m$ times in $(a, b)$ satisfies
   `|(windingDeg f a b)| ≤ m`.
2. **Disk-boundary degree and root criteria**:
   relating `windingDeg` along `circleMap 0 1` to `Circle.degree`, homotopy root existence on
   `Metric.closedBall 0 1` when `windingDeg ≠ 0`, phase-shift winding reductions for $w^N \Phi(w)$,
   and the argument-principle criterion
   `Complex.ne_zero_closedBall_of_analyticOnNhd_of_windingDeg_eq_zero` (via
   `TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd`) showing that a function analytic on
   `ball 0 1`, continuous on `closedBall 0 1`, nonvanishing on `sphere 0 1` and at `0`, with zero
   boundary winding degree has no zeros in `closedBall 0 1`.
3. **Non-vacuity and sharpness witnesses**:
   explicit winding-degree evaluation on `circleMap 0 1` and ray-avoidance degree zero.

## Main declarations

* `Complex.IsArgLift`, `Complex.isArgLift_def`, `Complex.isArgLift_iff`,
  `Complex.exists_isArgLift`, `Complex.windingDeg`, `Complex.windingDeg_eq_of_isArgLift`,
  `Complex.IsArgLift.sub_eq_windingDeg_mul`, `Complex.windingDeg_congr`,
  `Complex.windingDeg_mul`, `Complex.windingDeg_const`, `Complex.windingDeg_reverse`,
  `Complex.windingDeg_eq_zero_of_avoid_ray`, `Complex.abs_windingDeg_le_card_ray_hits`.
* `Complex.exists_root_ball_of_windingDeg_ne_zero`,
  `Complex.exists_root_closedBall_of_phase_mul_windingDeg_lt`,
  `Complex.ne_zero_closedBall_of_analyticOnNhd_of_windingDeg_eq_zero`.
* `Complex.windingDeg_circleMap_one`, `Complex.windingDeg_shifted_circleMap_zero`.

## References

* Janardhan Chevala, Sachin Bhalekar, *Stability Regions and Bifurcations for Higher-Order
  Fractional Difference Equations*, arXiv:2603.23090 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real unitInterval Interval

namespace Complex

/-! ### 1. Continuous Argument Lifts and Ray-Crossing Winding Bounds -/

section ArgumentLift

/-- A real-valued function `θ : ℝ → ℝ` is a continuous argument lift of `f : ℝ → ℂ` on `[a, b]`
if `θ` is continuous on `Set.Icc a b` and `f t = ‖f t‖ * Complex.exp ((θ t : ℂ) * Complex.I)` for
every `t ∈ Set.Icc a b`. -/
def IsArgLift (f : ℝ → ℂ) (a b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc a b) ∧
    ∀ t ∈ Icc a b, f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)

/-- Unfolding identity for `Complex.IsArgLift`. -/
theorem isArgLift_def (f : ℝ → ℂ) (a b : ℝ) (θ : ℝ → ℝ) :
    IsArgLift f a b θ = (ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) :=
  rfl

/-- Equivalence unfolding `Complex.IsArgLift`. -/
theorem isArgLift_iff {f : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ} :
    IsArgLift f a b θ ↔ ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) :=
  Iff.rfl

/-- Every curve continuous and nowhere zero on `[a, b]` (`a ≤ b`) admits a continuous argument
lift `θ : ℝ → ℝ`. -/
theorem exists_isArgLift {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsArgLift f a b θ := by
  obtain ⟨N, s, _, hs0, _, _, _, _, _, hθ, hlift⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition (w := (0 : ℂ)) hab hf
      (fun t ht ↦ hne t ht)
  refine ⟨fun t ↦ Complex.arg (f a) +
      ∑ j ∈ Finset.range N, (Complex.log (TauCeti.Contour.segRatio f 0 (s j) (s (j + 1)) t)).im,
    by simpa only [sub_zero] using hθ, fun t ht ↦ ?_⟩
  have h := hlift t ht
  simp only [sub_zero, ← hs0] at h ⊢
  rw [mul_comm Complex.I] at h
  exact h

/-- Two continuous argument lifts of the same nonvanishing curve on `[a, b]` differ by a constant
integer multiple of `2 * π`. -/
theorem exists_int_forall_eq_add_of_isArgLift {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hne : ∀ t ∈ Icc a b, f t ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsArgLift f a b θ₁) (h₂ : IsArgLift f a b θ₂) :
    ∃ m : ℤ, ∀ t ∈ Icc a b, θ₁ t = θ₂ t + (m : ℝ) * (2 * Real.pi) := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hcont₁ : Continuous (fun t : Icc a b ↦ θ₁ t) := h₁.1.domRestrict
  have hcont₂ : Continuous (fun t : Icc a b ↦ θ₂ t) := h₂.1.domRestrict
  have hexp : ∀ t : Icc a b, Circle.exp (θ₁ t) = Circle.exp (θ₂ t) := by
    intro t
    apply Subtype.ext
    simp only [Circle.coe_exp]
    have hnorm : (‖f t‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t t.property))
    have h3 : (‖f t‖ : ℂ) * Complex.exp ((θ₁ t : ℂ) * Complex.I) =
        (‖f t‖ : ℂ) * Complex.exp ((θ₂ t : ℂ) * Complex.I) :=
      (h₁.2 t t.property).symm.trans (h₂.2 t t.property)
    exact mul_left_cancel₀ hnorm h3
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hcont₁ hcont₂ hexp
  exact ⟨m, fun t ht ↦ hm ⟨t, ht⟩⟩

/-- Unit-circle basepoint for `Complex.directionLoop`. -/
def unitDirPoint (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz)]⟩

@[simp]
theorem coe_unitDirPoint (z : ℂ) (hz : z ≠ 0) :
    ((unitDirPoint z hz : Circle) : ℂ) = z / (‖z‖ : ℂ) :=
  rfl

/-- Unit-circle direction loop associated to a continuous closed nonvanishing curve `f` on `[a, b]`
(`a < b`). -/
def directionLoop {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hclosed : f a = f b) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    Path (unitDirPoint (f a) (hne a (left_mem_Icc.mpr hab.le)))
      (unitDirPoint (f a) (hne a (left_mem_Icc.mpr hab.le))) where
  toFun t := unitDirPoint (f (a + (t : ℝ) * (b - a)))
    (hne _ ⟨by nlinarith [t.property.1, hab], by nlinarith [t.property.2, hab]⟩)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hmap : Continuous (fun t : I ↦ a + (t : ℝ) * (b - a)) := by fun_prop
    have hfI : Continuous (fun t : I ↦ f (a + (t : ℝ) * (b - a))) :=
      hf.comp_continuous hmap fun t ↦ ⟨by nlinarith [t.property.1, hab], by nlinarith [t.property.2,
        hab]⟩
    refine hfI.div (Complex.continuous_ofReal.comp hfI.norm) fun t ↦ ?_
    have ht : a + (t : ℝ) * (b - a) ∈ Icc a b :=
      ⟨by nlinarith [t.property.1, hab], by nlinarith [t.property.2, hab]⟩
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ ht))
  source' := by ext; simp [coe_unitDirPoint]
  target' := by ext; simp [coe_unitDirPoint, hclosed]

@[simp]
theorem coe_directionLoop_apply {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    (t : I) :
    ((directionLoop hab hf hclosed hne t : Circle) : ℂ) =
      f (a + (t : ℝ) * (b - a)) / (‖f (a + (t : ℝ) * (b - a))‖ : ℂ) :=
  rfl

/-- Winding degree of a continuous closed nonvanishing curve `f : ℝ → ℂ` on `[a, b]` (`a < b`),
defined as the integer `Circle.degree` of its unit-circle direction loop (and `0` outside the
hypotheses). -/
def windingDeg (f : ℝ → ℂ) (a b : ℝ) : ℤ := by
  classical
  exact if h : a < b ∧ ContinuousOn f (Icc a b) ∧ f a = f b ∧ ∀ t ∈ Icc a b, f t ≠ 0 then
    Circle.degree (directionLoop h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- For any continuous argument lift `θ` of a closed nonvanishing curve `f` on `[a, b]` (`a < b`),
`θ b - θ a = (windingDeg f a b : ℝ) * (2 * Real.pi)`. -/
theorem IsArgLift.sub_eq_windingDeg_mul {f : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b)
    (hne : ∀ t ∈ Icc a b, f t ≠ 0) (hθ : IsArgLift f a b θ) :
    θ b - θ a = (windingDeg f a b : ℝ) * (2 * Real.pi) := by
  have hcond : a < b ∧ ContinuousOn f (Icc a b) ∧ f a = f b ∧ ∀ t ∈ Icc a b, f t ≠ 0 :=
    ⟨hab, hf, hclosed, hne⟩
  have hwd : windingDeg f a b = Circle.degree (directionLoop hab hf hclosed hne) := by
    classical
    unfold windingDeg
    exact dite_eq_left hcond
  rw [hwd]
  let θI : I → ℝ := fun t ↦ θ (a + (t : ℝ) * (b - a))
  have hθI_cont : Continuous θI :=
    hθ.1.comp_continuous (by fun_prop) fun t ↦
      ⟨by nlinarith [t.property.1, hab], by nlinarith [t.property.2, hab]⟩
  have hθI_lift : ∀ t : I, Circle.exp (θI t) = directionLoop hab hf hclosed hne t := by
    intro t
    apply Subtype.ext
    have ht : a + (t : ℝ) * (b - a) ∈ Icc a b :=
      ⟨by nlinarith [t.property.1, hab], by nlinarith [t.property.2, hab]⟩
    have hnorm : (‖f (a + (t : ℝ) * (b - a))‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ ht))
    rw [Circle.coe_exp, coe_directionLoop_apply]
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm]; exact (hθ.2 _ ht).symm)
  have hdeg := Circle.sub_eq_degree_mul (directionLoop hab hf hclosed hne) hθI_cont hθI_lift
  simpa [θI] using hdeg

/-- Characterization of `Complex.windingDeg` via any continuous argument lift `θ`. -/
theorem windingDeg_eq_of_isArgLift {f : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b)
    (hne : ∀ t ∈ Icc a b, f t ≠ 0) (hθ : IsArgLift f a b θ) {n : ℤ}
    (hn : θ b - θ a = (n : ℝ) * (2 * Real.pi)) :
    windingDeg f a b = n := by
  have h := (hθ.sub_eq_windingDeg_mul hab hf hclosed hne).symm.trans hn
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h

/-- Curves agreeing pointwise on `[a, b]` have the same `windingDeg`. -/
theorem windingDeg_congr {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hfg : ∀ t ∈ Icc a b, f t = g t) :
    windingDeg f a b = windingDeg g a b := by
  have hg : ContinuousOn g (Icc a b) := hf.congr fun t ht ↦ (hfg t ht).symm
  have hg_closed : g a = g b := by
    rw [← hfg a (left_mem_Icc.mpr hab.le), ← hfg b (right_mem_Icc.mpr hab.le), hclosed]
  have hg_ne : ∀ t ∈ Icc a b, g t ≠ 0 := fun t ht ↦ hfg t ht ▸ hne t ht
  obtain ⟨θ, hθ⟩ := exists_isArgLift hab.le hf hne
  have hθg : IsArgLift g a b θ :=
    ⟨hθ.1, fun t ht ↦ by rw [← hfg t ht]; exact hθ.2 t ht⟩
  exact (windingDeg_eq_of_isArgLift hab hg hg_closed hg_ne hθg
    (hθ.sub_eq_windingDeg_mul hab hf hclosed hne)).symm

/-- Multiplicativity of `Complex.windingDeg` under pointwise product on `[a, b]`. -/
theorem windingDeg_mul {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf_closed : f a = f b) (hf_ne : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hg_closed : g a = g b) (hg_ne : ∀ t ∈ Icc a b, g t ≠ 0) :
    windingDeg (fun t ↦ f t * g t) a b = windingDeg f a b + windingDeg g a b := by
  obtain ⟨θ₁, hθ₁⟩ := exists_isArgLift hab.le hf hf_ne
  obtain ⟨θ₂, hθ₂⟩ := exists_isArgLift hab.le hg hg_ne
  have hmul_cont : ContinuousOn (fun t ↦ f t * g t) (Icc a b) := hf.mul hg
  have hmul_closed : f a * g a = f b * g b := by rw [hf_closed, hg_closed]
  have hmul_ne : ∀ t ∈ Icc a b, f t * g t ≠ 0 := fun t ht ↦ mul_ne_zero (hf_ne t ht) (hg_ne t ht)
  have hθ : IsArgLift (fun t ↦ f t * g t) a b (fun t ↦ θ₁ t + θ₂ t) := by
    refine ⟨hθ₁.1.add hθ₂.1, fun t ht ↦ ?_⟩
    dsimp only
    calc f t * g t
        = ((‖f t‖ : ℂ) * Complex.exp ((θ₁ t : ℂ) * Complex.I)) *
            ((‖g t‖ : ℂ) * Complex.exp ((θ₂ t : ℂ) * Complex.I)) := by
          rw [← hθ₁.2 t ht, ← hθ₂.2 t ht]
      _ = (‖f t * g t‖ : ℂ) * Complex.exp (((θ₁ t + θ₂ t : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, norm_mul, Complex.ofReal_mul, add_mul, Complex.exp_add]
          ring
  refine windingDeg_eq_of_isArgLift hab hmul_cont hmul_closed hmul_ne hθ ?_
  have h1 := hθ₁.sub_eq_windingDeg_mul hab hf hf_closed hf_ne
  have h2 := hθ₂.sub_eq_windingDeg_mul hab hg hg_closed hg_ne
  push_cast
  linarith

/-- A constant nonvanishing curve has `windingDeg = 0`. -/
theorem windingDeg_const {c : ℂ} (hc : c ≠ 0) {a b : ℝ} (hab : a < b) :
    windingDeg (fun _ ↦ c) a b = 0 := by
  refine windingDeg_eq_of_isArgLift hab continuousOn_const rfl (fun _ _ ↦ hc)
    ⟨continuousOn_const, fun _ _ ↦ (Complex.norm_mul_exp_arg_mul_I c).symm⟩ (by simp)

/-- Reversing the orientation (`t ↦ f (a + b - t)`) negates `Complex.windingDeg`. -/
theorem windingDeg_reverse {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    windingDeg (fun t ↦ f (a + b - t)) a b = -windingDeg f a b := by
  obtain ⟨θ, hθ⟩ := exists_isArgLift hab.le hf hne
  have hmaps : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev_cont : ContinuousOn (fun t ↦ f (a + b - t)) (Icc a b) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hrev_closed : f (a + b - a) = f (a + b - b) := by
    simp only [add_sub_cancel_left, add_sub_cancel_right]; exact hclosed.symm
  have hrev_ne : ∀ t ∈ Icc a b, f (a + b - t) ≠ 0 := fun t ht ↦ hne _ (hmaps ht)
  have hθ_rev : IsArgLift (fun t ↦ f (a + b - t)) a b (fun t ↦ θ (a + b - t)) :=
    ⟨hθ.1.comp (continuous_const.sub continuous_id).continuousOn hmaps,
      fun t ht ↦ hθ.2 _ (hmaps ht)⟩
  refine windingDeg_eq_of_isArgLift hab hrev_cont hrev_closed hrev_ne hθ_rev ?_
  have h := hθ.sub_eq_windingDeg_mul hab hf hclosed hne
  simp only [add_sub_cancel_left, add_sub_cancel_right]
  push_cast
  linarith

/-- If a closed continuous nonvanishing curve `f` on `[a, b]` avoids the positive ray
`{s • u : s > 0}` for some `u ≠ 0`, then `windingDeg f a b = 0`. -/
theorem windingDeg_eq_zero_of_avoid_ray {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    {u : ℂ} (hu : u ≠ 0) (havoid : ∀ t ∈ Icc a b, ∀ s : ℝ, 0 < s → f t ≠ (s : ℂ) * u) :
    windingDeg f a b = 0 := by
  have hcond : a < b ∧ ContinuousOn f (Icc a b) ∧ f a = f b ∧ ∀ t ∈ Icc a b, f t ≠ 0 :=
    ⟨hab, hf, hclosed, hne⟩
  have hwd : windingDeg f a b = Circle.degree (directionLoop hab hf hclosed hne) := by
    classical
    unfold windingDeg
    exact dite_eq_left hcond
  rw [hwd]
  refine Circle.degree_eq_zero_of_forall_ne (c := unitDirPoint u hu)
    (directionLoop hab hf hclosed hne) fun t hEq ↦ ?_
  have ht : a + (t : ℝ) * (b - a) ∈ Icc a b :=
    ⟨by nlinarith [t.property.1, hab], by nlinarith [t.property.2, hab]⟩
  have hval := congrArg (fun c : Circle ↦ (c : ℂ)) hEq
  rw [coe_directionLoop_apply, coe_unitDirPoint] at hval
  have hnorm_f : 0 < ‖f (a + (t : ℝ) * (b - a))‖ := norm_pos_iff.mpr (hne _ ht)
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs_pos : 0 < ‖f (a + (t : ℝ) * (b - a))‖ / ‖u‖ := div_pos hnorm_f hnorm_u
  have h1 : f (a + (t : ℝ) * (b - a)) =
      ((‖f (a + (t : ℝ) * (b - a))‖ / ‖u‖ : ℝ) : ℂ) * u := by
    have h2 := congrArg ((‖f (a + (t : ℝ) * (b - a))‖ : ℂ) * ·) hval
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_f.ne')] at h2
    calc f (a + (t : ℝ) * (b - a))
        = (‖f (a + (t : ℝ) * (b - a))‖ : ℂ) * (u / (‖u‖ : ℂ)) := h2
      _ = ((‖f (a + (t : ℝ) * (b - a))‖ / ‖u‖ : ℝ) : ℂ) * u := by
        rw [Complex.ofReal_div]
        ring
  exact havoid _ ht _ hs_pos h1

private lemma floor_const_of_isPreconnected {θ : ℝ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hθ : ContinuousOn θ J) (φ : ℝ)
    (havoid : ∀ t ∈ J, ∀ k : ℤ, θ t - φ ≠ (k : ℝ) * (2 * Real.pi))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    Int.floor ((θ t₁ - φ) / (2 * Real.pi)) = Int.floor ((θ t₂ - φ) / (2 * Real.pi)) := by
  by_contra hne
  let g : ℝ → ℝ := fun t ↦ (θ t - φ) / (2 * Real.pi)
  have hg : ContinuousOn g J := (hθ.sub continuousOn_const).div_const _
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnot : ∀ t ∈ J, ∀ k : ℤ, g t ≠ (k : ℝ) := by
    intro t ht k hk
    refine havoid t ht k ?_
    have hk' := congrArg (· * (2 * Real.pi)) hk
    simpa [g, div_mul_cancel₀ _ h2pi.ne'] using hk'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let k : ℤ := Int.floor (g t₁) + 1
    have h1 : g t₁ < (k : ℝ) := by exact_mod_cast Int.lt_floor_add_one (g t₁)
    have h2 : (k : ℝ) ≤ g t₂ := le_trans (by exact_mod_cast hlt) (Int.floor_le (g t₂))
    obtain ⟨t, htJ, ht_eq⟩ := hJ.intermediate_value₂ ht₁ ht₂ hg continuousOn_const h1.le h2
    exact hnot t htJ k ht_eq
  · let k : ℤ := Int.floor (g t₂) + 1
    have h1 : g t₂ < (k : ℝ) := by exact_mod_cast Int.lt_floor_add_one (g t₂)
    have h2 : (k : ℝ) ≤ g t₁ := le_trans (by exact_mod_cast hlt) (Int.floor_le (g t₁))
    obtain ⟨t, htJ, ht_eq⟩ := hJ.intermediate_value₂ ht₂ ht₁ hg continuousOn_const h1.le h2
    exact hnot t htJ k ht_eq

private lemma floor_sub_le_card_of_sorted {θ : ℝ → ℝ} {a b : ℝ} (hθ : ContinuousOn θ (Icc a b))
    (φ : ℝ) (hstep : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc a b → t₂ ∈ Icc a b → |θ t₁ - θ t₂| < Real.pi →
      |Int.floor ((θ t₁ - φ) / (2 * Real.pi)) - Int.floor ((θ t₂ - φ) / (2 * Real.pi))| ≤ 1) :
    ∀ (l : List ℝ) (lo : ℝ), lo ∈ Icc a b → b ∈ Icc a b → lo < b →
      (∀ t ∈ l, t ∈ Ioo lo b) → l.Pairwise (· < ·) →
      (∀ t ∈ Icc lo b, t ∉ l → ∀ k : ℤ, θ t - φ ≠ (k : ℝ) * (2 * Real.pi)) →
      |Int.floor ((θ b - φ) / (2 * Real.pi)) - Int.floor ((θ lo - φ) / (2 * Real.pi))| ≤
        (l.length : ℤ)
  | [], lo, hlo, hb, hlob, _, _, havoid => by
    have heq := floor_const_of_isPreconnected isPreconnected_Icc (hθ.mono fun t ht ↦
      ⟨hlo.1.trans ht.1, ht.2.trans hb.2⟩) φ
      (fun t ht k ↦ havoid t ht (by simp) k) ⟨le_rfl, hlob.le⟩ ⟨hlob.le, le_rfl⟩
    simp [heq]
  | t₀ :: ts, lo, hlo, hb, hlob, hl_mem, hl_sorted, havoid => by
    have ht₀_Ioo : t₀ ∈ Ioo lo b := hl_mem t₀ List.mem_cons_self
    have ht₀_ab : t₀ ∈ Ioo a b := ⟨lt_of_le_of_lt hlo.1 ht₀_Ioo.1, lt_of_lt_of_le ht₀_Ioo.2 hb.2⟩
    have ht_lt_all : ∀ s ∈ ts, t₀ < s := (List.pairwise_cons.mp hl_sorted).1
    let hi_bd : ℝ := match ts with | [] => b | s :: _ => s
    have hhi_gt : t₀ < hi_bd := by
      cases ts with
      | nil => exact ht₀_Ioo.2
      | cons s ss => exact ht_lt_all s List.mem_cons_self
    have hhi_le : hi_bd ≤ b := by
      cases ts with
      | nil => exact le_rfl
      | cons s ss => exact (hl_mem s (List.mem_cons_of_mem _ List.mem_cons_self)).2.le
    let ρ : ℝ := min ((t₀ - lo) / 2) ((hi_bd - t₀) / 2)
    have hρ_pos : 0 < ρ :=
      lt_min (half_pos (sub_pos.mpr ht₀_Ioo.1)) (half_pos (sub_pos.mpr hhi_gt))
    have hcont : ContinuousAt θ t₀ := hθ.continuousAt (Icc_mem_nhds ht₀_ab.1 ht₀_ab.2)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ₂, hδ₂, hclose₂⟩ := hcont (Real.pi / 3) (by positivity)
    let η : ℝ := min ρ (δ₂ / 2)
    have hη_pos : 0 < η := lt_min hρ_pos (half_pos hδ₂)
    have hη_le_ρ : η ≤ ρ := min_le_left _ _
    have hη_lt_δ₂ : η < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    let t₁ : ℝ := t₀ - η
    let t₂ : ℝ := t₀ + η
    have ht₁_Icc : t₁ ∈ Icc lo t₀ :=
      ⟨by linarith [hη_le_ρ, min_le_left ((t₀ - lo) / 2) ((hi_bd - t₀) / 2), ht₀_Ioo.1],
       by linarith⟩
    have ht₂_Ioo : t₂ ∈ Ioo t₀ b :=
      ⟨by linarith,
       by linarith [hη_le_ρ, min_le_right ((t₀ - lo) / 2) ((hi_bd - t₀) / 2), hhi_le]⟩
    have ht₁_ab : t₁ ∈ Icc a b := ⟨hlo.1.trans ht₁_Icc.1, ht₁_Icc.2.trans ht₀_ab.2.le⟩
    have ht₂_ab : t₂ ∈ Icc a b := ⟨ht₀_ab.1.le.trans ht₂_Ioo.1.le, ht₂_Ioo.2.le.trans hb.2⟩
    have h1_eq : Int.floor ((θ t₁ - φ) / (2 * Real.pi)) =
        Int.floor ((θ lo - φ) / (2 * Real.pi)) := by
      refine floor_const_of_isPreconnected isPreconnected_Icc (hθ.mono fun t ht ↦
        ⟨hlo.1.trans ht.1, ht.2.trans ht₁_ab.2⟩) φ
        (fun t ht k ↦ havoid t ⟨ht.1, ht.2.trans (ht₁_Icc.2.trans ht₀_Ioo.2.le)⟩ ?_ k)
        ⟨ht₁_Icc.1, le_rfl⟩ ⟨le_rfl, ht₁_Icc.1⟩
      intro hm
      rcases List.mem_cons.mp hm with rfl | hts
      · linarith [ht.2]
      · linarith [ht_lt_all t hts, ht.2, ht₁_Icc.2]
    have hjump_η : |Int.floor ((θ t₂ - φ) / (2 * Real.pi)) -
        Int.floor ((θ t₁ - φ) / (2 * Real.pi))| ≤ 1 := by
      refine hstep t₂ t₁ ht₂_ab ht₁_ab ?_
      have hA : |θ t₂ - θ t₀| < Real.pi / 3 := by
        simpa [t₂, Real.dist_eq, abs_of_pos hη_pos] using
          hclose₂ (by simpa [Real.dist_eq, abs_of_pos hη_pos])
      have hB : |θ t₁ - θ t₀| < Real.pi / 3 := by
        simpa [t₁, Real.dist_eq, abs_neg, abs_of_pos hη_pos] using
          hclose₂ (by simpa [Real.dist_eq, abs_neg, abs_of_pos hη_pos])
      calc |θ t₂ - θ t₁| ≤ |θ t₂ - θ t₀| + |θ t₀ - θ t₁| := abs_sub_le _ _ _
        _ = |θ t₂ - θ t₀| + |θ t₁ - θ t₀| := by rw [abs_sub_comm (θ t₀)]
        _ < Real.pi / 3 + Real.pi / 3 := add_lt_add hA hB
        _ < Real.pi := by linarith [Real.pi_pos]
    have hts_mem : ∀ s ∈ ts, s ∈ Ioo t₂ b := by
      intro s hs
      have h_shi : hi_bd ≤ s := by
        cases ts with
        | nil => simp at hs
        | cons s₀ ss =>
          rcases List.mem_cons.mp hs with rfl | hss
          · exact le_rfl
          · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).1 s hss).le
      refine ⟨?_, (hl_mem s (List.mem_cons_of_mem _ hs)).2⟩
      have hρ_bd : ρ ≤ (hi_bd - t₀) / 2 := min_le_right _ _
      linarith [hη_le_ρ, hhi_gt]
    have hts_avoid : ∀ t ∈ Icc t₂ b, t ∉ ts → ∀ k : ℤ, θ t - φ ≠ (k : ℝ) * (2 * Real.pi) := by
      intro t ht hnt k
      refine havoid t ⟨(ht₀_Ioo.1.trans ht₂_Ioo.1).le.trans ht.1, ht.2⟩ ?_ k
      intro hm
      rcases List.mem_cons.mp hm with rfl | hts
      · linarith [ht.1, ht₂_Ioo.1]
      · exact hnt hts
    have ih := floor_sub_le_card_of_sorted hθ φ hstep ts t₂ ht₂_ab hb ht₂_Ioo.2 hts_mem
      (List.pairwise_cons.mp hl_sorted).2 hts_avoid
    calc |Int.floor ((θ b - φ) / (2 * Real.pi)) - Int.floor ((θ lo - φ) / (2 * Real.pi))|
        = |(Int.floor ((θ b - φ) / (2 * Real.pi)) - Int.floor ((θ t₂ - φ) / (2 * Real.pi))) +
            (Int.floor ((θ t₂ - φ) / (2 * Real.pi)) -
              Int.floor ((θ t₁ - φ) / (2 * Real.pi)))| := by
          rw [h1_eq]; ring_nf
      _ ≤ |Int.floor ((θ b - φ) / (2 * Real.pi)) - Int.floor ((θ t₂ - φ) / (2 * Real.pi))| +
            |Int.floor ((θ t₂ - φ) / (2 * Real.pi)) -
              Int.floor ((θ t₁ - φ) / (2 * Real.pi))| := abs_add_le _ _
      _ ≤ (ts.length : ℤ) + 1 := add_le_add ih hjump_η
      _ = ((t₀ :: ts).length : ℤ) := by simp

/-- **Ray-crossing winding bound**: if a closed continuous nonvanishing curve `f` on `[a, b]`
(`a < b`) misses the positive ray `{s • u : s > 0}` (`u ≠ 0`) everywhere on `[a, b] \ S` for a
finite set `S ⊆ Ioo a b`, then `(windingDeg f a b).natAbs ≤ S.card`. -/
theorem abs_windingDeg_le_card_ray_hits {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hclosed : f a = f b) (hne : ∀ t ∈ Icc a b, f t ≠ 0)
    {u : ℂ} (hu : u ≠ 0) {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Ioo a b)
    (havoid : ∀ t ∈ Icc a b, t ∉ S → ∀ s : ℝ, 0 < s → f t ≠ (s : ℂ) * u) :
    (windingDeg f a b).natAbs ≤ S.card := by
  obtain ⟨θ, hθ⟩ := exists_isArgLift hab.le hf hne
  let φ : ℝ := Complex.arg u
  have hu_polar : u = (‖u‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hstep : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc a b → t₂ ∈ Icc a b → |θ t₁ - θ t₂| < Real.pi →
      |Int.floor ((θ t₁ - φ) / (2 * Real.pi)) - Int.floor ((θ t₂ - φ) / (2 * Real.pi))| ≤ 1 := by
    intro t₁ t₂ _ _ hdiff
    have h1 : (Int.floor ((θ t₁ - φ) / (2 * Real.pi)) : ℝ) ≤ (θ t₁ - φ) / (2 * Real.pi) :=
      Int.floor_le _
    have h2 : (θ t₁ - φ) / (2 * Real.pi) < (Int.floor ((θ t₁ - φ) / (2 * Real.pi)) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have h3 : (Int.floor ((θ t₂ - φ) / (2 * Real.pi)) : ℝ) ≤ (θ t₂ - φ) / (2 * Real.pi) :=
      Int.floor_le _
    have h4 : (θ t₂ - φ) / (2 * Real.pi) < (Int.floor ((θ t₂ - φ) / (2 * Real.pi)) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hd_div : |(θ t₁ - φ) / (2 * Real.pi) - (θ t₂ - φ) / (2 * Real.pi)| < 1 / 2 := by
      have heq : (θ t₁ - φ) / (2 * Real.pi) - (θ t₂ - φ) / (2 * Real.pi) =
          (θ t₁ - θ t₂) / (2 * Real.pi) := by ring
      rw [heq, abs_div, abs_of_pos h2pi, div_lt_iff₀ h2pi]
      linarith
    rw [abs_lt] at hd_div
    have hlt_real : (Int.floor ((θ t₁ - φ) / (2 * Real.pi)) : ℝ) -
        (Int.floor ((θ t₂ - φ) / (2 * Real.pi)) : ℝ) < 3 / 2 := by linarith
    have hgt_real : -(3 / 2 : ℝ) < (Int.floor ((θ t₁ - φ) / (2 * Real.pi)) : ℝ) -
        (Int.floor ((θ t₂ - φ) / (2 * Real.pi)) : ℝ) := by linarith
    rw [abs_le]
    constructor
    · by_contra hlt
      push Not at hlt
      have : ((Int.floor ((θ t₁ - φ) / (2 * Real.pi)) -
          Int.floor ((θ t₂ - φ) / (2 * Real.pi)) : ℤ) : ℝ) ≤ -2 := by
        exact_mod_cast (by omega : Int.floor ((θ t₁ - φ) / (2 * Real.pi)) -
          Int.floor ((θ t₂ - φ) / (2 * Real.pi)) ≤ -2)
      push_cast at this
      linarith
    · by_contra hlt
      push Not at hlt
      have : (2 : ℝ) ≤ ((Int.floor ((θ t₁ - φ) / (2 * Real.pi)) -
          Int.floor ((θ t₂ - φ) / (2 * Real.pi)) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ Int.floor ((θ t₁ - φ) / (2 * Real.pi)) -
          Int.floor ((θ t₂ - φ) / (2 * Real.pi)))
      push_cast at this
      linarith
  let l : List ℝ := S.sort (· ≤ ·)
  have hl_sorted : l.Pairwise (· < ·) := by
    have hp : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hnd : l.Nodup := S.sort_nodup (· ≤ ·)
    exact (hp.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hl_mem : ∀ t ∈ l, t ∈ Ioo a b := fun t ht ↦ hS ((S.mem_sort (· ≤ ·)).mp ht)
  have hl_avoid : ∀ t ∈ Icc a b, t ∉ l → ∀ k : ℤ, θ t - φ ≠ (k : ℝ) * (2 * Real.pi) := by
    intro t ht hnt k hk
    have hntS : t ∉ S := fun h ↦ hnt ((S.mem_sort (· ≤ ·)).mpr h)
    have hexp : Complex.exp ((θ t : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
      have harg : (θ t : ℂ) * Complex.I =
          (φ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hk' := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hk
        push_cast at hk' ⊢
        linear_combination hk'
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hnorm_f : 0 < ‖f t‖ := norm_pos_iff.mpr (hne t ht)
    have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine havoid t ht hntS (‖f t‖ / ‖u‖) (div_pos hnorm_f hnorm_u) ?_
    calc f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := hθ.2 t ht
      _ = (‖f t‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rw [hexp]
      _ = ((‖f t‖ / ‖u‖ : ℝ) : ℂ) * ((‖u‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
          push_cast; field_simp [hnorm_u.ne']
      _ = ((‖f t‖ / ‖u‖ : ℝ) : ℂ) * u := by rw [← hu_polar]
  have hle := floor_sub_le_card_of_sorted hθ.1 φ hstep l a (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab hl_mem hl_sorted hl_avoid
  have hsub := hθ.sub_eq_windingDeg_mul hab hf hclosed hne
  have hgb : (θ b - φ) / (2 * Real.pi) = (θ a - φ) / (2 * Real.pi) + (windingDeg f a b : ℝ) := by
    field_simp [h2pi.ne']
    linarith
  have hfl : Int.floor ((θ b - φ) / (2 * Real.pi)) =
      Int.floor ((θ a - φ) / (2 * Real.pi)) + windingDeg f a b := by
    rw [hgb, Int.floor_add_intCast]
  rw [hfl, add_sub_cancel_left] at hle
  have hcard : l.length = S.card := S.length_sort (· ≤ ·)
  rw [hcard] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact hle

end ArgumentLift

/-! ### 2. Disk-Boundary Degree, Root Existence, and Argument Principle -/

section DiskBoundary

/-- Parameterizing the unit circle over `[0, 2 * π]` via `circleMap 0 1` gives `Circle.degree`
of the corresponding normalized unit-interval loop. -/
private lemma circleDegree_eq_windingDeg_circleMap {Ψ : ℂ → ℂ}
    (hΨ_cont : ContinuousOn Ψ (sphere 0 1)) (hΨ_ne : ∀ z ∈ sphere 0 1, Ψ z ≠ 0) :
    windingDeg (fun θ ↦ Ψ (circleMap 0 1 θ)) 0 (2 * Real.pi) =
      Circle.degree (directionLoop (by positivity : (0 : ℝ) < 2 * Real.pi)
        (hΨ_cont.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦
          circleMap_mem_sphere 0 zero_le_one θ)
        (by simpa [zero_add] using congrArg Ψ (periodic_circleMap 0 1 0).symm)
        fun θ _ ↦ hΨ_ne _ (circleMap_mem_sphere 0 zero_le_one θ)) := by
  have hcont : ContinuousOn (fun θ ↦ Ψ (circleMap 0 1 θ)) (Icc 0 (2 * Real.pi)) :=
    hΨ_cont.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦
      circleMap_mem_sphere 0 zero_le_one θ
  have hclosed : Ψ (circleMap 0 1 0) = Ψ (circleMap 0 1 (2 * Real.pi)) := by
    simpa [zero_add] using congrArg Ψ (periodic_circleMap 0 1 0).symm
  have hne : ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 1 θ) ≠ 0 :=
    fun θ _ ↦ hΨ_ne _ (circleMap_mem_sphere 0 zero_le_one θ)
  have hcond : (0 : ℝ) < 2 * Real.pi ∧
      ContinuousOn (fun θ ↦ Ψ (circleMap 0 1 θ)) (Icc 0 (2 * Real.pi)) ∧
      Ψ (circleMap 0 1 0) = Ψ (circleMap 0 1 (2 * Real.pi)) ∧
      ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 1 θ) ≠ 0 :=
    ⟨by positivity, hcont, hclosed, hne⟩
  classical
  unfold windingDeg
  exact dite_eq_left hcond

/-- **Root existence in `ball 0 1` from nonzero boundary winding degree**: if `Ψ` is continuous on
`closedBall 0 1` and nonvanishing on `sphere 0 1` with `windingDeg (Ψ ∘ circleMap 0 1) 0 (2π) ≠ 0`,
then `Ψ` vanishes at some point `w ∈ ball 0 1`. -/
theorem exists_root_ball_of_windingDeg_ne_zero {Ψ : ℂ → ℂ}
    (hcont : ContinuousOn Ψ (closedBall 0 1)) (hsp : ∀ z ∈ sphere 0 1, Ψ z ≠ 0)
    (hdeg : windingDeg (fun θ ↦ Ψ (circleMap 0 1 θ)) 0 (2 * Real.pi) ≠ 0) :
    ∃ w ∈ ball 0 1, Ψ w = 0 := by
  by_contra hno
  push Not at hno
  have hball_ne : ∀ w ∈ closedBall 0 1, Ψ w ≠ 0 := by
    intro w hw
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
    · exact hno w (mem_ball_zero_iff.mpr hlt)
    · exact hsp w (mem_sphere_zero_iff_norm.mpr heq)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let γ₀ : Path (unitDirPoint (Ψ 0) (hball_ne 0 (mem_closedBall_self zero_le_one)))
      (unitDirPoint (Ψ 0) (hball_ne 0 (mem_closedBall_self zero_le_one))) :=
    Path.refl _
  let F : C(I × I, Circle) :=
    { toFun := fun st ↦
        let z := ((st.1 : ℝ) : ℂ) * circleMap 0 1 (2 * Real.pi * (st.2 : ℝ))
        have hz : z ∈ closedBall 0 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg st.1.property.1,
            norm_circleMap_zero, abs_one, mul_one]
          exact st.1.property.2
        unitDirPoint (Ψ z) (hball_ne z hz)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hz_cont : Continuous (fun st : I × I ↦
            ((st.1 : ℝ) : ℂ) * circleMap 0 1 (2 * Real.pi * (st.2 : ℝ))) :=
          (Complex.continuous_ofReal.comp continuous_subtypeVal.fst').mul
            ((continuous_circleMap 0 1).comp (continuous_const.mul continuous_subtypeVal.snd'))
        have hmaps : ∀ st : I × I,
            ((st.1 : ℝ) : ℂ) * circleMap 0 1 (2 * Real.pi * (st.2 : ℝ)) ∈ closedBall 0 1 := by
          intro st
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg st.1.property.1,
            norm_circleMap_zero, abs_one, mul_one]
          exact st.1.property.2
        have hΨ_comp := hcont.comp_continuous hz_cont hmaps
        refine hΨ_comp.div (Complex.continuous_ofReal.comp hΨ_comp.norm) fun st ↦ ?_
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hball_ne _ (hmaps st))) }
  have hF_apply (s t : I) : ((F (s, t) : Circle) : ℂ) =
      Ψ (((s : ℝ) : ℂ) * circleMap 0 1 (2 * Real.pi * (t : ℝ))) /
        (‖Ψ (((s : ℝ) : ℂ) * circleMap 0 1 (2 * Real.pi * (t : ℝ)))‖ : ℂ) :=
    rfl
  have hloop_cont : ContinuousOn (fun θ ↦ Ψ (circleMap 0 1 θ)) (Icc 0 (2 * Real.pi)) :=
    (hcont.mono sphere_subset_closedBall).comp (continuous_circleMap 0 1).continuousOn
      fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ
  have hloop_closed : Ψ (circleMap 0 1 0) = Ψ (circleMap 0 1 (2 * Real.pi)) := by
    simpa [zero_add] using congrArg Ψ (periodic_circleMap 0 1 0).symm
  have hloop_ne : ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 1 θ) ≠ 0 :=
    fun θ _ ↦ hsp _ (circleMap_mem_sphere 0 zero_le_one θ)
  have h1 := Circle.degree_eq_of_homotopy γ₀
    (directionLoop h2pi hloop_cont hloop_closed hloop_ne) F
    (fun t ↦ by ext; rw [hF_apply]; simp [γ₀])
    (fun t ↦ by ext; rw [hF_apply, coe_directionLoop_apply]; simp [mul_comm])
    (fun s ↦ by
      ext
      rw [hF_apply, hF_apply]
      have hper : circleMap 0 1 (2 * Real.pi * (1 : I)) =
          circleMap 0 1 (2 * Real.pi * (0 : I)) := by
        simpa [zero_add] using periodic_circleMap 0 1 0
      rw [hper])
  rw [Circle.degree_refl] at h1
  rw [circleDegree_eq_windingDeg_circleMap (hcont.mono sphere_subset_closedBall) hsp] at hdeg
  exact hdeg h1.symm

/-- **Root existence on `closedBall 0 1` from a factored boundary phase bound**:
if `Ψ` is continuous on `closedBall 0 1`, `N : ℕ`, and on `[0, 2 * π]`,
`Ψ (circleMap 0 1 θ) = (circleMap 0 1 θ) ^ N * Φ θ` where either `Φ` vanishes somewhere on
`[0, 2 * π]` or `(windingDeg Φ 0 (2 * π)).natAbs < N`, then `∃ w ∈ closedBall 0 1, Ψ w = 0`. -/
theorem exists_root_closedBall_of_phase_mul_windingDeg_lt {Ψ : ℂ → ℂ} {Φ : ℝ → ℂ} {N : ℕ}
    (hcont : ContinuousOn Ψ (closedBall 0 1))
    (hΦ_cont : ContinuousOn Φ (Icc 0 (2 * Real.pi))) (hΦ_closed : Φ 0 = Φ (2 * Real.pi))
    (hfac : ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 1 θ) = (circleMap 0 1 θ) ^ N * Φ θ)
    (hdeg : (∀ θ ∈ Icc 0 (2 * Real.pi), Φ θ ≠ 0) →
      (windingDeg Φ 0 (2 * Real.pi)).natAbs < N) :
    ∃ w ∈ closedBall 0 1, Ψ w = 0 := by
  by_cases hsp : ∀ z ∈ sphere 0 1, Ψ z ≠ 0
  · have hΦ_ne : ∀ θ ∈ Icc 0 (2 * Real.pi), Φ θ ≠ 0 := by
      intro θ hθ hzero
      have hPsi0 : Ψ (circleMap 0 1 θ) = 0 := by rw [hfac θ hθ, hzero, mul_zero]
      exact hsp _ (circleMap_mem_sphere 0 zero_le_one θ) hPsi0
    have hlt : (windingDeg Φ 0 (2 * Real.pi)).natAbs < N := hdeg hΦ_ne
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow_cont : ContinuousOn (fun θ ↦ (circleMap 0 1 θ) ^ N) (Icc 0 (2 * Real.pi)) :=
      ((continuous_circleMap 0 1).pow N).continuousOn
    have hpow_closed : (circleMap 0 1 0) ^ N = (circleMap 0 1 (2 * Real.pi)) ^ N := by
      have hper : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by
        simpa [zero_add] using periodic_circleMap 0 1 0
      rw [hper]
    have hpow_ne : ∀ θ ∈ Icc 0 (2 * Real.pi), (circleMap 0 1 θ) ^ N ≠ 0 :=
      fun θ _ ↦ pow_ne_zero N (circleMap_ne_center one_ne_zero)
    have hpow_deg : windingDeg (fun θ ↦ (circleMap 0 1 θ) ^ N) 0 (2 * Real.pi) = (N : ℤ) := by
      refine windingDeg_eq_of_isArgLift h2pi hpow_cont hpow_closed hpow_ne
        (θ := fun θ ↦ (N : ℝ) * θ)
        ⟨(continuous_const.mul continuous_id).continuousOn, fun θ _ ↦ ?_⟩ ?_
      · have hnorm : ‖(circleMap 0 1 θ) ^ N‖ = 1 := by simp [norm_circleMap_zero]
        rw [hnorm, Complex.ofReal_one, one_mul]
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← exp_natCast_mul]
        congr 1
        rw [Complex.ofReal_mul, Complex.ofReal_natCast]
        ring
      · simp [mul_comm]
    have hPsi_cont : ContinuousOn (fun θ ↦ Ψ (circleMap 0 1 θ)) (Icc 0 (2 * Real.pi)) :=
      (hcont.mono sphere_subset_closedBall).comp (continuous_circleMap 0 1).continuousOn
        fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ
    have hPsi_closed : Ψ (circleMap 0 1 0) = Ψ (circleMap 0 1 (2 * Real.pi)) := by
      simpa [zero_add] using congrArg Ψ (periodic_circleMap 0 1 0).symm
    have hPsi_ne : ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 1 θ) ≠ 0 :=
      fun θ _ ↦ hsp _ (circleMap_mem_sphere 0 zero_le_one θ)
    have hPsi_deg : windingDeg (fun θ ↦ Ψ (circleMap 0 1 θ)) 0 (2 * Real.pi) =
        (N : ℤ) + windingDeg Φ 0 (2 * Real.pi) := by
      rw [windingDeg_congr h2pi hPsi_cont hPsi_closed hPsi_ne hfac,
        windingDeg_mul h2pi hpow_cont hpow_closed hpow_ne hΦ_cont hΦ_closed hΦ_ne, hpow_deg]
    have hPsi_ne0 : windingDeg (fun θ ↦ Ψ (circleMap 0 1 θ)) 0 (2 * Real.pi) ≠ 0 := by
      rw [hPsi_deg]
      intro heq
      have hneg : windingDeg Φ 0 (2 * Real.pi) = -(N : ℤ) := by omega
      have hnat : (windingDeg Φ 0 (2 * Real.pi)).natAbs = N := by rw [hneg]; simp
      omega
    obtain ⟨w, hw, hzw⟩ := exists_root_ball_of_windingDeg_ne_zero hcont hsp hPsi_ne0
    exact ⟨w, ball_subset_closedBall hw, hzw⟩
  · push Not at hsp
    obtain ⟨z, hz, hzw⟩ := hsp
    exact ⟨z, sphere_subset_closedBall hz, hzw⟩

/-- **Disk-boundary argument principle**: if `Ψ` is analytic on `ball 0 1`, continuous on
`closedBall 0 1`, `Ψ 0 ≠ 0`, `Ψ` never vanishes on `sphere 0 1`, and
`windingDeg (Ψ ∘ circleMap 0 1) 0 (2π) = 0`, then `Ψ` has no zeros on `closedBall 0 1`. -/
theorem ne_zero_closedBall_of_analyticOnNhd_of_windingDeg_eq_zero {Ψ : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ Ψ (ball 0 1)) (hcont : ContinuousOn Ψ (closedBall 0 1))
    (h0 : Ψ 0 ≠ 0) (hsp : ∀ z ∈ sphere 0 1, Ψ z ≠ 0)
    (hdeg : windingDeg (fun θ ↦ Ψ (circleMap 0 1 θ)) 0 (2 * Real.pi) = 0) :
    ∀ w ∈ closedBall 0 1, Ψ w ≠ 0 := by
  intro w hw hzw
  have hw_ball : w ∈ ball 0 1 := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
    · exact mem_ball_zero_iff.mpr hlt
    · exact absurd hzw (hsp w (mem_sphere_zero_iff_norm.mpr heq))
  -- Step 1: uniform lower bound on `sphere 0 1`, pushed inside to `r₀ < 1`.
  obtain ⟨z₁, hz₁, hz₁_min⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_isMinOn
    ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ (hcont.mono sphere_subset_closedBall).norm
  have hρ_pos : 0 < ‖Ψ z₁‖ := norm_pos_iff.mpr (hsp z₁ hz₁)
  have huc : UniformContinuousOn Ψ (closedBall 0 1) :=
    (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, huc_bd⟩ := huc (‖Ψ z₁‖ / 2) (half_pos hρ_pos)
  let r₀ : ℝ := max ((‖w‖ + 1) / 2) (1 - min (δ / 2) (1 / 2))
  have hr₀_pos : 0 < r₀ := by
    have : (1 : ℝ) - min (δ / 2) (1 / 2) ≥ 1 / 2 := by linarith [min_le_right (δ / 2) (1 / 2)]
    linarith [le_max_right ((‖w‖ + 1) / 2) (1 - min (δ / 2) (1 / 2))]
  have hr₀_lt_one : r₀ < 1 := by
    have h1 : (‖w‖ + 1) / 2 < 1 := by linarith [mem_ball_zero_iff.mp hw_ball]
    have h2 : 1 - min (δ / 2) (1 / 2) < 1 := by
      have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
      linarith
    exact max_lt h1 h2
  have hw_in_r₀ : w ∈ ball 0 r₀ := by
    rw [mem_ball_zero_iff]
    have : ‖w‖ < (‖w‖ + 1) / 2 := by linarith [mem_ball_zero_iff.mp hw_ball]
    exact lt_of_lt_of_le this (le_max_left _ _)
  -- Step 2: `Ψ` does not vanish on the annulus `r₀ ≤ ‖z‖ ≤ 1`, and has `windingDeg = 0` at `r₀`.
  have hann_ne : ∀ r ∈ Icc r₀ 1, ∀ θ : ℝ, Ψ (circleMap 0 r θ) ≠ 0 := by
    intro r hr θ
    have hr_nn : 0 ≤ r := le_trans hr₀_pos.le hr.1
    have hmem_r : circleMap 0 r θ ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr_nn]; exact hr.2
    have hmem_1 : circleMap 0 1 θ ∈ closedBall 0 1 :=
      sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
    have hdist_r : dist (circleMap 0 r θ) (circleMap 0 1 θ) < δ := by
      rw [Complex.dist_eq]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [show (r : ℂ) * Complex.exp (θ * Complex.I) - Complex.exp (θ * Complex.I) =
          ((r - 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) by push_cast; ring,
        norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hr.2])]
      have h1r : 1 - r ≤ 1 - r₀ := by linarith [hr.1]
      have hr₀_ge : 1 - min (δ / 2) (1 / 2) ≤ r₀ := le_max_right _ _
      have hle_min : -(r - 1) ≤ min (δ / 2) (1 / 2) := by linarith
      exact hle_min.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hclose := huc_bd _ hmem_r _ hmem_1 hdist_r
    have hmin_le : ‖Ψ z₁‖ ≤ ‖Ψ (circleMap 0 1 θ)‖ :=
      hz₁_min (circleMap_mem_sphere 0 zero_le_one θ)
    have htri := norm_sub_norm_le (Ψ (circleMap 0 1 θ)) (Ψ (circleMap 0 r θ))
    rw [norm_sub_rev, ← Complex.dist_eq] at htri
    exact norm_pos_iff.mp (by linarith)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr₀_sp_ne : ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 r₀ θ) ≠ 0 :=
    fun θ _ ↦ hann_ne r₀ ⟨le_rfl, hr₀_lt_one.le⟩ θ
  have hr₀_cont : ContinuousOn (fun θ ↦ Ψ (circleMap 0 r₀ θ)) (Icc 0 (2 * Real.pi)) :=
    hcont.comp (continuous_circleMap 0 r₀).continuousOn fun θ _ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_one.le
  have hr₀_closed : Ψ (circleMap 0 r₀ 0) = Ψ (circleMap 0 r₀ (2 * Real.pi)) := by
    simpa [zero_add] using congrArg Ψ (periodic_circleMap 0 r₀ 0).symm
  have hr₀_deg : windingDeg (fun θ ↦ Ψ (circleMap 0 r₀ θ)) 0 (2 * Real.pi) = 0 := by
    have hloop_cont : ContinuousOn (fun θ ↦ Ψ (circleMap 0 1 θ)) (Icc 0 (2 * Real.pi)) :=
      (hcont.mono sphere_subset_closedBall).comp (continuous_circleMap 0 1).continuousOn
        fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ
    have hloop_closed : Ψ (circleMap 0 1 0) = Ψ (circleMap 0 1 (2 * Real.pi)) := by
      simpa [zero_add] using congrArg Ψ (periodic_circleMap 0 1 0).symm
    have hloop_ne : ∀ θ ∈ Icc 0 (2 * Real.pi), Ψ (circleMap 0 1 θ) ≠ 0 :=
      fun θ _ ↦ hsp _ (circleMap_mem_sphere 0 zero_le_one θ)
    let H : C(I × I, Circle) :=
      { toFun := fun st ↦
          let r : ℝ := r₀ + (st.1 : ℝ) * (1 - r₀)
          let z := circleMap 0 r (2 * Real.pi * (st.2 : ℝ))
          have hr_mem : r ∈ Icc r₀ 1 :=
            ⟨by nlinarith [st.1.property.1, hr₀_lt_one], by nlinarith [st.1.property.2, hr₀_lt_one]⟩
          unitDirPoint (Ψ z) (hann_ne r hr_mem _)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hz_cont : Continuous (fun st : I × I ↦
              circleMap 0 (r₀ + (st.1 : ℝ) * (1 - r₀)) (2 * Real.pi * (st.2 : ℝ))) := by
            unfold circleMap
            fun_prop
          have hmaps : ∀ st : I × I,
              circleMap 0 (r₀ + (st.1 : ℝ) * (1 - r₀)) (2 * Real.pi * (st.2 : ℝ)) ∈
                closedBall 0 1 := by
            intro st
            have hr_mem : r₀ + (st.1 : ℝ) * (1 - r₀) ∈ Icc r₀ 1 :=
              ⟨by nlinarith [st.1.property.1, hr₀_lt_one], by nlinarith [st.1.property.2,
                hr₀_lt_one]⟩
            rw [mem_closedBall_zero_iff, norm_circleMap_zero,
              abs_of_nonneg (hr₀_pos.le.trans hr_mem.1)]
            exact hr_mem.2
          have hΨ_comp := hcont.comp_continuous hz_cont hmaps
          refine hΨ_comp.div (Complex.continuous_ofReal.comp hΨ_comp.norm) fun st ↦ ?_
          have hr_mem : r₀ + (st.1 : ℝ) * (1 - r₀) ∈ Icc r₀ 1 :=
            ⟨by nlinarith [st.1.property.1, hr₀_lt_one], by nlinarith [st.1.property.2, hr₀_lt_one]⟩
          exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hann_ne _ hr_mem _)) }
    have hH_apply (s t : I) : ((H (s, t) : Circle) : ℂ) =
        Ψ (circleMap 0 (r₀ + (s : ℝ) * (1 - r₀)) (2 * Real.pi * (t : ℝ))) /
          (‖Ψ (circleMap 0 (r₀ + (s : ℝ) * (1 - r₀)) (2 * Real.pi * (t : ℝ)))‖ : ℂ) :=
      rfl
    have hloop_hom := Circle.degree_eq_of_homotopy
      (directionLoop h2pi hr₀_cont hr₀_closed hr₀_sp_ne)
      (directionLoop h2pi hloop_cont hloop_closed hloop_ne) H
      (fun t ↦ by ext; rw [hH_apply, coe_directionLoop_apply]; simp [mul_comm])
      (fun t ↦ by ext; rw [hH_apply, coe_directionLoop_apply]; simp [mul_comm])
      (fun s ↦ by
        ext
        rw [hH_apply, hH_apply]
        have hper : circleMap 0 (r₀ + (s : ℝ) * (1 - r₀)) (2 * Real.pi * (1 : I)) =
            circleMap 0 (r₀ + (s : ℝ) * (1 - r₀)) (2 * Real.pi * (0 : I)) := by
          simpa [zero_add] using periodic_circleMap 0 (r₀ + (s : ℝ) * (1 - r₀)) 0
        rw [hper])
    rw [circleDegree_eq_windingDeg_circleMap (hcont.mono sphere_subset_closedBall) hsp] at hdeg
    have hwd_r₀ : windingDeg (fun θ ↦ Ψ (circleMap 0 r₀ θ)) 0 (2 * Real.pi) =
        Circle.degree (directionLoop h2pi hr₀_cont hr₀_closed hr₀_sp_ne) := by
      classical
      unfold windingDeg
      exact dite_eq_left ⟨h2pi, hr₀_cont, hr₀_closed, hr₀_sp_ne⟩
    rw [hwd_r₀, hloop_hom]
    exact hdeg
  -- Step 3: finiteness of zeros of `Ψ` on `closedBall 0 r₀`, then Argument Principle.
  let r' : ℝ := (r₀ + 1) / 2
  have hr₀_lt_r' : r₀ < r' := by
    have : r₀ < 1 := hr₀_lt_one
    dsimp [r']; linarith
  have hr'_lt_one : r' < 1 := by
    have : r₀ < 1 := hr₀_lt_one
    dsimp [r']; linarith
  have hann_ball_ne : ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → Ψ z ≠ 0 := by
    intro z hz_lo hz_hi
    have hz_eq : z = circleMap 0 ‖z‖ (Complex.arg z) := by
      rw [circleMap_zero]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hz_eq]
    exact hann_ne ‖z‖ ⟨hz_lo, hz_hi⟩ (Complex.arg z)
  have hzero_fin : (closedBall (0 : ℂ) r₀ ∩ {z | Ψ z = 0}).Finite := by
    by_contra hinf
    obtain ⟨z₀, hz₀_cl, hz₀_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall 0 r₀) inter_subset_left
    have hz₀_ball : z₀ ∈ ball 0 1 := closedBall_subset_ball hr₀_lt_one hz₀_cl
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, Ψ z = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun _ hz ↦ hz.2
    have hzero_ball : EqOn Ψ 0 (ball 0 1) :=
      han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 1).isPreconnected
        hz₀_ball hfreq
    exact h0 (hzero_ball (mem_ball_self zero_lt_one))
  let S : Finset ℂ := hzero_fin.toFinset
  have hS_zeros : ∀ z ∈ ball (0 : ℂ) r', Ψ z = 0 → z ∈ S := by
    intro z hz hzz
    have hz_lt_r' : ‖z‖ < r' := mem_ball_zero_iff.mp hz
    have hz_le_r₀ : ‖z‖ ≤ r₀ := by
      by_contra hgt
      push Not at hgt
      exact hann_ball_ne z hgt.le (hz_lt_r'.le.trans hr'_lt_one.le) hzz
    exact hzero_fin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr hz_le_r₀, hzz⟩
  let γ : ℝ → ℂ := fun t ↦ circleMap 0 r₀ (2 * Real.pi * t)
  have hγ_contdiff : ContDiff ℝ 1 γ :=
    (contDiff_circleMap 0 r₀).comp (contDiff_const.mul contDiff_id)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 :=
    hγ_contdiff.contDiffOn.absolutelyContinuousOnInterval
  have hγ_in : ∀ t ∈ [[(0 : ℝ), 1]], γ t ∈ ball (0 : ℂ) r' := by
    intro t _
    rw [mem_ball_zero_iff, show γ t = circleMap 0 r₀ (2 * Real.pi * t) from rfl,
      norm_circleMap_zero, abs_of_pos hr₀_pos]
    exact hr₀_lt_r'
  have hγ_closed : γ 0 = γ 1 := by
    dsimp [γ]
    simpa [zero_add, mul_zero, mul_one] using (periodic_circleMap 0 r₀ 0).symm
  have hγ_off : ∀ t ∈ [[(0 : ℝ), 1]], Ψ (γ t) ≠ 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hr₀_sp_ne (2 * Real.pi * t) ⟨mul_nonneg h2pi.le ht.1, by nlinarith [ht.2, Real.pi_pos]⟩
  have hγ_wind_eq : ∀ z : ℂ, z ∉ ball (0 : ℂ) r' →
      TauCeti.Contour.windingNumber γ 0 1 z = 0 := by
    intro z hz
    have hdist : r₀ < dist z 0 := by
      have hz' : r' ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
      rw [dist_zero_right]
      exact lt_of_lt_of_le hr₀_lt_r' hz'
    have hreparam : TauCeti.Contour.windingNumber γ 0 1 z =
        TauCeti.Contour.windingNumber (circleMap 0 r₀) 0 (2 * Real.pi) z := by
      have hre := TauCeti.Contour.windingNumber_comp_mul_add (γ := circleMap 0 r₀)
        (a := 0) (b := 1) (r := 2 * Real.pi) (s := 0) (z₀ := z)
      simpa [γ, Function.comp_def] using hre
    rw [hreparam]
    exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr₀_pos.le hdist
  have hnull : TauCeti.Contour.IsNullHomologous γ 0 1 (ball (0 : ℂ) r') :=
    TauCeti.Contour.isNullHomologous_iff.mpr hγ_wind_eq
  have hap := TauCeti.argumentPrinciple_windingNumber_of_analyticOnNhd isOpen_ball
    (han.mono (ball_subset_ball hr'_lt_one.le)) hS_zeros hγ_ac hγ_in hγ_closed hγ_off hnull
  -- Evaluate LHS of `hap` via `Circle.degree` and RHS at `w ∈ S`.
  let x₀ : ℂ := Ψ (γ 0)
  let γ_path : Path x₀ x₀ :=
    { toFun := fun t ↦ Ψ (γ (t : ℝ))
      continuous_toFun := by
        refine hcont.comp_continuous (hγ_contdiff.continuous.comp continuous_subtypeVal)
          fun t ↦ ?_
        rw [mem_closedBall_zero_iff, show γ (t : ℝ) = circleMap 0 r₀ (2 * Real.pi * t) from rfl,
          norm_circleMap_zero, abs_of_pos hr₀_pos]
        exact hr₀_lt_one.le
      source' := rfl
      target' := by simp [x₀, hγ_closed] }
  have hΨγ_ac : AbsolutelyContinuousOnInterval γ_path.extend 0 1 := by
    have hdiff_ball : ContDiffOn ℝ 1 (fun t : ℝ ↦ Ψ (γ t)) (uIcc 0 1) := by
      have hΨ_c1 : ContDiffOn ℝ 1 Ψ (ball 0 1) :=
        (han.contDiffOn_of_completeSpace (n := (1 : ℕ))).restrict_scalars ℝ
      exact hΨ_c1.comp hγ_contdiff.contDiffOn fun t ht ↦
        ball_subset_ball hr'_lt_one.le (hγ_in t ht)
    exact hdiff_ball.absolutelyContinuousOnInterval.congr
      (fun t ht ↦ by rw [Path.extend_apply γ_path (by simpa using ht)]; rfl)
  let p_loop : Path (unitDirPoint x₀ (hγ_off 0 (by simp)))
      (unitDirPoint x₀ (hγ_off 0 (by simp))) :=
    { toFun := fun t ↦ unitDirPoint (γ_path t)
        (hγ_off (t : ℝ) (by rw [uIcc_of_le zero_le_one]; exact t.property))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine γ_path.continuous.div (Complex.continuous_ofReal.comp γ_path.continuous.norm)
          fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
            (hγ_off (t : ℝ) (by rw [uIcc_of_le zero_le_one]; exact t.property)))
      source' := by ext; rfl
      target' := by ext; simp [coe_unitDirPoint, γ_path.target] }
  have hdeg_eq := TauCeti.Contour.windingNumber_eq_degree_of_eq_div_norm γ_path p_loop hΨγ_ac
    (fun t ↦ by rw [sub_zero]; rfl)
  have hp_deg : Circle.degree p_loop = 0 := by
    have hcongr := Circle.degree_congr p_loop (directionLoop h2pi hr₀_cont hr₀_closed hr₀_sp_ne)
      fun t ↦ by ext; simp [p_loop, γ_path, coe_directionLoop_apply, coe_unitDirPoint, γ, mul_comm]
    rw [hcongr]
    have hwd_r₀ : windingDeg (fun θ ↦ Ψ (circleMap 0 r₀ θ)) 0 (2 * Real.pi) =
        Circle.degree (directionLoop h2pi hr₀_cont hr₀_closed hr₀_sp_ne) := by
      classical
      unfold windingDeg
      exact dite_eq_left ⟨h2pi, hr₀_cont, hr₀_closed, hr₀_sp_ne⟩
    rwa [← hwd_r₀]
  have hLHS : TauCeti.Contour.windingNumber (Ψ ∘ γ) 0 1 0 = 0 := by
    have hc_eq := TauCeti.Contour.windingNumber_congr_curve (γ₁ := Ψ ∘ γ) (γ₂ := γ_path.extend)
      (a := 0) (b := 1) (z₀ := 0) fun t ht ↦ by
        rw [Set.uIoo_of_le zero_le_one] at ht
        exact (Path.extend_apply γ_path ⟨ht.1.le, ht.2.le⟩).symm
    rw [hc_eq, hdeg_eq, hp_deg, Int.cast_zero]
  have hw_in_S : w ∈ S :=
    hS_zeros w (mem_ball_zero_iff.mpr (lt_trans (mem_ball_zero_iff.mp hw_in_r₀) hr₀_lt_r')) hzw
  have hRHS_pos : 0 < ∑ z ∈ S, analyticOrderNatAt Ψ z := by
    have hmem_order : analyticOrderNatAt Ψ w ≠ 0 := by
      have han_w : AnalyticAt ℂ Ψ w := han w hw_ball
      have hne_top : analyticOrderAt Ψ w ≠ ⊤ := by
        intro htop
        rw [analyticOrderAt_eq_top] at htop
        have hzero_ball := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 1).isPreconnected hw_ball htop
        exact h0 (hzero_ball (mem_ball_self zero_lt_one))
      intro hzero
      have := congrArg ((↑) : ℕ → ℕ∞) hzero
      rw [Nat.cast_analyticOrderNatAt hne_top, Nat.cast_zero, han_w.analyticOrderAt_eq_zero] at this
      exact this hzw
    have hpos_w : 0 < analyticOrderNatAt Ψ w := Nat.pos_of_ne_zero hmem_order
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, hw_in_S, hpos_w⟩
  have hRHS_eq : (∑ z ∈ S, TauCeti.Contour.windingNumber γ 0 1 z * (analyticOrderNatAt Ψ z : ℂ)) =
      ((∑ z ∈ S, analyticOrderNatAt Ψ z : ℕ) : ℂ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_ball : z ∈ ball (0 : ℂ) r₀ := by
      have hz_cl := (hzero_fin.mem_toFinset.mp hz).1
      have hz_z := (hzero_fin.mem_toFinset.mp hz).2
      have hlt : ‖z‖ < r₀ := by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz_cl) with hlt | heq
        · exact hlt
        · exact absurd hz_z (hann_ball_ne z heq.ge (heq.le.trans hr₀_lt_one.le))
      exact mem_ball_zero_iff.mpr hlt
    have hreparam : TauCeti.Contour.windingNumber γ 0 1 z =
        TauCeti.Contour.windingNumber (circleMap 0 r₀) 0 (2 * Real.pi) z := by
      have hre := TauCeti.Contour.windingNumber_comp_mul_add (γ := circleMap 0 r₀)
        (a := 0) (b := 1) (r := 2 * Real.pi) (s := 0) (z₀ := z)
      simpa [γ, Function.comp_def] using hre
    rw [hreparam, TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt
      (by simpa [dist_zero_right] using mem_ball_zero_iff.mp hz_ball), one_mul]
  rw [hLHS, hRHS_eq] at hap
  have hcast : (∑ z ∈ S, analyticOrderNatAt Ψ z : ℕ) = 0 := by
    have hap' : ((∑ z ∈ S, analyticOrderNatAt Ψ z : ℕ) : ℂ) = 0 := hap.symm
    exact_mod_cast hap'
  omega

end DiskBoundary

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive winding-degree witness: `circleMap 0 1` traversed over `[0, 2 * π]` has
`windingDeg = 1`. -/
theorem windingDeg_circleMap_one :
    windingDeg (circleMap 0 1) 0 (2 * Real.pi) = 1 := by
  refine windingDeg_eq_of_isArgLift (by positivity) (continuous_circleMap 0 1).continuousOn
    (by simpa [zero_add] using (periodic_circleMap 0 1 0).symm)
    (fun _ _ ↦ circleMap_ne_center one_ne_zero)
    ⟨continuousOn_id, fun θ _ ↦ by
      rw [norm_circleMap_zero, abs_one, Complex.ofReal_one, one_mul]
      simp [circleMap]⟩
    (by simp)

/-- Sharpness / ray-avoidance witness: shifting `circleMap 0 1` by `2` keeps it inside the right
half-plane (`Re > 0`), avoiding the negative real ray, so `windingDeg = 0`. -/
theorem windingDeg_shifted_circleMap_zero :
    windingDeg (fun θ ↦ circleMap 0 1 θ + 2) 0 (2 * Real.pi) = 0 := by
  have hre_pos : ∀ θ : ℝ, 0 < (circleMap 0 1 θ + 2).re := fun θ ↦ by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.add_re,
      Complex.exp_ofReal_mul_I_re, Complex.re_ofNat]
    linarith [Real.neg_one_le_cos θ]
  refine windingDeg_eq_zero_of_avoid_ray (by positivity)
    ((continuous_circleMap 0 1).add continuous_const).continuousOn
    (by simpa [zero_add] using congrArg (· + (2 : ℂ)) (periodic_circleMap 0 1 0).symm)
    (fun θ _ h ↦ by have := hre_pos θ; simp [h] at this)
    (u := -1) (by norm_num) fun θ _ s hs h ↦ ?_
  have hre := congrArg Complex.re h
  simp only [mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re] at hre
  linarith [hre_pos θ]

end Witnesses

end Complex
