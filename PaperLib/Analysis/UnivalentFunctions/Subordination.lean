module

public import Mathlib.Analysis.Calculus.DSlope
public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Normalized Analytic Functions, Lindelöf Subordination, and Carathéodory Fekete–Szegö Bounds

This module develops foundational tools for geometric function theory on the open unit disc
`Metric.ball (0 : ℂ) 1`: the normalized analytic class $\mathcal{A}$, the Schwarz class $\Omega$,
Lindelöf subordination $f \prec g$ with its univalent characterization via holomorphic inverses,
the Noshiro–Warschawski difference-quotient positivity and class $\mathcal{R}$, probability-measure
Herglotz representations and circle moments, and the sharp Efraimidis–Livingston Fekete–Szegö
inequality on the normalized Carathéodory class $\mathcal{P}$.

## Main declarations

- `Complex.IsNormalizedAnalytic`, `Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn`: the
  normalized analytic class $\mathcal{A}$ and its bridge to `Complex.IsSchlicht`.
- `Complex.IsSchwarzMap`, `Complex.IsSubordinate`, `Complex.isSubordinate_of_injOn`,
  `Complex.isSubordinate_iff_of_injOn`, `Complex.IsSchlicht.isSubordinate_iff`: the Schwarz class
  $\Omega$, Lindelöf subordination $f \prec g$, and its univalent characterization.
- `Complex.re_div_sub_pos_of_convex_of_deriv_re_pos`, `Complex.IsNoshiroWarschawski`,
  `Complex.IsNoshiroWarschawski.isSchlicht`,
  `Complex.IsNoshiroWarschawski.isNormalizedCaratheodory_dslope`: the Noshiro–Warschawski
  difference-quotient inequality and class $\mathcal{R}$.
- `Complex.herglotzTransform_eq_integral_conj`,
  `Complex.isNormalizedCaratheodory_herglotzTransform`,
  `Complex.exists_isProbabilityMeasure_herglotzTransform_eq`,
  `Complex.isNormalizedCaratheodory_iff_exists_isProbabilityMeasure_herglotzTransform`,
  `Complex.circleMoment`, `Complex.iteratedDeriv_herglotzTransform_zero_div_factorial`:
  probability-measure Herglotz representation and circle moments.
- `Complex.IsNormalizedCaratheodory.norm_feketeSzego_le`,
  `Complex.norm_circleMoment_two_sub_mul_sq_le`, `Complex.diracOneCircleMeasure`,
  `Complex.symmetricPairCircleMeasure`,
  `Complex.exists_isProbabilityMeasure_norm_circleMoment_two_sub_mul_sq_eq`,
  `Complex.exists_isNormalizedCaratheodory_norm_feketeSzego_eq`: sharp Efraimidis–Livingston
  Fekete–Szegö inequality and extremal probability measures on `Circle`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex

/-! ### Normalized analytic class $\mathcal{A}$ -/

section NormalizedAnalytic

/-- The normalized analytic class $\mathcal{A}$ on `Metric.ball (0 : ℂ) 1`: functions complex
differentiable on $B(0, 1)$ with $f(0) = 0$ and $f'(0) = 1$. -/
def IsNormalizedAnalytic (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- Definitional characterization of `Complex.IsNormalizedAnalytic`. -/
@[simp, grind =]
theorem isNormalizedAnalytic_iff {f : ℂ → ℂ} :
    IsNormalizedAnalytic f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 :=
  Iff.rfl

/-- Every function in `Complex.IsNormalizedAnalytic` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.differentiableOn {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every function in `Complex.IsNormalizedAnalytic` vanishes at `0`. -/
theorem IsNormalizedAnalytic.map_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) : f 0 = 0 := hf.2.1

/-- Every function in `Complex.IsNormalizedAnalytic` has derivative `1` at `0`. -/
theorem IsNormalizedAnalytic.deriv_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv f 0 = 1 := hf.2.2

/-- The difference quotient `dslope f 0` of a function in `Complex.IsNormalizedAnalytic` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.differentiableOn_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
  (_root_.Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf.differentiableOn

/-- For `IsNormalizedAnalytic f`, the difference quotient `dslope f 0` takes the value `1` at `0`.
-/
theorem IsNormalizedAnalytic.dslope_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    dslope f 0 0 = 1 := by
  rw [dslope_same, hf.deriv_zero]

/-- For `IsNormalizedAnalytic f`, every `z : ℂ` satisfies `f z = z * dslope f 0 z`. -/
theorem IsNormalizedAnalytic.eq_mul_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (z : ℂ) :
    f z = z * dslope f 0 z := by
  have h := sub_smul_dslope f 0 z
  rw [sub_zero, smul_eq_mul, hf.map_zero, sub_zero] at h
  exact h.symm

/-- For `IsNormalizedAnalytic f` and `z ≠ 0`, `dslope f 0 z = f z / z`. -/
theorem IsNormalizedAnalytic.dslope_eq_div {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ≠ 0) : dslope f 0 z = f z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, hf.map_zero, sub_zero, sub_zero]

/-- Membership in `Complex.IsNormalizedAnalytic` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsNormalizedAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsNormalizedAnalytic f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨hf.differentiableOn.congr heq.symm, (heq h0).symm.trans hf.map_zero,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq.symm.trans hf.deriv_zero⟩

/-- A function belongs to the normalized schlicht class `Complex.IsSchlicht` if and only if it
belongs to `Complex.IsNormalizedAnalytic` and is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem isSchlicht_iff_isNormalizedAnalytic_and_injOn {f : ℂ → ℂ} :
    IsSchlicht f ↔ IsNormalizedAnalytic f ∧ Set.InjOn f (Metric.ball 0 1) := by
  rw [isSchlicht_iff, isNormalizedAnalytic_iff]
  tauto

/-- Every normalized schlicht function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsSchlicht.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsNormalizedAnalytic f :=
  (isSchlicht_iff_isNormalizedAnalytic_and_injOn.mp hf).1

/-- The identity map belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_id : IsNormalizedAnalytic id :=
  ⟨differentiableOn_id, rfl, deriv_id 0⟩

/-- No constant function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem not_isNormalizedAnalytic_const (c : ℂ) : ¬ IsNormalizedAnalytic (fun _ ↦ c) := fun hf ↦
  one_ne_zero (hf.deriv_zero.symm.trans (deriv_const (0 : ℂ) c))

/-- Positive non-vacuity witness for `Complex.IsNormalizedAnalytic`. -/
theorem exists_isNormalizedAnalytic : ∃ f : ℂ → ℂ, IsNormalizedAnalytic f :=
  ⟨id, isNormalizedAnalytic_id⟩

/-- Negative non-tautology witness for `Complex.IsNormalizedAnalytic`. -/
theorem exists_not_isNormalizedAnalytic : ∃ f : ℂ → ℂ, ¬ IsNormalizedAnalytic f :=
  ⟨fun _ ↦ 0, not_isNormalizedAnalytic_const 0⟩

end NormalizedAnalytic

/-! ### Schwarz class $\Omega$ and Lindelöf subordination $f \prec g$ -/

section SchwarzAndSubordination

/-- The Schwarz class $\Omega$ on `Metric.ball (0 : ℂ) 1`: holomorphic self-maps of
`Metric.ball (0 : ℂ) 1` fixing the origin. -/
def IsSchwarzMap (ω : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ω 0 = 0

/-- Definitional characterization of `Complex.IsSchwarzMap`. -/
@[simp, grind =]
theorem isSchwarzMap_iff {ω : ℂ → ℂ} :
    IsSchwarzMap ω ↔ DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
      Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) ∧ ω 0 = 0 := Iff.rfl

/-- Every Schwarz map is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.differentiableOn {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ ω (Metric.ball 0 1) := hω.1

/-- Every Schwarz map sends `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsSchwarzMap.mapsTo {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := hω.2.1

/-- Every Schwarz map fixes the origin. -/
theorem IsSchwarzMap.map_zero {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) : ω 0 = 0 := hω.2.2

/-- Schwarz lemma bound: every Schwarz map satisfies `‖ω z‖ ≤ ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.norm_le_norm {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ω z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball hω.differentiableOn (hω.mapsTo.mono_right ball_subset_closedBall)
    hω.map_zero (mem_ball_zero_iff.mp hz)

/-- Schwarz lemma bound for the difference quotient: every Schwarz map satisfies
`‖dslope ω 0 z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.norm_dslope_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖dslope ω 0 z‖ ≤ 1 := by
  have hmaps : Set.MapsTo ω (Metric.ball 0 1) (Metric.closedBall (ω 0) 1) := by
    rw [hω.map_zero]
    exact hω.mapsTo.mono_right ball_subset_closedBall
  simpa using norm_dslope_le_div_of_mapsTo_ball hω.differentiableOn hmaps hz

/-- The Schwarz class $\Omega$ is closed under composition. -/
theorem IsSchwarzMap.comp {ω₁ ω₂ : ℂ → ℂ} (h₁ : IsSchwarzMap ω₁) (h₂ : IsSchwarzMap ω₂) :
    IsSchwarzMap (ω₁ ∘ ω₂) :=
  ⟨h₁.differentiableOn.comp h₂.differentiableOn h₂.mapsTo, h₁.mapsTo.comp h₂.mapsTo, by
    rw [Function.comp_apply, h₂.map_zero, h₁.map_zero]⟩

/-- Membership in `Complex.IsSchwarzMap` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.congr {ω₁ ω₂ : ℂ → ℂ} (hω : IsSchwarzMap ω₁)
    (heq : Set.EqOn ω₁ ω₂ (Metric.ball 0 1)) : IsSchwarzMap ω₂ :=
  ⟨hω.differentiableOn.congr heq.symm, fun z hz ↦ by rw [← heq hz]; exact hω.mapsTo hz,
    (heq (mem_ball_self one_pos)).symm.trans hω.map_zero⟩

/-- The identity map belongs to the Schwarz class $\Omega$. -/
theorem isSchwarzMap_id : IsSchwarzMap id :=
  ⟨differentiableOn_id, mapsTo_id _, rfl⟩

/-- The constant zero map belongs to the Schwarz class $\Omega$. -/
theorem isSchwarzMap_zero : IsSchwarzMap (fun _ ↦ 0) :=
  ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self one_pos, rfl⟩

/-- Negative witness: the constant map `z ↦ 1` does not belong to `Complex.IsSchwarzMap`. -/
theorem not_isSchwarzMap_const_one : ¬ IsSchwarzMap (fun _ ↦ 1) := fun hω ↦
  one_ne_zero hω.map_zero

/-- Positive non-vacuity witness for `Complex.IsSchwarzMap`. -/
theorem exists_isSchwarzMap : ∃ ω : ℂ → ℂ, IsSchwarzMap ω := ⟨id, isSchwarzMap_id⟩

/-- Negative non-tautology witness for `Complex.IsSchwarzMap`. -/
theorem exists_not_isSchwarzMap : ∃ ω : ℂ → ℂ, ¬ IsSchwarzMap ω :=
  ⟨fun _ ↦ 1, not_isSchwarzMap_const_one⟩

/-- Lindelöf subordination $f \prec g$ on `Metric.ball (0 : ℂ) 1`: there exists a Schwarz map
`ω` such that `f z = g (ω z)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsSubordinate (f g : ℂ → ℂ) : Prop :=
  ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ Set.EqOn f (g ∘ ω) (Metric.ball 0 1)

/-- Definitional characterization of `Complex.IsSubordinate`. -/
@[simp, grind =]
theorem isSubordinate_iff {f g : ℂ → ℂ} :
    IsSubordinate f g ↔ ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ Set.EqOn f (g ∘ ω) (Metric.ball 0 1) :=
  Iff.rfl

/-- Lindelöf subordination is reflexive. -/
theorem IsSubordinate.refl (f : ℂ → ℂ) : IsSubordinate f f :=
  ⟨id, isSchwarzMap_id, fun _ _ ↦ rfl⟩

/-- Lindelöf subordination is transitive. -/
theorem IsSubordinate.trans {f g h : ℂ → ℂ} (hfg : IsSubordinate f g)
    (hgh : IsSubordinate g h) : IsSubordinate f h := by
  obtain ⟨ω₁, hω₁, heq₁⟩ := hfg
  obtain ⟨ω₂, hω₂, heq₂⟩ := hgh
  refine ⟨ω₂ ∘ ω₁, hω₂.comp hω₁, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [heq₁ hz, Function.comp_apply, heq₂ (hω₁.mapsTo hz), Function.comp_apply]

/-- Subordinate functions agree at the origin: if `IsSubordinate f g`, then `f 0 = g 0`. -/
theorem IsSubordinate.map_zero_eq {f g : ℂ → ℂ} (h : IsSubordinate f g) : f 0 = g 0 := by
  obtain ⟨ω, hω, heq⟩ := h
  rw [heq (mem_ball_self one_pos), Function.comp_apply, hω.map_zero]

/-- If `IsSubordinate f g`, then the image of `Metric.ball (0 : ℂ) 1` under `f` is contained in its
image under `g`. -/
theorem IsSubordinate.image_subset {f g : ℂ → ℂ} (h : IsSubordinate f g) :
    f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1 := by
  obtain ⟨ω, hω, heq⟩ := h
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨ω z, hω.mapsTo hz, (heq hz).symm⟩

/-- Left congruence for `Complex.IsSubordinate` with respect to agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSubordinate.congr_left {f₁ f₂ g : ℂ → ℂ} (h : IsSubordinate f₁ g)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsSubordinate f₂ g := by
  obtain ⟨ω, hω, hfg⟩ := h
  exact ⟨ω, hω, heq.symm.trans hfg⟩

/-- Right congruence for `Complex.IsSubordinate` with respect to agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSubordinate.congr_right {f g₁ g₂ : ℂ → ℂ} (h : IsSubordinate f g₁)
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) : IsSubordinate f g₂ := by
  obtain ⟨ω, hω, hfg⟩ := h
  exact ⟨ω, hω, fun z hz ↦ (hfg hz).trans (heq (hω.mapsTo hz))⟩

/-- **Univalent subordination criterion.** If `f` and `g` are holomorphic on
`Metric.ball (0 : ℂ) 1`, `g` is injective on `Metric.ball (0 : ℂ) 1`, `f 0 = g 0`, and
`f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1`, then `IsSubordinate f g`. -/
theorem isSubordinate_of_injOn {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hinj : Set.InjOn g (Metric.ball 0 1))
    (h0 : f 0 = g 0) (hsub : f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1) :
    IsSubordinate f g := by
  refine ⟨Function.invFunOn g (Metric.ball 0 1) ∘ f, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hg.invFunOn isOpen_ball hinj).comp hf fun z hz ↦ hsub ⟨z, hz, rfl⟩
  · intro z hz
    exact Function.invFunOn_mem (hsub ⟨z, hz, rfl⟩)
  · rw [Function.comp_apply, h0]
    exact hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
  · intro z hz
    rw [Function.comp_apply, Function.comp_apply]
    exact (Function.invFunOn_eq (hsub ⟨z, hz, rfl⟩)).symm

/-- **Univalent subordination characterization.** When `f` and `g` are holomorphic on
`Metric.ball (0 : ℂ) 1` and `g` is injective on `Metric.ball (0 : ℂ) 1`, `IsSubordinate f g` holds
if and only if `f 0 = g 0` and `f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1`. -/
theorem isSubordinate_iff_of_injOn {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hinj : Set.InjOn g (Metric.ball 0 1)) :
    IsSubordinate f g ↔ f 0 = g 0 ∧ f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1 :=
  ⟨fun h ↦ ⟨h.map_zero_eq, h.image_subset⟩, fun ⟨h0, hsub⟩ ↦
    isSubordinate_of_injOn hf hg hinj h0 hsub⟩

/-- **Subordination to a normalized schlicht map.** For `f` holomorphic on `Metric.ball (0 : ℂ) 1`
and `IsSchlicht g`, `IsSubordinate f g` holds if and only if `f 0 = 0` and
`f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1`. -/
theorem IsSchlicht.isSubordinate_iff {g f : ℂ → ℂ} (hg : IsSchlicht g)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsSubordinate f g ↔ f 0 = 0 ∧ f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1 := by
  rw [isSubordinate_iff_of_injOn hf hg.differentiableOn hg.injOn, hg.map_zero]

/-- Positive witness: the constant zero function is subordinate to the identity map. -/
theorem isSubordinate_zero_id : IsSubordinate (fun _ ↦ 0) id :=
  ⟨fun _ ↦ 0, isSchwarzMap_zero, fun _ _ ↦ rfl⟩

/-- Negative witness: the constant map `1` is not subordinate to the constant map `0`. -/
theorem not_isSubordinate_const_one_zero : ¬ IsSubordinate (fun _ ↦ 1) (fun _ ↦ 0) := fun h ↦
  one_ne_zero h.map_zero_eq

/-- Positive non-vacuity witness for `Complex.IsSubordinate`. -/
theorem exists_isSubordinate : ∃ f g : ℂ → ℂ, IsSubordinate f g :=
  ⟨fun _ ↦ 0, id, isSubordinate_zero_id⟩

/-- Negative non-tautology witness for `Complex.IsSubordinate`. -/
theorem exists_not_isSubordinate : ∃ f g : ℂ → ℂ, ¬ IsSubordinate f g :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, not_isSubordinate_const_one_zero⟩

end SchwarzAndSubordination

/-! ### Noshiro–Warschawski univalence theorem and class $\mathcal{R}$ -/

section NoshiroWarschawski

/-- **Noshiro–Warschawski difference-quotient positivity.** If `U ⊆ ℂ` is real-convex and
`0 < (deriv f z).re` for all `z ∈ U`, then for all distinct `z₁, z₂ ∈ U`,
`0 < ((f z₂ - f z₁) / (z₂ - z₁)).re`. -/
theorem re_div_sub_pos_of_convex_of_deriv_re_pos {U : Set ℂ} (hU : Convex ℝ U) {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, 0 < (deriv f z).re) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (hne : z₁ ≠ z₂) : 0 < ((f z₂ - f z₁) / (z₂ - z₁)).re := by
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  let g : ℝ → ℝ := fun t ↦ ((f (γ t) - f z₁) / (z₂ - z₁)).re
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hcomb : (1 - t) • z₁ + t • z₂ = γ t := by
      simp only [γ, Complex.real_smul, ofReal_sub, ofReal_one]; ring
    rw [← hcomb]
    exact hU hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (deriv f (γ t)).re t := fun t ht ↦ by
    have hγ_d : HasDerivAt γ (z₂ - z₁) t := by
      have h1 := ((hasDerivAt_id' t).ofReal_comp.mul_const (z₂ - z₁)).const_add z₁
      simpa [γ] using h1
    have hf_d : HasDerivAt f (deriv f (γ t)) (γ t) :=
      (differentiableAt_of_deriv_ne_zero
        fun h ↦ by simpa [h] using hf (γ t) (hγ_mem t ht)).hasDerivAt
    have hq_d : HasDerivAt (fun s : ℝ ↦ (f (γ s) - f z₁) / (z₂ - z₁)) (deriv f (γ t)) t := by
      have h1 := ((hf_d.scomp t hγ_d).sub_const (f z₁)).div_const (z₂ - z₁)
      refine h1.congr_deriv ?_
      rw [smul_eq_mul, mul_div_cancel_left₀ _ hsub_ne]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hq_d
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ (deriv f (γ t)).re)
    zero_lt_one hg_cont (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = ((f z₂ - f z₁) / (z₂ - z₁)).re := by simp [g, γ]
  rw [hg1, hg0, sub_zero, sub_zero, div_one] at hslope
  rw [← hslope]
  exact hf (γ c) (hγ_mem c (Ioo_subset_Icc_self hc))

/-- The Noshiro–Warschawski class $\mathcal{R}$: normalized analytic functions $f \in \mathcal{A}$
whose derivative belongs to the normalized Carathéodory class $\mathcal{P}$. -/
def IsNoshiroWarschawski (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ IsNormalizedCaratheodory (deriv f)

/-- Definitional characterization of `Complex.IsNoshiroWarschawski`. -/
@[simp, grind =]
theorem isNoshiroWarschawski_iff {f : ℂ → ℂ} :
    IsNoshiroWarschawski f ↔ IsNormalizedAnalytic f ∧ IsNormalizedCaratheodory (deriv f) := Iff.rfl

/-- Equivalent pointwise characterization of `Complex.IsNoshiroWarschawski`: `f` belongs to
$\mathcal{R}$ if and only if `IsNormalizedAnalytic f` and `0 < (deriv f z).re` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem isNoshiroWarschawski_iff_deriv_re_pos {f : ℂ → ℂ} :
    IsNoshiroWarschawski f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z).re := by
  refine ⟨fun hf ↦ ⟨hf.1, fun z hz ↦ hf.2.re_pos hz⟩, fun ⟨hfA, hre⟩ ↦ ⟨hfA, ?_⟩⟩
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  exact ⟨⟨hfA.differentiableOn.deriv isOpen_ball, fun z hz ↦ (hre z hz).le⟩, hfA.deriv_zero⟩

/-- Every function in the Noshiro–Warschawski class $\mathcal{R}$ is univalent (belongs to
`Complex.IsSchlicht`). -/
theorem IsNoshiroWarschawski.isSchlicht {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f) :
    IsSchlicht f :=
  isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨hf.1, (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (1 : ℂ) fun _ hz ↦ by
      simpa using hf.2.re_pos hz⟩

/-- For every function `f` in the Noshiro–Warschawski class $\mathcal{R}$, its normalized difference
quotient `dslope f 0` (i.e. $f(z)/z$ extended by $1$ at $0$) belongs to the normalized Carathéodory
class $\mathcal{P}$. -/
theorem IsNoshiroWarschawski.isNormalizedCaratheodory_dslope {f : ℂ → ℂ}
    (hf : IsNoshiroWarschawski f) : IsNormalizedCaratheodory (dslope f 0) := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨hf.1.differentiableOn_dslope, fun z hz ↦ ?_⟩, hf.1.dslope_zero⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [hf.1.dslope_zero, one_re]
    exact zero_le_one
  · rw [hf.1.dslope_eq_div hz0]
    have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) 1)
      (fun w hw ↦ hf.2.re_pos hw) (mem_ball_self one_pos) hz (Ne.symm hz0)
    rw [hf.1.map_zero, sub_zero, sub_zero] at hpos
    exact hpos.le

/-- The identity map belongs to the Noshiro–Warschawski class $\mathcal{R}$. -/
theorem isNoshiroWarschawski_id : IsNoshiroWarschawski id :=
  isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [deriv_id, one_re]; exact zero_lt_one⟩

/-- Negative witness: the constant zero function does not belong to `Complex.IsNoshiroWarschawski`.
-/
theorem not_isNoshiroWarschawski_zero : ¬ IsNoshiroWarschawski (fun _ ↦ 0) := fun hf ↦
  not_isNormalizedAnalytic_const 0 hf.1

/-- Positive non-vacuity witness for `Complex.IsNoshiroWarschawski`. -/
theorem exists_isNoshiroWarschawski : ∃ f : ℂ → ℂ, IsNoshiroWarschawski f :=
  ⟨id, isNoshiroWarschawski_id⟩

/-- Negative non-tautology witness for `Complex.IsNoshiroWarschawski`. -/
theorem exists_not_isNoshiroWarschawski : ∃ f : ℂ → ℂ, ¬ IsNoshiroWarschawski f :=
  ⟨fun _ ↦ 0, not_isNoshiroWarschawski_zero⟩

end NoshiroWarschawski

/-! ### Probability-measure Herglotz representation, circle moments, and Fekete–Szegö bounds -/

section HerglotzAndFeketeSzego

/-- Equivalent conjugate-kernel form of `MeasureTheory.Measure.herglotzTransform`:
`μ.herglotzTransform z = ∫ ζ : Circle, (1 + z * conj ζ) / (1 - z * conj ζ) ∂μ`. -/
theorem herglotzTransform_eq_integral_conj (μ : Measure Circle) (z : ℂ) :
    μ.herglotzTransform z =
      ∫ ζ : Circle, (1 + z * starRingEnd ℂ (ζ : ℂ)) / (1 - z * starRingEnd ℂ (ζ : ℂ)) ∂μ := by
  rw [Measure.herglotzTransform_def]
  congr 1
  ext ζ
  have hmul : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hconj_ne : starRingEnd ℂ (ζ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [← mul_div_mul_right ((ζ : ℂ) + z) ((ζ : ℂ) - z) hconj_ne]
  congr 1 <;> linear_combination hmul

/-- The Herglotz transform of any probability measure on `Circle` belongs to the normalized
Carathéodory class `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_herglotzTransform (μ : Measure Circle) [IsProbabilityMeasure μ] :
    IsNormalizedCaratheodory μ.herglotzTransform := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  exact ⟨⟨μ.differentiableOn_herglotzTransform, fun _ hz ↦ μ.re_herglotzTransform_nonneg hz⟩, by
    simp [Measure.herglotzTransform_zero, Measure.real]⟩

/-- **Probability-measure Herglotz representation on $\mathcal{P}$.** Every normalized Carathéodory
function `p` agrees on `Metric.ball (0 : ℂ) 1` with `μ.herglotzTransform` for some probability
measure `μ` on `Circle`. -/
theorem exists_isProbabilityMeasure_herglotzTransform_eq {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff] at hp
  obtain ⟨⟨hdiff, hre⟩, hp0⟩ := hp
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hdiff hre
  have him0 : (p 0).im = 0 := by rw [hp0, one_im]
  have hrep' : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := fun z hz ↦ by
    simpa [him0] using hrep z hz
  have hmass_real : μ.real Set.univ = 1 := by
    have h0 := congrArg re (hrep' 0 (mem_ball_self one_pos))
    simpa [hp0, Measure.herglotzTransform_zero] using h0.symm
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_one, ← hmass_real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
  exact ⟨μ, hprob, hrep'⟩

/-- **Herglotz characterization of the normalized Carathéodory class.** A function `p : ℂ → ℂ`
belongs to `Complex.IsNormalizedCaratheodory` if and only if it agrees on `Metric.ball (0 : ℂ) 1`
with the Herglotz transform of a probability measure on `Circle`. -/
theorem isNormalizedCaratheodory_iff_exists_isProbabilityMeasure_herglotzTransform {p : ℂ → ℂ} :
    IsNormalizedCaratheodory p ↔
      ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := by
  refine ⟨exists_isProbabilityMeasure_herglotzTransform_eq, ?_⟩
  rintro ⟨μ, hμ, hrep⟩
  have hH := isNormalizedCaratheodory_herglotzTransform μ
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff] at hH ⊢
  exact ⟨⟨hH.1.1.congr hrep, fun z hz ↦ by rw [hrep z hz]; exact hH.1.2 z hz⟩,
    (hrep 0 (mem_ball_self one_pos)).trans hH.2⟩

/-- The `n`-th trigonometric (conjugate) moment `∫ ζ : Circle, (conj ζ) ^ n ∂μ` of a measure `μ`
on the unit circle. -/
noncomputable def circleMoment (μ : Measure Circle) (n : ℕ) : ℂ :=
  ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ

/-- Definitional formula for `Complex.circleMoment`. -/
theorem circleMoment_def (μ : Measure Circle) (n : ℕ) :
    circleMoment μ n = ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ := by
  rw [circleMoment]

/-- The zeroth circle moment of a probability measure on `Circle` equals `1`. -/
@[simp]
theorem circleMoment_zero (μ : Measure Circle) [IsProbabilityMeasure μ] : circleMoment μ 0 = 1 := by
  rw [circleMoment_def]
  simp

/-- Every circle moment of a probability measure on `Circle` has norm at most `1`. -/
theorem norm_circleMoment_le_one (μ : Measure Circle) [IsProbabilityMeasure μ] (n : ℕ) :
    ‖circleMoment μ n‖ ≤ 1 := by
  rw [circleMoment_def]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [Circle.norm_coe])

/-- For every finite measure `μ` on `Circle` and every `1 ≤ n`, the `n`-th Taylor coefficient of
`μ.herglotzTransform` at `0` equals `2 * circleMoment μ n`. -/
theorem iteratedDeriv_herglotzTransform_zero_div_factorial (μ : Measure Circle) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n μ.herglotzTransform 0 / (n.factorial : ℂ) = 2 * circleMoment μ n := by
  have hrep : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      μ.herglotzTransform w = μ.herglotzTransform w + (μ.herglotzTransform 0).im * I :=
    fun _ _ ↦ by simp [Measure.herglotzTransform_zero]
  have hmom := (re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add μ hrep).2 n hn
  rwa [← circleMoment_def] at hmom

private lemma norm_iteratedDeriv_two_zero_div_two_le_of_isSchwarzMap {ω : ℂ → ℂ}
    (hω : IsSchwarzMap ω) : ‖iteratedDeriv 2 ω 0 / 2‖ ≤ 1 - ‖deriv ω 0‖ ^ 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hω_eq : ω = fun z ↦ z * ψ z := funext fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hderiv_eq : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hψz : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [hω_eq]
      exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hψ_d0 : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hψ'_d0 : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 :=
    ((hψ_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have h2_eq : iteratedDeriv 2 ω 0 = 2 * deriv ψ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
    have hd := hψ_d0.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hψ'_d0)
    rw [hd.deriv]; ring
  have hdiv : iteratedDeriv 2 ω 0 / 2 = deriv ψ 0 := by rw [h2_eq]; ring
  rw [hdiv, ← hψ0]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z₀ := fun z hz ↦ by
      simp only [Function.comp_apply, hnorm]
      exact hω.norm_dslope_le_one hz
    have hconst : Set.EqOn ψ (Function.const ℂ (ψ z₀)) (Metric.ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz₀ hismax
    have hd0 : deriv ψ 0 = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
      exact deriv_const 0 (ψ z₀)
    have hψ0_le : ‖ψ 0‖ ≤ 1 := hω.norm_dslope_le_one (mem_ball_self one_pos)
    rw [hd0, norm_zero]
    nlinarith [norm_nonneg (ψ 0)]
  · push Not at hmax
    have hmaps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hω.norm_dslope_le_one hz) (hmax z hz))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hmaps (mem_ball_self one_pos)
    have hψ0_lt : ‖ψ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
    have hpos : 0 < 1 - ‖ψ 0‖ ^ 2 := by nlinarith [norm_nonneg (ψ 0)]
    simpa [div_le_one hpos] using hsp

/-- **Sharp Efraimidis–Livingston Fekete–Szegö inequality on $\mathcal{P}$.** For every normalized
Carathéodory function `p` and every `ν : ℂ`,
`‖iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2‖ ≤ 2 * max 1 ‖2 * ν - 1‖`. -/
theorem IsNormalizedCaratheodory.norm_feketeSzego_le {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (ν : ℂ) : ‖iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2‖ ≤ 2 * max 1 ‖2 * ν - 1‖ := by
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap p
  have hω : IsSchwarzMap ω :=
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω z ≠ 0 := by
      have hlt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
      exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hderiv_rel : (fun z ↦ deriv p z * (1 - ω z) - p z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos), hrel.eventuallyEq_nhds]
      with z hz heq
    have hpd : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωd : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL : HasDerivAt (fun w ↦ p w * (1 - ω w))
        (deriv p z * (1 - ω z) + p z * -deriv ω z) z := hpd.fun_mul (hωd.const_sub 1)
    have hR : HasDerivAt (fun w ↦ 1 + ω w) (deriv ω z) z := hωd.const_add 1
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by
    have h0 := hderiv_rel.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at h0
    linear_combination h0
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    have hpd0 : HasDerivAt p (deriv p 0) 0 :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hωd0 : HasDerivAt ω (deriv ω 0) 0 :=
      (hω.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hp_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hω.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hL := (hp2.fun_mul (hωd0.const_sub 1)).fun_sub (hpd0.fun_mul hω2)
    have hEq := hL.deriv.symm.trans (hderiv_rel.deriv_eq.trans hω2.deriv)
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul, hc1] at hEq
    linear_combination hEq / 2
  have hrew : iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2 =
      2 * (iteratedDeriv 2 ω 0 / 2 - (2 * ν - 1) * (deriv ω 0) ^ 2) := by
    rw [hc1, hc2]; ring
  have h1 : ‖deriv ω 0‖ ≤ 1 := by
    simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  have h2 : ‖iteratedDeriv 2 ω 0 / 2‖ ≤ 1 - ‖deriv ω 0‖ ^ 2 :=
    norm_iteratedDeriv_two_zero_div_two_le_of_isSchwarzMap hω
  have htri : ‖iteratedDeriv 2 ω 0 / 2 - (2 * ν - 1) * (deriv ω 0) ^ 2‖ ≤
      ‖iteratedDeriv 2 ω 0 / 2‖ + ‖2 * ν - 1‖ * ‖deriv ω 0‖ ^ 2 := by
    calc ‖iteratedDeriv 2 ω 0 / 2 - (2 * ν - 1) * (deriv ω 0) ^ 2‖
        ≤ ‖iteratedDeriv 2 ω 0 / 2‖ + ‖(2 * ν - 1) * (deriv ω 0) ^ 2‖ := norm_sub_le _ _
      _ = ‖iteratedDeriv 2 ω 0 / 2‖ + ‖2 * ν - 1‖ * ‖deriv ω 0‖ ^ 2 := by
          rw [norm_mul, norm_pow]
  have hcomb : (1 - ‖deriv ω 0‖ ^ 2) + ‖2 * ν - 1‖ * ‖deriv ω 0‖ ^ 2 ≤ max 1 ‖2 * ν - 1‖ := by
    have hsq_nonneg : 0 ≤ ‖deriv ω 0‖ ^ 2 := sq_nonneg _
    have hsq_le : ‖deriv ω 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (deriv ω 0)]
    nlinarith [le_max_left (1 : ℝ) ‖2 * ν - 1‖, le_max_right (1 : ℝ) ‖2 * ν - 1‖]
  rw [hrew, norm_mul, Complex.norm_ofNat]
  linarith

/-- **Sharp Fekete–Szegö moment inequality on `Circle`.** For every probability measure `μ` on
`Circle` and every `γ : ℂ`, `‖circleMoment μ 2 - γ * (circleMoment μ 1) ^ 2‖ ≤ max 1 ‖γ - 1‖`. -/
theorem norm_circleMoment_two_sub_mul_sq_le (μ : Measure Circle) [IsProbabilityMeasure μ]
    (γ : ℂ) : ‖circleMoment μ 2 - γ * (circleMoment μ 1) ^ 2‖ ≤ max 1 ‖γ - 1‖ := by
  have hp := isNormalizedCaratheodory_herglotzTransform μ
  have hfs := hp.norm_feketeSzego_le (γ / 2)
  have hm1 : deriv μ.herglotzTransform 0 = 2 * circleMoment μ 1 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_herglotzTransform_zero_div_factorial μ (n := 1) le_rfl
  have hm2 : iteratedDeriv 2 μ.herglotzTransform 0 / 2 = 2 * circleMoment μ 2 := by
    simpa [Nat.factorial] using
      iteratedDeriv_herglotzTransform_zero_div_factorial μ (n := 2) (by decide)
  have h2ν : 2 * (γ / 2) - 1 = γ - 1 := by ring
  have hrew : iteratedDeriv 2 μ.herglotzTransform 0 / 2 -
      (γ / 2) * (deriv μ.herglotzTransform 0) ^ 2 =
      2 * (circleMoment μ 2 - γ * (circleMoment μ 1) ^ 2) := by
    rw [hm1, hm2]; ring
  rw [hrew, h2ν, norm_mul, Complex.norm_ofNat] at hfs
  linarith

/-- The Dirac probability measure at `1 : Circle`, realizing the Cayley–Carathéodory extremal
`(1 + z) / (1 - z)` via `herglotzTransform`. -/
noncomputable def diracOneCircleMeasure : Measure Circle := Measure.dirac 1

/-- Definitional formula for `Complex.diracOneCircleMeasure`. -/
theorem diracOneCircleMeasure_def : diracOneCircleMeasure = Measure.dirac 1 := by
  rw [diracOneCircleMeasure]

/-- `Complex.diracOneCircleMeasure` is a probability measure on `Circle`. -/
instance instIsProbabilityMeasureDiracOneCircleMeasure :
    IsProbabilityMeasure diracOneCircleMeasure := by
  rw [diracOneCircleMeasure_def]
  infer_instance

/-- Every circle moment of `Complex.diracOneCircleMeasure` equals `1`. -/
@[simp]
theorem circleMoment_diracOneCircleMeasure (n : ℕ) :
    circleMoment diracOneCircleMeasure n = 1 := by
  rw [circleMoment_def, diracOneCircleMeasure_def, integral_dirac]
  simp

/-- The symmetric two-point probability measure `(1/2) δ₁ + (1/2) δ₋₁` on `Circle`. -/
noncomputable def symmetricPairCircleMeasure : Measure Circle :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)

/-- Definitional formula for `Complex.symmetricPairCircleMeasure`. -/
theorem symmetricPairCircleMeasure_def :
    symmetricPairCircleMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) := by
  rw [symmetricPairCircleMeasure]

/-- `Complex.symmetricPairCircleMeasure` is a probability measure on `Circle`. -/
instance instIsProbabilityMeasureSymmetricPairCircleMeasure :
    IsProbabilityMeasure symmetricPairCircleMeasure := by
  refine ⟨?_⟩
  rw [symmetricPairCircleMeasure_def]
  simp [ENNReal.inv_two_add_inv_two]

/-- Closed-form circle moments of `Complex.symmetricPairCircleMeasure`:
`circleMoment symmetricPairCircleMeasure n = (1 + (-1) ^ n) / 2`. -/
theorem circleMoment_symmetricPairCircleMeasure (n : ℕ) :
    circleMoment symmetricPairCircleMeasure n = (1 + (-1 : ℂ) ^ n) / 2 := by
  rw [circleMoment_def, symmetricPairCircleMeasure_def]
  have hcont : Continuous fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ n :=
    (continuous_conj.comp continuous_subtypeVal).pow n
  have h1 : Integrable (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ n)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Circle)) :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      (by simp)
  have h2 : Integrable (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ n)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : Circle)) :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      (by simp)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((2⁻¹ : ℝ≥0∞).toReal : ℂ) = 2⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  simp only [Circle.coe_one, Circle.coe_neg, map_one, map_neg, one_pow, Complex.real_smul, hhalf]
  ring

/-- The first circle moment of `Complex.symmetricPairCircleMeasure` vanishes. -/
@[simp]
theorem circleMoment_symmetricPairCircleMeasure_one :
    circleMoment symmetricPairCircleMeasure 1 = 0 := by
  rw [circleMoment_symmetricPairCircleMeasure]
  norm_num

/-- The second circle moment of `Complex.symmetricPairCircleMeasure` equals `1`. -/
@[simp]
theorem circleMoment_symmetricPairCircleMeasure_two :
    circleMoment symmetricPairCircleMeasure 2 = 1 := by
  rw [circleMoment_symmetricPairCircleMeasure]
  norm_num

/-- Sharpness of `Complex.norm_circleMoment_two_sub_mul_sq_le`: for every `γ : ℂ`, there exists a
probability measure `μ` on `Circle` attaining
`‖circleMoment μ 2 - γ * (circleMoment μ 1) ^ 2‖ = max 1 ‖γ - 1‖`. -/
theorem exists_isProbabilityMeasure_norm_circleMoment_two_sub_mul_sq_eq (γ : ℂ) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ‖circleMoment μ 2 - γ * (circleMoment μ 1) ^ 2‖ = max 1 ‖γ - 1‖ := by
  by_cases hγ : 1 ≤ ‖γ - 1‖
  · refine ⟨diracOneCircleMeasure, inferInstance, ?_⟩
    rw [circleMoment_diracOneCircleMeasure, circleMoment_diracOneCircleMeasure, one_pow, mul_one,
      norm_sub_rev, max_eq_right hγ]
  · refine ⟨symmetricPairCircleMeasure, inferInstance, ?_⟩
    rw [circleMoment_symmetricPairCircleMeasure_two, circleMoment_symmetricPairCircleMeasure_one,
      max_eq_left (le_of_not_ge hγ)]
    simp

/-- Sharpness of `Complex.IsNormalizedCaratheodory.norm_feketeSzego_le`: for every `ν : ℂ`, there
exists `p` in `Complex.IsNormalizedCaratheodory` attaining
`‖iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2‖ = 2 * max 1 ‖2 * ν - 1‖`. -/
theorem exists_isNormalizedCaratheodory_norm_feketeSzego_eq (ν : ℂ) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2‖ = 2 * max 1 ‖2 * ν - 1‖ := by
  obtain ⟨μ, hμ, heq⟩ := exists_isProbabilityMeasure_norm_circleMoment_two_sub_mul_sq_eq (2 * ν)
  refine ⟨μ.herglotzTransform, isNormalizedCaratheodory_herglotzTransform μ, ?_⟩
  have hm1 : deriv μ.herglotzTransform 0 = 2 * circleMoment μ 1 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_herglotzTransform_zero_div_factorial μ (n := 1) le_rfl
  have hm2 : iteratedDeriv 2 μ.herglotzTransform 0 / 2 = 2 * circleMoment μ 2 := by
    simpa [Nat.factorial] using
      iteratedDeriv_herglotzTransform_zero_div_factorial μ (n := 2) (by decide)
  have hrew : iteratedDeriv 2 μ.herglotzTransform 0 / 2 - ν * (deriv μ.herglotzTransform 0) ^ 2 =
      2 * (circleMoment μ 2 - (2 * ν) * (circleMoment μ 1) ^ 2) := by
    rw [hm1, hm2]; ring
  rw [hrew, norm_mul, Complex.norm_ofNat, heq]

end HerglotzAndFeketeSzego

end Complex
