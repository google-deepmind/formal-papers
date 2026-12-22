module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interval Frenet–Serret Apparatus, Smooth Angle Lifting, and Dense Non-Vanishing

Smooth calculus and Frenet–Serret geometry on nontrivial real intervals $I \subseteq \mathbb{R}$
via `derivWithin` and `ContDiffOn ℝ ∞` (with `C^∞` smoothness built into `IsRegularCurveWithin`
and `IsNonDegenerateCurveOn`): `IsNontrivialInterval` calculus and FTC-1, `DenseNonzeroOn`
smooth primitives, interval Frenet–Serret apparatus, `FrenetSerret` bridges, sign rigidity, and
smooth angle lifting.

## Main declarations

- `InnerProductGeometry.IsNontrivialInterval`,
  `InnerProductGeometry.eq_const_of_derivWithin_eq_zero`,
  `InnerProductGeometry.eq_const_of_hasDerivWithinAt_zero`,
  `InnerProductGeometry.hasDerivWithinAt_intervalIntegral`,
  `InnerProductGeometry.contDiffOn_intervalIntegral`, `InnerProductGeometry.DenseNonzeroOn`,
  `InnerProductGeometry.eq_zero_of_mul_eq_zero_of_denseNonzeroOn`,
  `InnerProductGeometry.exists_contDiffOn_primitive_denseNonzeroOn`
- `InnerProductGeometry.IsRegularCurveWithin`, `InnerProductGeometry.IsNonDegenerateCurveOn`,
  `InnerProductGeometry.IsUnitSpeedOn`, `InnerProductGeometry.curveTangentWithin`,
  `InnerProductGeometry.curveNormalAccelWithin`, `InnerProductGeometry.frenetCurvatureWithin`,
  `InnerProductGeometry.principalNormalWithin`, `InnerProductGeometry.curveBinormalWithin`,
  `InnerProductGeometry.frenetTorsionWithin`, `InnerProductGeometry.frenet_serret_within_equations`,
  `InnerProductGeometry.frenet_serret_within_equations_of_isUnitSpeedOn`
- `InnerProductGeometry.eq_or_neg_const_on_interval`,
  `InnerProductGeometry.exists_smooth_angle_on_interval`,
  `InnerProductGeometry.exists_smooth_frame_rotation_on_interval`,
  `InnerProductGeometry.isNonDegenerateCurveOn_circularHelix_one_one`,
  `InnerProductGeometry.not_isNonDegenerateCurveOn_const`

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand types of regular curves and Bertrand framed
  curves in the Euclidean 3-space*, arXiv:2403.19138 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology WithLp
open scoped ContDiff Interval RealInnerProductSpace
namespace InnerProductGeometry

/-! ### 1. Nontrivial Intervals, Interval Calculus, and Dense Non-Vanishing -/
section IntervalCalculus

/-- A subset `I ⊆ ℝ` is a **nontrivial interval** if it is convex and nontrivial. -/
def IsNontrivialInterval (I : Set ℝ) : Prop := Convex ℝ I ∧ I.Nontrivial

lemma isNontrivialInterval_def (I : Set ℝ) :
    IsNontrivialInterval I ↔ Convex ℝ I ∧ I.Nontrivial := Iff.rfl

@[simp, grind =] lemma isNontrivialInterval_iff {I : Set ℝ} :
    IsNontrivialInterval I ↔ Convex ℝ I ∧ I.Nontrivial := Iff.rfl

namespace IsNontrivialInterval
theorem nonempty {I : Set ℝ} (hI : IsNontrivialInterval I) : I.Nonempty := hI.2.nonempty

theorem isPreconnected {I : Set ℝ} (hI : IsNontrivialInterval I) : IsPreconnected I :=
  hI.1.isPreconnected

theorem isConnected {I : Set ℝ} (hI : IsNontrivialInterval I) : IsConnected I :=
  ⟨hI.nonempty, hI.isPreconnected⟩

theorem interior_nonempty {I : Set ℝ} (hI : IsNontrivialInterval I) : (interior I).Nonempty :=
  hI.1.nontrivial_iff_nonempty_interior.mp hI.2

theorem uniqueDiffOn {I : Set ℝ} (hI : IsNontrivialInterval I) : UniqueDiffOn ℝ I :=
  uniqueDiffOn_convex hI.1 hI.interior_nonempty

/-- Either `I ⊆ Ici t`, `I ⊆ Iic t`, or `t ∈ interior I`. -/
theorem subset_Ici_or_Iic_or_mem_interior {I : Set ℝ} (hI : IsNontrivialInterval I) (t : ℝ) :
    I ⊆ Ici t ∨ I ⊆ Iic t ∨ t ∈ interior I := by
  by_cases hl : I ⊆ Ici t; · exact Or.inl hl
  by_cases hr : I ⊆ Iic t; · exact Or.inr (Or.inl hr)
  refine Or.inr (Or.inr ?_); rw [not_subset] at hl hr
  obtain ⟨a, ha, hat⟩ := hl; obtain ⟨b, hb, hbt⟩ := hr
  exact interior_mono (hI.1.ordConnected.out ha hb)
    (by rw [interior_Icc]; exact ⟨lt_of_not_ge hat, lt_of_not_ge hbt⟩)
end IsNontrivialInterval

private lemma isNontrivialInterval_of_convex {I : Set ℝ} (hc : Convex ℝ I)
    (hi : (interior I).Nonempty) : IsNontrivialInterval I :=
  ⟨hc, hc.nontrivial_iff_nonempty_interior.mpr hi⟩

theorem isNontrivialInterval_Ioo {a b : ℝ} (hab : a < b) : IsNontrivialInterval (Ioo a b) :=
  isNontrivialInterval_of_convex (convex_Ioo a b) (by rw [interior_Ioo]; exact nonempty_Ioo.mpr hab)

theorem isNontrivialInterval_Ico {a b : ℝ} (hab : a < b) : IsNontrivialInterval (Ico a b) :=
  isNontrivialInterval_of_convex (convex_Ico a b) (by rw [interior_Ico]; exact nonempty_Ioo.mpr hab)

theorem isNontrivialInterval_Icc {a b : ℝ} (hab : a < b) : IsNontrivialInterval (Icc a b) :=
  isNontrivialInterval_of_convex (convex_Icc a b) (by rw [interior_Icc]; exact nonempty_Ioo.mpr hab)

theorem isNontrivialInterval_univ : IsNontrivialInterval (univ : Set ℝ) :=
  ⟨convex_univ, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩⟩

private lemma eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f₁ f₂ : E} {I : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ I t)
    (h₁ : HasDerivWithinAt f f₁ I t) (h₂ : HasDerivWithinAt f f₂ I t) : f₁ = f₂ :=
  (h₁.derivWithin hu).symm.trans (h₂.derivWithin hu)

/-- A differentiable function on `I` with `derivWithin f I = 0` on `I` is constant on `I`. -/
theorem eq_const_of_derivWithin_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsNontrivialInterval I) {f : ℝ → E} (hf : DifferentiableOn ℝ f I)
    (hd : ∀ t ∈ I, derivWithin f I t = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ :=
  hI.1.is_const_of_fderivWithin_eq_zero hf (fun t ht ↦ by
    ext; simp [fderivWithin_derivWithin, hd t ht]) ht₁ ht₂

/-- A function with `HasDerivWithinAt f 0 I t` everywhere on `I` is constant on `I`. -/
theorem eq_const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsNontrivialInterval I) {f : ℝ → E}
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ :=
  eq_const_of_derivWithin_eq_zero hI (fun t ht ↦ (hf t ht).differentiableWithinAt)
    (fun t ht ↦ (hf t ht).derivWithin (hI.uniqueDiffOn t ht)) ht₁ ht₂

/-- **FTC-1 on nontrivial intervals**: `s ↦ ∫ x in t₀..s, f x` has `HasDerivWithinAt ... (f t) I t`
whenever `ContinuousOn f I` and `t₀, t ∈ I`. -/
theorem hasDerivWithinAt_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : Set ℝ} (hI : IsNontrivialInterval I) {f : ℝ → E}
    (hf : ContinuousOn f I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ x in t₀..s, f x) (f t) I t := by
  have hint : IntervalIntegrable f volume t₀ t :=
    (hf.mono (hI.1.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  rcases hI.subset_Ici_or_Iic_or_mem_interior t with hleft | hright | hint_mem
  · obtain ⟨y, hy, hyt⟩ := hI.2.exists_ne t; have hty := lt_of_le_of_ne (hleft hy) hyt.symm
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint (s := Ici t) (t := Ioi t)
      ⟨Ioo t y, Ioo_mem_nhdsGT hty, (hf.mono (Ioo_subset_Icc_self.trans
        (hI.1.ordConnected.out ht hy))).aestronglyMeasurable measurableSet_Ioo⟩
      (((hf t ht).mono (Ioo_subset_Icc_self.trans
        (hI.1.ordConnected.out ht hy))).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hty))).mono hleft
  · obtain ⟨x, hx, hxt⟩ := hI.2.exists_ne t; have hxt' := lt_of_le_of_ne (hright hx) hxt
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint (s := Iic t) (t := Iic t)
      ⟨Ioc x t, Ioc_mem_nhdsLE hxt', (hf.mono (Ioc_subset_Icc_self.trans
        (hI.1.ordConnected.out hx ht))).aestronglyMeasurable measurableSet_Ioc⟩
      (((hf t ht).mono (Ioc_subset_Icc_self.trans
        (hI.1.ordConnected.out hx ht))).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hxt'))).mono hright
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t hint_mem
    exact (intervalIntegral.integral_hasDerivAt_right hint ⟨Metric.ball t ε,
      Metric.ball_mem_nhds t hε, (hf.mono (hball.trans interior_subset)).aestronglyMeasurable
        measurableSet_ball⟩
      ((hf t ht).continuousAt (mem_interior_iff_mem_nhds.mp hint_mem))).hasDerivWithinAt

/-- **Smoothness of primitives on nontrivial intervals**: if `ContDiffOn ℝ ∞ f I` and `t₀ ∈ I`,
then `t ↦ ∫ s in t₀..t, f s` is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : Set ℝ} (hI : IsNontrivialInterval I) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ s in t₀..t, f s) I :=
  (contDiffOn_infty_iff_derivWithin hI.uniqueDiffOn).mpr ⟨fun _ ht ↦
    (hasDerivWithinAt_intervalIntegral hI hf.continuousOn ht₀ ht).differentiableWithinAt,
    hf.congr fun _ ht ↦ (hasDerivWithinAt_intervalIntegral hI hf.continuousOn ht₀ ht).derivWithin
      (hI.uniqueDiffOn _ ht)⟩
end IntervalCalculus

section DenseNonzero

/-- `f : ℝ → ℝ` is **densely nonzero on `I`** if `{t ∈ I | f t ≠ 0}` is dense in `I`. -/
def DenseNonzeroOn (I : Set ℝ) (f : ℝ → ℝ) : Prop := I ⊆ closure {t ∈ I | f t ≠ 0}

lemma denseNonzeroOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    DenseNonzeroOn I f ↔ I ⊆ closure {t ∈ I | f t ≠ 0} := Iff.rfl

@[simp, grind =] lemma denseNonzeroOn_iff {I : Set ℝ} {f : ℝ → ℝ} :
    DenseNonzeroOn I f ↔ I ⊆ closure {t ∈ I | f t ≠ 0} := Iff.rfl

/-- On a nonempty set `I`, a constant function is densely nonzero iff it is nonzero. -/
theorem DenseNonzeroOn.const_iff {I : Set ℝ} (hI : I.Nonempty) (c : ℝ) :
    DenseNonzeroOn I (fun _ ↦ c) ↔ c ≠ 0 := by
  rw [denseNonzeroOn_iff]; by_cases hc : c = 0; · subst hc; simp [hI.ne_empty]
  · simp [hc, subset_closure]

/-- Negation preserves dense non-vanishing on `I`. -/
theorem DenseNonzeroOn.neg {I : Set ℝ} {f : ℝ → ℝ} (hf : DenseNonzeroOn I f) :
    DenseNonzeroOn I (-f) := by simpa [denseNonzeroOn_iff] using hf

/-- If `g` is continuous on `I`, `f` is densely nonzero on `I`, and `f t * g t = 0` on `I`, then
`g` vanishes identically on `I`. -/
theorem eq_zero_of_mul_eq_zero_of_denseNonzeroOn {I : Set ℝ} {f g : ℝ → ℝ}
    (hg : ContinuousOn g I) (hf : DenseNonzeroOn I f) (hmul : ∀ t ∈ I, f t * g t = 0) :
    ∀ t ∈ I, g t = 0 := fun t ht ↦ by
  have hnb : (𝓝[{s ∈ I | f s ≠ 0}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hf ht)
  exact tendsto_nhds_unique
    ((hg t ht).mono_left (nhdsWithin_mono _ fun _ hs ↦ (mem_sep_iff.mp hs).1))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      ((mul_eq_zero.mp (hmul s (mem_sep_iff.mp hs).1)).resolve_left
        (mem_sep_iff.mp hs).2).symm))

private lemma exists_rat_mem_inter_ball {I : Set ℝ} (hI : IsNontrivialInterval I)
    {t r : ℝ} (ht : t ∈ I) (hr : 0 < r) : ∃ q : ℚ, (q : ℝ) ∈ I ∧ (q : ℝ) ∈ Metric.ball t r := by
  obtain ⟨y, hy, hyt⟩ := hI.2.exists_ne t; rcases lt_or_gt_of_ne hyt with hlt | hlt
  · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (max_lt (sub_lt_self t hr) hlt)
    exact ⟨q, hI.1.ordConnected.out hy ht ⟨(le_max_right _ _).trans hqa.le, hqb.le⟩,
      by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
         exact ⟨by linarith [le_max_left (t - r) y], by linarith⟩⟩
  · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hr) hlt)
    exact ⟨q, hI.1.ordConnected.out ht hy ⟨hqa.le, hqb.le.trans (min_le_right _ _)⟩,
      by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
         exact ⟨by linarith, by linarith [min_le_left (t + r) y]⟩⟩

/-- **Densely nonzero smooth primitive**: every `ContDiffOn ℝ ∞` function `α : ℝ → ℝ` on a
nontrivial interval `I` has a `ContDiffOn ℝ ∞` primitive `F` on `I` that is densely nonzero. -/
theorem exists_contDiffOn_primitive_denseNonzeroOn {I : Set ℝ} (hI : IsNontrivialInterval I)
    {α : ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α I) : ∃ F : ℝ → ℝ,
      ContDiffOn ℝ ∞ F I ∧ (∀ t ∈ I, HasDerivWithinAt F (α t) I t) ∧ DenseNonzeroOn I F := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty; let F₀ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, α s
  have hne_univ : Set.range (fun q : ℚ ↦ -F₀ q) ≠ univ :=
    fun h ↦ not_countable_univ (h ▸ countable_range _)
  obtain ⟨c, hc⟩ := (ne_univ_iff_exists_notMem _).mp hne_univ
  refine ⟨fun t ↦ F₀ t + c, (contDiffOn_intervalIntegral hI hα ht₀).add contDiffOn_const,
    fun t ht ↦ (hasDerivWithinAt_intervalIntegral hI hα.continuousOn ht₀ ht).add_const c,
    fun t ht ↦ ?_⟩
  by_contra hnot; rw [mem_closure_iff] at hnot; push Not at hnot
  obtain ⟨U, hUopen, htU, hUdisj⟩ := hnot
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen t htU
  obtain ⟨q, hqI, hqb⟩ := exists_rat_mem_inter_ball hI ht hr
  refine hc ⟨q, (eq_neg_of_add_eq_zero_right ?_).symm⟩
  by_contra hne
  exact (Set.Nonempty.ne_empty (⟨q, hball hqb, hqI, hne⟩ :
    (U ∩ {s ∈ I | F₀ s + c ≠ 0}).Nonempty)) hUdisj
end DenseNonzero

/-! ### 2. Interval Frenet–Serret Apparatus -/

section IntervalCurvePredicates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A curve `γ : ℝ → E` is **regular on `I`** if `ContDiffOn ℝ ∞ γ I` and `γ' ≠ 0` on `I`. -/
def IsRegularCurveWithin (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0

lemma isRegularCurveWithin_def (I : Set ℝ) (γ : ℝ → E) :
    IsRegularCurveWithin I γ ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0 := Iff.rfl

lemma isRegularCurveWithin_iff {I : Set ℝ} {γ : ℝ → E} :
    IsRegularCurveWithin I γ ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0 := Iff.rfl

/-- A curve `γ : ℝ → E` has **unit speed on `I`** if `‖derivWithin γ I s‖ = 1` on `I`. -/
def IsUnitSpeedOn (I : Set ℝ) (γ : ℝ → E) : Prop := ∀ s ∈ I, ‖derivWithin γ I s‖ = 1

lemma isUnitSpeedOn_def (I : Set ℝ) (γ : ℝ → E) :
    IsUnitSpeedOn I γ ↔ ∀ s ∈ I, ‖derivWithin γ I s‖ = 1 := Iff.rfl

lemma isUnitSpeedOn_iff {I : Set ℝ} {γ : ℝ → E} :
    IsUnitSpeedOn I γ ↔ ∀ s ∈ I, ‖derivWithin γ I s‖ = 1 := Iff.rfl
end IntervalCurvePredicates

section IntervalFrenetInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Within-interval unit tangent `‖derivWithin γ I t‖⁻¹ • derivWithin γ I t`. -/
noncomputable def curveTangentWithin (γ : ℝ → E) (I : Set ℝ) (t : ℝ) : E :=
  ‖derivWithin γ I t‖⁻¹ • derivWithin γ I t

lemma curveTangentWithin_def (γ : ℝ → E) (I : Set ℝ) (t : ℝ) :
    curveTangentWithin γ I t = ‖derivWithin γ I t‖⁻¹ • derivWithin γ I t := rfl

@[simp] lemma curveTangentWithin_const (x : E) (I : Set ℝ) (t : ℝ) :
    curveTangentWithin (fun _ ↦ x) I t = 0 := by simp [curveTangentWithin_def]

/-- Within-interval normal acceleration `(γ''(t))^\perp`. -/
noncomputable def curveNormalAccelWithin (γ : ℝ → E) (I : Set ℝ) (t : ℝ) : E :=
  derivWithin (derivWithin γ I) I t - (‖derivWithin γ I t‖ ^ 2)⁻¹ •
    ⟪derivWithin (derivWithin γ I) I t, derivWithin γ I t⟫ • derivWithin γ I t

lemma curveNormalAccelWithin_def (γ : ℝ → E) (I : Set ℝ) (t : ℝ) :
    curveNormalAccelWithin γ I t = derivWithin (derivWithin γ I) I t -
      (‖derivWithin γ I t‖ ^ 2)⁻¹ •
        ⟪derivWithin (derivWithin γ I) I t, derivWithin γ I t⟫ • derivWithin γ I t := rfl

@[simp] lemma curveNormalAccelWithin_const (x : E) (I : Set ℝ) (t : ℝ) :
    curveNormalAccelWithin (fun _ ↦ x) I t = 0 := by
  have hd : derivWithin (fun _ : ℝ ↦ x) I = fun _ ↦ 0 :=
    funext fun s ↦ congrFun (derivWithin_const (𝕜 := ℝ) (s := I) (c := x)) s
  simp [curveNormalAccelWithin_def, hd]

/-- Within-interval Frenet curvature `‖γ'(t)‖⁻² * ‖(γ''(t))^\perp‖`. -/
noncomputable def frenetCurvatureWithin (γ : ℝ → E) (I : Set ℝ) (t : ℝ) : ℝ :=
  (‖derivWithin γ I t‖ ^ 2)⁻¹ * ‖curveNormalAccelWithin γ I t‖

lemma frenetCurvatureWithin_def (γ : ℝ → E) (I : Set ℝ) (t : ℝ) :
    frenetCurvatureWithin γ I t =
      (‖derivWithin γ I t‖ ^ 2)⁻¹ * ‖curveNormalAccelWithin γ I t‖ := rfl

@[simp] lemma frenetCurvatureWithin_const (x : E) (I : Set ℝ) (t : ℝ) :
    frenetCurvatureWithin (fun _ ↦ x) I t = 0 := by simp [frenetCurvatureWithin_def]

/-- Within-interval principal normal `‖(γ''(t))^\perp‖⁻¹ • (γ''(t))^\perp`. -/
noncomputable def principalNormalWithin (γ : ℝ → E) (I : Set ℝ) (t : ℝ) : E :=
  ‖curveNormalAccelWithin γ I t‖⁻¹ • curveNormalAccelWithin γ I t

lemma principalNormalWithin_def (γ : ℝ → E) (I : Set ℝ) (t : ℝ) :
    principalNormalWithin γ I t =
      ‖curveNormalAccelWithin γ I t‖⁻¹ • curveNormalAccelWithin γ I t := rfl

@[simp] lemma principalNormalWithin_const (x : E) (I : Set ℝ) (t : ℝ) :
    principalNormalWithin (fun _ ↦ x) I t = 0 := by simp [principalNormalWithin_def]

theorem frenetCurvatureWithin_nonneg (γ : ℝ → E) (I : Set ℝ) (t : ℝ) :
    0 ≤ frenetCurvatureWithin γ I t := by rw [frenetCurvatureWithin_def]; positivity

theorem norm_curveTangentWithin {γ : ℝ → E} {I : Set ℝ} {t : ℝ} (hreg : derivWithin γ I t ≠ 0) :
    ‖curveTangentWithin γ I t‖ = 1 := by
  rw [curveTangentWithin_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)

theorem norm_principalNormalWithin {γ : ℝ → E} {I : Set ℝ} {t : ℝ}
    (hacc : curveNormalAccelWithin γ I t ≠ 0) : ‖principalNormalWithin γ I t‖ = 1 := by
  rw [principalNormalWithin_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hacc)

@[simp, grind =] theorem inner_curveNormalAccelWithin_derivWithin (γ : ℝ → E) (I : Set ℝ)
    (t : ℝ) : ⟪curveNormalAccelWithin γ I t, derivWithin γ I t⟫ = 0 := by
  by_cases hreg : derivWithin γ I t = 0; · simp [curveNormalAccelWithin_def, hreg]
  · have hn0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
    rw [curveNormalAccelWithin_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp [hn0]; ring

@[simp, grind =] theorem inner_derivWithin_curveNormalAccelWithin (γ : ℝ → E) (I : Set ℝ)
    (t : ℝ) : ⟪derivWithin γ I t, curveNormalAccelWithin γ I t⟫ = 0 := by
  rw [real_inner_comm, inner_curveNormalAccelWithin_derivWithin]

@[simp, grind =] theorem inner_curveTangentWithin_principalNormalWithin (γ : ℝ → E) (I : Set ℝ)
    (t : ℝ) : ⟪curveTangentWithin γ I t, principalNormalWithin γ I t⟫ = 0 := by
  rw [curveTangentWithin_def, principalNormalWithin_def, real_inner_smul_left,
    real_inner_smul_right, inner_derivWithin_curveNormalAccelWithin, mul_zero, mul_zero]

@[simp, grind =] theorem inner_principalNormalWithin_curveTangentWithin (γ : ℝ → E) (I : Set ℝ)
    (t : ℝ) : ⟪principalNormalWithin γ I t, curveTangentWithin γ I t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangentWithin_principalNormalWithin]
end IntervalFrenetInnerProduct

section IntervalFrenetSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
/-- A space curve `γ : ℝ → ℝ³` is **non-degenerate on `I`** if `ContDiffOn ℝ ∞ γ I` and
`γ' × γ'' ≠ 0` on `I`. -/
def IsNonDegenerateCurveOn (I : Set ℝ) (γ : ℝ → ℝ³) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) ≠ 0

lemma isNonDegenerateCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ³) :
    IsNonDegenerateCurveOn I γ ↔ ContDiffOn ℝ ∞ γ I ∧
      ∀ t ∈ I, cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) ≠ 0 := Iff.rfl

lemma isNonDegenerateCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ³} :
    IsNonDegenerateCurveOn I γ ↔ ContDiffOn ℝ ∞ γ I ∧
      ∀ t ∈ I, cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) ≠ 0 := Iff.rfl

/-- Every non-degenerate curve on `I` is regular on `I`. -/
theorem IsNonDegenerateCurveOn.isRegularCurveWithin {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) : IsRegularCurveWithin I γ := by
  refine ⟨hγ.1, fun t ht h0 ↦ ?_⟩
  have hc := hγ.2 t ht; rw [h0, cross3_zero_left] at hc; exact hc rfl

/-- Within-interval binormal `curveTangentWithin γ I t × principalNormalWithin γ I t`. -/
noncomputable def curveBinormalWithin (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ³ :=
  cross3 (curveTangentWithin γ I t) (principalNormalWithin γ I t)

lemma curveBinormalWithin_def (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    curveBinormalWithin γ I t = cross3 (curveTangentWithin γ I t) (principalNormalWithin γ I t) :=
  rfl

@[simp] lemma curveBinormalWithin_const (x : ℝ³) (I : Set ℝ) (t : ℝ) :
    curveBinormalWithin (fun _ ↦ x) I t = 0 := by simp [curveBinormalWithin_def]

/-- Within-interval Frenet torsion `-‖γ'(t)‖⁻¹ * ⟪B'(t), N(t)⟫`. -/
noncomputable def frenetTorsionWithin (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ :=
  -‖derivWithin γ I t‖⁻¹ * ⟪derivWithin (curveBinormalWithin γ I) I t, principalNormalWithin γ I t⟫

lemma frenetTorsionWithin_def (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    frenetTorsionWithin γ I t = -‖derivWithin γ I t‖⁻¹ *
      ⟪derivWithin (curveBinormalWithin γ I) I t, principalNormalWithin γ I t⟫ := rfl

@[simp] lemma frenetTorsionWithin_const (x : ℝ³) (I : Set ℝ) (t : ℝ) :
    frenetTorsionWithin (fun _ ↦ x) I t = 0 := by simp [frenetTorsionWithin_def]

@[simp, grind =] theorem inner_curveTangentWithin_curveBinormalWithin (γ : ℝ → ℝ³) (I : Set ℝ)
    (t : ℝ) : ⟪curveTangentWithin γ I t, curveBinormalWithin γ I t⟫ = 0 := by
  rw [curveBinormalWithin_def, inner_self_cross3]

@[simp, grind =] theorem inner_curveBinormalWithin_curveTangentWithin (γ : ℝ → ℝ³) (I : Set ℝ)
    (t : ℝ) : ⟪curveBinormalWithin γ I t, curveTangentWithin γ I t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangentWithin_curveBinormalWithin]

@[simp, grind =] theorem inner_principalNormalWithin_curveBinormalWithin (γ : ℝ → ℝ³) (I : Set ℝ)
    (t : ℝ) : ⟪principalNormalWithin γ I t, curveBinormalWithin γ I t⟫ = 0 := by
  rw [curveBinormalWithin_def, inner_cross3_self]

@[simp, grind =] theorem inner_curveBinormalWithin_principalNormalWithin (γ : ℝ → ℝ³) (I : Set ℝ)
    (t : ℝ) : ⟪curveBinormalWithin γ I t, principalNormalWithin γ I t⟫ = 0 := by
  rw [real_inner_comm, inner_principalNormalWithin_curveBinormalWithin]

/-! #### Bridges to Global `FrenetSerret` Invariants -/

private lemma derivWithin_derivWithin_eq_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {I : Set ℝ} {t : ℝ} (ht : t ∈ interior I) :
    derivWithin (derivWithin γ I) I t = deriv (deriv γ) t := by
  have hev : derivWithin γ I =ᶠ[𝓝 t] deriv γ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)
  rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]; exact hev.deriv_eq

private lemma derivWithin_eqOn_of_uniqueDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hf : Differentiable ℝ f) :
    EqOn (derivWithin f I) (deriv f) I := fun s hs ↦
  (hf s).hasDerivAt.hasDerivWithinAt.derivWithin (hI s hs)

private lemma derivWithin_derivWithin_eq_of_uniqueDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hγ : ContDiff ℝ 2 γ)
    {t : ℝ} (ht : t ∈ I) : derivWithin (derivWithin γ I) I t = deriv (deriv γ) t :=
  ((((hγ.deriv' (n := 1)).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).congr
    (derivWithin_eqOn_of_uniqueDiffOn hI (hγ.differentiable (by norm_num)))
    (derivWithin_eqOn_of_uniqueDiffOn hI (hγ.differentiable (by norm_num)) ht)).derivWithin
      (hI t ht)

private lemma frenet_bridges_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {I : Set ℝ} {t : ℝ} (h1 : derivWithin γ I t = deriv γ t)
    (h2 : derivWithin (derivWithin γ I) I t = deriv (deriv γ) t) :
    curveNormalAccelWithin γ I t = curveNormalAccel γ t ∧
      frenetCurvatureWithin γ I t = frenetCurvature γ t ∧
      principalNormalWithin γ I t = principalNormal γ t := by
  have ha : curveNormalAccelWithin γ I t = curveNormalAccel γ t := by
    rw [curveNormalAccelWithin_def, curveNormalAccel_def, h1, h2]
  exact ⟨ha, by rw [frenetCurvatureWithin_def, frenetCurvature_def, h1, ha],
    by rw [principalNormalWithin_def, principalNormal_def, ha]⟩

section Bridges
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ : ℝ → E) {I : Set ℝ} {t : ℝ}
theorem curveTangentWithin_eq_curveTangent_of_mem_interior (ht : t ∈ interior I) :
    curveTangentWithin γ I t = curveTangent γ t := by
  rw [curveTangentWithin_def, curveTangent_def,
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]

theorem curveTangentWithin_eq_curveTangent_of_isOpen (hI : IsOpen I) (ht : t ∈ I) :
    curveTangentWithin γ I t = curveTangent γ t :=
  curveTangentWithin_eq_curveTangent_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

theorem curveNormalAccelWithin_eq_curveNormalAccel_of_mem_interior (ht : t ∈ interior I) :
    curveNormalAccelWithin γ I t = curveNormalAccel γ t :=
  (frenet_bridges_of_eq (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
    (derivWithin_derivWithin_eq_of_mem_interior ht)).1

theorem curveNormalAccelWithin_eq_curveNormalAccel_of_isOpen (hI : IsOpen I) (ht : t ∈ I) :
    curveNormalAccelWithin γ I t = curveNormalAccel γ t :=
  curveNormalAccelWithin_eq_curveNormalAccel_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

theorem frenetCurvatureWithin_eq_frenetCurvature_of_mem_interior (ht : t ∈ interior I) :
    frenetCurvatureWithin γ I t = frenetCurvature γ t :=
  (frenet_bridges_of_eq (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
    (derivWithin_derivWithin_eq_of_mem_interior ht)).2.1

theorem frenetCurvatureWithin_eq_frenetCurvature_of_isOpen (hI : IsOpen I) (ht : t ∈ I) :
    frenetCurvatureWithin γ I t = frenetCurvature γ t :=
  frenetCurvatureWithin_eq_frenetCurvature_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

theorem principalNormalWithin_eq_principalNormal_of_mem_interior (ht : t ∈ interior I) :
    principalNormalWithin γ I t = principalNormal γ t :=
  (frenet_bridges_of_eq (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
    (derivWithin_derivWithin_eq_of_mem_interior ht)).2.2

theorem principalNormalWithin_eq_principalNormal_of_isOpen (hI : IsOpen I) (ht : t ∈ I) :
    principalNormalWithin γ I t = principalNormal γ t :=
  principalNormalWithin_eq_principalNormal_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

/-- Under `DifferentiableAt ℝ γ t` and `UniqueDiffWithinAt ℝ I t`,
`curveTangentWithin γ I t = curveTangent γ t`. -/
theorem curveTangentWithin_eq_curveTangent_of_uniqueDiffWithinAt {γ : ℝ → E}
    (hγ : DifferentiableAt ℝ γ t) (ht : UniqueDiffWithinAt ℝ I t) :
    curveTangentWithin γ I t = curveTangent γ t := by
  rw [curveTangentWithin_def, curveTangent_def, hγ.hasDerivAt.hasDerivWithinAt.derivWithin ht]

theorem curveNormalAccelWithin_eq_curveNormalAccel_of_uniqueDiffOn {γ : ℝ → E}
    (hγ : ContDiff ℝ 3 γ) (hI : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    curveNormalAccelWithin γ I t = curveNormalAccel γ t :=
  (frenet_bridges_of_eq (derivWithin_eqOn_of_uniqueDiffOn hI (hγ.differentiable (by norm_num)) ht)
    (derivWithin_derivWithin_eq_of_uniqueDiffOn hI (hγ.of_le (by norm_num)) ht)).1

theorem frenetCurvatureWithin_eq_frenetCurvature_of_uniqueDiffOn {γ : ℝ → E}
    (hγ : ContDiff ℝ 3 γ) (hI : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    frenetCurvatureWithin γ I t = frenetCurvature γ t :=
  (frenet_bridges_of_eq (derivWithin_eqOn_of_uniqueDiffOn hI (hγ.differentiable (by norm_num)) ht)
    (derivWithin_derivWithin_eq_of_uniqueDiffOn hI (hγ.of_le (by norm_num)) ht)).2.1

theorem principalNormalWithin_eq_principalNormal_of_uniqueDiffOn {γ : ℝ → E}
    (hγ : ContDiff ℝ 3 γ) (hI : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    principalNormalWithin γ I t = principalNormal γ t :=
  (frenet_bridges_of_eq (derivWithin_eqOn_of_uniqueDiffOn hI (hγ.differentiable (by norm_num)) ht)
    (derivWithin_derivWithin_eq_of_uniqueDiffOn hI (hγ.of_le (by norm_num)) ht)).2.2

@[simp] lemma curveTangentWithin_univ : curveTangentWithin γ univ t = curveTangent γ t :=
  curveTangentWithin_eq_curveTangent_of_isOpen γ isOpen_univ (mem_univ t)

@[simp] lemma curveNormalAccelWithin_univ :
    curveNormalAccelWithin γ univ t = curveNormalAccel γ t :=
  curveNormalAccelWithin_eq_curveNormalAccel_of_isOpen γ isOpen_univ (mem_univ t)

@[simp] lemma frenetCurvatureWithin_univ : frenetCurvatureWithin γ univ t = frenetCurvature γ t :=
  frenetCurvatureWithin_eq_frenetCurvature_of_isOpen γ isOpen_univ (mem_univ t)

@[simp] lemma principalNormalWithin_univ : principalNormalWithin γ univ t = principalNormal γ t :=
  principalNormalWithin_eq_principalNormal_of_isOpen γ isOpen_univ (mem_univ t)
end Bridges

section SpaceBridges
variable (γ : ℝ → ℝ³) {I : Set ℝ} {t : ℝ}
theorem curveBinormalWithin_eq_curveBinormal_of_mem_interior (ht : t ∈ interior I) :
    curveBinormalWithin γ I t = curveBinormal γ t := by
  rw [curveBinormalWithin_def, curveBinormal_eq_cross3,
    curveTangentWithin_eq_curveTangent_of_mem_interior γ ht,
    principalNormalWithin_eq_principalNormal_of_mem_interior γ ht]

theorem curveBinormalWithin_eq_curveBinormal_of_isOpen (hI : IsOpen I) (ht : t ∈ I) :
    curveBinormalWithin γ I t = curveBinormal γ t :=
  curveBinormalWithin_eq_curveBinormal_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

theorem frenetTorsionWithin_eq_frenetTorsion_of_mem_interior (ht : t ∈ interior I) :
    frenetTorsionWithin γ I t = frenetTorsion γ t := by
  have hev : curveBinormalWithin γ I =ᶠ[𝓝 t] curveBinormal γ :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds ht)
      fun _ hs ↦ curveBinormalWithin_eq_curveBinormal_of_mem_interior γ hs
  rw [frenetTorsionWithin_def, frenetTorsion_def,
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht),
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht), hev.deriv_eq,
    principalNormalWithin_eq_principalNormal_of_mem_interior γ ht]

theorem frenetTorsionWithin_eq_frenetTorsion_of_isOpen (hI : IsOpen I) (ht : t ∈ I) :
    frenetTorsionWithin γ I t = frenetTorsion γ t :=
  frenetTorsionWithin_eq_frenetTorsion_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

theorem curveBinormalWithin_eq_curveBinormal_of_uniqueDiffOn {γ : ℝ → ℝ³}
    (hγ : ContDiff ℝ 3 γ) (hI : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    curveBinormalWithin γ I t = curveBinormal γ t := by
  rw [curveBinormalWithin_def, curveBinormal_eq_cross3,
    curveTangentWithin_eq_curveTangent_of_uniqueDiffWithinAt
      ((hγ.differentiable (by norm_num)) t) (hI t ht),
    principalNormalWithin_eq_principalNormal_of_uniqueDiffOn hγ hI ht]

theorem frenetTorsionWithin_eq_frenetTorsion_of_uniqueDiffOn {γ : ℝ → ℝ³}
    (hγ : ContDiff ℝ 3 γ) (hI : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    frenetTorsionWithin γ I t = frenetTorsion γ t := by
  have hd_eq := derivWithin_eqOn_of_uniqueDiffOn hI (hγ.differentiable (by norm_num)) ht
  have hN_eq := principalNormalWithin_eq_principalNormal_of_uniqueDiffOn hγ hI ht
  by_cases hreg : deriv γ t = 0; · simp [frenetTorsionWithin_def, frenetTorsion_def, hd_eq, hreg]
  by_cases hacc : curveNormalAccel γ t = 0
  · simp [frenetTorsionWithin_def, frenetTorsion_def, hN_eq, principalNormal_def, hacc]
  have hB_eq : EqOn (curveBinormalWithin γ I) (curveBinormal γ) I :=
    fun s hs ↦ curveBinormalWithin_eq_curveBinormal_of_uniqueDiffOn hγ hI hs
  have hB_deriv := ((hasDerivAt_curveBinormal hγ.contDiffAt hreg hacc).differentiableAt.hasDerivAt
    |>.hasDerivWithinAt.congr hB_eq (hB_eq ht)).derivWithin (hI t ht)
  rw [frenetTorsionWithin_def, frenetTorsion_def, hd_eq, hB_deriv, hN_eq]

@[simp] lemma curveBinormalWithin_univ : curveBinormalWithin γ univ t = curveBinormal γ t :=
  curveBinormalWithin_eq_curveBinormal_of_isOpen γ isOpen_univ (mem_univ t)

@[simp] lemma frenetTorsionWithin_univ : frenetTorsionWithin γ univ t = frenetTorsion γ t :=
  frenetTorsionWithin_eq_frenetTorsion_of_isOpen γ isOpen_univ (mem_univ t)
end SpaceBridges

/-! #### Cross-Product Formulas and Right-Handed Frame Properties -/

private lemma cross3_derivWithin_curveNormalAccelWithin (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    cross3 (derivWithin γ I t) (curveNormalAccelWithin γ I t) =
      cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) := by
  rw [curveNormalAccelWithin_def, cross3_sub_right, cross3_smul_right, cross3_smul_right,
    cross3_self, smul_zero, smul_zero, sub_zero]

/-- `‖γ'(t) × γ''(t)‖ = ‖γ'(t)‖ * ‖curveNormalAccelWithin γ I t‖`. -/
theorem norm_cross3_derivWithin_eq_mul_norm_curveNormalAccelWithin (γ : ℝ → ℝ³) (I : Set ℝ)
    (t : ℝ) : ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖ =
      ‖derivWithin γ I t‖ * ‖curveNormalAccelWithin γ I t‖ := by
  rw [← cross3_derivWithin_curveNormalAccelWithin]
  exact norm_cross3_of_inner_eq_zero (inner_derivWithin_curveNormalAccelWithin γ I t)

/-- Cross-product curvature formula: `κ_{γ, I}(t) = ‖γ'(t) × γ''(t)‖ / ‖γ'(t)‖ ^ 3`. -/
theorem frenetCurvatureWithin_eq_norm_cross3_div (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    frenetCurvatureWithin γ I t =
      ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖ /
        ‖derivWithin γ I t‖ ^ 3 := by
  rw [frenetCurvatureWithin_def, norm_cross3_derivWithin_eq_mul_norm_curveNormalAccelWithin]
  by_cases hreg : derivWithin γ I t = 0; · simp [hreg]
  · have hn0 := norm_ne_zero_iff.mpr hreg; field_simp [hn0]

/-- Cross-product binormal formula: `B_{γ, I}(t) = ‖γ'(t) × γ''(t)‖⁻¹ • (γ'(t) × γ''(t))`. -/
theorem curveBinormalWithin_eq_cross3_deriv (γ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    curveBinormalWithin γ I t =
      ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖⁻¹ •
        cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) := by
  rw [curveBinormalWithin_def, curveTangentWithin_def, principalNormalWithin_def,
    norm_cross3_derivWithin_eq_mul_norm_curveNormalAccelWithin, _root_.mul_inv_rev, mul_comm,
    cross3_smul_left, cross3_smul_right, smul_smul, cross3_derivWithin_curveNormalAccelWithin]

private lemma curveNormalAccelWithin_ne_zero_of_nonDegenerate {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    curveNormalAccelWithin γ I t ≠ 0 := fun hacc ↦ by
  have hn := norm_cross3_derivWithin_eq_mul_norm_curveNormalAccelWithin γ I t
  rw [hacc, norm_zero, mul_zero, norm_eq_zero] at hn; exact hγ.2 t ht hn

/-- On a non-degenerate curve on `I`, `0 < frenetCurvatureWithin γ I t` for all `t ∈ I`. -/
theorem frenetCurvatureWithin_pos {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    0 < frenetCurvatureWithin γ I t := by
  rw [frenetCurvatureWithin_def]
  exact mul_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hγ.isRegularCurveWithin.2 t ht)) 2))
    (norm_pos_iff.mpr (curveNormalAccelWithin_ne_zero_of_nonDegenerate hγ ht))

/-- On a non-degenerate curve on `I`, `(T_{γ, I}(t), N_{γ, I}(t), B_{γ, I}(t))` is a
right-handed orthonormal frame at every `t ∈ I`. -/
theorem isRightHandedFrame3_frenetWithin {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    IsRightHandedFrame3 (curveTangentWithin γ I t) (principalNormalWithin γ I t)
      (curveBinormalWithin γ I t) :=
  (isRightHandedFrame3_iff _ _ _).mpr
    ⟨norm_curveTangentWithin (hγ.isRegularCurveWithin.2 t ht),
      norm_principalNormalWithin (curveNormalAccelWithin_ne_zero_of_nonDegenerate hγ ht),
      inner_curveTangentWithin_principalNormalWithin γ I t, curveBinormalWithin_def γ I t⟩

/-! #### Smoothness and Frenet–Serret Equations on Intervals -/
private lemma contDiffOn_cross3 {f g : ℝ → ℝ³} {I : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) :
    ContDiffOn ℝ ∞ (fun t ↦ cross3 (f t) (g t)) I := by
  have hfi := contDiffOn_euclidean.mp hf; have hgi := contDiffOn_euclidean.mp hg
  refine contDiffOn_euclidean.mpr fun i ↦ ?_; fin_cases i
  · simpa [cross3_apply_zero] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa [cross3_apply_one] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa [cross3_apply_two] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma contDiffOn_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hf : ContDiffOn ℝ ∞ f I) (h0 : ∀ t ∈ I, f t ≠ 0) :
    ContDiffOn ℝ ∞ (fun t ↦ ‖f t‖) I := by
  refine ((hf.inner ℝ hf).sqrt fun t ht ↦ ?_).congr fun _ _ ↦ by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 t ht))

private lemma contDiffOn_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hf : ContDiffOn ℝ ∞ f I) (h0 : ∀ t ∈ I, f t ≠ 0) :
    ContDiffOn ℝ ∞ (fun t ↦ ‖f t‖⁻¹ • f t) I :=
  ((contDiffOn_norm_of_ne_zero hf h0).inv fun t ht ↦ norm_ne_zero_iff.mpr (h0 t ht)).smul hf

private lemma contDiffOn_inv_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hf : ContDiffOn ℝ ∞ f I) (h0 : ∀ t ∈ I, f t ≠ 0) :
    ContDiffOn ℝ ∞ (fun t ↦ (‖f t‖ ^ 2)⁻¹) I :=
  ((hf.inner ℝ hf).congr fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm).inv fun t ht ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 t ht))

private lemma inner_derivWithin_eq_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {f' : E} {I : Set ℝ} {t : ℝ}
    (hu : UniqueDiffWithinAt ℝ I t) (hf : HasDerivWithinAt f f' I t)
    (hnorm : ∀ s ∈ I, ‖f s‖ = 1) (htI : t ∈ I) : ⟪f', f t⟫ = 0 := by
  have h1 := eq_of_hasDerivWithinAt hu (hf.inner ℝ hf)
    ((hasDerivWithinAt_const t I (1 : ℝ)).congr
      (fun s hs ↦ by rw [real_inner_self_eq_norm_sq, hnorm s hs, one_pow])
      (by rw [real_inner_self_eq_norm_sq, hnorm t htI, one_pow]))
  linarith [real_inner_comm f' (f t)]

private lemma hasDerivWithinAt_inv_norm_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {f' : E} {I : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' I t) (h0 : f t ≠ 0) :
    HasDerivWithinAt (fun s ↦ ‖f s‖⁻¹ • f s)
      (‖f t‖⁻¹ • (f' - (‖f t‖ ^ 2)⁻¹ • ⟪f', f t⟫ • f t)) I t := by
  have hn0 := norm_ne_zero_iff.mpr h0
  have hns : HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫) I t := by
    simpa only [real_inner_self_eq_norm_sq, two_mul] using
      (hf.inner ℝ hf).congr_deriv (by rw [real_inner_comm, ← two_mul])
  have hnorm : HasDerivWithinAt (fun s ↦ ‖f s‖) (⟪f t, f'⟫ / ‖f t‖) I t := by
    have hsq := hns.sqrt (pow_ne_zero 2 hn0)
    have heq : (fun s ↦ √(‖f s‖ ^ 2)) = fun s ↦ ‖f s‖ := funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    rw [heq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hsq; exact hsq
  refine ((hnorm.inv hn0).smul hf).congr_deriv ?_
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, real_inner_comm (f t)]
  congr 2; field_simp [hn0]

private lemma hasDerivWithinAt_cross3 {f g : ℝ → ℝ³} {f' g' : ℝ³} {I : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' I t) (hg : HasDerivWithinAt g g' I t) :
    HasDerivWithinAt (fun s ↦ cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') I t := by
  have heuc : ∀ {φ : ℝ → ℝ³} {φ' : ℝ³}, HasDerivWithinAt φ φ' I t ↔
      ∀ i : Fin 3, HasDerivWithinAt (fun s ↦ (φ s).ofLp i) (φ'.ofLp i) I t := fun {φ φ'} ↦ by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    refine forall_congr' fun i ↦ ?_
    rw [show PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ φ' =
      ContinuousLinearMap.toSpanSingleton ℝ (φ'.ofLp i) from by ext; simp,
      ← hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hfi := heuc.mp hf; have hgi := heuc.mp hg; refine heuc.mpr fun i ↦ ?_; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, cross3_apply_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, cross3_apply_one]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, cross3_apply_two]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

private lemma derivWithin2_eq_tan_add_normal {I : Set ℝ} {γ : ℝ → ℝ³}
    (hγ : IsNonDegenerateCurveOn I γ) {s : ℝ} (hs : s ∈ I) :
    derivWithin (derivWithin γ I) I s =
      ⟪derivWithin (derivWithin γ I) I s, curveTangentWithin γ I s⟫ • curveTangentWithin γ I s +
        (‖derivWithin γ I s‖ ^ 2 * frenetCurvatureWithin γ I s) •
          principalNormalWithin γ I s := by
  have hn0 := norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 s hs)
  have ha0 := norm_ne_zero_iff.mpr (curveNormalAccelWithin_ne_zero_of_nonDegenerate hγ hs)
  have htan : (‖derivWithin γ I s‖ ^ 2)⁻¹ • ⟪derivWithin (derivWithin γ I) I s,
      derivWithin γ I s⟫ • derivWithin γ I s =
      ⟪derivWithin (derivWithin γ I) I s, curveTangentWithin γ I s⟫ •
        curveTangentWithin γ I s := by
    rw [curveTangentWithin_def, real_inner_smul_right, smul_smul, smul_smul]
    congr 1; field_simp [hn0]
  have hacc : curveNormalAccelWithin γ I s =
      (‖derivWithin γ I s‖ ^ 2 * frenetCurvatureWithin γ I s) • principalNormalWithin γ I s := by
    rw [frenetCurvatureWithin_def, principalNormalWithin_def, smul_smul,
      show ‖derivWithin γ I s‖ ^ 2 * ((‖derivWithin γ I s‖ ^ 2)⁻¹ *
        ‖curveNormalAccelWithin γ I s‖) * ‖curveNormalAccelWithin γ I s‖⁻¹ = 1 by
          field_simp [hn0, ha0], one_smul]
  nth_rw 1 [← sub_add_cancel (derivWithin (derivWithin γ I) I s) ((‖derivWithin γ I s‖ ^ 2)⁻¹ •
    ⟪derivWithin (derivWithin γ I) I s, derivWithin γ I s⟫ • derivWithin γ I s)]
  rw [← curveNormalAccelWithin_def, hacc, htan, add_comm]

section NonDegenerateFrenet
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ : ℝ → ℝ³} (hγ : IsNonDegenerateCurveOn I γ)
include hI hγ

private lemma contDiffOn_curveNormalAccelWithin :
    ContDiffOn ℝ ∞ (curveNormalAccelWithin γ I) I := by
  have hd1 := hγ.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  have hd2 := hd1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  rw [show curveNormalAccelWithin γ I = _ from funext (curveNormalAccelWithin_def γ I)]
  exact hd2.sub ((contDiffOn_inv_norm_sq hd1 hγ.isRegularCurveWithin.2).smul
    ((hd2.inner ℝ hd1).smul hd1))

/-- The within-interval unit tangent `curveTangentWithin γ I` is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_curveTangentWithin : ContDiffOn ℝ ∞ (curveTangentWithin γ I) I := by
  rw [show curveTangentWithin γ I = _ from funext (curveTangentWithin_def γ I)]
  exact contDiffOn_inv_norm_smul (hγ.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp))
    hγ.isRegularCurveWithin.2

/-- The within-interval Frenet curvature `frenetCurvatureWithin γ I` is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_frenetCurvatureWithin : ContDiffOn ℝ ∞ (frenetCurvatureWithin γ I) I := by
  rw [show frenetCurvatureWithin γ I = _ from funext (frenetCurvatureWithin_def γ I)]
  exact (contDiffOn_inv_norm_sq (hγ.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp))
    hγ.isRegularCurveWithin.2).mul (contDiffOn_norm_of_ne_zero
    (contDiffOn_curveNormalAccelWithin hI hγ)
    fun t ht ↦ curveNormalAccelWithin_ne_zero_of_nonDegenerate hγ ht)

/-- The within-interval principal normal `principalNormalWithin γ I` is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_principalNormalWithin : ContDiffOn ℝ ∞ (principalNormalWithin γ I) I := by
  rw [show principalNormalWithin γ I = _ from funext (principalNormalWithin_def γ I)]
  exact contDiffOn_inv_norm_smul (contDiffOn_curveNormalAccelWithin hI hγ)
    fun t ht ↦ curveNormalAccelWithin_ne_zero_of_nonDegenerate hγ ht

/-- The within-interval binormal `curveBinormalWithin γ I` is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_curveBinormalWithin : ContDiffOn ℝ ∞ (curveBinormalWithin γ I) I := by
  rw [show curveBinormalWithin γ I = _ from funext (curveBinormalWithin_def γ I)]
  exact contDiffOn_cross3 (contDiffOn_curveTangentWithin hI hγ)
    (contDiffOn_principalNormalWithin hI hγ)

/-- The within-interval Frenet torsion `frenetTorsionWithin γ I` is `ContDiffOn ℝ ∞` on `I`. -/
theorem contDiffOn_frenetTorsionWithin : ContDiffOn ℝ ∞ (frenetTorsionWithin γ I) I := by
  have hd1 := hγ.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  have hB' := (contDiffOn_curveBinormalWithin hI hγ).derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  rw [show frenetTorsionWithin γ I = _ from funext (frenetTorsionWithin_def γ I)]
  exact ((contDiffOn_norm_of_ne_zero hd1 hγ.isRegularCurveWithin.2).inv
    fun t ht ↦ norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 t ht)).neg.mul
    (hB'.inner ℝ (contDiffOn_principalNormalWithin hI hγ))

/-- **First Frenet–Serret equation on an interval** (`HasDerivWithinAt` form). -/
theorem hasDerivWithinAt_curveTangentWithin {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (curveTangentWithin γ I)
      ((‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t) • principalNormalWithin γ I t) I t := by
  have hd1 := hγ.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  have hraw : HasDerivWithinAt (curveTangentWithin γ I)
      (‖derivWithin γ I t‖⁻¹ • curveNormalAccelWithin γ I t) I t := by
    rw [show curveTangentWithin γ I = _ from funext (curveTangentWithin_def γ I),
      curveNormalAccelWithin_def]
    exact hasDerivWithinAt_inv_norm_smul ((hd1.differentiableOn (by simp)) t ht).hasDerivWithinAt
      (hγ.isRegularCurveWithin.2 t ht)
  refine hraw.congr_deriv ?_
  have hn0 := norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 t ht)
  have ha0 := norm_ne_zero_iff.mpr (curveNormalAccelWithin_ne_zero_of_nonDegenerate hγ ht)
  rw [frenetCurvatureWithin_def, principalNormalWithin_def, smul_smul]; congr 1
  field_simp [hn0, ha0]

/-- **First Frenet–Serret equation on an interval** (`derivWithin` form). -/
theorem derivWithin_curveTangentWithin {t : ℝ} (ht : t ∈ I) :
    derivWithin (curveTangentWithin γ I) I t =
      (‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t) • principalNormalWithin γ I t :=
  (hasDerivWithinAt_curveTangentWithin hI hγ ht).derivWithin (hI.uniqueDiffOn t ht)

/-- **Third Frenet–Serret equation on an interval** (`HasDerivWithinAt` form). -/
theorem hasDerivWithinAt_curveBinormalWithin {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (curveBinormalWithin γ I)
      (-(‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) • principalNormalWithin γ I t) I t := by
  have hB_has := (((contDiffOn_curveBinormalWithin hI hγ).differentiableOn (by simp))
    t ht).hasDerivWithinAt
  have hBB' := inner_derivWithin_eq_zero_of_norm_eq_one (hI.uniqueDiffOn t ht) hB_has
    (fun s hs ↦ (isRightHandedFrame3_frenetWithin hγ hs).norm_b) ht
  have hTB' : ⟪derivWithin (curveBinormalWithin γ I) I t, curveTangentWithin γ I t⟫ = 0 := by
    have h1 := eq_of_hasDerivWithinAt (hI.uniqueDiffOn t ht)
      ((hasDerivWithinAt_curveTangentWithin hI hγ ht).inner ℝ hB_has)
      ((hasDerivWithinAt_const t I (0 : ℝ)).congr
        (fun s _ ↦ inner_curveTangentWithin_curveBinormalWithin γ I s)
        (inner_curveTangentWithin_curveBinormalWithin γ I t))
    rw [real_inner_smul_left, inner_principalNormalWithin_curveBinormalWithin, mul_zero,
      add_zero, real_inner_comm] at h1; exact h1
  have hτ : ‖derivWithin γ I t‖ * frenetTorsionWithin γ I t =
      -⟪derivWithin (curveBinormalWithin γ I) I t, principalNormalWithin γ I t⟫ := by
    rw [frenetTorsionWithin_def]; field_simp [norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 t ht)]
  exact hB_has.congr_deriv ((isRightHandedFrame3_frenetWithin hγ ht).db_eq_neg_tau_smul_n
    hTB' hBB' hτ)

/-- **Third Frenet–Serret equation on an interval** (`derivWithin` form). -/
theorem derivWithin_curveBinormalWithin {t : ℝ} (ht : t ∈ I) :
    derivWithin (curveBinormalWithin γ I) I t =
      -(‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) • principalNormalWithin γ I t :=
  (hasDerivWithinAt_curveBinormalWithin hI hγ ht).derivWithin (hI.uniqueDiffOn t ht)

/-- **Second Frenet–Serret equation on an interval** (`HasDerivWithinAt` form). -/
theorem hasDerivWithinAt_principalNormalWithin {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (principalNormalWithin γ I)
      (-(‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t) • curveTangentWithin γ I t +
        (‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) • curveBinormalWithin γ I t) I t := by
  have heq : EqOn (fun s ↦ cross3 (curveBinormalWithin γ I s) (curveTangentWithin γ I s))
      (principalNormalWithin γ I) I :=
    fun s hs ↦ (isRightHandedFrame3_frenetWithin hγ hs).cross3_b_t
  exact ((hasDerivWithinAt_cross3 (hasDerivWithinAt_curveBinormalWithin hI hγ ht)
    (hasDerivWithinAt_curveTangentWithin hI hγ ht)).congr heq.symm (heq ht).symm).congr_deriv
    ((isRightHandedFrame3_frenetWithin hγ ht).dn_eq_neg_kappa_smul_t_add_tau_smul_b
      (κ := ‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t)
      (τ := ‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) rfl rfl rfl)

/-- **Second Frenet–Serret equation on an interval** (`derivWithin` form). -/
theorem derivWithin_principalNormalWithin {t : ℝ} (ht : t ∈ I) :
    derivWithin (principalNormalWithin γ I) I t =
      -(‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t) • curveTangentWithin γ I t +
        (‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) • curveBinormalWithin γ I t :=
  (hasDerivWithinAt_principalNormalWithin hI hγ ht).derivWithin (hI.uniqueDiffOn t ht)

/-- **Arbitrary-speed Frenet–Serret equations on an interval**. -/
theorem frenet_serret_within_equations {t : ℝ} (ht : t ∈ I) :
    derivWithin (curveTangentWithin γ I) I t =
        (‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t) • principalNormalWithin γ I t ∧
      derivWithin (principalNormalWithin γ I) I t =
        -(‖derivWithin γ I t‖ * frenetCurvatureWithin γ I t) • curveTangentWithin γ I t +
          (‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) • curveBinormalWithin γ I t ∧
      derivWithin (curveBinormalWithin γ I) I t =
        -(‖derivWithin γ I t‖ * frenetTorsionWithin γ I t) • principalNormalWithin γ I t :=
  ⟨derivWithin_curveTangentWithin hI hγ ht, derivWithin_principalNormalWithin hI hγ ht,
    derivWithin_curveBinormalWithin hI hγ ht⟩

/-- **Scalar triple product formula for within-interval torsion**:
`frenetTorsionWithin γ I t = [γ'(t), γ''(t), γ'''(t)] / ‖γ'(t) × γ''(t)‖²`. -/
theorem frenetTorsionWithin_eq_tripleProduct3_div {t : ℝ} (ht : t ∈ I) :
    frenetTorsionWithin γ I t =
      tripleProduct3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)
          (derivWithin (derivWithin (derivWithin γ I) I) I t) /
        ‖cross3 (derivWithin γ I t) (derivWithin (derivWithin γ I) I t)‖ ^ 2 := by
  have hd1 := hγ.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  have hd2 := hd1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  let v : ℝ → ℝ := fun s ↦ ‖derivWithin γ I s‖
  let a : ℝ → ℝ := fun s ↦ ⟪derivWithin (derivWithin γ I) I s, curveTangentWithin γ I s⟫
  let b : ℝ → ℝ := fun s ↦ v s ^ 2 * frenetCurvatureWithin γ I s
  have ha_cd : ContDiffOn ℝ ∞ a I := hd2.inner ℝ (contDiffOn_curveTangentWithin hI hγ)
  have hb_cd : ContDiffOn ℝ ∞ b I :=
    ((contDiffOn_norm_of_ne_zero hd1 hγ.isRegularCurveWithin.2).pow 2).mul
      (contDiffOn_frenetCurvatureWithin hI hγ)
  have hγ1_eq : derivWithin γ I t = v t • curveTangentWithin γ I t := by
    dsimp only [v]; rw [curveTangentWithin_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 t ht)), one_smul]
  have hsum := (((ha_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt.smul
    (hasDerivWithinAt_curveTangentWithin hI hγ ht)).add
    (((hb_cd.differentiableOn (by simp)) t ht).hasDerivWithinAt.smul
      (hasDerivWithinAt_principalNormalWithin hI hγ ht))
  have huniq := eq_of_hasDerivWithinAt (hI.uniqueDiffOn t ht)
    (((hd2.differentiableOn (by simp)) t ht).hasDerivWithinAt) (hsum.congr
      (fun s hs ↦ derivWithin2_eq_tan_add_normal hγ hs) (derivWithin2_eq_tan_add_normal hγ ht))
  have hγ3_eq : derivWithin (derivWithin (derivWithin γ I) I) I t =
      (derivWithin a I t - b t * (v t * frenetCurvatureWithin γ I t)) • curveTangentWithin γ I t +
        (a t * (v t * frenetCurvatureWithin γ I t) + derivWithin b I t) •
          principalNormalWithin γ I t +
        (v t ^ 3 * frenetCurvatureWithin γ I t * frenetTorsionWithin γ I t) •
          curveBinormalWithin γ I t := by
    rw [huniq]; dsimp only [b, v]; simp only [smul_add, neg_smul, smul_neg, smul_smul]; module
  rw [hγ1_eq, derivWithin2_eq_tan_add_normal hγ ht, hγ3_eq]; dsimp only [v, a, b]
  exact ((isRightHandedFrame3_frenetWithin hγ ht).torsion_eq_tripleProduct3_div_norm_cross3_sq
    (norm_ne_zero_iff.mpr (hγ.isRegularCurveWithin.2 t ht)) (frenetCurvatureWithin_pos hγ ht).ne'
    (a t) (frenetTorsionWithin γ I t) _ _).symm

/-- **Unit-speed Frenet–Serret equations on an interval** (`HasDerivWithinAt` form). -/
theorem hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn (hunit : IsUnitSpeedOn I γ)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivWithinAt (curveTangentWithin γ I)
        (frenetCurvatureWithin γ I s • principalNormalWithin γ I s) I s ∧
      HasDerivWithinAt (principalNormalWithin γ I)
        (-frenetCurvatureWithin γ I s • curveTangentWithin γ I s +
          frenetTorsionWithin γ I s • curveBinormalWithin γ I s) I s ∧
      HasDerivWithinAt (curveBinormalWithin γ I)
        (-frenetTorsionWithin γ I s • principalNormalWithin γ I s) I s := by
  have h1 := hasDerivWithinAt_curveTangentWithin hI hγ hs
  have h2 := hasDerivWithinAt_principalNormalWithin hI hγ hs
  have h3 := hasDerivWithinAt_curveBinormalWithin hI hγ hs
  rw [hunit s hs, one_mul] at h1 h2 h3
  exact ⟨h1, by simpa [neg_smul] using h2, by simpa [neg_smul] using h3⟩

/-- **Unit-speed Frenet–Serret equations on an interval** (`derivWithin` form). -/
theorem frenet_serret_within_equations_of_isUnitSpeedOn (hunit : IsUnitSpeedOn I γ)
    {s : ℝ} (hs : s ∈ I) :
    derivWithin (curveTangentWithin γ I) I s =
        frenetCurvatureWithin γ I s • principalNormalWithin γ I s ∧
      derivWithin (principalNormalWithin γ I) I s =
        -frenetCurvatureWithin γ I s • curveTangentWithin γ I s +
          frenetTorsionWithin γ I s • curveBinormalWithin γ I s ∧
      derivWithin (curveBinormalWithin γ I) I s =
        -frenetTorsionWithin γ I s • principalNormalWithin γ I s :=
  have h := hasDerivWithinAt_frenet_serret_within_of_isUnitSpeedOn hI hγ hunit hs
  ⟨h.1.derivWithin (hI.uniqueDiffOn s hs), h.2.1.derivWithin (hI.uniqueDiffOn s hs),
    h.2.2.derivWithin (hI.uniqueDiffOn s hs)⟩
end NonDegenerateFrenet

section UnitSpeedInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Set ℝ} {γ : ℝ → E}
/-- For a unit-speed curve on `I`, `curveTangentWithin γ I s = derivWithin γ I s` on `I`. -/
theorem curveTangentWithin_of_isUnitSpeedOn (hunit : IsUnitSpeedOn I γ) {s : ℝ} (hs : s ∈ I) :
    curveTangentWithin γ I s = derivWithin γ I s := by
  rw [curveTangentWithin_def, hunit s hs, inv_one, one_smul]

/-- For a `C^∞` unit-speed curve on `I`, `γ''(s)` is orthogonal to `γ'(s)` on `I`. -/
theorem inner_derivWithin_derivWithin_of_isUnitSpeedOn (hI : IsNontrivialInterval I)
    (hγ : ContDiffOn ℝ ∞ γ I) (hunit : IsUnitSpeedOn I γ) {s : ℝ} (hs : s ∈ I) :
    ⟪derivWithin (derivWithin γ I) I s, derivWithin γ I s⟫ = 0 :=
  inner_derivWithin_eq_zero_of_norm_eq_one (hI.uniqueDiffOn s hs)
    (((hγ.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).differentiableOn
      (by simp)) s hs).hasDerivWithinAt hunit hs

/-- For a `C^∞` unit-speed curve on `I`, `curveNormalAccelWithin γ I s = γ''(s)`. -/
theorem curveNormalAccelWithin_of_isUnitSpeedOn (hI : IsNontrivialInterval I)
    (hγ : ContDiffOn ℝ ∞ γ I) (hunit : IsUnitSpeedOn I γ) {s : ℝ} (hs : s ∈ I) :
    curveNormalAccelWithin γ I s = derivWithin (derivWithin γ I) I s := by
  simp [curveNormalAccelWithin_def, inner_derivWithin_derivWithin_of_isUnitSpeedOn hI hγ hunit hs]

/-- For a `C^∞` unit-speed curve on `I`, `frenetCurvatureWithin γ I s = ‖γ''(s)‖`. -/
theorem frenetCurvatureWithin_of_isUnitSpeedOn (hI : IsNontrivialInterval I)
    (hγ : ContDiffOn ℝ ∞ γ I) (hunit : IsUnitSpeedOn I γ) {s : ℝ} (hs : s ∈ I) :
    frenetCurvatureWithin γ I s = ‖derivWithin (derivWithin γ I) I s‖ := by
  rw [frenetCurvatureWithin_def, curveNormalAccelWithin_of_isUnitSpeedOn hI hγ hunit hs,
    hunit s hs, one_pow, inv_one, one_mul]
end UnitSpeedInnerProduct

end IntervalFrenetSpace

/-! ### 3. Smooth Angle Lifting, Sign Rigidity, and Space-Curve Witnesses -/

section AngleLiftingAndRigidity
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Sign rigidity on connected sets**: if `u, v : ℝ → E` are continuous on a connected set `I`
with `‖u t‖ = 1` and `u t = v t ∨ u t = -v t` for all `t ∈ I`, then either `u = v` or `u = -v` on
`I`. -/
theorem eq_or_neg_const_on_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsConnected I) {u v : ℝ → E} (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (hu_norm : ∀ t ∈ I, ‖u t‖ = 1) (hpm : ∀ t ∈ I, u t = v t ∨ u t = -v t) :
    (∀ t ∈ I, u t = v t) ∨ (∀ t ∈ I, u t = -v t) := by
  have hpre : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI.isPreconnected
  have hne : Nonempty I := hI.nonempty.to_subtype
  let A : Set I := {x : I | u x = v x}; let B : Set I := {x : I | u x = -v x}
  have hA_cl : IsClosed A := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hu)
    (continuousOn_iff_continuous_domRestrict.mp hv)
  have hB_cl : IsClosed B := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hu)
    (continuousOn_iff_continuous_domRestrict.mp hv.neg)
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
    change u x = v x at hxA; change u x = -v x at hxB
    have h2 : (2 : ℝ) • u x = 0 := by rw [two_smul]; nth_rw 1 [hxA]; rw [hxB, add_neg_cancel]
    have hu0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hn := hu_norm x.val x.property; rw [hu0, norm_zero] at hn; norm_num at hn
  have hA_compl : Aᶜ = B := Set.ext fun x ↦ ⟨fun hx ↦ ((hpm x.val x.property).resolve_left hx),
    fun hx hA ↦ Set.disjoint_left.mp hAB_disj hA hx⟩
  rcases isClopen_iff.mp ⟨hA_cl, isClosed_compl_iff.mp (hA_compl ▸ hB_cl)⟩ with hA | hA
  · exact Or.inr fun t ht ↦ by change (⟨t, ht⟩ : I) ∈ B; rw [← hA_compl, hA]; simp
  · exact Or.inl fun t ht ↦ by change (⟨t, ht⟩ : I) ∈ A; rw [hA]; trivial

private lemma exists_angle_at_point {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ₀ : ℝ, Real.cos θ₀ = a ∧ Real.sin θ₀ = b := by
  have ha_lo : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha_hi : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsqrt : √(1 - a ^ 2) = |b| := by rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 b with hb | hb
  · exact ⟨Real.arccos a, Real.cos_arccos ha_lo ha_hi,
      by rw [Real.sin_arccos, hsqrt, abs_of_nonneg hb]⟩
  · exact ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha_lo ha_hi],
      by rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_nonpos hb, neg_neg]⟩

/-- **Smooth angle lifting on nontrivial intervals**: if `u, v : ℝ → ℝ` are `ContDiffOn ℝ ∞` on a
nontrivial interval `I` with `u t ^ 2 + v t ^ 2 = 1` on `I`, then there exists `θ : ℝ → ℝ` with
`ContDiffOn ℝ ∞ θ I` and `u t = cos (θ t)` and `v t = sin (θ t)` for all `t ∈ I`. -/
theorem exists_smooth_angle_on_interval {I : Set ℝ} (hI : IsNontrivialInterval I)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u I) (hv : ContDiffOn ℝ ∞ v I)
    (huv : ∀ t ∈ I, u t ^ 2 + v t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧ ∀ t ∈ I, u t = Real.cos (θ t) ∧ v t = Real.sin (θ t) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty; obtain ⟨θ₀, hcos₀, hsin₀⟩ := exists_angle_at_point (huv t₀ ht₀)
  let u' := derivWithin u I; let v' := derivWithin v I
  let α : ℝ → ℝ := fun t ↦ u t * v' t - v t * u' t
  have hα : ContDiffOn ℝ ∞ α I := (hu.mul (hv.derivWithin (m := ∞) hI.uniqueDiffOn (by simp))).sub
    (hv.mul (hu.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)))
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, α s
  have hu_d : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t :=
    fun t ht ↦ ((hu.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hv_d : ∀ t ∈ I, HasDerivWithinAt v (v' t) I t :=
    fun t ht ↦ ((hv.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hperp : ∀ t ∈ I, u t * u' t + v t * v' t = 0 := fun t ht ↦ by
    have hsum := eq_of_hasDerivWithinAt (hI.uniqueDiffOn t ht) (((hu_d t ht).pow 2).add
      ((hv_d t ht).pow 2)) ((hasDerivWithinAt_const t I (1 : ℝ)).congr huv (huv t ht))
    norm_num at hsum; linarith
  have hcs : ∀ t ∈ I, HasDerivWithinAt (fun r ↦ Real.cos (θ r)) (-Real.sin (θ t) * α t) I t ∧
      HasDerivWithinAt (fun r ↦ Real.sin (θ r)) (Real.cos (θ t) * α t) I t := fun t ht ↦
    ⟨(Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_intervalIntegral hI hα.continuousOn ht₀ ht).const_add θ₀),
     (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_intervalIntegral hI hα.continuousOn ht₀ ht).const_add θ₀)⟩
  let c : ℝ → ℝ := fun t ↦ u t * Real.cos (θ t) + v t * Real.sin (θ t)
  let s : ℝ → ℝ := fun t ↦ v t * Real.cos (θ t) - u t * Real.sin (θ t)
  have hc_d : ∀ t ∈ I, HasDerivWithinAt c 0 I t := fun t ht ↦ by
    refine (((hu_d t ht).mul (hcs t ht).1).add ((hv_d t ht).mul (hcs t ht).2)).congr_deriv ?_
    dsimp only [Function.comp_def, α]; linear_combination -(u' t * Real.cos (θ t) +
      v' t * Real.sin (θ t)) * huv t ht + (u t * Real.cos (θ t) + v t * Real.sin (θ t)) * hperp t ht
  have hs_d : ∀ t ∈ I, HasDerivWithinAt s 0 I t := fun t ht ↦ by
    refine (((hv_d t ht).mul (hcs t ht).1).sub ((hu_d t ht).mul (hcs t ht).2)).congr_deriv ?_
    dsimp only [Function.comp_def, α]; linear_combination -(v' t * Real.cos (θ t) -
      u' t * Real.sin (θ t)) * huv t ht + (v t * Real.cos (θ t) - u t * Real.sin (θ t)) * hperp t ht
  refine ⟨θ, contDiffOn_const.add (contDiffOn_intervalIntegral hI hα ht₀), fun t ht ↦ ?_⟩
  have hct : c t = 1 := (eq_const_of_hasDerivWithinAt_zero hI hc_d ht ht₀).trans
    (by dsimp only [c, θ]; simp [hcos₀, hsin₀]; linear_combination huv t₀ ht₀)
  have hst : s t = 0 := (eq_const_of_hasDerivWithinAt_zero hI hs_d ht ht₀).trans
    (by dsimp only [s, θ]; simp [hcos₀, hsin₀]; ring)
  dsimp only [c, s] at hct hst
  constructor <;> [linear_combination Real.cos (θ t) * hct - Real.sin (θ t) * hst -
    u t * Real.cos_sq_add_sin_sq (θ t);
    linear_combination Real.sin (θ t) * hct + Real.cos (θ t) * hst -
    v t * Real.cos_sq_add_sin_sq (θ t)]

/-- **Smooth $SO(2)$ frame rotation lifting on intervals**: given two `ContDiffOn ℝ ∞`
right-handed frames `(e₁, e₂, e₃)` and `(f₁, f₂, f₃)` on `I` with `e₃ t = f₃ t` for all `t ∈ I`,
there exists a `ContDiffOn ℝ ∞` angle `θ : ℝ → ℝ` on `I` rotating `(e₁, e₂)` onto `(f₁, f₂)`. -/
theorem exists_smooth_frame_rotation_on_interval {I : Set ℝ} (hI : IsNontrivialInterval I)
    {e₁ e₂ e₃ f₁ f₂ f₃ : ℝ → ℝ³} (he₁ : ContDiffOn ℝ ∞ e₁ I) (he₂ : ContDiffOn ℝ ∞ e₂ I)
    (hf₁ : ContDiffOn ℝ ∞ f₁ I) (he : ∀ t ∈ I, IsRightHandedFrame3 (e₁ t) (e₂ t) (e₃ t))
    (hf : ∀ t ∈ I, IsRightHandedFrame3 (f₁ t) (f₂ t) (f₃ t)) (he₃f₃ : ∀ t ∈ I, e₃ t = f₃ t) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧ ∀ t ∈ I,
      f₁ t = Real.cos (θ t) • e₁ t - Real.sin (θ t) • e₂ t ∧
        f₂ t = Real.sin (θ t) • e₁ t + Real.cos (θ t) • e₂ t := by
  let u : ℝ → ℝ := fun t ↦ ⟪e₁ t, f₁ t⟫; let v : ℝ → ℝ := fun t ↦ -⟪e₂ t, f₁ t⟫
  have hexp : ∀ t ∈ I, f₁ t = u t • e₁ t - v t • e₂ t := fun t ht ↦ by
    have h3 : ⟪e₃ t, f₁ t⟫ = 0 := by rw [he₃f₃ t ht, real_inner_comm, (hf t ht).inner_t_b]
    have hcoord := (he t ht).eq_inner_smul_add (f₁ t)
    rw [h3, zero_smul, add_zero] at hcoord; simpa [u, v, sub_eq_add_neg, neg_smul] using hcoord
  have huv : ∀ t ∈ I, u t ^ 2 + v t ^ 2 = 1 := fun t ht ↦ by
    have het := he t ht; have h1 : ‖f₁ t‖ ^ 2 = 1 := by rw [(hf t ht).norm_t, one_pow]
    rw [← real_inner_self_eq_norm_sq, hexp t ht] at h1
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      het.inner_t_t, het.inner_n_n, het.inner_t_n, het.inner_n_t] at h1; linarith
  obtain ⟨θ, hθ, hθ_eq⟩ :=
    exists_smooth_angle_on_interval hI (he₁.inner ℝ hf₁) (he₂.inner ℝ hf₁).neg huv
  refine ⟨θ, hθ, fun t ht ↦ ?_⟩; obtain ⟨hcos, hsin⟩ := hθ_eq t ht
  have hf₁t : f₁ t = Real.cos (θ t) • e₁ t - Real.sin (θ t) • e₂ t := by
    dsimp only [u, v] at hexp; rw [hexp t ht, hcos, hsin]
  refine ⟨hf₁t, ?_⟩; have het := he t ht
  calc f₂ t = cross3 (f₃ t) (f₁ t) := (hf t ht).cross3_b_t.symm
    _ = cross3 (e₃ t) (Real.cos (θ t) • e₁ t - Real.sin (θ t) • e₂ t) := by rw [← he₃f₃ t ht, hf₁t]
    _ = Real.cos (θ t) • e₂ t - Real.sin (θ t) • (-e₁ t) := by
        rw [cross3_sub_right, cross3_smul_right, cross3_smul_right, het.cross3_b_t, het.cross3_b_n]
    _ = Real.sin (θ t) • e₁ t + Real.cos (θ t) • e₂ t := by rw [smul_neg, sub_neg_eq_add, add_comm]

/-! #### Positive and Negative Witnesses -/

/-- For every `r > 0` and `h : ℝ`, `circularHelix r h` is non-degenerate on `Set.univ`. -/
theorem isNonDegenerateCurveOn_circularHelix {r : ℝ} (hr : 0 < r) (h : ℝ) :
    IsNonDegenerateCurveOn univ (circularHelix r h) := by
  refine ⟨(contDiff_circularHelix r h).contDiffOn, fun t _ ↦ ?_⟩
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (show 0 < frenetCurvature (circularHelix r h) t
    by rw [frenetCurvature_circularHelix hr]; positivity)
  simpa [derivWithin_univ, cross3_def] using
    (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc

/-- Concrete positive witness: `circularHelix 1 1` is non-degenerate on `Set.univ`. -/
theorem isNonDegenerateCurveOn_circularHelix_one_one :
    IsNonDegenerateCurveOn univ (circularHelix 1 1) :=
  isNonDegenerateCurveOn_circularHelix zero_lt_one 1

/-- Negative witness: no constant curve on a nonempty set `I` is regular on `I`. -/
theorem not_isRegularCurveWithin_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.Nonempty) (x : E) : ¬ IsRegularCurveWithin I (fun _ ↦ x) := fun hreg ↦ by
  obtain ⟨t, ht⟩ := hI; exact hreg.2 t ht (by simp)

/-- Negative witness: no constant space curve on a nonempty set `I` is non-degenerate on `I`. -/
theorem not_isNonDegenerateCurveOn_const {I : Set ℝ} (hI : I.Nonempty) (x : ℝ³) :
    ¬ IsNonDegenerateCurveOn I (fun _ ↦ x) := fun hnd ↦
  not_isRegularCurveWithin_const hI x hnd.isRegularCurveWithin

/-- Negative witness: no constant curve on a nonempty set `I` has unit speed on `I`. -/
theorem not_isUnitSpeedOn_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.Nonempty) (x : E) : ¬ IsUnitSpeedOn I (fun _ ↦ x) := fun hunit ↦ by
  obtain ⟨t, ht⟩ := hI; have h1 := hunit t ht
  rw [show derivWithin (fun _ : ℝ ↦ x) I t = 0 by simp, norm_zero] at h1; norm_num at h1
end AngleLiftingAndRigidity
end InnerProductGeometry
