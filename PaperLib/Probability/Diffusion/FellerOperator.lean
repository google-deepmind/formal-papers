module

public import PaperLib.Probability.Diffusion.ScaleSpeed
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Feller Generalized Second-Order Differential Operator $D_v D_u$ and Iterated Potentials

This module develops Feller's generalized second-order differential operator $D_v D_u$ associated
with a pair of scale and speed `StieltjesFunction ℝ`s $(u, v)$, its classical smooth bridges,
iterated Feller potentials, quadratic lower bounds, and compact-support cutoff localization:

1. **Generalized Feller operator $D_v D_u$ (`HasFellerGen`)**: right-continuous $u$-derivative $D$
   with $D(b) - D(a) = \int_{(a,b]} h\,\mathrm{d}v$ and $f(b) - f(a) = \int_{(a,b]} D\,\mathrm{d}u$,
   linearity, scale harmonicity, and continuity under continuous $u$.
2. **Smooth classical bridges**: `stieltjesOfContinuousNonneg` for
   $x \mapsto \int_0^x w(y)\,\mathrm{d}y$, equivalence of `HasFellerGen id (2 • id)` with
   $\frac{1}{2} f'' = h$, Landau–Kolmogorov `HasFellerGen.isContDiffTwoBounded_of_bdd`, and
   `hasFellerGen_smoothVolume`.
3. **Feller potential $\Psi$ and iterated potentials $\Psi_n$**: `fellerPotential`,
   `fellerPotential_ge_half_sq`, and `fellerIteratedPotential` ($D_v D_u \Psi_{n+1} = \Psi_n$).
4. **Compact-support cutoff localization & witnesses**: `exists_bounded_hasFellerGen_eqOn` and
   positive/negative witnesses (`hasFellerGen_fellerPotential_id_two_id`,
   `hasFellerGen_sin_id_two_id`, `not_hasFellerGen_abs_id_two_id`).

## Main declarations

* `ProbabilityTheory.HasFellerGen`, `ProbabilityTheory.stieltjesOfContinuousNonneg`,
  `ProbabilityTheory.hasFellerGen_id_two_id_iff`,
  `ProbabilityTheory.HasFellerGen.isContDiffTwoBounded_of_bdd`,
  `ProbabilityTheory.hasFellerGen_smoothVolume`.
* `ProbabilityTheory.fellerPotential`, `ProbabilityTheory.fellerPotential_ge_half_sq`,
  `ProbabilityTheory.fellerIteratedPotential`,
  `ProbabilityTheory.hasFellerGen_fellerIteratedPotential_succ`.
* `ProbabilityTheory.exists_bounded_hasFellerGen_eqOn`,
  `ProbabilityTheory.hasFellerGen_fellerPotential_id_two_id`,
  `ProbabilityTheory.hasFellerGen_sin_id_two_id`,
  `ProbabilityTheory.not_hasFellerGen_abs_id_two_id`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal

namespace ProbabilityTheory

section StieltjesHelpers

private lemma stieltjes_measure_Ioc_ne_top (w : StieltjesFunction ℝ) (a b : ℝ) :
    w.measure (Ioc a b) ≠ ⊤ := by simp [StieltjesFunction.measure_Ioc]

private lemma isFiniteMeasure_stieltjes_Ioc (w : StieltjesFunction ℝ) (a b : ℝ) :
    IsFiniteMeasure (w.measure.restrict (Ioc a b)) := ⟨by simp [StieltjesFunction.measure_Ioc]⟩

private lemma integral_const_stieltjes_Ioc (w : StieltjesFunction ℝ) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) : ∫ _ in Ioc a b, c ∂w.measure = (w b - w a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (w.mono hab))]

private lemma integrableOn_Ioc_of_continuous (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (a b : ℝ) : IntegrableOn g (Ioc a b) w.measure :=
  (hg.continuousOn.integrableOn_Icc (μ := w.measure)).mono_set Ioc_subset_Icc_self

private lemma integrableOn_Ioc_of_meas_bdd (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hmeas : Measurable g) (a b M : ℝ) (hM : ∀ x ∈ Ioc a b, |g x| ≤ M) :
    IntegrableOn g (Ioc a b) w.measure := by
  have := isFiniteMeasure_stieltjes_Ioc w a b
  refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hM x hx

private lemma integrableOn_Ioc_of_monotone (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Monotone g) (a b : ℝ) : IntegrableOn g (Ioc a b) w.measure :=
  integrableOn_Ioc_of_meas_bdd w hg.measurable a b (max |g a| |g b|) fun _ hx ↦
    abs_le.mpr ⟨by linarith [hg hx.1.le, neg_abs_le (g a), le_max_left |g a| |g b|],
      by linarith [hg hx.2, le_abs_self (g b), le_max_right |g a| |g b|]⟩

private lemma stieltjes_integral_Ioc_add (w : StieltjesFunction ℝ) {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hg1 : IntegrableOn g (Ioc a b) w.measure)
    (hg2 : IntegrableOn g (Ioc b c) w.measure) :
    (∫ x in Ioc a b, g x ∂w.measure) + ∫ x in Ioc b c, g x ∂w.measure =
      ∫ x in Ioc a c, g x ∂w.measure := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg1 hg2,
    Ioc_union_Ioc_eq_Ioc hab hbc]

private noncomputable def signedStieltjesIntegral (w : StieltjesFunction ℝ) (g : ℝ → ℝ)
    (x₀ y : ℝ) : ℝ :=
  if x₀ ≤ y then ∫ z in Ioc x₀ y, g z ∂w.measure else -(∫ z in Ioc y x₀, g z ∂w.measure)

private lemma signedStieltjesIntegral_sub (w : StieltjesFunction ℝ) {g : ℝ → ℝ} (x₀ : ℝ)
    (hg : ∀ c d, IntegrableOn g (Ioc c d) w.measure) {a b : ℝ} (hab : a ≤ b) :
    signedStieltjesIntegral w g x₀ b - signedStieltjesIntegral w g x₀ a =
      ∫ z in Ioc a b, g z ∂w.measure := by
  dsimp only [signedStieltjesIntegral]; split_ifs with hb ha ha
  · linarith [stieltjes_integral_Ioc_add w ha hab (hg x₀ a) (hg a b)]
  · push Not at ha; linarith [stieltjes_integral_Ioc_add w ha.le hb (hg a x₀) (hg x₀ b)]
  · exfalso; exact hb (ha.trans hab)
  · push Not at ha hb; linarith [stieltjes_integral_Ioc_add w hab hb.le (hg a b) (hg b x₀)]

private lemma signedStieltjesIntegral_mono (w : StieltjesFunction ℝ) {g : ℝ → ℝ} (x₀ : ℝ)
    (hg : ∀ c d, IntegrableOn g (Ioc c d) w.measure) (hgnn : ∀ z, 0 ≤ g z) :
    Monotone (signedStieltjesIntegral w g x₀) := fun a b hab ↦ by
  have hnn := setIntegral_nonneg (μ := w.measure) (s := Ioc a b) measurableSet_Ioc fun z _ ↦ hgnn z
  linarith [signedStieltjesIntegral_sub w x₀ hg hab]

private lemma stieltjes_integral_const_bound (w : StieltjesFunction ℝ) {g : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hg : IntegrableOn g (Ioc a b) w.measure) (hM : ∀ x ∈ Ioc a b, |g x| ≤ M) :
    |∫ x in Ioc a b, g x ∂w.measure| ≤ M * (w b - w a) :=
  abs_integral_le_integral_abs.trans <|
    (setIntegral_mono_on hg.abs (integrableOn_const (stieltjes_measure_Ioc_ne_top w a b))
      measurableSet_Ioc hM).trans_eq (by rw [integral_const_stieltjes_Ioc w hab]; ring)

private lemma stieltjes_measure_le_restrict_Ioc (u : StieltjesFunction ℝ) {c d b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ y₁ y₂, y₁ ∈ Icc c d → y₂ ∈ Icc c d → y₁ ≤ y₂ → b * (y₂ - y₁) ≤ u y₂ - u y₁) :
    (ENNReal.ofReal b • (volume : Measure ℝ)).restrict (Ioc c d) ≤
      u.measure.restrict (Ioc c d) := by
  by_cases hcd : c ≤ d
  · let cl : ℝ → ℝ := fun t ↦ min (max t c) d
    have hcm : Monotone cl := fun _ _ h ↦ min_le_min_right d (max_le_max_right c h)
    have hcc : Continuous cl := (continuous_id.max continuous_const).min continuous_const
    let δ : StieltjesFunction ℝ :=
      { toFun := fun x ↦ u (cl x) - b * cl x
        mono' := fun x₁ x₂ hx ↦ by
          have hm : ∀ t, cl t ∈ Icc c d := fun t ↦ ⟨le_min (le_max_right t c) hcd, min_le_right _ _⟩
          linarith [hu (cl x₁) (cl x₂) (hm x₁) (hm x₂) (hcm hx)]
        right_continuous' := fun x ↦
          ((u.right_continuous (cl x)).comp hcc.continuousWithinAt fun _ ht ↦ hcm ht).sub
            (continuous_const.mul hcc).continuousWithinAt }
    have hEq : u.measure.restrict (Ioc c d) =
        (ENNReal.ofReal b • (volume : Measure ℝ)).restrict (Ioc c d) +
          δ.measure.restrict (Ioc c d) := by
      rw [← Measure.restrict_add]; refine Measure.ext_of_Ioc _ _ fun p q _ ↦ ?_
      simp only [Measure.restrict_apply measurableSet_Ioc, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Ioc_inter_Ioc]
      set p' := max p c; set q' := min q d
      by_cases hpq' : p' ≤ q'
      · have hp' : p' ∈ Icc c d := ⟨le_max_right p c, hpq'.trans (min_le_right q d)⟩
        have hq' : q' ∈ Icc c d := ⟨(le_max_right p c).trans hpq', min_le_right q d⟩
        have hδ : δ q' - δ p' = (u q' - u p') - b * (q' - p') := by
          change (u (cl q') - b * cl q') - (u (cl p') - b * cl p') = _; dsimp only [cl]
          rw [max_eq_left hp'.1, min_eq_left hp'.2, max_eq_left hq'.1, min_eq_left hq'.2]; ring
        rw [StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, Real.volume_Ioc,
          ← ENNReal.ofReal_mul hb, hδ, ← ENNReal.ofReal_add (mul_nonneg hb (sub_nonneg.mpr hpq'))
            (sub_nonneg.mpr (hu p' q' hp' hq' hpq'))]; congr 1; ring
      · rw [Ioc_eq_empty (by linarith), measure_empty, measure_empty, measure_empty, mul_zero,
          add_zero]
    rw [hEq]; exact Measure.le_add_right le_rfl
  · rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, Measure.restrict_empty]

private lemma stieltjes_lipschitz_tendsto {w : StieltjesFunction ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    {x M : ℝ} (hM0 : 0 ≤ M) (hw : ContinuousWithinAt w s x)
    (hlip : ∀ y ∈ s, |y - x| < 1 → dist (f y) (f x) ≤ M * dist (w y) (w x)) :
    ContinuousWithinAt f s x := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hw (ε / (M + 1)) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun y hy hd ↦ ?_⟩
  have h1 : |y - x| < 1 := by simpa [Real.dist_eq] using hd.trans_le (min_le_right _ _)
  have hdw : dist (w y) (w x) < ε / (M + 1) := hδ hy (hd.trans_le (min_le_left _ _))
  have hmul : (M + 1) * dist (w y) (w x) < ε :=
    (mul_lt_mul_of_pos_left hdw (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  nlinarith [hlip y hy h1, dist_nonneg (x := w y) (y := w x)]

private lemma stieltjes_id_measure : (StieltjesFunction.id).measure = (volume : Measure ℝ) :=
  Real.volume_eq_stieltjes_id.symm

private lemma stieltjes_two_id_measure :
    ((2 : ℝ≥0) • StieltjesFunction.id).measure = (2 : ℝ≥0) • (volume : Measure ℝ) := by
  rw [StieltjesFunction.measure_smul, stieltjes_id_measure]

end StieltjesHelpers

section FellerOperator

/-- Feller's generalized second-order differential operator relation $D_v D_u f = h$ for a pair of
`StieltjesFunction ℝ`s $(u, v)$: there exists a right-continuous function $D : \mathbb{R} \to
\mathbb{R}$ (the $u$-derivative $D_u f$) such that for all $a \le b$, $h$ is $v$-integrable on
$(a, b]$ with $D(b) - D(a) = \int_{(a, b]} h\,\mathrm{d}v$, and $D$ is $u$-integrable on $(a, b]$
with $f(b) - f(a) = \int_{(a, b]} D\,\mathrm{d}u$. -/
def HasFellerGen (u v : StieltjesFunction ℝ) (f h : ℝ → ℝ) : Prop :=
  ∃ D : ℝ → ℝ, (∀ x, ContinuousWithinAt D (Ici x) x) ∧
    (∀ a b, a ≤ b → IntegrableOn h (Ioc a b) v.measure ∧
      D b - D a = ∫ z in Ioc a b, h z ∂v.measure) ∧
    (∀ a b, a ≤ b → IntegrableOn D (Ioc a b) u.measure ∧
      f b - f a = ∫ y in Ioc a b, D y ∂u.measure)

/-- Definitional unfolding of `ProbabilityTheory.HasFellerGen`. -/
@[simp, grind =] lemma hasFellerGen_iff {u v : StieltjesFunction ℝ} {f h : ℝ → ℝ} :
    HasFellerGen u v f h ↔
      ∃ D : ℝ → ℝ, (∀ x, ContinuousWithinAt D (Ici x) x) ∧
        (∀ a b, a ≤ b → IntegrableOn h (Ioc a b) v.measure ∧
          D b - D a = ∫ z in Ioc a b, h z ∂v.measure) ∧
        (∀ a b, a ≤ b → IntegrableOn D (Ioc a b) u.measure ∧
          f b - f a = ∫ y in Ioc a b, D y ∂u.measure) := Iff.rfl

/-- Every constant function lies in the domain of $D_v D_u$ with $D_v D_u c = 0$. -/
theorem hasFellerGen_const (u v : StieltjesFunction ℝ) (c : ℝ) :
    HasFellerGen u v (fun _ ↦ c) 0 :=
  ⟨0, fun _ ↦ continuousWithinAt_const, fun _ _ _ ↦ ⟨integrableOn_zero, by simp⟩,
    fun _ _ _ ↦ ⟨integrableOn_zero, by simp⟩⟩

/-- The zero function satisfies `HasFellerGen u v 0 0`. -/
theorem hasFellerGen_zero (u v : StieltjesFunction ℝ) : HasFellerGen u v 0 0 :=
  hasFellerGen_const u v 0

/-- The scale function $u$ itself is $D_v D_u$-harmonic: $D_v D_u u = 0$ with $u$-derivative $1$. -/
theorem hasFellerGen_scale (u v : StieltjesFunction ℝ) : HasFellerGen u v u 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ continuousWithinAt_const, fun _ _ _ ↦ ⟨integrableOn_zero, by simp⟩,
    fun a b hab ↦ ⟨integrableOn_const (stieltjes_measure_Ioc_ne_top u a b),
      by rw [integral_const_stieltjes_Ioc u hab, mul_one]⟩⟩

/-- Additivity of `ProbabilityTheory.HasFellerGen`. -/
theorem HasFellerGen.add {u v : StieltjesFunction ℝ} {f₁ f₂ h₁ h₂ : ℝ → ℝ}
    (hf₁ : HasFellerGen u v f₁ h₁) (hf₂ : HasFellerGen u v f₂ h₂) :
    HasFellerGen u v (f₁ + f₂) (h₁ + h₂) := by
  obtain ⟨D₁, hD₁_rc, hD₁_v, hD₁_u⟩ := hf₁; obtain ⟨D₂, hD₂_rc, hD₂_v, hD₂_u⟩ := hf₂
  refine ⟨D₁ + D₂, fun x ↦ (hD₁_rc x).add (hD₂_rc x), fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨hint1, heq1⟩ := hD₁_v a b hab; obtain ⟨hint2, heq2⟩ := hD₂_v a b hab
    exact ⟨hint1.add hint2, by
      rw [Pi.add_apply, Pi.add_apply, show (h₁ + h₂) = fun z ↦ h₁ z + h₂ z from rfl,
        integral_add hint1 hint2, ← heq1, ← heq2]; ring⟩
  · obtain ⟨hint1, heq1⟩ := hD₁_u a b hab; obtain ⟨hint2, heq2⟩ := hD₂_u a b hab
    exact ⟨hint1.add hint2, by
      rw [Pi.add_apply, Pi.add_apply, show (D₁ + D₂) = fun y ↦ D₁ y + D₂ y from rfl,
        integral_add hint1 hint2, ← heq1, ← heq2]; ring⟩

/-- Scalar homogeneity of `ProbabilityTheory.HasFellerGen`. -/
theorem HasFellerGen.smul {u v : StieltjesFunction ℝ} {f h : ℝ → ℝ}
    (hf : HasFellerGen u v f h) (c : ℝ) : HasFellerGen u v (c • f) (c • h) := by
  obtain ⟨D, hD_rc, hD_v, hD_u⟩ := hf
  refine ⟨c • D, fun x ↦ (hD_rc x).const_smul c, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨hint, heq⟩ := hD_v a b hab
    exact ⟨hint.smul c, by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        show (c • h) = fun z ↦ c • h z from rfl, integral_smul, smul_eq_mul, ← heq]; ring⟩
  · obtain ⟨hint, heq⟩ := hD_u a b hab
    exact ⟨hint.smul c, by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        show (c • D) = fun y ↦ c • D y from rfl, integral_smul, smul_eq_mul, ← heq]; ring⟩

/-- Negation homogeneity of `ProbabilityTheory.HasFellerGen`. -/
theorem HasFellerGen.neg {u v : StieltjesFunction ℝ} {f h : ℝ → ℝ}
    (hf : HasFellerGen u v f h) : HasFellerGen u v (-f) (-h) := by
  simpa [neg_one_smul] using hf.smul (-1)

/-- If the scale function $u$ is continuous and `HasFellerGen u v f h` holds, then $f$ is
continuous on $\mathbb{R}$. -/
theorem HasFellerGen.continuous {u v : StieltjesFunction ℝ} {f h : ℝ → ℝ}
    (hf : HasFellerGen u v f h) (hu : Continuous u) : Continuous f := by
  obtain ⟨D, _, hD_v, hD_u⟩ := hf
  rw [continuous_iff_continuousAt]; intro x; rw [← continuousWithinAt_univ]
  obtain ⟨hint_v0, _⟩ := hD_v (x - 1) (x + 1) (by linarith)
  let M : ℝ := |D (x - 1)| + ∫ z in Ioc (x - 1) (x + 1), |h z| ∂v.measure
  have hM : ∀ y ∈ Icc (x - 1) (x + 1), |D y| ≤ M := fun y hy ↦ by
    have hmono := setIntegral_mono_set hint_v0.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hy.2))
    rw [show D y = D (x - 1) + ∫ z in Ioc (x - 1) y, h z ∂v.measure by
      linarith [(hD_v (x - 1) y hy.1).2]]
    linarith [abs_add_le (D (x - 1)) (∫ z in Ioc (x - 1) y, h z ∂v.measure),
      abs_integral_le_integral_abs (f := h) (μ := v.measure.restrict (Ioc (x - 1) y))]
  have hstep : ∀ {p q}, p ≤ q → Ioc p q ⊆ Icc (x - 1) (x + 1) →
      |f q - f p| ≤ M * (u q - u p) := fun {p q} hpq hsub ↦ by
    rw [(hD_u p q hpq).2]
    exact stieltjes_integral_const_bound u hpq (hD_u p q hpq).1 fun t ht ↦ hM t (hsub ht)
  refine stieltjes_lipschitz_tendsto ((abs_nonneg _).trans (hM x ⟨by linarith, by linarith⟩))
    hu.continuousWithinAt fun y _ h1 ↦ ?_
  simp only [Real.dist_eq]; rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (u.mono hxy))]
    exact hstep hxy fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, (abs_lt.mp h1).2]⟩
  · rw [abs_sub_comm, abs_sub_comm (u y) (u x), abs_of_nonneg (sub_nonneg.mpr (u.mono hyx))]
    exact hstep hyx fun t ht ↦ ⟨by linarith [ht.1, (abs_lt.mp h1).1], by linarith [ht.2]⟩

end FellerOperator

section SmoothClassicalBridge

/-- Stieltjes function $x \mapsto \int_0^x w(y)\,\mathrm{d}y$ associated with a continuous
nonnegative density $w : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def stieltjesOfContinuousNonneg (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_nonneg : ∀ x, 0 ≤ w x) : StieltjesFunction ℝ where
  toFun x := ∫ y in (0 : ℝ)..x, w y
  mono' a b hab := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 a)
      (hw_cont.intervalIntegrable (μ := volume) a b)
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun y _ ↦ hw_nonneg y]
  right_continuous' x :=
    ((hw_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt).continuousWithinAt

/-- Definitional evaluation of `ProbabilityTheory.stieltjesOfContinuousNonneg`. -/
lemma stieltjesOfContinuousNonneg_def (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (x : ℝ) :
    stieltjesOfContinuousNonneg w hw_cont hw_nonneg x = ∫ y in (0 : ℝ)..x, w y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.stieltjesOfContinuousNonneg`. -/
@[simp, grind =] lemma stieltjesOfContinuousNonneg_apply (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (x : ℝ) :
    stieltjesOfContinuousNonneg w hw_cont hw_nonneg x = ∫ y in (0 : ℝ)..x, w y := rfl

/-- Continuity of `ProbabilityTheory.stieltjesOfContinuousNonneg`. -/
theorem continuous_stieltjesOfContinuousNonneg (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_nonneg : ∀ x, 0 ≤ w x) :
    Continuous (stieltjesOfContinuousNonneg w hw_cont hw_nonneg) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hw_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

/-- Strict monotonicity of `ProbabilityTheory.stieltjesOfContinuousNonneg` when $w > 0$
everywhere. -/
theorem strictMono_stieltjesOfContinuousNonneg (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) :
    StrictMono (stieltjesOfContinuousNonneg w hw_cont fun x ↦ (hw_pos x).le) :=
  strictMono_of_deriv_pos fun x ↦ by
    have hd : HasDerivAt (stieltjesOfContinuousNonneg w hw_cont fun y ↦ (hw_pos y).le) (w x) x :=
      (hw_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    rw [hd.deriv]; exact hw_pos x

/-- The Stieltjes measure of `ProbabilityTheory.stieltjesOfContinuousNonneg` equals Lebesgue
measure with density `ENNReal.ofReal ∘ w`. -/
theorem stieltjesOfContinuousNonneg_measure_eq_withDensity (w : ℝ → ℝ) (hw_cont : Continuous w)
    (hw_nonneg : ∀ x, 0 ≤ w x) :
    (stieltjesOfContinuousNonneg w hw_cont hw_nonneg).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  rw [StieltjesFunction.measure_Ioc, stieltjesOfContinuousNonneg_apply,
    stieltjesOfContinuousNonneg_apply, withDensity_apply _ measurableSet_Ioc]
  have hsub : (∫ y in (0 : ℝ)..b, w y) - ∫ y in (0 : ℝ)..a, w y = ∫ y in a..b, w y := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 a)
      (hw_cont.intervalIntegrable (μ := volume) a b)]
  rw [hsub, intervalIntegral.integral_of_le hab.le]
  exact ofReal_integral_eq_lintegral_ofReal
    ((hw_cont.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall hw_nonneg)

private lemma hasDerivAt_of_integral_Ioc_volume {F G : ℝ → ℝ} (hG : Continuous G)
    (hFG : ∀ a b, a ≤ b → F b - F a = ∫ x in Ioc a b, G x) (x : ℝ) : HasDerivAt F (G x) x := by
  have hEq : F = fun t ↦ F 0 + ∫ y in (0 : ℝ)..t, G y := funext fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht]; linarith [hFG 0 t ht]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith [hFG t 0 ht]
  rw [hEq]
  exact ((hasDerivAt_const x (F 0)).add (hG.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_deriv
    (zero_add (G x))

/-- Classical Brownian bridge: for a continuous function $h : \mathbb{R} \to \mathbb{R}$,
`HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) f h` holds if and only if
$f \in C^2(\mathbb{R})$ and $\frac{1}{2} f''(x) = h(x)$ for all $x \in \mathbb{R}$. -/
theorem hasFellerGen_id_two_id_iff {f h : ℝ → ℝ} (hh : Continuous h) :
    HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) f h ↔
      ContDiff ℝ 2 f ∧ ∀ x, (1 / 2 : ℝ) * deriv (deriv f) x = h x := by
  constructor
  · rintro ⟨D, _, hD_v, hD_u⟩
    have hDv_vol : ∀ a b, a ≤ b → D b - D a = ∫ z in Ioc a b, (2 * h z) := fun a b hab ↦ by
      have h1 := (hD_v a b hab).2
      rw [stieltjes_two_id_measure, Measure.restrict_smul, integral_smul_nnreal_measure] at h1
      simp only [NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul] at h1
      rw [h1, ← integral_const_mul]
    have hDu_vol : ∀ a b, a ≤ b → f b - f a = ∫ y in Ioc a b, D y := fun a b hab ↦ by
      simpa only [stieltjes_id_measure] using (hD_u a b hab).2
    have hD_deriv := hasDerivAt_of_integral_Ioc_volume (continuous_const.mul hh) hDv_vol
    have hf_deriv := hasDerivAt_of_integral_Ioc_volume
      (continuous_iff_continuousAt.mpr fun x ↦ (hD_deriv x).continuousAt) hDu_vol
    have hdf_eq : deriv f = D := funext fun x ↦ (hf_deriv x).deriv
    have hD_c1 : ContDiff ℝ 1 D := by
      rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hD_deriv x).differentiableAt, by simp, ?_⟩
      rw [show deriv D = fun x ↦ 2 * h x from funext fun x ↦ (hD_deriv x).deriv]
      exact contDiff_zero.mpr (continuous_const.mul hh)
    have hf_c2 : ContDiff ℝ 2 f := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨fun x ↦ (hf_deriv x).differentiableAt, by simp, hdf_eq ▸ hD_c1⟩
    exact ⟨hf_c2, fun x ↦ by
      rw [show deriv (deriv f) x = 2 * h x from hdf_eq ▸ (hD_deriv x).deriv]; ring⟩
  · rintro ⟨hf_c2, hEq⟩
    have hdf_cont : Continuous (deriv f) := hf_c2.continuous_deriv one_le_two
    refine ⟨deriv f, fun x ↦ hdf_cont.continuousWithinAt, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · refine ⟨integrableOn_Ioc_of_continuous ((2 : ℝ≥0) • StieltjesFunction.id) hh a b, ?_⟩
      rw [stieltjes_two_id_measure, Measure.restrict_smul, integral_smul_nnreal_measure]
      simp only [NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul]
      rw [← integral_const_mul, ← intervalIntegral.integral_of_le hab]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (f := deriv f) (f' := fun z ↦ 2 * h z)
        (fun z _ ↦ (hf_c2.differentiable_deriv_two z).hasDerivAt.congr_deriv (by linarith [hEq z]))
        ((continuous_const.mul hh).intervalIntegrable a b)).symm
    · refine ⟨integrableOn_Ioc_of_continuous StieltjesFunction.id hdf_cont a b, ?_⟩
      rw [stieltjes_id_measure, ← intervalIntegral.integral_of_le hab]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (f := f) (f' := deriv f) (fun y _ ↦ (hf_c2.differentiable two_ne_zero y).hasDerivAt)
        (hdf_cont.intervalIntegrable a b)).symm

/-- Bounded-$C^2$ Landau–Kolmogorov regularity: if `HasFellerGen id (2 • id) f h` holds with
continuous $h$ and both $f$ and $h$ uniformly bounded on $\mathbb{R}$, then $f$ belongs to
`ProbabilityTheory.IsContDiffTwoBounded`. -/
theorem HasFellerGen.isContDiffTwoBounded_of_bdd {f h : ℝ → ℝ}
    (hfg : HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) f h)
    (hh : Continuous h) (hf_bdd : ∃ Mf, ∀ x, |f x| ≤ Mf) (hh_bdd : ∃ Mh, ∀ x, |h x| ≤ Mh) :
    IsContDiffTwoBounded f := by
  obtain ⟨hf_c2, hEq⟩ := (hasFellerGen_id_two_id_iff hh).mp hfg
  obtain ⟨Mf, hMf⟩ := hf_bdd; obtain ⟨Mh, hMh⟩ := hh_bdd
  have hd2_bdd : ∀ x, |deriv (deriv f) x| ≤ 2 * Mh := fun x ↦ by
    rw [show deriv (deriv f) x = 2 * h x by linarith [hEq x], abs_mul, abs_of_nonneg zero_le_two]
    linarith [hMh x]
  have hd1_bdd : ∀ x, |deriv f x| ≤ 2 * Mf + 2 * Mh := fun x ↦ by
    obtain ⟨c, ⟨hc1, hc2⟩, hcmvt⟩ := exists_deriv_eq_slope f (lt_add_one x)
      hf_c2.continuous.continuousOn (hf_c2.differentiable two_ne_zero).differentiableOn
    have hfc : deriv f c = f (x + 1) - f x := by simpa [add_sub_cancel_left] using hcmvt
    obtain ⟨d, _, hdmvt⟩ := exists_deriv_eq_slope (deriv f) hc1
      (hf_c2.continuous_deriv one_le_two).continuousOn
      hf_c2.differentiable_deriv_two.differentiableOn
    have hdiff : deriv f c - deriv f x = deriv (deriv f) d * (c - x) :=
      ((eq_div_iff (sub_ne_zero.mpr hc1.ne')).mp hdmvt).symm
    have hcx_le : |c - x| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hc1)]; linarith
    have h1 : |deriv f c| ≤ 2 * Mf := by
      rw [hfc]; linarith [abs_sub (f (x + 1)) (f x), hMf (x + 1), hMf x]
    have hMh0 : 0 ≤ Mh := (abs_nonneg (h d)).trans (hMh d)
    have h2 : |deriv f c - deriv f x| ≤ 2 * Mh := by
      rw [hdiff, abs_mul]
      linarith [mul_le_mul (hd2_bdd d) hcx_le (abs_nonneg _) (by positivity : 0 ≤ 2 * Mh)]
    calc |deriv f x| = |deriv f c - (deriv f c - deriv f x)| := by ring_nf
      _ ≤ |deriv f c| + |deriv f c - deriv f x| := abs_sub _ _
      _ ≤ 2 * Mf + 2 * Mh := add_le_add h1 h2
  exact ⟨hf_c2, ⟨Mf, hMf⟩, ⟨2 * Mf + 2 * Mh, hd1_bdd⟩, ⟨2 * Mh, hd2_bdd⟩⟩

private lemma stieltjesOfContinuousNonneg_integral_eq_sub {w g F : ℝ → ℝ} (hw : Continuous w)
    (hwnn : ∀ x, 0 ≤ w x) (hg : Continuous g) (hF : ∀ x, HasDerivAt F (w x * g x) x) {a b : ℝ}
    (hab : a ≤ b) :
    IntegrableOn g (Ioc a b) (stieltjesOfContinuousNonneg w hw hwnn).measure ∧
      F b - F a = ∫ x in Ioc a b, g x ∂(stieltjesOfContinuousNonneg w hw hwnn).measure := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw.measurable
  refine ⟨integrableOn_Ioc_of_continuous _ hg a b, ?_⟩
  rw [stieltjesOfContinuousNonneg_measure_eq_withDensity, restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
      rw [ENNReal.toReal_ofReal (hwnn x), smul_eq_mul],
    ← intervalIntegral.integral_of_le hab]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ ↦ hF x)
    ((hw.mul hg).intervalIntegrable a b)).symm

/-- Smooth cross-sectional volume bridge: for a positive $C^1$ cross-sectional volume function
$V : \mathbb{R} \to \mathbb{R}$ with scale $u_V(x) = \int_0^x V(y)^{-1}\,\mathrm{d}y$ and speed
$v_V(x) = \int_0^x 2 V(y)\,\mathrm{d}y$, every $f \in C^2(\mathbb{R})$ satisfies
`HasFellerGen uV vV f (diffusionGenerator (fun x ↦ (1 / 2) * V'(x) / V(x)) (fun _ ↦ 1) f)`. -/
theorem hasFellerGen_smoothVolume {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (hV_pos : ∀ x, 0 < V x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    HasFellerGen
      (stieltjesOfContinuousNonneg (fun y ↦ (V y)⁻¹)
        (hV.continuous.inv₀ fun y ↦ (hV_pos y).ne') fun y ↦ inv_nonneg.mpr (hV_pos y).le)
      (stieltjesOfContinuousNonneg (fun y ↦ 2 * V y)
        (continuous_const.mul hV.continuous) fun y ↦ mul_nonneg zero_le_two (hV_pos y).le)
      f (diffusionGenerator (fun x ↦ (1 / 2 : ℝ) * deriv V x / V x) (fun _ ↦ 1) f) := by
  let h : ℝ → ℝ := diffusionGenerator (fun x ↦ (1 / 2 : ℝ) * deriv V x / V x) (fun _ ↦ 1) f
  let D : ℝ → ℝ := fun x ↦ V x * deriv f x
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have hd2f_cont : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f from hf)).2.2.continuous_deriv le_rfl
  have hh_cont : Continuous h := by
    rw [show h = fun x ↦ ((1 / 2 : ℝ) * deriv V x / V x) * deriv f x +
      (1 / 2 : ℝ) * 1 * deriv (deriv f) x from funext (diffusionGenerator_apply _ _ f)]
    exact (((continuous_const.mul (hV.continuous_deriv le_rfl)).div hV.continuous
      fun x ↦ (hV_pos x).ne').mul hdf_cont).add (continuous_const.mul hd2f_cont)
  refine ⟨D, fun x ↦ (hV.continuous.mul hdf_cont).continuousWithinAt,
    fun a b hab ↦ stieltjesOfContinuousNonneg_integral_eq_sub (F := D) _ _ hh_cont
      (fun x ↦ ?_) hab,
    fun a b hab ↦ stieltjesOfContinuousNonneg_integral_eq_sub (F := f) _ _
      (hV.continuous.mul hdf_cont) (fun x ↦ ?_) hab⟩
  · refine ((hV.differentiable one_ne_zero x).hasDerivAt.mul
      (hf.differentiable_deriv_two x).hasDerivAt).congr_deriv ?_
    have hVx : V x ≠ 0 := (hV_pos x).ne'
    dsimp only [h]; rw [diffusionGenerator_apply]; field_simp [hVx]
  · refine (hf.differentiable two_ne_zero x).hasDerivAt.congr_deriv ?_
    rw [Pi.mul_apply, ← mul_assoc, inv_mul_cancel₀ (hV_pos x).ne', one_mul]

end SmoothClassicalBridge

section FellerPotential

/-- Feller potential $\Psi(x) = \int_{x_0}^x (v(y) - v(x_0))\,\mathrm{d}u(y)$ anchored at $x_0$
satisfying $D_v D_u \Psi = 1$, $\Psi(x_0) = 0$, and $\Psi \ge 0$. -/
noncomputable def fellerPotential (u v : StieltjesFunction ℝ) (x₀ x : ℝ) : ℝ :=
  if x₀ ≤ x then ∫ y in Ioc x₀ x, (v y - v x₀) ∂u.measure
  else ∫ y in Ioc x x₀, (v x₀ - v y) ∂u.measure

/-- Definitional evaluation of `ProbabilityTheory.fellerPotential`. -/
lemma fellerPotential_def (u v : StieltjesFunction ℝ) (x₀ x : ℝ) :
    fellerPotential u v x₀ x =
      if x₀ ≤ x then ∫ y in Ioc x₀ x, (v y - v x₀) ∂u.measure
      else ∫ y in Ioc x x₀, (v x₀ - v y) ∂u.measure := rfl

/-- At the anchor point $x_0$, `ProbabilityTheory.fellerPotential` vanishes. -/
@[simp, grind =] lemma fellerPotential_self (u v : StieltjesFunction ℝ) (x₀ : ℝ) :
    fellerPotential u v x₀ x₀ = 0 := by simp [fellerPotential_def]

/-- Nonnegativity $0 \le \Psi(x)$ of `ProbabilityTheory.fellerPotential`. -/
theorem fellerPotential_nonneg (u v : StieltjesFunction ℝ) (x₀ x : ℝ) :
    0 ≤ fellerPotential u v x₀ x := by
  rw [fellerPotential_def]; split_ifs with hx
  · exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦ sub_nonneg.mpr (v.mono hy.1.le)
  · exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦ sub_nonneg.mpr (v.mono hy.2)

/-- Increment formula $\Psi(b) - \Psi(a) = \int_{(a, b]} (v(y) - v(x_0))\,\mathrm{d}u(y)$ for all
$a \le b$. -/
theorem fellerPotential_sub_eq (u v : StieltjesFunction ℝ) (x₀ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    fellerPotential u v x₀ b - fellerPotential u v x₀ a =
      ∫ y in Ioc a b, (v y - v x₀) ∂u.measure := by
  have hEq : ∀ t, fellerPotential u v x₀ t =
      signedStieltjesIntegral u (fun y ↦ v y - v x₀) x₀ t := fun t ↦ by
    rw [fellerPotential_def, signedStieltjesIntegral]; split_ifs
    · rfl
    · rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by ring
  rw [hEq b, hEq a]
  exact signedStieltjesIntegral_sub u x₀
    (fun c d ↦ integrableOn_Ioc_of_monotone u (fun _ _ h ↦ sub_le_sub_right (v.mono h) _) c d) hab

/-- `ProbabilityTheory.fellerPotential` satisfies $D_v D_u \Psi = 1$. -/
theorem hasFellerGen_fellerPotential (u v : StieltjesFunction ℝ) (x₀ : ℝ) :
    HasFellerGen u v (fellerPotential u v x₀) (fun _ ↦ 1) :=
  ⟨fun y ↦ v y - v x₀, fun x ↦ (v.right_continuous x).sub continuousWithinAt_const,
    fun a b hab ↦ ⟨integrableOn_const (stieltjes_measure_Ioc_ne_top v a b),
      by rw [integral_const_stieltjes_Ioc v hab, mul_one]; ring⟩,
    fun a b hab ↦ ⟨integrableOn_Ioc_of_monotone u (fun _ _ h ↦ sub_le_sub_right (v.mono h) _) a b,
      fellerPotential_sub_eq u v x₀ hab⟩⟩

/-- Continuity of `ProbabilityTheory.fellerPotential` when the scale function $u$ is continuous. -/
theorem continuous_fellerPotential {u : StieltjesFunction ℝ} (hu : Continuous u)
    (v : StieltjesFunction ℝ) (x₀ : ℝ) : Continuous (fellerPotential u v x₀) :=
  (hasFellerGen_fellerPotential u v x₀).continuous hu

/-- Euclidean Brownian potential formula: for $u = \mathrm{id}$ and $v = 2\,\mathrm{id}$,
$\Psi(x) = (x - x_0)^2$. -/
@[simp, grind =] theorem fellerPotential_id_two_id (x₀ x : ℝ) :
    fellerPotential StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) x₀ x =
      (x - x₀) ^ 2 := by
  have hftc : ∀ a b, ∫ y in a..b, (2 * (y - x₀)) = (b - x₀) ^ 2 - (a - x₀) ^ 2 := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := fun y ↦ (y - x₀) ^ 2)
      (fun y _ ↦ (((hasDerivAt_id y).sub_const x₀).pow 2).congr_deriv (by simp))
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)
  rw [fellerPotential_def, stieltjes_id_measure]; split_ifs with hx
  · have hpos : ∀ y : ℝ, ((2 : ℝ≥0) • StieltjesFunction.id) y -
        ((2 : ℝ≥0) • StieltjesFunction.id) x₀ = 2 * (y - x₀) := fun y ↦ by
      change (2 : ℝ) * y - (2 : ℝ) * x₀ = 2 * (y - x₀); ring
    simp_rw [hpos, ← intervalIntegral.integral_of_le hx, hftc x₀ x]; ring
  · push Not at hx
    have hneg : ∀ y : ℝ, ((2 : ℝ≥0) • StieltjesFunction.id) x₀ -
        ((2 : ℝ≥0) • StieltjesFunction.id) y = -(2 * (y - x₀)) := fun y ↦ by
      change (2 : ℝ) * x₀ - (2 : ℝ) * y = -(2 * (y - x₀)); ring
    simp_rw [hneg, integral_neg, ← intervalIntegral.integral_of_le hx.le, hftc x x₀]; ring

private lemma linear_integral_le_stieltjes {u : StieltjesFunction ℝ} {p q b : ℝ} (hpq : p ≤ q)
    (hb : 0 ≤ b)
    (hle : (ENNReal.ofReal b • (volume : Measure ℝ)).restrict (Ioc p q) ≤
      u.measure.restrict (Ioc p q))
    {g F w : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ y ∈ Ioc p q, 0 ≤ g y)
    (hF : ∀ y, HasDerivAt F (g y) y) (hw : IntegrableOn w (Ioc p q) u.measure)
    (hgw : ∀ y ∈ Ioc p q, g y ≤ w y) :
    b * (F q - F p) ≤ ∫ y in Ioc p q, w y ∂u.measure := by
  have hint_g := integrableOn_Ioc_of_continuous u hg_cont p q
  have h1 := setIntegral_mono_on hint_g hw measurableSet_Ioc hgw
  have h2 : ∫ y in Ioc p q, g y ∂(ENNReal.ofReal b • (volume : Measure ℝ)) ≤
      ∫ y in Ioc p q, g y ∂u.measure := by
    refine integral_mono_measure hle ?_ hint_g
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using hg_nn y hy
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul,
    ← intervalIntegral.integral_of_le hpq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p) (b := q) (fun y _ ↦ hF y)
      (hg_cont.intervalIntegrable p q)] at h2
  linarith

/-- Quadratic lower bound on `ProbabilityTheory.fellerPotential`: if $u$ and $v$ both have
increment slope at least $b \ge 0$ on $[x_0 - R, x_0 + R]$ ($R \ge 0$), then
$\frac{b^2}{2}(x - x_0)^2 \le \Psi(x)$ for every $x \in [x_0 - R, x_0 + R]$. -/
theorem fellerPotential_ge_half_sq {u v : StieltjesFunction ℝ} {x₀ R b : ℝ}
    (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hu : ∀ y₁ y₂, y₁ ∈ Icc (x₀ - R) (x₀ + R) → y₂ ∈ Icc (x₀ - R) (x₀ + R) →
      y₁ ≤ y₂ → b * (y₂ - y₁) ≤ u y₂ - u y₁)
    (hv : ∀ y₁ y₂, y₁ ∈ Icc (x₀ - R) (x₀ + R) → y₂ ∈ Icc (x₀ - R) (x₀ + R) →
      y₁ ≤ y₂ → b * (y₂ - y₁) ≤ v y₂ - v y₁)
    {x : ℝ} (hx : x ∈ Icc (x₀ - R) (x₀ + R)) :
    (b ^ 2 / 2) * (x - x₀) ^ 2 ≤ fellerPotential u v x₀ x := by
  have hx₀ : x₀ ∈ Icc (x₀ - R) (x₀ + R) := ⟨sub_le_self x₀ hR, le_add_of_nonneg_right hR⟩
  have hle_sub : ∀ {p q}, Ioc p q ⊆ Ioc (x₀ - R) (x₀ + R) →
      (ENNReal.ofReal b • (volume : Measure ℝ)).restrict (Ioc p q) ≤
        u.measure.restrict (Ioc p q) := fun {p q} hsub ↦ by
    have hmono := Measure.restrict_mono_measure (stieltjes_measure_le_restrict_Ioc u hb hu)
      (Ioc p q)
    rwa [Measure.restrict_restrict_of_subset hsub,
      Measure.restrict_restrict_of_subset hsub] at hmono
  rw [fellerPotential_def]; split_ifs with hx_ge
  · have h := linear_integral_le_stieltjes hx_ge hb
      (hle_sub fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans hx.2⟩)
      (g := fun y ↦ b * (y - x₀)) (F := fun y ↦ (b / 2) * (y - x₀) ^ 2)
      (continuous_const.mul (continuous_id.sub continuous_const))
      (fun y hy ↦ mul_nonneg hb (sub_nonneg.mpr hy.1.le))
      (fun y ↦ (((hasDerivAt_id y).sub_const x₀).pow 2 |>.const_mul (b / 2)).congr_deriv
        (by simp; ring))
      (integrableOn_Ioc_of_monotone u (fun _ _ h ↦ sub_le_sub_right (v.mono h) _) _ _)
      (fun y hy ↦ hv x₀ y hx₀ ⟨by linarith [hy.1], hy.2.trans hx.2⟩ hy.1.le)
    linarith [show b * ((b / 2) * (x - x₀) ^ 2 - (b / 2) * (x₀ - x₀) ^ 2) =
      (b ^ 2 / 2) * (x - x₀) ^ 2 by ring]
  · push Not at hx_ge
    have h := linear_integral_le_stieltjes hx_ge.le hb
      (hle_sub fun y hy ↦ ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩)
      (g := fun y ↦ b * (x₀ - y)) (F := fun y ↦ -(b / 2) * (x₀ - y) ^ 2)
      (continuous_const.mul (continuous_const.sub continuous_id))
      (fun y hy ↦ mul_nonneg hb (sub_nonneg.mpr hy.2))
      (fun y ↦ (((hasDerivAt_const y x₀).sub (hasDerivAt_id y)).pow 2
        |>.const_mul (-(b / 2))).congr_deriv (by simp; ring))
      (((integrableOn_Ioc_of_monotone u (g := fun y ↦ v y - v x₀)
        (fun _ _ h ↦ sub_le_sub_right (v.mono h) (v x₀)) x x₀).neg).congr_fun
        (fun y _ ↦ by simp) measurableSet_Ioc)
      (fun y hy ↦ hv y x₀ ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩ hx₀ hy.2)
    linarith [show b * (-(b / 2) * (x₀ - x₀) ^ 2 - -(b / 2) * (x₀ - x) ^ 2) =
      (b ^ 2 / 2) * (x - x₀) ^ 2 by ring]

/-- Iterated Feller potentials $\Psi_n$ anchored at $x_0$: $\Psi_0 \equiv 1$ and
$\Psi_{n+1}(x) = \int_{x_0}^x \int_{x_0}^y \Psi_n(z)\,\mathrm{d}v(z)\,\mathrm{d}u(y)$
(oriented symmetrically for $x < x_0$ so that $\Psi_n \ge 0$ everywhere). -/
noncomputable def fellerIteratedPotential (u v : StieltjesFunction ℝ) (x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x =>
    if x₀ ≤ x then
      ∫ y in Ioc x₀ x, (∫ z in Ioc x₀ y, fellerIteratedPotential u v x₀ n z ∂v.measure) ∂u.measure
    else
      ∫ y in Ioc x x₀, (∫ z in Ioc y x₀, fellerIteratedPotential u v x₀ n z ∂v.measure) ∂u.measure

/-- Zeroth iterated Feller potential $\Psi_0 \equiv 1$. -/
@[simp, grind =] lemma fellerIteratedPotential_zero (u v : StieltjesFunction ℝ) (x₀ x : ℝ) :
    fellerIteratedPotential u v x₀ 0 x = 1 := rfl

/-- Successor recurrence formula for `ProbabilityTheory.fellerIteratedPotential`. -/
@[grind =] lemma fellerIteratedPotential_succ_def (u v : StieltjesFunction ℝ) (x₀ : ℝ)
    (n : ℕ) (x : ℝ) :
    fellerIteratedPotential u v x₀ (n + 1) x =
      if x₀ ≤ x then
        ∫ y in Ioc x₀ x, (∫ z in Ioc x₀ y, fellerIteratedPotential u v x₀ n z ∂v.measure) ∂u.measure
      else
        ∫ y in Ioc x x₀,
          (∫ z in Ioc y x₀, fellerIteratedPotential u v x₀ n z ∂v.measure) ∂u.measure := rfl

/-- The first iterated Feller potential $\Psi_1$ coincides with
`ProbabilityTheory.fellerPotential`. -/
@[simp, grind =] theorem fellerIteratedPotential_one_eq_fellerPotential
    (u v : StieltjesFunction ℝ) (x₀ x : ℝ) :
    fellerIteratedPotential u v x₀ 1 x = fellerPotential u v x₀ x := by
  rw [fellerIteratedPotential, fellerPotential_def]; split_ifs with hx
  · exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      simp only [fellerIteratedPotential_zero]; rw [integral_const_stieltjes_Ioc v hy.1.le, mul_one]
  · exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      simp only [fellerIteratedPotential_zero]; rw [integral_const_stieltjes_Ioc v hy.2, mul_one]

/-- Nonnegativity $0 \le \Psi_n(x)$ of every iterated Feller potential. -/
theorem fellerIteratedPotential_nonneg (u v : StieltjesFunction ℝ) (x₀ : ℝ) :
    ∀ n x, 0 ≤ fellerIteratedPotential u v x₀ n x
  | 0, _ => zero_le_one
  | n + 1, x => by
    rw [fellerIteratedPotential]; split_ifs <;>
      exact setIntegral_nonneg measurableSet_Ioc fun y _ ↦
        setIntegral_nonneg measurableSet_Ioc fun z _ ↦ fellerIteratedPotential_nonneg u v x₀ n z

/-- Every positive-index iterated Feller potential $\Psi_{n+1}$ vanishes at the anchor $x_0$. -/
@[simp, grind =] lemma fellerIteratedPotential_self (u v : StieltjesFunction ℝ) (x₀ : ℝ) (n : ℕ) :
    fellerIteratedPotential u v x₀ (n + 1) x₀ = 0 := by simp [fellerIteratedPotential]

private lemma rightContinuous_signedIntegral (v : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (x₀ : ℝ) :
    ∀ x, ContinuousWithinAt (signedStieltjesIntegral v g x₀) (Ici x) x := fun x ↦ by
  obtain ⟨M, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc x (x + 1)))
  have hM : ∀ y ∈ Icc x (x + 1), |g y| ≤ M := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM_raw y hy
  refine stieltjes_lipschitz_tendsto ((abs_nonneg _).trans (hM x ⟨le_rfl, by linarith⟩))
    (v.right_continuous x) fun y hy_ici h1 ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (v.mono hy_ici)),
    signedStieltjesIntegral_sub v x₀
      (fun c d ↦ integrableOn_Ioc_of_continuous v hg_cont c d) hy_ici]
  exact stieltjes_integral_const_bound v hy_ici (integrableOn_Ioc_of_continuous v hg_cont x y)
    fun z hz ↦ hM z ⟨hz.1.le, by linarith [hz.2, (abs_lt.mp h1).2]⟩

private lemma measurable_signedIntegral_of_continuous (v : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (a : ℝ) : Measurable (signedStieltjesIntegral v g a) := by
  have hp := fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ max (g z) 0)
    (hg.max continuous_const) c d
  have hn := fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ max (-g z) 0)
    (hg.neg.max continuous_const) c d
  have hsplit : ∀ c d, (∫ z in Ioc c d, g z ∂v.measure) =
      (∫ z in Ioc c d, max (g z) 0 ∂v.measure) - ∫ z in Ioc c d, max (-g z) 0 ∂v.measure :=
    fun c d ↦ (setIntegral_congr_fun measurableSet_Ioc fun z _ ↦
      (max_zero_sub_eq_self (g z)).symm).trans (integral_sub (hp c d) (hn c d))
  have hEq : signedStieltjesIntegral v g a = fun y ↦
      signedStieltjesIntegral v (fun z ↦ max (g z) 0) a y -
        signedStieltjesIntegral v (fun z ↦ max (-g z) 0) a y := funext fun y ↦ by
    dsimp only [signedStieltjesIntegral]; split_ifs <;> [rw [hsplit]; (rw [hsplit]; ring)]
  rw [hEq]
  exact (signedStieltjesIntegral_mono v a hp fun _ ↦ le_max_right _ _).measurable.sub
    (signedStieltjesIntegral_mono v a hn fun _ ↦ le_max_right _ _).measurable

private lemma hasFellerGen_fellerIteratedPotential_and_cont {u : StieltjesFunction ℝ}
    (hu : Continuous u) (v : StieltjesFunction ℝ) (x₀ : ℝ) :
    ∀ n, Continuous (fellerIteratedPotential u v x₀ n) ∧
      HasFellerGen u v (fellerIteratedPotential u v x₀ (n + 1))
        (fellerIteratedPotential u v x₀ n)
  | 0 => ⟨continuous_const, by
      rw [show fellerIteratedPotential u v x₀ 1 = fellerPotential u v x₀ from
        funext (fellerIteratedPotential_one_eq_fellerPotential u v x₀)]
      exact hasFellerGen_fellerPotential u v x₀⟩
  | n + 1 => by
    have hcont := (hasFellerGen_fellerIteratedPotential_and_cont hu v x₀ n).2.continuous hu
    let g := fellerIteratedPotential u v x₀ (n + 1)
    let D := signedStieltjesIntegral v g x₀
    have hg_int := fun c d ↦ integrableOn_Ioc_of_continuous v hcont c d
    have hD_mono := signedStieltjesIntegral_mono v x₀ hg_int
      (fellerIteratedPotential_nonneg u v x₀ (n + 1))
    refine ⟨hcont, D, rightContinuous_signedIntegral v hcont x₀,
      fun a b hab ↦ ⟨hg_int a b, signedStieltjesIntegral_sub v x₀ hg_int hab⟩, fun a b hab ↦ ?_⟩
    have hintD := fun c d ↦ integrableOn_Ioc_of_monotone u hD_mono c d
    refine ⟨hintD a b, ?_⟩
    have hEq : ∀ c, fellerIteratedPotential u v x₀ (n + 2) c =
        signedStieltjesIntegral u D x₀ c := fun c ↦ by
      rw [fellerIteratedPotential, signedStieltjesIntegral]; split_ifs with hc
      · refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        dsimp only [D, signedStieltjesIntegral, g]; split_ifs with hxy
        · rfl
        · exfalso; exact hxy hy.1.le
      · rw [← integral_neg]
        have hzero : u.measure {x₀} = 0 := by
          rw [StieltjesFunction.measure_singleton, hu.continuousWithinAt.leftLim_eq, sub_self,
            ENNReal.ofReal_zero]
        rw [integral_Ioc_eq_integral_Ioo' hzero, integral_Ioc_eq_integral_Ioo' hzero]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        dsimp only [D, signedStieltjesIntegral, g]; split_ifs with hxy
        · exfalso; exact not_lt_of_ge hxy hy.2
        · rw [neg_neg]
    rw [hEq b, hEq a]; exact signedStieltjesIntegral_sub u x₀ hintD hab

/-- Every iterated Feller potential $\Psi_{n+1}$ satisfies $D_v D_u \Psi_{n+1} = \Psi_n$ when the
scale function $u$ is continuous. -/
theorem hasFellerGen_fellerIteratedPotential_succ {u : StieltjesFunction ℝ} (hu : Continuous u)
    (v : StieltjesFunction ℝ) (x₀ : ℝ) (n : ℕ) :
    HasFellerGen u v (fellerIteratedPotential u v x₀ (n + 1))
      (fellerIteratedPotential u v x₀ n) :=
  (hasFellerGen_fellerIteratedPotential_and_cont hu v x₀ n).2

end FellerPotential

section CompactLocalization

private noncomputable def unitBump (c t : ℝ) : ℝ := max 0 ((t - c) * (c + 1 - t))

private lemma continuous_unitBump (c : ℝ) : Continuous (unitBump c) :=
  continuous_const.max ((continuous_id.sub continuous_const).mul
    (continuous_const.sub continuous_id))

private lemma integral_unitBump_pos {v : StieltjesFunction ℝ} (hv : StrictMono v) (c : ℝ) :
    0 < ∫ z in Ioc c (c + 1), unitBump c z ∂v.measure := by
  have hsub : Ioc (c + 1 / 4) (c + 3 / 4) ⊆ Ioc c (c + 1) :=
    Ioc_subset_Ioc (by linarith) (by linarith)
  have hint := integrableOn_Ioc_of_continuous v (continuous_unitBump c) c (c + 1)
  have hpos : 0 < v (c + 3 / 4) - v (c + 1 / 4) := sub_pos.mpr (hv (by linarith))
  have hlow : (v (c + 3 / 4) - v (c + 1 / 4)) * (1 / 16 : ℝ) ≤
      ∫ z in Ioc (c + 1 / 4) (c + 3 / 4), unitBump c z ∂v.measure := by
    rw [← integral_const_stieltjes_Ioc v (by linarith : c + 1 / 4 ≤ c + 3 / 4) (1 / 16 : ℝ)]
    exact setIntegral_mono_on (integrableOn_const (stieltjes_measure_Ioc_ne_top v _ _))
      (hint.mono_set hsub) measurableSet_Ioc fun z hz ↦
        le_trans (by nlinarith [hz.1, hz.2]) (le_max_right 0 _)
  have hmono := setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ le_max_left 0 _)
    (Eventually.of_forall hsub)
  have : 0 < (v (c + 3 / 4) - v (c + 1 / 4)) * (1 / 16 : ℝ) := by positivity
  linarith

private lemma exists_unit_ramp {v : StieltjesFunction ℝ} (hv : StrictMono v) (c y0 y1 T : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g c = y0 ∧ g (c + 1) = y1 ∧
      (∀ z ≤ c, g z = y0) ∧ (∀ z ≥ c + 1, g z = y1) ∧
      ∫ z in Ioc c (c + 1), g z ∂v.measure = T := by
  let base : ℝ → ℝ := fun z ↦ y0 + (y1 - y0) * max 0 (min 1 (z - c))
  have hbase_cont : Continuous base := continuous_const.add <|
    continuous_const.mul (continuous_const.max (continuous_const.min
      (continuous_id.sub continuous_const)))
  let I : ℝ := ∫ z in Ioc c (c + 1), base z ∂v.measure
  let J : ℝ := ∫ z in Ioc c (c + 1), unitBump c z ∂v.measure
  have hJ : 0 < J := integral_unitBump_pos hv c
  let α : ℝ := (T - I) / J
  refine ⟨fun z ↦ base z + α * unitBump c z,
    hbase_cont.add (continuous_const.mul (continuous_unitBump c)), ?_, ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · dsimp only [base, unitBump]
    rw [sub_self, min_eq_right zero_le_one, max_self, mul_zero, zero_mul, max_self]; ring
  · dsimp only [base, unitBump]
    rw [add_sub_cancel_left, min_self, max_eq_right zero_le_one, sub_self, mul_zero, max_self]; ring
  · dsimp only [base, unitBump]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; ring
  · dsimp only [base, unitBump]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]; ring
  · rw [integral_add (integrableOn_Ioc_of_continuous v hbase_cont c (c + 1))
      (integrableOn_Ioc_of_continuous v (g := fun z ↦ α * unitBump c z)
        (continuous_const.mul (continuous_unitBump c)) c (c + 1)), integral_const_mul α]
    change I + α * J = T; dsimp only [α]; rw [div_mul_cancel₀ _ hJ.ne']; ring

private lemma exists_continuous_cutoff_extension {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hh : Continuous h) (ta tb : ℝ) :
    ∃ ht : ℝ → ℝ, Continuous ht ∧ EqOn ht h (Icc a b) ∧ (∃ Mh, ∀ x, |ht x| ≤ Mh) ∧
      (∀ z ≤ a - 1, ht z = 0) ∧ (∀ z, b + 1 ≤ z → ht z = 0) ∧
      (∫ z in Ioc (a - 1) a, ht z ∂v.measure = ta) ∧
      (∫ z in Ioc b (b + 1), ht z ∂v.measure = tb) := by
  obtain ⟨gL, hgL_cont, _, hgLa, hgL_zero, _, hintL_raw⟩ :=
    exists_unit_ramp hv (a - 1) 0 (h a) ta
  rw [sub_add_cancel] at hgLa hintL_raw
  obtain ⟨gR, hgR_cont, hgRb, _, _, hgR_zero, hintR_raw⟩ :=
    exists_unit_ramp hv b (h b) 0 tb
  let ht : ℝ → ℝ := fun z ↦ if z < a then gL z else if z ≤ b then h z else gR z
  have hht_left : ∀ z ≤ a, ht z = gL z := fun z hz ↦ by
    dsimp only [ht]; split_ifs with h1 h2
    · rfl
    · obtain rfl := le_antisymm hz (not_lt.mp h1); exact hgLa.symm
    · exfalso; exact h2 (hz.trans hab)
  have hht_right : ∀ z ≥ b, ht z = gR z := fun z hz ↦ by
    dsimp only [ht]; split_ifs with h1 h2
    · exfalso; linarith
    · obtain rfl := le_antisymm h2 hz; exact hgRb.symm
    · rfl
  have hht_mid : EqOn ht h (Icc a b) := fun z hz ↦ by
    dsimp only [ht]; split_ifs with h1 h2
    · exfalso; linarith [hz.1]
    · rfl
    · exfalso; exact h2 hz.2
  have hht_cont : Continuous ht := by
    have hu : Iic a ∪ Icc a b = Iic b := Set.ext fun z ↦
      ⟨fun h ↦ h.elim (fun h ↦ h.trans hab) And.right,
        fun h ↦ (le_total z a).imp id fun h2 ↦ ⟨h2, h⟩⟩
    have h1 : ContinuousOn ht (Iic b) := hu ▸
      (hgL_cont.continuousOn.congr fun z hz ↦ hht_left z hz).union_of_isClosed
        (hh.continuousOn.congr hht_mid) isClosed_Iic isClosed_Icc
    exact continuousOn_univ.mp <| Iic_union_Ici (a := b) ▸
      h1.union_of_isClosed (hgR_cont.continuousOn.congr fun z hz ↦ hht_right z hz)
        isClosed_Iic isClosed_Ici
  have hzL : ∀ z ≤ a - 1, ht z = 0 := fun z hz ↦ (hht_left z (by linarith)).trans (hgL_zero z hz)
  have hzR : ∀ z, b + 1 ≤ z → ht z = 0 := fun z hz ↦
    (hht_right z (by linarith)).trans (hgR_zero z hz)
  have hht_bdd : ∃ Mh, ∀ x, |ht x| ≤ Mh := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hht_cont.continuousOn (s := Icc (a - 1) (b + 1)))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨by linarith, by linarith⟩)
    refine ⟨M, fun x ↦ ?_⟩
    rcases le_or_gt x (a - 1) with h1 | h1
    · rw [hzL x h1, abs_zero]; exact hM0
    · rcases le_or_gt (b + 1) x with h2 | h2
      · rw [hzR x h2, abs_zero]; exact hM0
      · simpa [Real.norm_eq_abs] using hM x ⟨h1.le, h2.le⟩
  exact ⟨ht, hht_cont, hht_mid, hht_bdd, hzL, hzR,
    (setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hht_left z hz.2).trans hintL_raw,
    (setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hht_right z hz.1.le).trans hintR_raw⟩

private lemma abs_le_of_vanishing_outside (w : StieltjesFunction ℝ) {F g : ℝ → ℝ} {L R : ℝ}
    (hg_int : IntegrableOn g (Ioc L R) w.measure)
    (hsub : ∀ p q, p ≤ q → F q - F p = ∫ t in Ioc p q, g t ∂w.measure)
    (hzL : ∀ t ≤ L, g t = 0) (hzR : ∀ t, R ≤ t → g t = 0) (x : ℝ) :
    |F x| ≤ |F L| + ∫ t in Ioc L R, |g t| ∂w.measure := by
  have hI0 : 0 ≤ ∫ t in Ioc L R, |g t| ∂w.measure :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  rcases le_or_gt x L with h1 | h1
  · have h0 : ∫ t in Ioc x L, g t ∂w.measure = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hzL t ht.2, integral_zero]
    rw [show F x = F L by linarith [hsub x L h1]]; linarith
  · rcases le_or_gt R x with h2 | h2
    · by_cases hLR : L ≤ R
      · have h0 : ∫ t in Ioc R x, g t ∂w.measure = 0 := by
          rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hzR t ht.1.le, integral_zero]
        rw [show F x = F L + ∫ t in Ioc L R, g t ∂w.measure by
          linarith [hsub R x h2, hsub L R hLR]]
        linarith [abs_add_le (F L) (∫ t in Ioc L R, g t ∂w.measure),
          abs_integral_le_integral_abs (f := g) (μ := w.measure.restrict (Ioc L R))]
      · have h0 : ∫ t in Ioc L x, g t ∂w.measure = 0 := by
          rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hzR t (by linarith [ht.1]),
            integral_zero]
        rw [show F x = F L by linarith [hsub L x h1.le]]; linarith
    · rw [show F x = F L + ∫ t in Ioc L x, g t ∂w.measure by linarith [hsub L x h1.le]]
      have hmono := abs_integral_le_integral_abs.trans (setIntegral_mono_set hg_int.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right h2.le)))
      linarith [abs_add_le (F L) (∫ t in Ioc L x, g t ∂w.measure)]

/-- Compact-support cutoff localization for `ProbabilityTheory.HasFellerGen`: given
`HasFellerGen u v f h` with `StrictMono v`, continuous $h$, and $a \le b$, there exist bounded
functions `ft`, `ht` with continuous `ht` and `HasFellerGen u v ft ht` that agree with $f$ and $h$
on $[a, b]$. -/
theorem exists_bounded_hasFellerGen_eqOn {u v : StieltjesFunction ℝ} (hv : StrictMono v)
    {a b : ℝ} (hab : a ≤ b) {f h : ℝ → ℝ} (hfg : HasFellerGen u v f h) (hh : Continuous h) :
    ∃ (ft ht : ℝ → ℝ), HasFellerGen u v ft ht ∧ Continuous ht ∧
      (∃ Mf, ∀ x, |ft x| ≤ Mf) ∧ (∃ Mh, ∀ x, |ht x| ≤ Mh) ∧
      EqOn ft f (Icc a b) ∧ EqOn ht h (Icc a b) := by
  obtain ⟨D, _, hD_v, hD_u⟩ := hfg
  obtain ⟨ht, hht_cont, hht_mid, hht_bdd, hzL, hzR, hint_L, hint_R⟩ :=
    exists_continuous_cutoff_extension hv hab hh (D a) (-D b)
  let Dt : ℝ → ℝ := fun y ↦ D a + signedStieltjesIntegral v ht a y
  have hht_int := fun c d ↦ integrableOn_Ioc_of_continuous v hht_cont c d
  have hDt_sub : ∀ p q, p ≤ q → Dt q - Dt p = ∫ z in Ioc p q, ht z ∂v.measure := fun p q hpq ↦ by
    dsimp only [Dt]; linarith [signedStieltjesIntegral_sub v a hht_int hpq]
  have hDt_mid : ∀ y ∈ Icc a b, Dt y = D y := fun y hy ↦ by
    dsimp only [Dt, signedStieltjesIntegral]; split_ifs with hay
    · rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hht_mid ⟨hz.1.le, hz.2.trans hy.2⟩,
        ← (hD_v a y hy.1).2]; ring
    · exfalso; exact hay hy.1
  have hDt_zL : ∀ y ≤ a - 1, Dt y = 0 := fun y hy ↦ by
    have h0 : ∫ z in Ioc y (a - 1), ht z ∂v.measure = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hzL z hz.2, integral_zero]
    have h3 : Dt (a - 1) = 0 := by
      dsimp only [Dt, signedStieltjesIntegral]; split_ifs
      · exfalso; linarith
      · rw [hint_L]; ring
    linarith [hDt_sub y (a - 1) hy]
  have hDt_zR : ∀ y, b + 1 ≤ y → Dt y = 0 := fun y hy ↦ by
    have h0 : ∫ z in Ioc (b + 1) y, ht z ∂v.measure = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hzR z hz.1.le, integral_zero]
    linarith [hDt_sub (b + 1) y hy, hDt_sub b (b + 1) (by linarith), hDt_mid b ⟨hab, le_rfl⟩]
  have hMD := abs_le_of_vanishing_outside v (hht_int (a - 1) (b + 1)) hDt_sub hzL hzR
  have hDt_int := fun p q ↦ integrableOn_Ioc_of_meas_bdd u (g := Dt)
    (measurable_const.add (measurable_signedIntegral_of_continuous v hht_cont a)) p q _
    fun y _ ↦ hMD y
  let ft : ℝ → ℝ := fun x ↦ f a + signedStieltjesIntegral u Dt a x
  have hft_sub : ∀ p q, p ≤ q → ft q - ft p = ∫ y in Ioc p q, Dt y ∂u.measure := fun p q hpq ↦ by
    dsimp only [ft]; linarith [signedStieltjesIntegral_sub u a hDt_int hpq]
  have hft_mid : EqOn ft f (Icc a b) := fun x hx ↦ by
    dsimp only [ft, signedStieltjesIntegral]; split_ifs with hax
    · rw [setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ hDt_mid y ⟨hy.1.le, hy.2.trans hx.2⟩,
        ← (hD_u a x hx.1).2]; ring
    · exfalso; exact hax hx.1
  exact ⟨ft, ht, ⟨Dt,
    fun x ↦ continuousWithinAt_const.add (rightContinuous_signedIntegral v hht_cont a x),
    fun p q hpq ↦ ⟨hht_int p q, hDt_sub p q hpq⟩,
    fun p q hpq ↦ ⟨hDt_int p q, hft_sub p q hpq⟩⟩, hht_cont,
    ⟨_, abs_le_of_vanishing_outside u (hDt_int (a - 1) (b + 1)) hft_sub hDt_zL hDt_zR⟩,
    hht_bdd, hft_mid, hht_mid⟩

end CompactLocalization

section Witnesses

/-- Positive witness: for $u = \mathrm{id}$ and $v = 2\,\mathrm{id}$, the quadratic Feller
potential $x \mapsto (x - x_0)^2$ satisfies `HasFellerGen id (2 • id) _ (fun _ ↦ 1)`. -/
theorem hasFellerGen_fellerPotential_id_two_id (x₀ : ℝ) :
    HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id)
      (fellerPotential StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) x₀)
      (fun _ ↦ 1) :=
  hasFellerGen_fellerPotential StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) x₀

/-- Positive bounded witness: $\sin$ satisfies
`HasFellerGen id (2 • id) Real.sin (fun x ↦ -(1 / 2) * Real.sin x)`. -/
theorem hasFellerGen_sin_id_two_id :
    HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id)
      Real.sin (fun x ↦ -(1 / 2 : ℝ) * Real.sin x) := by
  have hh : Continuous (fun x ↦ -(1 / 2 : ℝ) * Real.sin x) :=
    continuous_const.mul Real.continuous_sin
  rw [hasFellerGen_id_two_id_iff hh]
  refine ⟨Real.contDiff_sin.of_le le_top, fun x ↦ ?_⟩
  rw [Real.deriv_sin, Real.deriv_cos]; ring

/-- Negative witness: `abs` does not lie in the domain of $D_{2\,\mathrm{id}} D_{\mathrm{id}}$ for
any continuous $h$, since `abs` is not differentiable at $0$. -/
theorem not_hasFellerGen_abs_id_two_id :
    ∀ h : ℝ → ℝ, Continuous h →
      ¬ HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) abs h := by
  intro h hh hfg
  have hf_c2 : ContDiff ℝ 2 (abs : ℝ → ℝ) := ((hasFellerGen_id_two_id_iff hh).mp hfg).1
  exact not_differentiableAt_abs_zero (hf_c2.differentiable two_ne_zero 0)

end Witnesses

end ProbabilityTheory
