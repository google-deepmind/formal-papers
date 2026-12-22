/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lorentzian Curve Length, Lorentzian Distance, and Isometry Invariance

This module defines the intrinsic Lorentzian proper-time length functional `Lorentzian.curveELength`
(and real-valued `Lorentzian.curveLength`) and the Lorentzian distance function `Lorentzian.dist`
(in `[0, ∞] = ℝ≥0∞`) on a time-oriented smooth Lorentzian manifold `(X, g, τ)`, following Beem,
Ehrlich, and Easley (*Global Lorentzian Geometry*, Chapter 4):

* **Lorentzian curve length**: `Lorentzian.curveELength` and `Lorentzian.curveLength`, interval
  additivity, congruence on `Icc a b`, translation-shift invariance, and integral representation for
  integrable curves.
* **Lorentzian distance**: `Lorentzian.dist`, vanishing off the causal relation, vanishing on the
  diagonal of causal spacetimes, lower bounds from piecewise-smooth and locally Lipschitz causal
  curves, and the reverse triangle inequality `d(p, q) + d(q, r) ≤ d(p, r)` for `p ≤ q ≤ r`.
* **Isometry invariance**: `Lorentzian.IsFutureCausalIsometry` (a pseudo-Riemannian isometry
  preserving future-pointing causal vectors) preserves `curveELength`, `IsLipFutureCausalCurveOn`,
  `LipCausalLe`, and `Lorentzian.dist`.
* **Minkowski witnesses**: exact evaluation `Lorentzian.dist minkowskiTimeOrientation2 (0, 0)
  (0, 1) = 1` and `Lorentzian.dist minkowskiTimeOrientation2 (0, 0) (1, 0) = 0`.

## Main declarations

* `Lorentzian.curveELength`, `Lorentzian.curveLength`
* `Lorentzian.curveELength_add_of_mem_Icc`, `Lorentzian.curveELength_congr`,
  `Lorentzian.curveELength_comp_add_const`, `Lorentzian.curveELength_eq_ofReal_intervalIntegral`
* `Lorentzian.dist`, `Lorentzian.dist_eq_zero_of_not_lipCausalLe`,
  `Lorentzian.dist_self_of_isLipCausalSpacetime`, `Lorentzian.curveELength_le_dist`,
  `Lorentzian.dist_triangle`
* `Lorentzian.IsFutureCausalIsometry`, `Lorentzian.IsFutureCausalIsometry.ofTimelikePairing`,
  `Lorentzian.IsFutureCausalIsometry.curveELength_eq`,
  `Lorentzian.IsFutureCausalIsometry.dist_eq`
* `Lorentzian.dist_minkowski2_vertical`, `Lorentzian.dist_minkowski2_spacelike`

## References

* A. Z. Ali, Yu. L. Sachkov, *Lorentzian anti-de Sitter plane*, arXiv:2407.07172 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Lorentzian

/-! ### 1. Lorentzian Curve Length -/

section CurveLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The extended Lorentzian proper-time length of a curve `γ : ℝ → X` on `[a, b]` with respect to
a smooth nondegenerate metric `g`, defined as `∫⁻ t in [a, b], ofReal √(-g(γ(t))(γ'(t), γ'(t)))`.
At points where `γ` is not differentiable (`γ'(t) = 0`) or spacelike (`-g(γ'(t), γ'(t)) ≤ 0`),
the integrand vanishes. -/
@[expose]
def curveELength (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b,
    ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))

/-- Unfolding lemma for `Lorentzian.curveELength`. -/
theorem curveELength_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) :
    curveELength g γ a b =
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := rfl

/-- The real-valued Lorentzian length of a curve `γ : ℝ → X` on `[a, b]`. -/
@[expose]
def curveLength (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) : ℝ :=
  (curveELength g γ a b).toReal

/-- Unfolding lemma for `Lorentzian.curveLength`. -/
theorem curveLength_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) :
    curveLength g γ a b = (curveELength g γ a b).toReal := rfl

@[simp]
theorem curveELength_self (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a : ℝ) : curveELength g γ a a = 0 := by
  rw [curveELength_def, Icc_self, Measure.restrict_singleton, lintegral_smul_measure]
  simp

@[simp]
theorem curveLength_self (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a : ℝ) : curveLength g γ a a = 0 := by
  rw [curveLength_def, curveELength_self, ENNReal.toReal_zero]

theorem curveELength_eq_zero_of_lt (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a b : ℝ} (hba : b < a) : curveELength g γ a b = 0 := by
  rw [curveELength_def, Icc_eq_empty_of_lt hba, Measure.restrict_empty, lintegral_zero_measure]

theorem curveLength_nonneg (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) : 0 ≤ curveLength g γ a b :=
  ENNReal.toReal_nonneg

/-- Congruence of `curveELength` for curves agreeing on `[a, b]`. -/
theorem curveELength_congr {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {γ δ : ℝ → X} {a b : ℝ} (he : EqOn γ δ (Icc a b)) :
    curveELength g γ a b = curveELength g δ a b := by
  rw [curveELength_def, curveELength_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hnhds : γ =ᶠ[𝓝 t] δ := eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) he
  have hpt : γ t = δ t := he (Ioo_subset_Icc_self ht)
  have hvel : HEq (curveVelocity I γ t) (curveVelocity I δ t) := by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ, ← curveVelocityLiftWithin_snd,
      ← curveVelocityLiftWithin_snd,
      (hnhds.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq hpt]; rfl
  have hsub : ∀ {x y : X} (_ : x = y) {v : TangentSpace I x} {w : TangentSpace I y},
      HEq v w → g x v v = g y w w := by
    rintro _ _ rfl _ _ hw; rw [eq_of_heq hw]
  rw [hsub hpt hvel]

/-- Congruence of `curveLength` for curves agreeing on `[a, b]`. -/
theorem curveLength_congr {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {γ δ : ℝ → X} {a b : ℝ} (he : EqOn γ δ (Icc a b)) :
    curveLength g γ a b = curveLength g δ a b := by
  rw [curveLength_def, curveLength_def, curveELength_congr he]

/-- Interval additivity of `curveELength` for `a ≤ c ≤ b`. -/
theorem curveELength_add_of_mem_Icc (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    curveELength g γ a c + curveELength g γ c b = curveELength g γ a b := by
  let f : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
  change (∫⁻ t in Icc a c, f t) + (∫⁻ t in Icc c b, f t) = ∫⁻ t in Icc a b, f t
  rw [Measure.restrict_congr_set (s := Icc a c) Ico_ae_eq_Icc.symm,
    Measure.restrict_congr_set (s := Icc c b) Ico_ae_eq_Icc.symm,
    Measure.restrict_congr_set (s := Icc a b) Ico_ae_eq_Icc.symm,
    ← lintegral_add_measure, ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
    Ico_union_Ico_eq_Ico hac hcb]

/-- Time-shift invariance of `curveELength`. -/
theorem curveELength_comp_add_const (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b c : ℝ) :
    curveELength g (fun t ↦ γ (t + c)) (a - c) (b - c) = curveELength g γ a b := by
  let φ : ℝ → ℝ := fun t ↦ t + c
  have hpre : φ ⁻¹' Icc a b = Icc (a - c) (b - c) := by
    ext t; simp [φ, le_sub_iff_add_le]
  have hvel (t : ℝ) : curveVelocity I (fun s ↦ γ (s + c)) t = curveVelocity I γ (t + c) := by
    by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + c)
    · have hc := curveVelocity_comp (I := I) (γ := γ) (φ := φ) (c := (1 : ℝ)) (t := t)
        ((hasDerivAt_id t).add_const c) hmd
      rwa [one_smul] at hc
    · have hmd' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (s + c)) t := by
        intro hcomp
        apply hmd
        have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s - c) (t + c) :=
          ((hasDerivAt_id (t + c)).sub_const c).differentiableAt.mdifferentiableAt
        have hcomp' : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (u + c)) ((t + c) - c) := by
          simpa only [add_sub_cancel_right] using hcomp
        exact (hcomp'.comp (t + c) hsub_md).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp)
      have h0 : curveVelocity I (fun s ↦ γ (s + c)) t = 0 := by
        rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd']; rfl
      have h1 : curveVelocity I γ (t + c) = 0 := by
        rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]; rfl
      rw [h0, h1]
  rw [curveELength_def, curveELength_def, ← hpre]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) c
  have hemb := (MeasurableEquiv.addRight c).measurableEmbedding
  let F : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
  have hlhs :
      (∫⁻ t in φ ⁻¹' Icc a b,
        ENNReal.ofReal (Real.sqrt (-g (γ (t + c)) (curveVelocity I (fun s ↦ γ (s + c)) t)
          (curveVelocity I (fun s ↦ γ (s + c)) t)))) =
        ∫⁻ t in φ ⁻¹' Icc a b, F (φ t) :=
    setLIntegral_congr_fun (measurableSet_Icc.preimage (measurable_add_const c)) fun t _ ↦ by
      simp only [F, φ, hvel t]
  rw [hlhs]
  exact hmp.setLIntegral_comp_preimage_emb hemb F (Icc a b)

/-- Integral representation of `curveELength` when the Lorentzian speed function is interval
integrable on `[a, b]` (`a ≤ b`). -/
theorem curveELength_eq_ofReal_intervalIntegral
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) volume a b) :
    curveELength g γ a b =
      ENNReal.ofReal
        (∫ t in a..b, Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
  rw [curveELength_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    intervalIntegral.integral_of_le hab]
  have hint_ioc : IntegrableOn
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
      (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
  exact (ofReal_integral_eq_lintegral_ofReal hint_ioc
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).symm

/-- Real-valued integral representation of `curveLength` when the Lorentzian speed function is
interval integrable on `[a, b]` (`a ≤ b`). -/
theorem curveLength_eq_intervalIntegral
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) volume a b) :
    curveLength g γ a b =
      ∫ t in a..b, Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
  rw [curveLength_def, curveELength_eq_ofReal_intervalIntegral hab hint, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _

end CurveLength

/-! ### 2. Lorentzian Distance and Reverse Triangle Inequality -/

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **Lorentzian distance** `d(p, q) ∈ [0, ∞]` on a time-oriented Lorentzian manifold
`(X, g, τ)`: the supremum of `curveELength g γ a b` over all locally Lipschitz future-pointing
causal curves `γ` on `[a, b]` with `γ a = p` and `γ b = q`, defaulting to `0` when no such curve
exists. -/
@[expose]
def dist {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (p q : X) : ℝ≥0∞ :=
  ⨆ (γ : ℝ → X) (a : ℝ) (b : ℝ)
    (_ : IsLipFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q),
    curveELength g γ a b

/-- Unfolding lemma for `Lorentzian.dist`. -/
theorem dist_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (p q : X) :
    dist τ p q =
      ⨆ (γ : ℝ → X) (a : ℝ) (b : ℝ)
        (_ : IsLipFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q),
        curveELength g γ a b := rfl

/-- If `q` is not in the causal future of `p`, then `Lorentzian.dist τ p q = 0`. -/
theorem dist_eq_zero_of_not_lipCausalLe
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) {p q : X} (hpq : ¬ LipCausalLe τ p q) :
    dist τ p q = 0 := by
  rw [dist_def]
  refine le_antisymm (iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
    iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_) bot_le
  exact absurd ((lipCausalLe_iff τ p q).mpr (Or.inr ⟨γ, a, b, hγ, ha, hb⟩)) hpq

/-- In a causally well-behaved spacetime (no closed locally Lipschitz future-pointing causal
curves), the Lorentzian distance from a point to itself vanishes. -/
theorem dist_self_of_isLipCausalSpacetime
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} (hc : IsLipCausalSpacetime τ) (p : X) :
    dist τ p p = 0 := by
  rw [dist_def]
  refine le_antisymm (iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
    iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_) bot_le
  exact absurd (ha.trans hb.symm)
    ((isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve τ).mp hc γ a b hγ)

/-- Any locally Lipschitz future-pointing causal curve from `γ a` to `γ b` lower-bounds
`Lorentzian.dist τ (γ a) (γ b)`. -/
theorem curveELength_le_dist {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ γ a b) :
    curveELength g γ a b ≤ dist τ (γ a) (γ b) := by
  rw [dist_def]
  exact le_iSup₂_of_le γ a <| le_iSup₂_of_le b ⟨hγ, rfl, rfl⟩ le_rfl

/-- Any piecewise-smooth future-pointing causal curve from `γ a` to `γ b` lower-bounds
`Lorentzian.dist τ (γ a) (γ b)`. -/
theorem IsFutureCausalCurveOn.curveELength_le_dist
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn τ γ a b) :
    curveELength g γ a b ≤ dist τ (γ a) (γ b) :=
  Lorentzian.curveELength_le_dist hγ.isLipFutureCausalCurveOn

/-- Helper: concatenating two curves preserving `curveELength` additivity. -/
private theorem exists_isLipFutureCausalCurveOn_concat_length
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ₁ γ₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsLipFutureCausalCurveOn τ γ₁ a₁ b₁) (h₂ : IsLipFutureCausalCurveOn τ γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ (γ : ℝ → X) (a b : ℝ), IsLipFutureCausalCurveOn τ γ a b ∧
      γ a = γ₁ a₁ ∧ γ b = γ₂ b₂ ∧
      curveELength g γ a b = curveELength g γ₁ a₁ b₁ + curveELength g γ₂ a₂ b₂ := by
  classical
  set shift : ℝ := a₂ - b₁
  set γ₂' : ℝ → X := fun t ↦ γ₂ (t + shift)
  have h₂' : IsLipFutureCausalCurveOn τ γ₂' b₁ (b₂ - shift) := by
    have htmp := h₂.comp_add_const (c := shift)
    have hleft : a₂ - shift = b₁ := by dsimp only [shift]; ring
    rwa [hleft] at htmp
  set γ : ℝ → X := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
  have hγ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hγ₂ : EqOn γ γ₂' (Icc b₁ (b₂ - shift)) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [γ, le_rfl, ↓reduceIte, γ₂', shift, add_sub_cancel]; exact hjoin
    · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
  have hcat : IsLipFutureCausalCurveOn τ γ a₁ (b₂ - shift) :=
    (h₁.congr hγ₁).trans (h₂'.congr hγ₂)
  refine ⟨γ, a₁, b₂ - shift, hcat, hγ₁ (left_mem_Icc.mpr h₁.lt.le), ?_, ?_⟩
  · simpa only [γ₂', shift, sub_add_cancel] using hγ₂ (right_mem_Icc.mpr h₂'.lt.le)
  · rw [← Lorentzian.curveELength_add_of_mem_Icc g γ h₁.lt.le h₂'.lt.le,
      curveELength_congr hγ₁, curveELength_congr hγ₂]
    have hshift : curveELength g γ₂' b₁ (b₂ - shift) = curveELength g γ₂ a₂ b₂ := by
      have htmp := curveELength_comp_add_const g γ₂ a₂ b₂ shift
      have hleft : a₂ - shift = b₁ := by dsimp only [shift]; ring
      rwa [hleft] at htmp
    rw [hshift]

private theorem ennreal_add_le_of_forall_lt {a b c : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ c₁ < a, ∀ c₂ < b, c₁ + c₂ ≤ c) : a + b ≤ c := by
  by_contra hnot
  have hlt : c < a + b := lt_of_not_ge hnot
  by_cases ha_top : a = ⊤
  · subst ha_top
    have hc_top : c < ⊤ := hlt.trans_le le_top
    have hc1_top : c + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hc_top, ENNReal.one_lt_top⟩
    have hle := h (c + 1) hc1_top 0 hb
    rw [add_zero] at hle
    have : c < c + 1 := ENNReal.lt_add_right hc_top.ne one_ne_zero
    exact this.not_ge hle
  by_cases hb_top : b = ⊤
  · subst hb_top
    have hc_top : c < ⊤ := hlt.trans_le le_top
    have hc1_top : c + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hc_top, ENNReal.one_lt_top⟩
    have hle := h 0 ha (c + 1) hc1_top
    rw [zero_add] at hle
    have : c < c + 1 := ENNReal.lt_add_right hc_top.ne one_ne_zero
    exact this.not_ge hle
  have hab_top : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha_top, hb_top⟩
  have hc_top : c ≠ ⊤ := (hlt.trans_le le_top).ne
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
  have hlt_real : c.toReal < a.toReal + b.toReal := by
    have := (ENNReal.toReal_lt_toReal hc_top hab_top).mpr hlt
    rwa [ENNReal.toReal_add ha_top hb_top] at this
  set δ : ℝ := min (min a.toReal b.toReal) (a.toReal + b.toReal - c.toReal) / 3
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_lt_a : δ < a.toReal := by
    dsimp only [δ]
    linarith [min_le_left (min a.toReal b.toReal) (a.toReal + b.toReal - c.toReal),
      min_le_left a.toReal b.toReal]
  have hδ_lt_b : δ < b.toReal := by
    dsimp only [δ]
    linarith [min_le_left (min a.toReal b.toReal) (a.toReal + b.toReal - c.toReal),
      min_le_right a.toReal b.toReal]
  have h2δ_lt : 2 * δ < a.toReal + b.toReal - c.toReal := by
    dsimp only [δ]
    have hmin := min_le_right (min a.toReal b.toReal) (a.toReal + b.toReal - c.toReal)
    linarith
  have hc1_lt : ENNReal.ofReal (a.toReal - δ) < a :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) ha_top).mpr (by linarith)
  have hc2_lt : ENNReal.ofReal (b.toReal - δ) < b :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hb_top).mpr (by linarith)
  have hle := h _ hc1_lt _ hc2_lt
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)] at hle
  have hc_lt : c < ENNReal.ofReal (a.toReal - δ + (b.toReal - δ)) := by
    rw [← ENNReal.ofReal_toReal hc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact hc_lt.not_ge hle

/-- **Reverse triangle inequality** for Lorentzian distance: whenever `p ≤ q` and `q ≤ r` in
`LipCausalLe τ`, we have `d(p, q) + d(q, r) ≤ d(p, r)`. -/
theorem dist_triangle {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {p q r : X}
    (hpq : LipCausalLe τ p q) (hqr : LipCausalLe τ q r) :
    dist τ p q + dist τ q r ≤ dist τ p r := by
  by_cases hp0 : dist τ p q = 0
  · rw [hp0, zero_add]
    rcases (lipCausalLe_iff τ p q).mp hpq with rfl | ⟨γ₁, a₁, b₁, hγ₁, ha₁, hb₁⟩
    · exact le_rfl
    · rw [dist_def]
      refine iSup_le fun γ₂ ↦ iSup_le fun a₂ ↦ iSup_le fun b₂ ↦
        iSup_le fun ⟨hγ₂, ha₂, hb₂⟩ ↦ ?_
      obtain ⟨γ, a, b, hγ, ha, hb, hlen⟩ :=
        exists_isLipFutureCausalCurveOn_concat_length hγ₁ hγ₂ (hb₁.trans ha₂.symm)
      have hd := curveELength_le_dist hγ
      rw [ha, ha₁, hb, hb₂] at hd
      exact le_add_self.trans (hlen.symm.trans_le hd)
  by_cases hq0 : dist τ q r = 0
  · rw [hq0, add_zero]
    rcases (lipCausalLe_iff τ q r).mp hqr with rfl | ⟨γ₂, a₂, b₂, hγ₂, ha₂, hb₂⟩
    · exact le_rfl
    · rw [dist_def]
      refine iSup_le fun γ₁ ↦ iSup_le fun a₁ ↦ iSup_le fun b₁ ↦
        iSup_le fun ⟨hγ₁, ha₁, hb₁⟩ ↦ ?_
      obtain ⟨γ, a, b, hγ, ha, hb, hlen⟩ :=
        exists_isLipFutureCausalCurveOn_concat_length hγ₁ hγ₂ (hb₁.trans ha₂.symm)
      have hd := curveELength_le_dist hγ
      rw [ha, ha₁, hb, hb₂] at hd
      exact le_self_add.trans (hlen.symm.trans_le hd)
  refine ennreal_add_le_of_forall_lt (pos_iff_ne_zero.mpr hp0) (pos_iff_ne_zero.mpr hq0)
    fun c₁ hc₁ c₂ hc₂ ↦ ?_
  simp only [dist_def, lt_iSup_iff] at hc₁ hc₂
  rcases hc₁ with ⟨γ₁, a₁, b₁, ⟨hγ₁, ha₁, hb₁⟩, hlen₁⟩
  rcases hc₂ with ⟨γ₂, a₂, b₂, ⟨hγ₂, ha₂, hb₂⟩, hlen₂⟩
  obtain ⟨γ, a, b, hγ, ha, hb, hlen⟩ :=
    exists_isLipFutureCausalCurveOn_concat_length hγ₁ hγ₂ (hb₁.trans ha₂.symm)
  have hd := curveELength_le_dist hγ
  rw [ha, ha₁, hb, hb₂] at hd
  exact (add_le_add hlen₁.le hlen₂.le).trans (hlen.symm.trans_le hd)

end Distance

/-! ### 3. Future-Preserving Causal Isometries and Invariance of Lorentzian Distance -/

section Isometry

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {X₃ : Type*} [TopologicalSpace X₃] [ChartedSpace H₃ X₃] [IsManifold I₃ ∞ X₃]

/-- A **time-orientation-preserving (future-causal) Lorentzian isometry** between time-oriented
smooth manifolds `(X₁, g₁, τ₁)` and `(X₂, g₂, τ₂)`: a smooth pseudo-Riemannian isometry whose
differential preserves future-pointing causal vectors. -/
structure IsFutureCausalIsometry
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := X₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ₁ : TimeOrientation g₁) (τ₂ : TimeOrientation g₂)
    extends PseudoRiemannianIsometry g₁ g₂ where
  /-- Differential preservation of the future causal cone. -/
  map_future_iff' : ∀ (x : X₁) (v : TangentSpace I₁ x),
    IsFutureCausalVector τ₂ (toPseudoRiemannianIsometry x)
      (mfderiv I₁ I₂ toPseudoRiemannianIsometry x v) ↔ IsFutureCausalVector τ₁ x v

namespace IsFutureCausalIsometry

variable {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := X₁)}
  {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
  {g₃ : ContMDiffNondegenerateMetric (I := I₃) (M := X₃)}
  {τ₁ : TimeOrientation g₁} {τ₂ : TimeOrientation g₂} {τ₃ : TimeOrientation g₃}

instance instEquivLike : EquivLike (IsFutureCausalIsometry τ₁ τ₂) X₁ X₂ where
  coe Φ := Φ.toPseudoRiemannianIsometry
  inv Φ := Φ.toPseudoRiemannianIsometry.symm
  left_inv Φ := Φ.left_inv
  right_inv Φ := Φ.right_inv
  coe_injective' Φ Ψ h₁ _ := by
    cases Φ; cases Ψ; congr; exact DFunLike.coe_injective h₁

@[simp, grind =]
theorem coe_toPseudoRiemannianIsometry (Φ : IsFutureCausalIsometry τ₁ τ₂) :
    ⇑Φ.toPseudoRiemannianIsometry = ⇑Φ := rfl

@[ext]
theorem ext {Φ Ψ : IsFutureCausalIsometry τ₁ τ₂} (H : ∀ x, Φ x = Ψ x) : Φ = Ψ :=
  DFunLike.ext Φ Ψ H

protected theorem contMDiff (Φ : IsFutureCausalIsometry τ₁ τ₂) : ContMDiff I₁ I₂ ∞ Φ :=
  Φ.toPseudoRiemannianIsometry.contMDiff

protected theorem continuous (Φ : IsFutureCausalIsometry τ₁ τ₂) : Continuous Φ :=
  Φ.toPseudoRiemannianIsometry.continuous

protected theorem mdifferentiable (Φ : IsFutureCausalIsometry τ₁ τ₂) :
    MDifferentiable I₁ I₂ Φ := Φ.toPseudoRiemannianIsometry.mdifferentiable

protected theorem mdifferentiableAt (Φ : IsFutureCausalIsometry τ₁ τ₂) (x : X₁) :
    MDifferentiableAt I₁ I₂ Φ x := Φ.toPseudoRiemannianIsometry.mdifferentiableAt x

theorem apply_mfderiv (Φ : IsFutureCausalIsometry τ₁ τ₂) (x : X₁)
    (u v : TangentSpace I₁ x) :
    g₂ (Φ x) (mfderiv I₁ I₂ Φ x u) (mfderiv I₁ I₂ Φ x v) = g₁ x u v :=
  Φ.toPseudoRiemannianIsometry.apply_mfderiv x u v

theorem map_future_iff (Φ : IsFutureCausalIsometry τ₁ τ₂) (x : X₁)
    (v : TangentSpace I₁ x) :
    IsFutureCausalVector τ₂ (Φ x) (mfderiv I₁ I₂ Φ x v) ↔ IsFutureCausalVector τ₁ x v :=
  Φ.map_future_iff' x v

theorem map_future (Φ : IsFutureCausalIsometry τ₁ τ₂) (x : X₁)
    {v : TangentSpace I₁ x} (hv : IsFutureCausalVector τ₁ x v) :
    IsFutureCausalVector τ₂ (Φ x) (mfderiv I₁ I₂ Φ x v) :=
  (Φ.map_future_iff x v).mpr hv

/-- Identity future-causal isometry. -/
@[expose]
def refl (τ₁ : TimeOrientation g₁) : IsFutureCausalIsometry τ₁ τ₁ where
  toPseudoRiemannianIsometry := PseudoRiemannianIsometry.refl g₁
  map_future_iff' x v := by
    change IsFutureCausalVector τ₁ (id x) (mfderiv I₁ I₁ id x v) ↔ _
    rw [mfderiv_id]; rfl

@[simp]
theorem refl_apply (τ₁ : TimeOrientation g₁) (x : X₁) : refl τ₁ x = x := rfl

/-- Inverse of a future-causal isometry. -/
@[expose]
def symm (Φ : IsFutureCausalIsometry τ₁ τ₂) : IsFutureCausalIsometry τ₂ τ₁ where
  toPseudoRiemannianIsometry := Φ.toPseudoRiemannianIsometry.symm
  map_future_iff' y w := by
    let x := Φ.toPseudoRiemannianIsometry.symm y
    let v := mfderiv I₂ I₁ Φ.toPseudoRiemannianIsometry.symm y w
    have hcomp : mfderiv I₁ I₂ Φ x v = w := by
      have hid : mfderiv I₂ I₂ (fun z ↦ Φ (Φ.toPseudoRiemannianIsometry.symm z)) y =
          (mfderiv I₁ I₂ Φ x).comp (mfderiv I₂ I₁ Φ.toPseudoRiemannianIsometry.symm y) :=
        mfderiv_comp y (Φ.mdifferentiableAt x)
          (Φ.toPseudoRiemannianIsometry.symm.mdifferentiableAt y)
      have hfun : (fun z ↦ Φ (Φ.toPseudoRiemannianIsometry.symm z)) = id :=
        funext fun z ↦ Φ.toPseudoRiemannianIsometry.apply_symm_apply z
      rw [hfun, mfderiv_id] at hid
      exact (ContinuousLinearMap.ext_iff.mp hid w).symm
    have hpt : Φ x = y := Φ.toPseudoRiemannianIsometry.apply_symm_apply y
    have hcast : ∀ {y' : X₂} (hy : y' = y) {w' : TangentSpace I₂ y'},
        HEq w' w → (IsFutureCausalVector τ₂ y' w' ↔ IsFutureCausalVector τ₂ y w) := by
      rintro _ rfl _ hw; rw [eq_of_heq hw]
    rw [← Φ.map_future_iff x v]
    exact hcast hpt (by rw [hcomp]; exact HEq.refl _)

@[simp]
theorem symm_apply_apply (Φ : IsFutureCausalIsometry τ₁ τ₂) (x : X₁) :
    Φ.symm (Φ x) = x := Φ.toPseudoRiemannianIsometry.symm_apply_apply x

@[simp]
theorem apply_symm_apply (Φ : IsFutureCausalIsometry τ₁ τ₂) (y : X₂) :
    Φ (Φ.symm y) = y := Φ.toPseudoRiemannianIsometry.apply_symm_apply y

/-- Composition of two future-causal isometries. -/
@[expose]
def trans (Φ : IsFutureCausalIsometry τ₁ τ₂) (Ψ : IsFutureCausalIsometry τ₂ τ₃) :
    IsFutureCausalIsometry τ₁ τ₃ where
  toPseudoRiemannianIsometry := Φ.toPseudoRiemannianIsometry.trans Ψ.toPseudoRiemannianIsometry
  map_future_iff' x v := by
    have hcomp : mfderiv I₁ I₃ (Ψ ∘ Φ) x v = mfderiv I₂ I₃ Ψ (Φ x) (mfderiv I₁ I₂ Φ x v) := by
      rw [mfderiv_comp x (Ψ.mdifferentiableAt (Φ x)) (Φ.mdifferentiableAt x)]; rfl
    change IsFutureCausalVector τ₃ (Ψ (Φ x)) (mfderiv I₁ I₃ (Ψ ∘ Φ) x v) ↔ _
    rw [hcomp, Ψ.map_future_iff (Φ x), Φ.map_future_iff x v]

@[simp]
theorem trans_apply (Φ : IsFutureCausalIsometry τ₁ τ₂) (Ψ : IsFutureCausalIsometry τ₂ τ₃)
    (x : X₁) : Φ.trans Ψ x = Ψ (Φ x) := rfl

/-- In Lorentzian signature `(n, 1)`, a pseudo-Riemannian isometry whose differential pairs
negatively with the target time orientation everywhere preserves the future causal cone. -/
@[expose]
def ofTimelikePairing [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {n : ℕ} (hg₁ : IsLorentzianMetric n g₁) (Φ : PseudoRiemannianIsometry g₁ g₂)
    (htime : ∀ x : X₁, g₂ (Φ x) (τ₂ (Φ x)) (mfderiv I₁ I₂ Φ x (τ₁ x)) < 0) :
    IsFutureCausalIsometry τ₁ τ₂ where
  toPseudoRiemannianIsometry := Φ
  map_future_iff' x v := by
    have hg₂ : IsLorentzianMetric n g₂ := (Φ.isLorentzianMetric_iff n).mpr hg₁
    have hT_ftl : IsFutureTimelikeVector τ₂ (Φ x) (mfderiv I₁ I₂ Φ x (τ₁ x)) :=
      (isFutureTimelikeVector_iff _ _ _).mpr
        ⟨by rw [Φ.apply_mfderiv]; exact τ₁.timelike x, htime x⟩
    have hfwd : ∀ u : TangentSpace I₁ x,
        IsFutureCausalVector τ₁ x u → IsFutureCausalVector τ₂ (Φ x) (mfderiv I₁ I₂ Φ x u) := by
      intro u hu
      have hu' := (isFutureCausalVector_iff τ₁ x u).mp hu
      have hu_caus : IsCausalVector g₂ (Φ x) (mfderiv I₁ I₂ Φ x u) :=
        (isCausalVector_iff g₂ _ _).mpr
          ⟨by rw [Φ.apply_mfderiv]; exact hu'.1,
           by simpa only [map_zero] using (Φ.injective_mfderiv x).ne hu.ne_zero⟩
      rcases hg₂.isFutureCausalVector_or_neg τ₂ hu_caus with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · exact hpos
      · exfalso
        have hpair := hg₂.apply_neg_of_isFutureTimelikeVector hT_ftl hneg
        rw [map_neg, Φ.apply_mfderiv] at hpair
        linarith [hu'.2]
    refine ⟨fun hw ↦ ?_, hfwd v⟩
    have hw' := (isFutureCausalVector_iff τ₂ _ _).mp hw
    have hv_caus : IsCausalVector g₁ x v :=
      (isCausalVector_iff g₁ x v).mpr
        ⟨by rw [← Φ.apply_mfderiv x v v]; exact hw'.1,
         fun h0 ↦ hw.ne_zero (by rw [h0, map_zero])⟩
    rcases hg₁.isFutureCausalVector_or_neg τ₁ hv_caus with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact hpos
    · exfalso
      have himg := hfwd (-v) hneg
      rw [map_neg] at himg
      exact hw.not_neg himg

@[simp]
theorem ofTimelikePairing_apply [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {n : ℕ} (hg₁ : IsLorentzianMetric n g₁) (Φ : PseudoRiemannianIsometry g₁ g₂)
    (htime : ∀ x : X₁, g₂ (Φ x) (τ₂ (Φ x)) (mfderiv I₁ I₂ Φ x (τ₁ x)) < 0) (x : X₁) :
    ofTimelikePairing hg₁ Φ htime x = Φ x := rfl

omit [IsManifold I₁ ∞ X₁] [IsManifold I₂ ∞ X₂] in
private theorem isLocalLipschitzCurveOn_comp_contMDiff [I₁.Boundaryless]
    {f : X₁ → X₂} (hf : ContMDiff I₁ I₂ 1 f) {γ : ℝ → X₁} {s : Set ℝ}
    (hγ : IsLocalLipschitzCurveOn I₁ γ s) :
    IsLocalLipschitzCurveOn I₂ (f ∘ γ) s := by
  rw [isLocalLipschitzCurveOn_iff] at hγ ⊢
  refine ⟨hf.continuous.comp_continuousOn hγ.1, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ.2 t₀ ht₀
  have hcd : ContDiffAt ℝ 1 ((extChartAt I₂ (f (γ t₀))) ∘ f ∘ (extChartAt I₁ (γ t₀)).symm)
      (extChartAt I₁ (γ t₀) (γ t₀)) := by
    have h1 := (contMDiffAt_iff.mp (hf (γ t₀))).2
    rw [I₁.range_eq_univ, contDiffWithinAt_univ] at h1
    exact h1.contDiffAt univ_mem
  obtain ⟨K₁, V, hV, hlip₁⟩ := hcd.exists_lipschitzOnWith
  have hcont_chart : ContinuousOn ((extChartAt I₁ (γ t₀)) ∘ γ) u := hlip₀.continuousOn
  have hmem₁ : ((extChartAt I₁ (γ t₀)) ∘ γ) ⁻¹' V ∈ 𝓝[u] t₀ :=
    (hcont_chart t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin hV
  have hmem₂ : (f ∘ γ) ⁻¹' (extChartAt I₂ (f (γ t₀))).source ∈ 𝓝[s] t₀ :=
    ((hf.continuous.comp_continuousOn hγ.1) t₀ ht₀).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (f (γ t₀)))
  have hu' : u ∩ ((extChartAt I₁ (γ t₀)) ∘ γ) ⁻¹' V ∩
      (f ∘ γ) ⁻¹' (extChartAt I₂ (f (γ t₀))).source ∈ 𝓝[s] t₀ := by
    have h1 : u ∩ ((extChartAt I₁ (γ t₀)) ∘ γ) ⁻¹' V ∈ 𝓝[s] t₀ :=
      nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin hmem₁)
    exact inter_mem h1 hmem₂
  refine ⟨_, K₁ * C₀, hu', fun _ ht ↦ ht.2, fun a ha b hb ↦ ?_⟩
  have hinv {q} (hq : q ∈ u) :
      ((extChartAt I₂ ((f ∘ γ) t₀)) ∘ f ∘ (extChartAt I₁ (γ t₀)).symm)
        ((extChartAt I₁ (γ t₀) ∘ γ) q) = ((extChartAt I₂ ((f ∘ γ) t₀)) ∘ (f ∘ γ)) q := by
    simp only [Function.comp_apply, (extChartAt I₁ (γ t₀)).left_inv (hmaps hq)]
  rw [← hinv ha.1.1, ← hinv hb.1.1]
  exact (hlip₁ ha.1.2 hb.1.2).trans <|
    (mul_le_mul_of_nonneg_left (hlip₀ ha.1.1 hb.1.1) zero_le).trans_eq
      (by rw [ENNReal.coe_mul, mul_assoc])

/-- Future-causal isometries push forward locally Lipschitz future-pointing causal curves. -/
theorem isLipFutureCausalCurveOn_comp [I₁.Boundaryless]
    (Φ : IsFutureCausalIsometry τ₁ τ₂) {γ : ℝ → X₁} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ₁ γ a b) :
    IsLipFutureCausalCurveOn τ₂ (Φ ∘ γ) a b := by
  have hlt := hγ.lt
  have hloc := isLocalLipschitzCurveOn_comp_contMDiff (Φ.contMDiff.of_le (by simp))
    hγ.isLocalLipschitzCurveOn
  have hae := ((isLipFutureCausalCurveOn_iff τ₁ γ a b).mp hγ).2.2
  refine (isLipFutureCausalCurveOn_iff τ₂ (Φ ∘ γ) a b).mpr ⟨hlt, hloc, ?_⟩
  filter_upwards [hae] with t ⟨hmd, hfc⟩
  refine ⟨(Φ.mdifferentiableAt (γ t)).comp t hmd, ?_⟩
  change IsFutureCausalVector τ₂ (Φ (γ t)) (curveVelocity I₂ (Φ ∘ γ) t)
  rw [← curveVelocityWithin_univ,
    curveVelocityWithin_map (Φ.mdifferentiableAt (γ t)) uniqueDiffWithinAt_univ
      hmd.mdifferentiableWithinAt,
    curveVelocityWithin_univ]
  exact Φ.map_future (γ t) hfc

/-- Future-causal isometries preserve `IsLipFutureCausalCurveOn`. -/
theorem isLipFutureCausalCurveOn_comp_iff [I₁.Boundaryless] [I₂.Boundaryless]
    (Φ : IsFutureCausalIsometry τ₁ τ₂) {γ : ℝ → X₁} {a b : ℝ} :
    IsLipFutureCausalCurveOn τ₂ (Φ ∘ γ) a b ↔ IsLipFutureCausalCurveOn τ₁ γ a b := by
  refine ⟨fun h ↦ ?_, Φ.isLipFutureCausalCurveOn_comp⟩
  have hcomp : ⇑Φ.symm ∘ (⇑Φ ∘ γ) = γ := funext fun t ↦ Φ.symm_apply_apply (γ t)
  exact hcomp ▸ Φ.symm.isLipFutureCausalCurveOn_comp h

/-- Future-causal isometries preserve the Lipschitz causal preorder `LipCausalLe`. -/
theorem lipCausalLe_iff [I₁.Boundaryless] [I₂.Boundaryless]
    (Φ : IsFutureCausalIsometry τ₁ τ₂) (p q : X₁) :
    LipCausalLe τ₂ (Φ p) (Φ q) ↔ LipCausalLe τ₁ p q := by
  constructor
  · intro h
    rcases (TauCeti.Manifold.lipCausalLe_iff τ₂ (Φ p) (Φ q)).mp h with
      heq | ⟨δ, a, b, hδ, ha, hb⟩
    · have hpq : p = q := Φ.toEquiv.injective heq
      subst hpq; exact .refl τ₁ p
    · refine (TauCeti.Manifold.lipCausalLe_iff τ₁ p q).mpr
        (Or.inr ⟨Φ.symm ∘ δ, a, b, Φ.symm.isLipFutureCausalCurveOn_comp hδ, ?_, ?_⟩)
      · simp [ha]
      · simp [hb]
  · intro h
    rcases (TauCeti.Manifold.lipCausalLe_iff τ₁ p q).mp h with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
    · exact .refl τ₂ (Φ p)
    · exact (TauCeti.Manifold.lipCausalLe_iff τ₂ (Φ (γ a)) (Φ (γ b))).mpr
        (Or.inr ⟨Φ ∘ γ, a, b, Φ.isLipFutureCausalCurveOn_comp hγ, rfl, rfl⟩)

/-- Future-causal isometries preserve `curveELength` for every curve `γ : ℝ → X₁`. -/
theorem curveELength_eq (Φ : IsFutureCausalIsometry τ₁ τ₂) (γ : ℝ → X₁) (a b : ℝ) :
    curveELength g₂ (Φ ∘ γ) a b = curveELength g₁ γ a b := by
  rw [curveELength_def, curveELength_def]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ t
  · have hvel : curveVelocity I₂ (Φ ∘ γ) t = mfderiv I₁ I₂ Φ (γ t) (curveVelocity I₁ γ t) := by
      rw [← curveVelocityWithin_univ,
        curveVelocityWithin_map (Φ.mdifferentiableAt (γ t)) uniqueDiffWithinAt_univ
          hmd.mdifferentiableWithinAt,
        curveVelocityWithin_univ]
    rw [Function.comp_apply, hvel, Φ.apply_mfderiv]
  · have hmd2 : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I₂ (Φ ∘ γ) t := by
      intro h
      apply hmd
      have hcomp : ⇑Φ.symm ∘ (⇑Φ ∘ γ) = γ := funext fun s ↦ Φ.symm_apply_apply (γ s)
      rw [← hcomp]
      exact (Φ.symm.mdifferentiableAt (Φ (γ t))).comp t h
    have hv1 : curveVelocity I₁ γ t = 0 := by
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]; rfl
    have hv2 : curveVelocity I₂ (Φ ∘ γ) t = 0 := by
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd2]; rfl
    simp only [Function.comp_apply, hv1, hv2, map_zero]

/-- Future-causal isometries preserve `curveLength` for every curve `γ : ℝ → X₁`. -/
theorem curveLength_eq (Φ : IsFutureCausalIsometry τ₁ τ₂) (γ : ℝ → X₁) (a b : ℝ) :
    curveLength g₂ (Φ ∘ γ) a b = curveLength g₁ γ a b := by
  rw [curveLength_def, curveLength_def, Φ.curveELength_eq]

/-- Future-causal isometries preserve Lorentzian distance `Lorentzian.dist`. -/
theorem dist_eq [I₁.Boundaryless] [I₂.Boundaryless]
    (Φ : IsFutureCausalIsometry τ₁ τ₂) (p q : X₁) :
    dist τ₂ (Φ p) (Φ q) = dist τ₁ p q := by
  refine le_antisymm ?_ ?_
  · rw [dist_def]
    refine iSup_le fun δ ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun ⟨hδ, ha, hb⟩ ↦ ?_
    let γ : ℝ → X₁ := Φ.symm ∘ δ
    have hγ : IsLipFutureCausalCurveOn τ₁ γ a b := Φ.symm.isLipFutureCausalCurveOn_comp hδ
    have hga : γ a = p := by simp [γ, ha]
    have hgb : γ b = q := by simp [γ, hb]
    have hcomp : Φ ∘ γ = δ := funext fun t ↦ Φ.apply_symm_apply (δ t)
    have hlen : curveELength g₂ δ a b = curveELength g₁ γ a b := by
      calc curveELength g₂ δ a b = curveELength g₂ (Φ ∘ γ) a b := by rw [hcomp]
        _ = curveELength g₁ γ a b := Φ.curveELength_eq γ a b
    rw [hlen, ← hga, ← hgb]
    exact curveELength_le_dist hγ
  · rw [dist_def]
    refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
    have hlen : curveELength g₁ γ a b = curveELength g₂ (Φ ∘ γ) a b :=
      (Φ.curveELength_eq γ a b).symm
    rw [hlen]
    have hca : (Φ ∘ γ) a = Φ p := congrArg Φ ha
    have hcb : (Φ ∘ γ) b = Φ q := congrArg Φ hb
    rw [← hca, ← hcb]
    exact curveELength_le_dist (Φ.isLipFutureCausalCurveOn_comp hγ)

end IsFutureCausalIsometry

end Isometry

/-! ### 4. Minkowski Distance Witnesses -/

section MinkowskiWitnesses

private theorem isFutureCausalVector_minkowski2_iff (x : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    IsFutureCausalVector minkowskiTimeOrientation2 x v ↔
      (v : ℝ × ℝ).1 ^ 2 ≤ (v : ℝ × ℝ).2 ^ 2 ∧ 0 < (v : ℝ × ℝ).2 := by
  rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by nlinarith, by linarith⟩
  · intro ⟨h1, h2⟩
    exact ⟨by nlinarith, by linarith⟩

private theorem minkowskiMetric2_self_neg (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    -minkowskiMetric2 x v v = (v : ℝ × ℝ).2 ^ 2 - (v : ℝ × ℝ).1 ^ 2 := by
  rw [minkowskiMetric2_apply]
  ring

private theorem mfderiv_snd_apply (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd x v : ℝ) = (v : ℝ × ℝ).2 := by
  rw [mfderiv_eq_fderiv, fderiv_snd]
  rfl

/-- Positive witness: in `2`-dimensional Minkowski space, `dist (0, 0) (0, 1) = 1`. -/
theorem dist_minkowski2_vertical :
    dist minkowskiTimeOrientation2 (0, 0) (0, 1) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [dist_def]
    refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
    have hcoord_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 (Prod.snd : ℝ × ℝ → ℝ) :=
      contDiff_snd.contMDiff
    have hae_lip := ((isLipFutureCausalCurveOn_iff minkowskiTimeOrientation2 γ a b).mp hγ).2.2
    have hae_deriv : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        deriv (Prod.snd ∘ γ) t = (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).2 := by
      filter_upwards [hγ.isLocalLipschitzCurveOn.ae_hasDerivAt_comp hcoord_cd] with t ht
      rw [ht.deriv, mfderiv_snd_apply]
    have hae_le :
        (fun t ↦ ENNReal.ofReal (Real.sqrt (-minkowskiMetric2 (γ t)
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t))))
          ≤ᵐ[volume.restrict (Icc a b)]
        (fun t ↦ ENNReal.ofReal (deriv (Prod.snd ∘ γ) t)) := by
      filter_upwards [hae_lip, hae_deriv] with t ⟨_, hfc⟩ hdt
      rw [isFutureCausalVector_minkowski2_iff] at hfc
      rw [minkowskiMetric2_self_neg, hdt]
      apply ENNReal.ofReal_le_ofReal
      have hsq : (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).2 ^ 2 -
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).1 ^ 2 ≤
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).2 ^ 2 := by
        nlinarith [sq_nonneg (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).1]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hfc.2.le)
    have hae_nonneg : ∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 ≤ deriv (Prod.snd ∘ γ) t := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_lip,
        ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_deriv] with
        t ⟨_, hfc⟩ hdt
      rw [isFutureCausalVector_minkowski2_iff] at hfc
      rw [hdt]
      exact hfc.2.le
    have hint_deriv : IntervalIntegrable (deriv (Prod.snd ∘ γ)) volume a b :=
      (hγ.isLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp
        hγ.lt.le hcoord_cd).intervalIntegrable_deriv_of_finiteDimensional
    have hftc : (∫ t in a..b, deriv (Prod.snd ∘ γ) t) = 1 := by
      have h0 := hγ.isLocalLipschitzCurveOn.integral_deriv_comp_eq_sub hγ.lt.le hcoord_cd
      rw [ha, hb] at h0
      simpa only [sub_zero] using h0
    calc curveELength minkowskiMetric2 γ a b
        ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (deriv (Prod.snd ∘ γ) t) := by
          rw [curveELength_def]; exact lintegral_mono_ae hae_le
      _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv (Prod.snd ∘ γ) t) := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ = ENNReal.ofReal (∫ t in a..b, deriv (Prod.snd ∘ γ) t) := by
          rw [intervalIntegral.integral_of_le hγ.lt.le]
          exact (ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp hint_deriv)
            hae_nonneg).symm
      _ = 1 := by rw [hftc, ENNReal.ofReal_one]
  · let γ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (Icc 0 1) :=
      ((contDiff_const.prodMk contDiff_id).contMDiff).contMDiffOn
    have hγ_fc : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ 0 1 := by
      refine IsFutureCausalCurveOn.of_contMDiffOn zero_lt_one hγ_cd fun t ht ↦ ?_
      have hd : HasDerivWithinAt γ (0, 1) (Icc 0 1) t :=
        (hasDerivWithinAt_const t _ 0).prodMk (hasDerivWithinAt_id t (Icc 0 1))
      have hv : (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc 0 1) t : ℝ × ℝ) = (0, 1) := by
        rw [curveVelocityWithin_eq_derivWithin, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      rw [isFutureCausalVector_minkowski2_iff, hv]
      norm_num
    have hlen : curveELength minkowskiMetric2 γ 0 1 = 1 := by
      have hae : (fun t ↦ ENNReal.ofReal (Real.sqrt (-minkowskiMetric2 (γ t)
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t)))) =
          fun _ ↦ 1 := by
        funext t
        have hd : HasDerivAt γ (0, 1) t := (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)
        have hv : (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ) = (0, 1) := by
          rw [curveVelocity_eq_deriv, hd.deriv]
        rw [minkowskiMetric2_self_neg, hv]
        norm_num
      rw [curveELength_def, hae, setLIntegral_const, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, one_mul]
    calc (1 : ℝ≥0∞) = curveELength minkowskiMetric2 γ 0 1 := hlen.symm
      _ ≤ dist minkowskiTimeOrientation2 (γ 0) (γ 1) :=
          Lorentzian.IsFutureCausalCurveOn.curveELength_le_dist hγ_fc
      _ = dist minkowskiTimeOrientation2 (0, 0) (0, 1) := rfl

/-- Negative witness: in `2`-dimensional Minkowski space, the spacelike pair `(0, 0)` and
`(1, 0)` has `dist (0, 0) (1, 0) = 0`. -/
theorem dist_minkowski2_spacelike :
    dist minkowskiTimeOrientation2 (0, 0) (1, 0) = 0 := by
  refine dist_eq_zero_of_not_lipCausalLe minkowskiTimeOrientation2 fun hle ↦ ?_
  rcases (TauCeti.Manifold.lipCausalLe_iff minkowskiTimeOrientation2 (0, 0) (1, 0)).mp hle with
    heq | ⟨γ, a, b, hγ, ha, hb⟩
  · exact one_ne_zero (congrArg Prod.fst heq).symm
  · let f : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1
    have hf_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 f :=
      (contDiff_snd.sub contDiff_fst).contMDiff
    have hae_lip := ((isLipFutureCausalCurveOn_iff minkowskiTimeOrientation2 γ a b).mp hγ).2.2
    have hftc := hγ.isLocalLipschitzCurveOn.integral_deriv_comp_eq_sub hγ.lt.le hf_cd
    have hmf (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f x v : ℝ) = (v : ℝ × ℝ).2 - (v : ℝ × ℝ).1 := by
      have hdf : HasFDerivAt f
          (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
        hasFDerivAt_snd.sub hasFDerivAt_fst
      rw [mfderiv_eq_fderiv, hdf.fderiv]
      rfl
    have hnonneg : (0 : ℝ) ≤ ∫ t in a..b, deriv (f ∘ γ) t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hγ.lt.le ?_
      filter_upwards [hae_lip, hγ.isLocalLipschitzCurveOn.ae_hasDerivAt_comp hf_cd] with
        t ⟨_, hfc⟩ hdt
      change (0 : ℝ) ≤ deriv (f ∘ γ) t
      rw [isFutureCausalVector_minkowski2_iff] at hfc
      rw [hdt.deriv, hmf]
      by_contra hlt
      rw [not_le] at hlt
      have hpos : 0 < (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).2 +
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t : ℝ × ℝ).1 := by linarith [hfc.2]
      nlinarith [hfc.1]
    rw [ha, hb] at hftc
    change ∫ t in a..b, deriv (f ∘ γ) t = (0 - 1) - (0 - 0) at hftc
    linarith

end MinkowskiWitnesses

end Lorentzian

end
