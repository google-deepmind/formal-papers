/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.HalfInextendibleCurve
public import PaperLib.Geometry.Lorentzian.NullCausalityEncoding
public import PaperLib.Geometry.Lorentzian.NullDistanceTopology
public import PaperLib.Geometry.Lorentzian.TimelikeFlow

import PaperLib.Geometry.Lorentzian.CauchyGlobalHyperbolic
import PaperLib.Geometry.Lorentzian.ProductSpacetime

/-!
# Proper Time Functions, Cauchy Level Sets, and Global Causality Encoding

This module develops proper time functions (`Manifold.IsProperTimeFunction`), their equivalence
with having compact Cauchy level sets, global hyperbolicity of spacetimes foliated by Cauchy
level sets, the Cauchy property of complete `h`-steep temporal functions, and the resulting
Sakovich--Sormani / Burtscher--García-Heveling causality encoding corollaries under standard Lean
axioms.

## Main declarations

* `Manifold.IsProperTimeFunction`: time functions `τ` for which `τ ⁻¹' Icc a b` is compact for
  all `a, b ∈ range τ` (`a ≤ b`).
* `Manifold.isInextendibleLipFutureCausalCurve_of_past_and_future`: gluing a past-inextendible
  and a future-inextendible locally Lipschitz causal curve at a common point into a two-sided
  inextendible causal curve.
* `Manifold.isInextendibleLipFutureCausalCurve_timelikeFlow_neg`: global inextendibility of the
  time-reversed `timelikeFlow` trajectory.
* `Manifold.isCauchyTimeFunction_of_isHSteepTemporalFunction`: every `h`-steep temporal function
  with respect to a complete Riemannian metric `h` is a Cauchy time function.
* `Manifold.isLipGloballyHyperbolic_of_forall_isLipCauchySurface`: any Lorentzian spacetime
  admitting a time function whose level sets are all Lipschitz Cauchy surfaces is Lipschitz
  globally hyperbolic.
* `Manifold.isProperTimeFunction_iff_forall_compact_isLipCauchySurface`: a time function `τ` is
  proper if and only if every level set `τ ⁻¹' {a}` (`a ∈ range τ`) is a compact Lipschitz Cauchy
  surface.
* `Manifold.isLipGloballyHyperbolic_of_isProperTimeFunction`: every spacetime admitting a proper
  time function is Lipschitz globally hyperbolic.
* `Manifold.encodesCausality_of_forall_isLipCauchySurface`,
  `Manifold.encodesCausality_of_isProperTimeFunction`,
  `Manifold.exists_encodesCausality_minkowski_witness`: global causality encoding for locally
  anti-Lipschitz time functions with Cauchy level sets or properness, plus a Minkowski witness.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Proper Time Functions -/

section DefsAndBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A time function `τ : X → ℝ` is **proper** if for all `a, b ∈ range τ` with `a ≤ b`, the
preimage `τ ⁻¹' Icc a b` is compact. -/
def IsProperTimeFunction (τ_or : TimeOrientation g) (τ : X → ℝ) : Prop :=
  IsTimeFunction τ_or τ ∧ ∀ a ∈ range τ, ∀ b ∈ range τ, a ≤ b → IsCompact (τ ⁻¹' Icc a b)

theorem isProperTimeFunction_def (τ_or : TimeOrientation g) (τ : X → ℝ) :
    IsProperTimeFunction τ_or τ ↔
      IsTimeFunction τ_or τ ∧ ∀ a ∈ range τ, ∀ b ∈ range τ, a ≤ b → IsCompact (τ ⁻¹' Icc a b) :=
  Iff.rfl

@[simp, grind =]
theorem isProperTimeFunction_iff (τ_or : TimeOrientation g) (τ : X → ℝ) :
    IsProperTimeFunction τ_or τ ↔
      IsTimeFunction τ_or τ ∧ ∀ a ∈ range τ, ∀ b ∈ range τ, a ≤ b → IsCompact (τ ⁻¹' Icc a b) :=
  Iff.rfl

theorem IsProperTimeFunction.isTimeFunction {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsProperTimeFunction τ_or τ) : IsTimeFunction τ_or τ := hτ.1

theorem IsProperTimeFunction.isCompact_preimage_Icc {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsProperTimeFunction τ_or τ) {a b : ℝ} (ha : a ∈ range τ) (hb : b ∈ range τ)
    (hab : a ≤ b) : IsCompact (τ ⁻¹' Icc a b) :=
  hτ.2 a ha b hb hab

theorem IsProperTimeFunction.isCompact_levelSet {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsProperTimeFunction τ_or τ) (a : ℝ) : IsCompact (τ ⁻¹' {a}) := by
  by_cases ha : a ∈ range τ
  · simpa only [Icc_self] using hτ.isCompact_preimage_Icc ha ha le_rfl
  · have he : τ ⁻¹' {a} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ ha ⟨x, hx⟩
    rw [he]; exact isCompact_empty

end DefsAndBasic

/-! ### 2. Gluing Half-Inextendible Causal Curves and Steep Time Functions -/

section GluingAndSteep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- Gluing a past-inextendible locally Lipschitz causal curve `η` starting at `x₀` and a
future-inextendible locally Lipschitz causal curve `γ` starting at `x₀` gives a two-sided
inextendible locally Lipschitz future-pointing causal curve through `x₀` at `t = 0`. -/
theorem isInextendibleLipFutureCausalCurve_of_past_and_future {τ_or : TimeOrientation g}
    {x₀ : X} {η γ : ℝ → X} (hη : IsPastInextendibleLipCausalFrom τ_or x₀ η)
    (hγ : IsFutureInextendibleLipCausalFrom τ_or x₀ γ) :
    IsInextendibleLipFutureCausalCurve τ_or (fun t ↦ if 0 ≤ t then γ t else η (-t)) := by
  let δ : ℝ → X := fun t ↦ if 0 ≤ t then γ t else η (-t)
  have hδ_pos : ∀ {a b : ℝ}, 0 ≤ a → a < b → EqOn δ γ (Icc a b) := fun ha _ t ht ↦ by
    simp only [δ, ha.trans ht.1, ↓reduceIte]
  have hδ_neg : ∀ {a b : ℝ}, a < b → b ≤ 0 → EqOn δ (fun s ↦ η (-s)) (Icc a b) :=
    fun _ hb t ht ↦ by
      rcases (ht.2.trans hb).eq_or_lt with rfl | hlt
      · simp only [δ, le_rfl, ↓reduceIte, neg_zero, hγ.zero_eq, hη.zero_eq]
      · simp only [δ, hlt.not_ge, ↓reduceIte]
  have hpiece_neg : ∀ {a b : ℝ}, a < b → b ≤ 0 → IsLipFutureCausalCurveOn τ_or δ a b :=
    fun hab hb ↦ by
      have hpast := hη.isLipPastCausalCurveOn (neg_nonneg.mpr hb) (neg_lt_neg hab)
      have hfut := hpast.comp_sub_left 0
      rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add] at hfut
      exact (hfut.congr fun t _ ↦ by rw [zero_sub]).congr (hδ_neg hab hb)
  refine (isInextendibleLipFutureCausalCurve_iff τ_or δ).mpr ⟨fun a b hab ↦ ?_, ?_, ?_⟩
  · rcases le_or_gt 0 a with ha | ha
    · exact (hγ.isLipFutureCausalCurveOn ha hab).congr (hδ_pos ha hab)
    · rcases le_or_gt b 0 with hb | hb
      · exact hpiece_neg hab hb
      · exact (hpiece_neg ha le_rfl).trans
          ((hγ.isLipFutureCausalCurveOn le_rfl hb).congr (hδ_pos le_rfl hb))
  · rintro ⟨p, hp⟩
    have hev : (γ : ℝ → X) =ᶠ[atTop] δ :=
      eventually_atTop.mpr ⟨0, fun t ht ↦ by simp only [δ, ht, ↓reduceIte]⟩
    exact hγ.not_tendsto ⟨p, hp.congr' hev.symm⟩
  · rintro ⟨q, hq⟩
    have hcomp : Tendsto (fun s ↦ δ (-s)) atTop (𝓝 q) := hq.comp tendsto_neg_atTop_atBot
    have hev : (η : ℝ → X) =ᶠ[atTop] fun s ↦ δ (-s) :=
      eventually_atTop.mpr ⟨1, fun s hs ↦ by
        simp only [δ, show ¬ (0 : ℝ) ≤ -s by linarith, ↓reduceIte, neg_neg]⟩
    exact hη.not_tendsto ⟨q, hcomp.congr' hev.symm⟩

/-- For any smooth complete Riemannian metric `g_R`, the time-reversed flow curve
`t ↦ timelikeFlow τ_or g_R (-t) x₀` is a two-sided inextendible locally Lipschitz future-pointing
causal curve. -/
theorem isInextendibleLipFutureCausalCurve_timelikeFlow_neg [FiniteDimensional ℝ E] [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless] (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x₀ : X) :
    IsInextendibleLipFutureCausalCurve τ_or (fun t ↦ timelikeFlow τ_or g_R (-t) x₀) := by
  refine (isInextendibleLipFutureCausalCurve_iff _ _).mpr ⟨fun a b hab ↦ ?_, ?_, ?_⟩
  · exact (Manifold.IsFutureTimelikeCurve.isFutureTimelikeCurveOn
      (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp x₀) hab).isLipFutureCausalCurveOn
  · exact not_exists_tendsto_timelikeFlow_neg_atTop τ_or g_R hcomp x₀
  · rintro ⟨q, hq⟩
    have hcomp_t : Tendsto (fun t ↦ timelikeFlow τ_or g_R t x₀) atTop (𝓝 q) := by
      simpa only [Function.comp_def, neg_neg] using hq.comp tendsto_neg_atTop_atBot
    exact not_exists_tendsto_timelikeFlow_atTop τ_or g_R hcomp x₀ ⟨q, hcomp_t⟩

/-- Every `h`-steep temporal function with respect to a complete smooth Riemannian metric `h` is a
Cauchy time function. -/
theorem isCauchyTimeFunction_of_isHSteepTemporalFunction [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space X] [PreconnectedSpace X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    (hcomp :
      let _ : MetricSpace (WithMetric h) := MetricSpace.ofRiemannianMetric I (WithMetric h);
      CompleteSpace (WithMetric h))
    {τ : X → ℝ} (hτ : IsHSteepTemporalFunction τ_or h τ) :
    IsCauchyTimeFunction τ_or τ := by
  let _ : MetricSpace (WithMetric h) := MetricSpace.ofRiemannianMetric I (WithMetric h)
  have htime : IsTimeFunction τ_or τ := IsTemporalFunction.isTimeFunction hg hτ.isTemporalFunction
  rw [isCauchyTimeFunction_iff_tendsto htime]
  intro γ hγ
  have hstrict : StrictMono (τ ∘ γ) := fun a b hab ↦
    htime.strictMono_of_isLipFutureCausalCurveOn
      (((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 a b hab)
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hle_dist : ∀ {a b : ℝ}, a ≤ b →
      dist (WithMetric.toWithMetric h (γ a)) (WithMetric.toWithMetric h (γ b)) ≤
        τ (γ b) - τ (γ a) := fun {a b} hab ↦ by
    apply dist_le_tau_sub_of_isHSteepTemporalFunction hτ
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl τ_or _
    · exact (lipCausalLe_iff τ_or _ _).mpr
        (Or.inr ⟨γ, a, b, ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 a b hlt,
          rfl, rfl⟩)
  refine ⟨?_, ?_⟩
  · by_contra hnt; rw [tendsto_atTop_atTop] at hnt; push Not at hnt; obtain ⟨B, hB⟩ := hnt
    have hbdd : ∀ t : ℝ, τ (γ t) ≤ B := fun t ↦
      let ⟨u, hut, huB⟩ := hB t; (hstrict.monotone hut).trans huB.le
    have hseq : Tendsto (fun m : ℕ ↦ τ (γ m)) atTop (𝓝 (⨆ m : ℕ, τ (γ m))) :=
      tendsto_atTop_ciSup (fun _ _ hmn ↦ hstrict.monotone (by exact_mod_cast hmn))
        ⟨B, mem_upperBounds.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ hbdd m⟩
    have hlim : Tendsto (τ ∘ γ) atTop (𝓝 (⨆ m : ℕ, τ (γ m))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hseq.comp tendsto_nat_floor_atTop)
        ((hseq.comp (tendsto_add_atTop_nat 1)).comp tendsto_nat_floor_atTop)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hstrict.monotone (Nat.floor_le ht)⟩)
        (eventually_atTop.mpr ⟨0, fun t _ ↦
          hstrict.monotone (by exact_mod_cast (Nat.lt_floor_add_one t).le)⟩)
    have hcauchy : Cauchy (Filter.map (WithMetric.toWithMetric h ∘ γ) atTop) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
      refine ⟨(WithMetric.toWithMetric h ∘ γ) '' Ici T₀, image_mem_map (Ici_mem_atTop T₀), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hx_e := hT₀ x hx; have hy_e := hT₀ y hy; rw [Real.dist_eq] at hx_e hy_e
      rcases le_total x y with hxy | hyx
      · exact (hle_dist hxy).trans_lt (by
          dsimp only [Function.comp_apply] at hx_e hy_e
          linarith [abs_lt.mp hx_e, abs_lt.mp hy_e])
      · rw [dist_comm]
        exact (hle_dist hyx).trans_lt (by
          dsimp only [Function.comp_apply] at hx_e hy_e
          linarith [abs_lt.mp hx_e, abs_lt.mp hy_e])
    obtain ⟨p_w, hp_w⟩ := CompleteSpace.complete hcauchy
    exact ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).2.1 ⟨p_w.ofWithMetric,
      WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp
        (Filter.tendsto_def.mpr fun s hs ↦ mem_map.mp (hp_w hs))⟩
  · by_contra hnb; rw [tendsto_atBot_atBot] at hnb; push Not at hnb; obtain ⟨B, hB⟩ := hnb
    have hbdd : ∀ t : ℝ, B ≤ τ (γ t) := fun t ↦
      let ⟨u, hut, huB⟩ := hB t; huB.le.trans (hstrict.monotone hut)
    have hseq : Tendsto (fun m : ℕ ↦ τ (γ (-m))) atTop (𝓝 (⨅ m : ℕ, τ (γ (-m)))) :=
      tendsto_atTop_ciInf (fun _ _ hmn ↦ hstrict.monotone (neg_le_neg (Nat.cast_le.mpr hmn)))
        ⟨B, mem_lowerBounds.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ hbdd (-m)⟩
    have hlim : Tendsto (fun t ↦ τ (γ (-t))) atTop (𝓝 (⨅ m : ℕ, τ (γ (-m)))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((hseq.comp (tendsto_add_atTop_nat 1)).comp tendsto_nat_floor_atTop)
        (hseq.comp tendsto_nat_floor_atTop)
        (eventually_atTop.mpr ⟨0, fun t _ ↦
          hstrict.monotone (neg_le_neg (by exact_mod_cast (Nat.lt_floor_add_one t).le))⟩)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hstrict.monotone (neg_le_neg (Nat.floor_le ht))⟩)
    have hcauchy : Cauchy (Filter.map (fun t ↦ WithMetric.toWithMetric h (γ (-t))) atTop) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
      refine ⟨(fun t ↦ WithMetric.toWithMetric h (γ (-t))) '' Ici T₀,
        image_mem_map (Ici_mem_atTop T₀), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hx_e := hT₀ x hx; have hy_e := hT₀ y hy; rw [Real.dist_eq] at hx_e hy_e
      rcases le_total x y with hxy | hyx
      · rw [dist_comm]
        exact (hle_dist (neg_le_neg hxy)).trans_lt (by linarith [abs_lt.mp hx_e, abs_lt.mp hy_e])
      · exact (hle_dist (neg_le_neg hyx)).trans_lt (by linarith [abs_lt.mp hx_e, abs_lt.mp hy_e])
    obtain ⟨q_w, hq_w⟩ := CompleteSpace.complete hcauchy
    have hbot : Tendsto γ atBot (𝓝 q_w.ofWithMetric) := by
      have ht := WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp
        (Filter.tendsto_def.mpr fun s hs ↦ mem_map.mp (hq_w hs))
      simpa only [Function.comp_def, neg_neg] using ht.comp tendsto_neg_atBot_atTop
    exact ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).2.2 ⟨q_w.ofWithMetric, hbot⟩

end GluingAndSteep

/-! ### 3. Proper Time Function Equivalence and Global Hyperbolicity -/

section ProperEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- If a time function `τ` has the property that every level set `τ ⁻¹' {a}` (`a ∈ range τ`) is
a Lipschitz Cauchy surface, then the spacetime is Lipschitz globally hyperbolic. -/
theorem isLipGloballyHyperbolic_of_forall_isLipCauchySurface [T2Space X]
    [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (hS : ∀ a ∈ range τ, IsLipCauchySurface τ_or (τ ⁻¹' {a})) :
    IsLipGloballyHyperbolic n g τ_or := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNE
  · rw [isLipGloballyHyperbolic_iff]
    exact ⟨hg, isLipCausalSpacetime_of_isTimeFunction hτ, fun x ↦ (IsEmpty.false x).elim⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let γ₀ : ℝ → X := fun t ↦ timelikeFlow τ_or g_R (-t) x₀
  have hγ₀ : IsInextendibleLipFutureCausalCurve τ_or γ₀ :=
    isInextendibleLipFutureCausalCurve_timelikeFlow_neg τ_or g_R hcomp x₀
  let f : ℝ → ℝ := τ ∘ γ₀
  have hf_mono : StrictMono f := fun s t hst ↦
    hτ.strictMono_of_isLipFutureCausalCurveOn
      (((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ₀).1 s t hst)
      (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst
  have hex : ∀ x : X, ∃ t : ℝ, f t = τ x := fun x ↦ by
    obtain ⟨t, ht, -⟩ := (isLipCauchySurface_iff _ _).mp (hS (τ x) (mem_range_self x)) γ₀ hγ₀
    exact ⟨t, ht⟩
  let τ' : X → ℝ := fun x ↦ Classical.choose (hex x)
  have hfτ' : ∀ x : X, f (τ' x) = τ x := fun x ↦ Classical.choose_spec (hex x)
  have hτ'_cont : Continuous τ' := by
    rw [continuous_iff_continuousAt]; intro x
    rw [Metric.continuousAt_iff']; intro ε hε
    have hu : f (τ' x - ε) < τ x := by rw [← hfτ' x]; exact hf_mono (by linarith)
    have hv : τ x < f (τ' x + ε) := by rw [← hfτ' x]; exact hf_mono (by linarith)
    have hnhds : τ ⁻¹' Ioo (f (τ' x - ε)) (f (τ' x + ε)) ∈ 𝓝 x :=
      hτ.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hu hv)
    filter_upwards [hnhds] with y hy
    rw [mem_preimage, mem_Ioo, ← hfτ' y] at hy
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hf_mono.lt_iff_lt.mp hy.1], by linarith [hf_mono.lt_iff_lt.mp hy.2]⟩
  have hτ'_time : IsTimeFunction τ_or τ' := by
    rw [isTimeFunction_iff]
    refine ⟨hτ'_cont, fun p q hpq hpq_ne ↦ ?_⟩
    have hlt := hτ.lt_of_lipCausalLe_ne hpq hpq_ne
    rw [← hfτ' p, ← hfτ' q] at hlt
    exact hf_mono.lt_iff_lt.mp hlt
  have hτ'_cauchy : IsCauchyTimeFunction τ_or τ' := by
    rw [isCauchyTimeFunction_iff]
    refine ⟨hτ'_time, fun s ↦ ?_⟩
    have hpre : τ' ⁻¹' {s} = τ ⁻¹' {f s} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hx ↦ by rw [← hfτ' x, hx], fun hx ↦ hf_mono.injective (by rw [hfτ' x, hx])⟩
    rw [hpre]
    exact hS (f s) (mem_range_self (γ₀ s))
  exact isLipGloballyHyperbolic_of_isCauchyTimeFunction hg hτ'_cauchy

/-- A time function `τ` on a smooth Lorentzian spacetime is **proper** if and only if every level
set `τ ⁻¹' {a}` (`a ∈ range τ`) is a compact Lipschitz Cauchy surface. -/
theorem isProperTimeFunction_iff_forall_compact_isLipCauchySurface [T2Space X]
    [SecondCountableTopology X] [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} (τ : X → ℝ) :
    IsProperTimeFunction τ_or τ ↔
      IsTimeFunction τ_or τ ∧
        ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a}) ∧ IsLipCauchySurface τ_or (τ ⁻¹' {a}) := by
  constructor
  · intro hτ
    refine ⟨hτ.isTimeFunction, fun a ha ↦ ⟨hτ.isCompact_levelSet a, ?_⟩⟩
    rw [isLipCauchySurface_iff]
    intro γ hγ
    have hstrict : StrictMono (τ ∘ γ) := fun s t hst ↦
      hτ.isTimeFunction.strictMono_of_isLipFutureCausalCurveOn
        (((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 s t hst)
        (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst
    suffices hex : ∃ t : ℝ, γ t ∈ τ ⁻¹' {a} by
      obtain ⟨t, ht⟩ := hex
      exact ⟨t, ht, fun s hs ↦ hstrict.injective
        ((mem_singleton_iff.mp (mem_preimage.mp hs)).trans
          (mem_singleton_iff.mp (mem_preimage.mp ht)).symm)⟩
    by_contra hnone
    have hne_a : ∀ t : ℝ, τ (γ t) ≠ a := fun t ht ↦ hnone ⟨t, ht⟩
    have hcont : Continuous (τ ∘ γ) := hτ.isTimeFunction.continuous.comp <|
      continuous_iff_continuousAt.mpr fun t ↦
        ((((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 (t - 1) (t + 1)
          (by linarith)).continuousOn).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    rcases lt_or_gt_of_ne (hne_a 0) with h0_lt | h0_gt
    · have hlt_all : ∀ t : ℝ, τ (γ t) < a := fun t ↦ by
        by_contra! hge
        rcases le_total 0 t with h0t | ht0
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc h0t hcont.continuousOn ⟨h0_lt.le, hge⟩
          exact hne_a s hs
        · have hm : τ (γ t) ≤ τ (γ 0) := hstrict.monotone ht0
          linarith
      have hfut : IsFutureInextendibleLipCausalFrom τ_or (γ 0) γ := by
        rw [isFutureInextendibleLipCausalFrom_iff]
        exact ⟨rfl, fun a' b' _ hab' ↦
            ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 a' b' hab',
          ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).2.1⟩
      have hK := hτ.isCompact_preimage_Icc (mem_range_self (γ 0)) ha h0_lt.le
      have hmaps : MapsTo γ (Ici 0) (τ ⁻¹' Icc (τ (γ 0)) a) := fun t ht ↦
        ⟨hstrict.monotone (mem_Ici.mp ht), (hlt_all t).le⟩
      exact not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom hg hτ.isTimeFunction hK
        hfut hmaps
    · have hgt_all : ∀ t : ℝ, a < τ (γ t) := fun t ↦ by
        by_contra! hle
        rcases le_total t 0 with ht0 | h0t
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 hcont.continuousOn ⟨hle, h0_gt.le⟩
          exact hne_a s hs
        · have hm : τ (γ 0) ≤ τ (γ t) := hstrict.monotone h0t
          linarith
      let η : ℝ → X := fun s ↦ γ (-s)
      have hpast : IsPastInextendibleLipCausalFrom τ_or (γ 0) η := by
        rw [isPastInextendibleLipCausalFrom_iff]
        refine ⟨by simp [η], fun a' b' _ hab' ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
        · have hf := ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).1 (-b') (-a')
            (neg_lt_neg hab')
          have hfut := hf.comp_sub_left 0
          rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add] at hfut
          exact hfut.congr fun t _ ↦ by dsimp only [η]; rw [zero_sub]
        · exact ((isInextendibleLipFutureCausalCurve_iff _ _).mp hγ).2.2 ⟨q, by
            simpa only [Function.comp_def, η, neg_neg] using hq.comp tendsto_neg_atBot_atTop⟩
      have hK := hτ.isCompact_preimage_Icc ha (mem_range_self (γ 0)) h0_gt.le
      have hmaps : MapsTo η (Ici 0) (τ ⁻¹' Icc a (τ (γ 0))) := fun s hs ↦
        ⟨(hgt_all (-s)).le, hstrict.monotone (neg_nonpos.mpr (mem_Ici.mp hs))⟩
      exact not_mapsTo_isCompact_of_isPastInextendibleLipCausalFrom hg hτ.isTimeFunction hK
        hpast hmaps
  · rintro ⟨hτ, hS⟩
    refine ⟨hτ, fun a ha b hb hab ↦ ?_⟩
    rcases hab.eq_or_lt with rfl | hab_lt
    · simpa only [Icc_self] using (hS a ha).1
    obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    have hK_w : IsSeqCompact (WithMetric.toWithMetric g_R '' (τ ⁻¹' Icc a b)) := by
      intro y_seq hy_seq
      let x_seq : ℕ → X := fun k ↦ (y_seq k).ofWithMetric
      have hx_mem : ∀ k, τ (x_seq k) ∈ Icc a b := fun k ↦ by
        obtain ⟨x, hx, hxy⟩ := hy_seq k
        have hxeq : x_seq k = x := by simp [x_seq, ← hxy]
        rwa [hxeq]
      have hα_inext : ∀ k,
          IsInextendibleLipFutureCausalCurve τ_or (fun t ↦ timelikeFlow τ_or g_R (-t) (x_seq k)) :=
        fun k ↦ isInextendibleLipFutureCausalCurve_timelikeFlow_neg τ_or g_R hcomp (x_seq k)
      have hit_a : ∀ k, ∃ s ≤ (0 : ℝ), τ (timelikeFlow τ_or g_R (-s) (x_seq k)) = a := fun k ↦ by
        obtain ⟨s, hs, -⟩ := (isLipCauchySurface_iff _ _).mp (hS a ha).2 _ (hα_inext k)
        have hmono : StrictMono (fun t ↦ τ (timelikeFlow τ_or g_R (-t) (x_seq k))) := fun u v huv ↦
          (strictAnti_timeFunction_comp_timelikeFlow τ_or g_R hcomp hτ (x_seq k)) (neg_lt_neg huv)
        have hfa : τ (timelikeFlow τ_or g_R (-s) (x_seq k)) = a := by simpa using hs
        have hf0 : a ≤ τ (timelikeFlow τ_or g_R (-(0 : ℝ)) (x_seq k)) := by
          simpa using (hx_mem k).1
        have hs_le : s ≤ 0 := not_lt.mp fun hlt ↦ by
          have hlt' := hmono hlt
          dsimp only at hlt'
          linarith [hfa, hf0]
        exact ⟨s, hs_le, hfa⟩
      have hit_b : ∀ k, ∃ t ≥ (0 : ℝ), τ (timelikeFlow τ_or g_R (-t) (x_seq k)) = b := fun k ↦ by
        obtain ⟨t, ht, -⟩ := (isLipCauchySurface_iff _ _).mp (hS b hb).2 _ (hα_inext k)
        have hmono : StrictMono (fun t ↦ τ (timelikeFlow τ_or g_R (-t) (x_seq k))) := fun u v huv ↦
          (strictAnti_timeFunction_comp_timelikeFlow τ_or g_R hcomp hτ (x_seq k)) (neg_lt_neg huv)
        have hfb : τ (timelikeFlow τ_or g_R (-t) (x_seq k)) = b := by simpa using ht
        have hf0 : τ (timelikeFlow τ_or g_R (-(0 : ℝ)) (x_seq k)) ≤ b := by
          simpa using (hx_mem k).2
        have ht_ge : 0 ≤ t := not_lt.mp fun hlt ↦ by
          have hlt' := hmono hlt
          dsimp only at hlt'
          linarith [hfb, hf0]
        exact ⟨t, ht_ge, hfb⟩
      choose s_seq hs_nonpos hs_eq using hit_a
      choose t_seq ht_nonneg ht_eq using hit_b
      let p_seq : ℕ → X := fun k ↦ timelikeFlow τ_or g_R (-s_seq k) (x_seq k)
      have hp_mem : ∀ k, p_seq k ∈ τ ⁻¹' {a} := fun k ↦ hs_eq k
      obtain ⟨p, hpS, φ, hφ_mono, hp_tend⟩ := (hS a ha).1.isSeqCompact hp_mem
      have hαp_inext : IsInextendibleLipFutureCausalCurve τ_or
          (fun u ↦ timelikeFlow τ_or g_R (-u) p) :=
        isInextendibleLipFutureCausalCurve_timelikeFlow_neg τ_or g_R hcomp p
      obtain ⟨u_b, hu_b, -⟩ := (isLipCauchySurface_iff _ _).mp (hS b hb).2 _ hαp_inext
      have h_ub_gt : b < τ (timelikeFlow τ_or g_R (-(u_b + 1)) p) := by
        have hmono : StrictMono (fun u ↦ τ (timelikeFlow τ_or g_R (-u) p)) := fun u v huv ↦
          (strictAnti_timeFunction_comp_timelikeFlow τ_or g_R hcomp hτ p) (neg_lt_neg huv)
        have h1 : τ (timelikeFlow τ_or g_R (-u_b) p) = b := by simpa using hu_b
        have hlt := hmono (lt_add_one u_b)
        dsimp only at hlt
        linarith
      have htend_u : Tendsto (fun k ↦ τ (timelikeFlow τ_or g_R (-(u_b + 1)) (p_seq (φ k)))) atTop
          (𝓝 (τ (timelikeFlow τ_or g_R (-(u_b + 1)) p))) :=
        hτ.continuous.continuousAt.tendsto.comp <|
          ((contMDiff_timelikeFlow_right τ_or g_R hcomp (-(u_b + 1))).continuous.continuousAt
            ).tendsto.comp hp_tend
      obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_u (Ioi_mem_nhds h_ub_gt))
      let T_seq : ℕ → ℝ := fun k ↦ t_seq k - s_seq k
      have hT_bd : ∀ k ≥ K, T_seq (φ k) < u_b + 1 := fun k hk ↦ by
        have hgt_b : b < τ (timelikeFlow τ_or g_R (-(u_b + 1)) (p_seq (φ k))) := hK k hk
        have heq_b : τ (timelikeFlow τ_or g_R (-T_seq (φ k)) (p_seq (φ k))) = b := by
          have hadd := timelikeFlow_add τ_or g_R hcomp (-T_seq (φ k)) (-s_seq (φ k)) (x_seq (φ k))
          have hsum : -T_seq (φ k) + -s_seq (φ k) = -t_seq (φ k) := by dsimp [T_seq]; ring
          rw [hsum] at hadd
          dsimp only [p_seq]; rw [← hadd]; exact ht_eq (φ k)
        have hmono : StrictMono (fun u ↦ τ (timelikeFlow τ_or g_R (-u) (p_seq (φ k)))) :=
          fun u v huv ↦ (strictAnti_timeFunction_comp_timelikeFlow τ_or g_R hcomp hτ
            (p_seq (φ k))) (neg_lt_neg huv)
        by_contra! hle
        exact hgt_b.not_ge (heq_b ▸ hmono.monotone hle)
      have hT_nonneg : ∀ k, 0 ≤ -s_seq k ∧ -s_seq k ≤ T_seq k := fun k ↦
        ⟨neg_nonneg.mpr (hs_nonpos k), by dsimp [T_seq]; linarith [ht_nonneg k]⟩
      let u_seq : ℕ → ℝ := fun k ↦ if K ≤ k then -s_seq (φ k) else 0
      have hu_Icc : ∀ k, u_seq k ∈ Icc 0 (u_b + 1) := fun k ↦ by
        dsimp only [u_seq]; split_ifs with hk
        · exact ⟨(hT_nonneg (φ k)).1, (hT_nonneg (φ k)).2.trans (hT_bd k hk).le⟩
        · have hub_nn : 0 ≤ u_b + 1 := by
            have := (hT_nonneg (φ K)).1.trans ((hT_nonneg (φ K)).2.trans (hT_bd K le_rfl).le)
            exact this
          exact ⟨le_rfl, hub_nn⟩
      obtain ⟨u_star, _, ψ, hψ_mono, hu_tend⟩ := isCompact_Icc.isSeqCompact hu_Icc
      let ρ : ℕ → ℕ := fun k ↦ φ (ψ k)
      have hρ_mono : StrictMono ρ := hφ_mono.comp hψ_mono
      have hu_sub : Tendsto (fun k ↦ -s_seq (ρ k)) atTop (𝓝 u_star) :=
        hu_tend.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ by
          simp [u_seq, ρ, hk.trans (hψ_mono.id_le k)]⟩)
      have hp_sub : Tendsto (fun k ↦ p_seq (ρ k)) atTop (𝓝 p) :=
        hp_tend.comp hψ_mono.tendsto_atTop
      let x_lim : X := timelikeFlow τ_or g_R (-u_star) p
      have hx_lim_tend : Tendsto (fun k ↦ x_seq (ρ k)) atTop (𝓝 x_lim) := by
        have hpair := (hu_sub.neg).prodMk_nhds hp_sub
        have ht := (continuous_timelikeFlow_uncurry τ_or g_R hcomp).continuousAt.tendsto.comp hpair
        refine ht.congr fun k ↦ ?_
        have hadd := timelikeFlow_add τ_or g_R hcomp (s_seq (ρ k)) (-s_seq (ρ k)) (x_seq (ρ k))
        have hsum : s_seq (ρ k) + -s_seq (ρ k) = 0 := add_neg_cancel _
        rw [hsum, timelikeFlow_zero] at hadd
        simpa only [Function.comp_apply, neg_neg, p_seq] using hadd.symm
      have hx_lim_mem : x_lim ∈ τ ⁻¹' Icc a b :=
        (isClosed_Icc.preimage hτ.continuous).mem_of_tendsto hx_lim_tend
          (Eventually.of_forall fun k ↦ hx_mem (ρ k))
      refine ⟨WithMetric.toWithMetric g_R x_lim, mem_image_of_mem _ hx_lim_mem, ρ, hρ_mono, ?_⟩
      exact (WithMetric.continuous_toWithMetric.tendsto x_lim).comp hx_lim_tend
    have himg := hK_w.isCompact.image (WithMetric.continuous_ofWithMetric (g := g_R))
    simpa only [image_image, WithMetric.ofWithMetric_toWithMetric, image_id'] using himg

/-- Every smooth Lorentzian spacetime admitting a proper time function is Lipschitz globally
hyperbolic. -/
theorem isLipGloballyHyperbolic_of_isProperTimeFunction [T2Space X] [SecondCountableTopology X]
    [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsProperTimeFunction τ_or τ) :
    IsLipGloballyHyperbolic n g τ_or :=
  isLipGloballyHyperbolic_of_forall_isLipCauchySurface hg hτ.isTimeFunction fun a ha ↦
    (((isProperTimeFunction_iff_forall_compact_isLipCauchySurface hg τ).mp hτ).2 a ha).2

end ProperEquivalence

/-! ### 4. Global Causality Encoding Corollaries and Minkowski Witness -/

section EncodingCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **Cauchy level-set causality encoding (`[BuGH, Thm. 1.9]` / `[SakSor]`)**: if `τ` is a locally
anti-Lipschitz time function whose level sets `τ ⁻¹' {a}` (`a ∈ range τ`) are all Lipschitz Cauchy
surfaces, then `τ` globally encodes causality. -/
theorem encodesCausality_of_forall_isLipCauchySurface [T2Space X] [SecondCountableTopology X]
    [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsLipCauchySurface τ_or (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ := by
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  refine encodesCausality_of_forall_pastInextendible_meets_levelSet hg hτ fun a ha q hqa η hη ↦ ?_
  let γ_fut : ℝ → X := fun t ↦ timelikeFlow τ_or g_R (-t) q
  have hγ_fut : IsFutureInextendibleLipCausalFrom τ_or q γ_fut := by
    rw [isFutureInextendibleLipCausalFrom_iff]
    refine ⟨by simp [γ_fut], fun u v _ huv ↦ ?_,
      not_exists_tendsto_timelikeFlow_neg_atTop τ_or g_R hcomp q⟩
    exact (Manifold.IsFutureTimelikeCurve.isFutureTimelikeCurveOn
      (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp q) huv).isLipFutureCausalCurveOn
  let δ : ℝ → X := fun t ↦ if 0 ≤ t then γ_fut t else η (-t)
  have hδ := isInextendibleLipFutureCausalCurve_of_past_and_future hη hγ_fut
  obtain ⟨t, ht, -⟩ := (isLipCauchySurface_iff _ _).mp (hS a ha) δ hδ
  have hstrict : StrictMono (τ ∘ δ) := fun u v huv ↦
    hτ.isTimeFunction.strictMono_of_isLipFutureCausalCurveOn
      (((isInextendibleLipFutureCausalCurve_iff _ _).mp hδ).1 u v huv)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  have hδt : τ (δ t) = a := by simpa using ht
  have hδ0 : δ 0 = q := by simp [δ, γ_fut]
  have ht_le : t ≤ 0 := not_lt.mp fun h0t ↦ by
    have hlt := hstrict h0t
    dsimp only [Function.comp_apply] at hlt
    linarith [hδ0 ▸ hqa, hδt]
  refine ⟨-t, neg_nonneg.mpr ht_le, ?_⟩
  rcases ht_le.eq_or_lt with rfl | hlt
  · simp only [neg_zero, hη.zero_eq, ← hδ0, hδt]
  · simpa only [δ, hlt.not_ge, ↓reduceIte] using hδt

/-- **Proper time function causality encoding (`[SakSor, Thm. 4.1]`)**: every locally
anti-Lipschitz proper time function globally encodes causality. -/
theorem encodesCausality_of_isProperTimeFunction [T2Space X] [SecondCountableTopology X]
    [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hanti : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hprop : IsProperTimeFunction τ_or τ) :
    EncodesCausality τ_or τ :=
  encodesCausality_of_forall_isLipCauchySurface hg hanti fun a ha ↦
    (((isProperTimeFunction_iff_forall_compact_isLipCauchySurface hg τ).mp hprop).2 a ha).2

/-- Non-vacuity witness: on `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`, there exist
a complete Riemannian metric `h` and a locally anti-Lipschitz Cauchy time function `τ` that globally
encodes causality (`EncodesCausality minkowskiTimeOrientation2 τ`). -/
theorem exists_encodesCausality_minkowski_witness :
    ∃ (h : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
      (τ : ℝ × ℝ → ℝ),
      IsLocallyAntiLipschitzTimeFunction minkowskiTimeOrientation2 h τ ∧
      IsCauchyTimeFunction minkowskiTimeOrientation2 τ ∧
      EncodesCausality minkowskiTimeOrientation2 τ := by
  obtain ⟨h, τ, hcomp, hsteep⟩ := minkowski_exists_complete_isHSteepTemporalFunction
  have hanti := isLocallyAntiLipschitzTimeFunction_of_isHSteepTemporalFunction hsteep
  have hcauchy := isCauchyTimeFunction_of_isHSteepTemporalFunction
    isLorentzianMetric_minkowskiMetric2 hcomp hsteep
  exact ⟨h, τ, hanti, hcauchy, encodesCausality_of_forall_isLipCauchySurface
    isLorentzianMetric_minkowskiMetric2 hanti fun a _ ↦
      ((isCauchyTimeFunction_iff _ _).mp hcauchy).2 a⟩

end EncodingCorollaries

end Manifold

end
