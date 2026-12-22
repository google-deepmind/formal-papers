/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Unique-Maximizer Compact Danskin Envelopes and Probability Ambiguity Sets

Unique-maximizer continuity on compact parameter sets, Fréchet and Hilbert-space Danskin envelope
differentiability without an a priori continuous maximizer selection, and probability-measure
expectation envelope differentiability over weakly compact ambiguity sets.

## Main declarations

* `Optimization.exists_nhds_isMaxOn_of_isCompact`: neighborhood maximizer selection on a nonempty
  compact set when `φ x` is continuous on `C` near `x₀`.
* `Optimization.continuousAt_argmax_of_unique_isMaxOn`: continuity and identification `u x₀ = y₀`
  of any local maximizer selection under uniform convergence to `φ x₀` and uniqueness of the
  maximizer `y₀ ∈ C` at `x₀`.
* `Optimization.hasFDerivAt_sSup_of_unique_isMaxOn`,
  `Optimization.hasGradientAt_sSup_of_unique_isMaxOn`: unique-maximizer compact Danskin envelope
  differentiability (normed-space Fréchet and complete inner-product-space gradient forms) built on
  `Optimization.hasFDerivAt_sSup_of_isMaxOn` and `Optimization.hasGradientAt_sSup_of_isMaxOn`.
* `Optimization.hasGradientAt_integral_probabilityMeasure`: dominated differentiation under a
  probability-measure Bochner integral.
* `Optimization.hasGradientAt_sSup_integral_probabilityMeasure`: Danskin gradient formula for
  suprema of expectations over nonempty weakly compact sets of probability measures with a unique
  maximizer at `w₀`.

## References

* Yves Rychener, Daniel Kuhn, Tobias Sutter, *End-to-End Learning for Stochastic Optimization: A
  Bayesian Perspective*, arXiv:2306.04174 (2023) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Unique-maximizer continuity on compact parameter sets -/

section UniqueArgmax

/-- On a nonempty compact subset `C` of a topological space, if `φ x` is continuous on `C` for all
`x` near `x₀`, then there exists a selector `u : X → Y` maximizing `φ x` over `C` near `x₀`. -/
public theorem exists_nhds_isMaxOn_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set Y} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {φ : X → Y → ℝ} {x₀ : X} (hcont : ∀ᶠ x in 𝓝 x₀, ContinuousOn (φ x) C) :
    ∃ u : X → Y, ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x) := by
  classical
  let u : X → Y := fun x ↦
    if h : ∃ y ∈ C, IsMaxOn (φ x) C y then h.choose else hC_ne.some
  refine ⟨u, ?_⟩
  filter_upwards [hcont] with x hx
  have hex : ∃ y ∈ C, IsMaxOn (φ x) C y := hC_comp.exists_isMaxOn hC_ne hx
  simpa [u, hex] using hex.choose_spec

/-- **Unique-maximizer continuity on compact sets**: if `u x` maximizes `φ x` on compact `C` near
`x₀`, `φ x₀` is continuous on `C` with unique maximizer `y₀ ∈ C`, and `φ x` converges uniformly on
`C` to `φ x₀` as `x → x₀`, then `ContinuousAt u x₀` and `u x₀ = y₀`. -/
public theorem continuousAt_argmax_of_unique_isMaxOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set Y} (hC_comp : IsCompact C) {φ : X → Y → ℝ} {u : X → Y}
    {x₀ : X} {y₀ : Y}
    (hu_max : ∀ᶠ x in 𝓝 x₀, u x ∈ C ∧ IsMaxOn (φ x) C (u x))
    (hcont₀ : ContinuousOn (φ x₀) C)
    (hy₀ : y₀ ∈ C)
    (huniq : IsMaxOn (φ x₀) C y₀ ∧ ∀ y ∈ C, IsMaxOn (φ x₀) C y → y = y₀)
    (hunif : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ C, |φ x y - φ x₀ y| ≤ ε) :
    ContinuousAt u x₀ ∧ u x₀ = y₀ := by
  have hu₀_mem : u x₀ ∈ C ∧ IsMaxOn (φ x₀) C (u x₀) := hu_max.self_of_nhds
  have hu₀ : u x₀ = y₀ := huniq.2 (u x₀) hu₀_mem.1 hu₀_mem.2
  refine ⟨?_, hu₀⟩
  rw [ContinuousAt, hu₀, _root_.tendsto_nhds]
  intro V hV_open hy₀V
  let K : Set Y := C \ V
  have hK_comp : IsCompact K := hC_comp.diff hV_open
  by_cases hK_ne : K.Nonempty
  · obtain ⟨z, hzK, hzmax⟩ := hK_comp.exists_isMaxOn hK_ne (hcont₀.mono sdiff_subset)
    have hlt : φ x₀ z < φ x₀ y₀ := by
      by_contra hle
      push Not at hle
      have hmax_z : IsMaxOn (φ x₀) C z := fun y hy ↦ (huniq.1 hy).trans hle
      have hzeq : z = y₀ := huniq.2 z hzK.1 hmax_z
      exact hzK.2 (hzeq ▸ hy₀V)
    let ε : ℝ := (φ x₀ y₀ - φ x₀ z) / 3
    have hε : 0 < ε := div_pos (sub_pos.2 hlt) (by norm_num)
    filter_upwards [hu_max, hunif ε hε] with x hxmax hunif_x
    by_contra hnotV
    have huxK : u x ∈ K := ⟨hxmax.1, hnotV⟩
    have h1 : φ x₀ (u x) ≤ φ x₀ z := hzmax huxK
    have h2 : φ x (u x) - φ x₀ (u x) ≤ ε := (abs_le.1 (hunif_x (u x) hxmax.1)).2
    have h3 : -ε ≤ φ x y₀ - φ x₀ y₀ := (abs_le.1 (hunif_x y₀ hy₀)).1
    have h4 : φ x y₀ ≤ φ x (u x) := hxmax.2 hy₀
    dsimp only [ε] at h2 h3
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    filter_upwards [hu_max] with x hxmax
    by_contra hnotV
    have huxK : u x ∈ K := ⟨hxmax.1, hnotV⟩
    rw [hK_ne] at huxK
    exact huxK

end UniqueArgmax

/-! ### Unique-maximizer compact Danskin envelope theorems -/

section UniqueCompactDanskin

/-- **Unique-maximizer compact Danskin theorem (Fréchet derivative form)**: if `C` is nonempty and
compact, `φ x` is continuous on `C` near `x₀` and converges uniformly on `C` to `φ x₀` as
`x → x₀`, `y₀ ∈ C` is the unique maximizer of `φ x₀` on `C`, `x ↦ φ x y` has Fréchet derivative
`dx x y` near `(x₀, y₀)`, and `Function.uncurry dx` is continuous at `(x₀, y₀)`, then
`HasFDerivAt (fun x ↦ sSup ((φ x) '' C)) (dx x₀ y₀) x₀`. -/
public theorem hasFDerivAt_sSup_of_unique_isMaxOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace Y] {C : Set Y} (hC_ne : C.Nonempty)
    (hC_comp : IsCompact C) {φ : X → Y → ℝ} {dx : X → Y → (X →L[ℝ] ℝ)} {x₀ : X} {y₀ : Y}
    (hφ_cont : ∀ᶠ x in 𝓝 x₀, ContinuousOn (φ x) C)
    (hφ_unif : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ C, |φ x y - φ x₀ y| ≤ ε)
    (hy₀ : y₀ ∈ C)
    (huniq : IsMaxOn (φ x₀) C y₀ ∧ ∀ y ∈ C, IsMaxOn (φ x₀) C y → y = y₀)
    (hφ_deriv : ∀ᶠ p in 𝓝 (x₀, y₀), HasFDerivAt (fun x ↦ φ x p.2) (dx p.1 p.2) p.1)
    (hdx_cont : ContinuousAt (Function.uncurry dx) (x₀, y₀)) :
    HasFDerivAt (fun x ↦ sSup ((φ x) '' C)) (dx x₀ y₀) x₀ := by
  obtain ⟨u, hu_max⟩ := exists_nhds_isMaxOn_of_isCompact hC_ne hC_comp hφ_cont
  obtain ⟨hu_cont, hu₀⟩ := continuousAt_argmax_of_unique_isMaxOn hC_comp hu_max
    hφ_cont.self_of_nhds hy₀ huniq hφ_unif
  rw [← hu₀] at hφ_deriv hdx_cont ⊢
  exact hasFDerivAt_sSup_of_isMaxOn hu_max hu_cont hφ_deriv hdx_cont

/-- **Unique-maximizer compact Danskin theorem (Hilbert-space gradient form)**: if `C` is nonempty
and compact, `φ x` is continuous on `C` near `x₀` and converges uniformly on `C` to `φ x₀` as
`x → x₀`, `y₀ ∈ C` is the unique maximizer of `φ x₀` on `C`, `x ↦ φ x y` has gradient `gx x y`
near `(x₀, y₀)`, and `Function.uncurry gx` is continuous at `(x₀, y₀)`, then
`HasGradientAt (fun x ↦ sSup ((φ x) '' C)) (gx x₀ y₀) x₀`. -/
public theorem hasGradientAt_sSup_of_unique_isMaxOn {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [TopologicalSpace Y]
    {C : Set Y} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {φ : X → Y → ℝ} {gx : X → Y → X} {x₀ : X} {y₀ : Y}
    (hφ_cont : ∀ᶠ x in 𝓝 x₀, ContinuousOn (φ x) C)
    (hφ_unif : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ C, |φ x y - φ x₀ y| ≤ ε)
    (hy₀ : y₀ ∈ C)
    (huniq : IsMaxOn (φ x₀) C y₀ ∧ ∀ y ∈ C, IsMaxOn (φ x₀) C y → y = y₀)
    (hφ_grad : ∀ᶠ p in 𝓝 (x₀, y₀), HasGradientAt (fun x ↦ φ x p.2) (gx p.1 p.2) p.1)
    (hgx_cont : ContinuousAt (Function.uncurry gx) (x₀, y₀)) :
    HasGradientAt (fun x ↦ sSup ((φ x) '' C)) (gx x₀ y₀) x₀ := by
  obtain ⟨u, hu_max⟩ := exists_nhds_isMaxOn_of_isCompact hC_ne hC_comp hφ_cont
  obtain ⟨hu_cont, hu₀⟩ := continuousAt_argmax_of_unique_isMaxOn hC_comp hu_max
    hφ_cont.self_of_nhds hy₀ huniq hφ_unif
  rw [← hu₀] at hφ_grad hgx_cont ⊢
  exact hasGradientAt_sSup_of_isMaxOn hu_max hu_cont hφ_grad hgx_cont

end UniqueCompactDanskin

/-! ### Expectation-over-ProbabilityMeasure Danskin differentiation -/

section ProbabilityMeasureDanskin

private lemma norm_innerSL_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (v : X) :
    ‖innerSL ℝ v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun u ↦ ?_
  simpa [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v u

/-- Dominated differentiation under a probability-measure Bochner integral: if `w ↦ f w y` has
gradient `gx w y` near `w₀` uniformly bounded by `M` with measurability in `y` and `f w₀`
integrable against `Q`, then `w ↦ ∫ y, f w y ∂Q` has gradient `∫ y, gx w₀ y ∂Q` at `w₀`. -/
public theorem hasGradientAt_integral_probabilityMeasure {X 𝒴 : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [MeasurableSpace 𝒴]
    {f : X → 𝒴 → ℝ} {gx : X → 𝒴 → X} {w₀ : X} {M : ℝ} (Q : ProbabilityMeasure 𝒴)
    (hf_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (f w) (Q : Measure 𝒴))
    (hf_int : Integrable (f w₀) (Q : Measure 𝒴))
    (hgx_meas : AEStronglyMeasurable (gx w₀) (Q : Measure 𝒴))
    (hgx_bound : ∀ᶠ w in 𝓝 w₀, ∀ y : 𝒴, ‖gx w y‖ ≤ M)
    (hf_grad : ∀ᶠ w in 𝓝 w₀, ∀ y : 𝒴, HasGradientAt (fun z ↦ f z y) (gx w y) w) :
    HasGradientAt (fun w ↦ ∫ y, f w y ∂Q) (∫ y, gx w₀ y ∂Q) w₀ := by
  obtain ⟨s, hs_mem, hs_spec⟩ := (hgx_bound.and hf_grad).exists_mem
  have hgx_int : Integrable (gx w₀) (Q : Measure 𝒴) :=
    (integrable_const M).mono' hgx_meas
      (Eventually.of_forall fun y ↦ (hs_spec w₀ (mem_of_mem_nhds hs_mem)).1 y)
  have hfderiv : HasFDerivAt (fun w ↦ ∫ y, f w y ∂(Q : Measure 𝒴))
      (∫ y, innerSL ℝ (gx w₀ y) ∂(Q : Measure 𝒴)) w₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs_mem hf_meas hf_int
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable hgx_meas)
      (Eventually.of_forall fun y w hw ↦
        (norm_innerSL_le (gx w y)).trans ((hs_spec w hw).1 y))
      (integrable_const M)
      (Eventually.of_forall fun y w hw ↦
        hasGradientAt_iff_hasFDerivAt_innerSL.1 ((hs_spec w hw).2 y))
  rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ) hgx_int] at hfderiv
  exact hasGradientAt_iff_hasFDerivAt_innerSL.2 hfderiv

private lemma stronglyMeasurable_of_hasGradientAt_ball {X 𝒴 : Type*}
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {f : X → 𝒴 → ℝ} {gx : X → 𝒴 → X} {w₀ w : X} {δ : ℝ}
    (hw : w ∈ Metric.ball w₀ δ)
    (hf_cont : ∀ z ∈ Metric.ball w₀ δ, Continuous (f z))
    (hf_grad : ∀ z ∈ Metric.ball w₀ δ, ∀ y : 𝒴, HasGradientAt (fun x ↦ f x y) (gx z y) z) :
    StronglyMeasurable (gx w) := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ X
  let c : Module.Basis.ofVectorSpaceIndex ℝ X → X := fun i ↦
    (InnerProductSpace.toDual ℝ X).symm ((b.coord i).toContinuousLinearMap)
  have hcoord_meas : ∀ i, Measurable (fun y : 𝒴 ↦ ⟪gx w y, c i⟫_ℝ) := by
    intro i
    have htend0 : Tendsto (fun t : ℝ ↦ w + t • c i) (𝓝 0) (𝓝 w) := by
      have hcont_path : Continuous (fun t : ℝ ↦ w + t • c i) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hcont_path.tendsto (0 : ℝ)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hev : ∀ᶠ n : ℕ in atTop,
        w + ((n : ℝ) + 1)⁻¹ • c i ∈ Metric.ball w₀ δ :=
      (htend0.comp hinv).eventually (Metric.isOpen_ball.mem_nhds hw)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let seq : ℕ → 𝒴 → ℝ := fun n y ↦
      ((n + N : ℕ) + 1 : ℝ) *
        (f (w + (((n + N : ℕ) + 1 : ℝ)⁻¹) • c i) y - f w y)
    have hseq_meas : ∀ n : ℕ, Measurable (seq n) := fun n ↦ by
      have hz : w + (((n + N : ℕ) + 1 : ℝ)⁻¹) • c i ∈ Metric.ball w₀ δ :=
        hN (n + N) (Nat.le_add_left N n)
      exact (continuous_const.mul ((hf_cont _ hz).sub (hf_cont w hw))).measurable
    have hseq_lim : ∀ y : 𝒴, Tendsto (fun n ↦ seq n y) atTop (𝓝 ⟪gx w y, c i⟫_ℝ) := by
      intro y
      have hpath : HasDerivAt (fun t : ℝ ↦ w + t • c i) (c i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c i)).const_add w
      have hf0 : HasFDerivAt (fun x ↦ f x y) (innerSL ℝ (gx w y)) (w + (0 : ℝ) • c i) := by
        simpa only [zero_smul, add_zero] using
          hasGradientAt_iff_hasFDerivAt_innerSL.1 (hf_grad w hw y)
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (w + t • c i) y) ⟪gx w y, c i⟫_ℝ 0 := by
        simpa [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt (0 : ℝ) hpath
      have hslope_eq : slope (fun t : ℝ ↦ f (w + t • c i) y) 0 =
          fun t : ℝ ↦ t⁻¹ * (f (w + t • c i) y - f w y) :=
        funext fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (w + t • c i) y - f w y))
          (𝓝[≠] 0) (𝓝 ⟪gx w y, c i⟫_ℝ) :=
        hslope_eq ▸ hasDerivAt_iff_tendsto_slope.1 hderiv
      have ht_tend : Tendsto (fun n : ℕ ↦ (((n + N : ℕ) + 1 : ℝ)⁻¹)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ ?_)
        · simpa only [Function.comp_def, Nat.cast_add, add_assoc] using
            hinv.comp (tendsto_add_atTop_nat N)
        · exact inv_ne_zero (by positivity)
      have hcomp := hslope.comp ht_tend
      simpa [seq, Function.comp_def, inv_inv] using hcomp
    exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.2 hseq_lim)
  have heq : gx w = fun y ↦
      ∑ i : Module.Basis.ofVectorSpaceIndex ℝ X, ⟪gx w y, c i⟫_ℝ • b i := by
    funext y
    refine (b.sum_repr (gx w y)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hdual : (b.coord i).toContinuousLinearMap (gx w y) = ⟪c i, gx w y⟫_ℝ := by
      simp [c]
    simpa [real_inner_comm] using hdual
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hcoord_meas i).stronglyMeasurable.smul_const (b i)

/-- **Expectation-over-ProbabilityMeasure Danskin theorem**: for a nonempty weakly compact set
`U : Set (ProbabilityMeasure 𝒴)` on a topological space `𝒴` with `[OpensMeasurableSpace 𝒴]` and
a finite-dimensional real Hilbert space `X`, if `f : X → 𝒴 → ℝ` is continuous and bounded at `w₀`,
continuous in `y` near `w₀`, differentiable in `w` near `w₀` with uniformly bounded and uniformly
equicontinuous gradient `gx : X → 𝒴 → X` continuous in `y` at `w₀`, and `Q₀ ∈ U` is the unique
maximizer of `Q ↦ ∫ y, f w₀ y ∂Q` on `U`, then `w ↦ sSup ((fun Q ↦ ∫ y, f w y ∂Q) '' U)` has
gradient `∫ y, gx w₀ y ∂Q₀` at `w₀`. -/
public theorem hasGradientAt_sSup_integral_probabilityMeasure {X 𝒴 : Type*}
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set (ProbabilityMeasure 𝒴)} {f : X → 𝒴 → ℝ} {gx : X → 𝒴 → X}
    {w₀ : X} {Q₀ : ProbabilityMeasure 𝒴} {B M : ℝ}
    (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U)
    (hf_cont : ∀ᶠ w in 𝓝 w₀, Continuous (f w))
    (hf_bound : ∀ y : 𝒴, |f w₀ y| ≤ B)
    (hgx₀_cont : Continuous (gx w₀))
    (hgx_bound : ∀ᶠ w in 𝓝 w₀, ∀ y : 𝒴, ‖gx w y‖ ≤ M)
    (hf_grad : ∀ᶠ w in 𝓝 w₀, ∀ y : 𝒴, HasGradientAt (fun z ↦ f z y) (gx w y) w)
    (hgx_equi : ∀ ε > 0, ∀ᶠ w in 𝓝 w₀, ∀ y : 𝒴, ‖gx w y - gx w₀ y‖ ≤ ε)
    (hQ₀ : Q₀ ∈ U)
    (huniq : IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, f w₀ y ∂Q) U Q₀ ∧
      ∀ Q ∈ U, IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, f w₀ y ∂Q) U Q → Q = Q₀) :
    HasGradientAt
      (fun w ↦ sSup ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, f w y ∂Q) '' U))
      (∫ y, gx w₀ y ∂Q₀) w₀ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 (hf_cont.and (hgx_bound.and hf_grad))
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨y₀⟩ := Q₀.nonempty
    exact (norm_nonneg _).trans ((hδ (Metric.mem_ball_self hδ_pos)).2.1 y₀)
  have hmvt : ∀ w ∈ Metric.ball w₀ δ, ∀ y : 𝒴, |f w y - f w₀ y| ≤ M * ‖w - w₀‖ := by
    intro w hw y
    have hderiv : ∀ z ∈ Metric.ball w₀ δ,
        HasFDerivWithinAt (fun x ↦ f x y) (innerSL ℝ (gx z y)) (Metric.ball w₀ δ) z :=
      fun z hz ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.1 ((hδ hz).2.2 y)).hasFDerivWithinAt
    have hnorm : ∀ z ∈ Metric.ball w₀ δ, ‖innerSL ℝ (gx z y)‖ ≤ M := fun z hz ↦
      (norm_innerSL_le _).trans ((hδ hz).2.1 y)
    simpa [Real.norm_eq_abs] using
      (convex_ball w₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hnorm
        (Metric.mem_ball_self hδ_pos) hw
  have hf_bdd_ball : ∀ w ∈ Metric.ball w₀ δ, ∀ y : 𝒴, |f w y| ≤ B + M * δ := by
    intro w hw y
    have hdist : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h1 := hmvt w hw y
    have h2 := hf_bound y
    have h3 : M * ‖w - w₀‖ ≤ M * δ := mul_le_mul_of_nonneg_left hdist.le hM_nonneg
    calc
      |f w y| = |(f w y - f w₀ y) + f w₀ y| := by ring_nf
      _ ≤ |f w y - f w₀ y| + |f w₀ y| := abs_add_le _ _
      _ ≤ M * ‖w - w₀‖ + B := add_le_add h1 h2
      _ ≤ B + M * δ := by linarith
  have hf_int_ball : ∀ w ∈ Metric.ball w₀ δ, ∀ Q : ProbabilityMeasure 𝒴,
      Integrable (f w) (Q : Measure 𝒴) := fun w hw Q ↦
    (integrable_const (max (B + M * δ) 0)).mono'
      ((hδ hw).1.stronglyMeasurable.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (hf_bdd_ball w hw y).trans (le_max_left _ _))
  have hφ_cont : ∀ᶠ w in 𝓝 w₀,
      ContinuousOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, f w y ∂Q) U := by
    filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with w hw
    exact (ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le (B + M * δ) (hδ hw).1
      fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd_ball w hw y).continuousOn
  have hφ_unif : ∀ ε > 0, ∀ᶠ w in 𝓝 w₀,
      ∀ Q ∈ U, |∫ y, f w y ∂Q - ∫ y, f w₀ y ∂Q| ≤ ε := by
    intro ε hε
    have htend : Tendsto (fun w ↦ M * ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
      have h0 : Tendsto (fun w ↦ ‖w - w₀‖) (𝓝 w₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos, htend.eventually (Iic_mem_nhds hε)] with
        w hw hMle Q _
    have hsub : ∫ y, f w y ∂(Q : Measure 𝒴) - ∫ y, f w₀ y ∂(Q : Measure 𝒴) =
        ∫ y, (f w y - f w₀ y) ∂(Q : Measure 𝒴) :=
      (integral_sub (hf_int_ball w hw Q) (hf_int_ball w₀ (Metric.mem_ball_self hδ_pos) Q)).symm
    rw [hsub]
    have hbd := norm_integral_le_of_norm_le_const (μ := (Q : Measure 𝒴))
      (f := fun y ↦ f w y - f w₀ y) (C := M * ‖w - w₀‖)
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hmvt w hw y)
    have hreal : (Q : Measure 𝒴).real Set.univ = 1 := by simp
    rw [hreal, mul_one, Real.norm_eq_abs] at hbd
    exact hbd.trans hMle
  have hgx_sm : ∀ w ∈ Metric.ball w₀ δ, StronglyMeasurable (gx w) := fun w hw ↦
    stronglyMeasurable_of_hasGradientAt_ball hw (fun z hz ↦ (hδ hz).1) (fun z hz ↦ (hδ hz).2.2)
  have hgx_int : ∀ w ∈ Metric.ball w₀ δ, ∀ Q : ProbabilityMeasure 𝒴,
      Integrable (gx w) (Q : Measure 𝒴) := fun w hw Q ↦
    (integrable_const M).mono' (hgx_sm w hw).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (hδ hw).2.1 y)
  have hφ_grad : ∀ᶠ p : X × ProbabilityMeasure 𝒴 in 𝓝 (w₀, Q₀),
      HasGradientAt (fun w ↦ ∫ y, f w y ∂p.2) (∫ y, gx p.1 y ∂p.2) p.1 := by
    have hmem : Metric.ball w₀ δ ×ˢ Set.univ ∈ 𝓝 (w₀, Q₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds w₀ hδ_pos) univ_mem
    filter_upwards [hmem] with p hp
    have hw_nhds : Metric.ball w₀ δ ∈ 𝓝 p.1 := Metric.isOpen_ball.mem_nhds hp.1
    refine hasGradientAt_integral_probabilityMeasure (M := M) p.2 ?_ (hf_int_ball p.1 hp.1 p.2)
      (hgx_sm p.1 hp.1).aestronglyMeasurable ?_ ?_
    · filter_upwards [hw_nhds] with z hz
      exact (hδ hz).1.stronglyMeasurable.aestronglyMeasurable
    · filter_upwards [hw_nhds] with z hz
      exact (hδ hz).2.1
    · filter_upwards [hw_nhds] with z hz
      exact (hδ hz).2.2
  have hG_cont : ContinuousAt
      (Function.uncurry fun w (Q : ProbabilityMeasure 𝒴) ↦ ∫ y, gx w y ∂Q) (w₀, Q₀) := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcontQ : ContinuousAt (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, gx w₀ y ∂Q) Q₀ :=
      (ProbabilityMeasure.continuous_integral_of_continuous_of_norm_le M hgx₀_cont
        (hδ (Metric.mem_ball_self hδ_pos)).2.1).continuousAt
    have hQ_ev : ∀ᶠ Q : ProbabilityMeasure 𝒴 in 𝓝 Q₀,
        ‖∫ y, gx w₀ y ∂Q - ∫ y, gx w₀ y ∂Q₀‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hcontQ.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have hw_ev : ∀ᶠ w in 𝓝 w₀, w ∈ Metric.ball w₀ δ ∧ ∀ y : 𝒴, ‖gx w y - gx w₀ y‖ ≤ ε / 2 :=
      Filter.inter_mem (Metric.ball_mem_nhds w₀ hδ_pos) (hgx_equi (ε / 2) (half_pos hε))
    rw [nhds_prod_eq]
    filter_upwards [hw_ev.prod_mk hQ_ev] with p ⟨⟨hw_ball, hweq⟩, hQ_lt⟩
    have hsub : ∫ y, gx p.1 y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(p.2 : Measure 𝒴) =
        ∫ y, (gx p.1 y - gx w₀ y) ∂(p.2 : Measure 𝒴) :=
      (integral_sub (hgx_int p.1 hw_ball p.2)
        (hgx_int w₀ (Metric.mem_ball_self hδ_pos) p.2)).symm
    have hbd1 : ‖∫ y, gx p.1 y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(p.2 : Measure 𝒴)‖ ≤ ε / 2 := by
      rw [hsub]
      have hle := norm_integral_le_of_norm_le_const (μ := (p.2 : Measure 𝒴))
        (f := fun y ↦ gx p.1 y - gx w₀ y) (C := ε / 2) (Eventually.of_forall hweq)
      have hreal : (p.2 : Measure 𝒴).real Set.univ = 1 := by simp
      simpa [hreal] using hle
    rw [dist_eq_norm]
    calc
      ‖∫ y, gx p.1 y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(Q₀ : Measure 𝒴)‖
          = ‖(∫ y, gx p.1 y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(p.2 : Measure 𝒴)) +
              (∫ y, gx w₀ y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(Q₀ : Measure 𝒴))‖ := by
        abel_nf
      _ ≤ ‖∫ y, gx p.1 y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(p.2 : Measure 𝒴)‖ +
            ‖∫ y, gx w₀ y ∂(p.2 : Measure 𝒴) - ∫ y, gx w₀ y ∂(Q₀ : Measure 𝒴)‖ :=
        norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hbd1 hQ_lt
      _ = ε := add_halves ε
  exact hasGradientAt_sSup_of_unique_isMaxOn hU_ne hU_comp hφ_cont hφ_unif hQ₀ huniq hφ_grad hG_cont

end ProbabilityMeasureDanskin

end Optimization

end
