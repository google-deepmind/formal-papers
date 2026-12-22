/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Openness of Immersions and Smooth Embeddings on Compact Manifolds

In the weak Whitney `C^n` topology (`TauCeti.ManifoldWeakWhitney`) on maps `C^n⟮I, M; J, N⟯`
between finite-dimensional boundaryless manifolds with `1 ≤ n` and `M` compact:

1. **Openness of immersions**: `{f : C^n⟮I, M; J, N⟯ | Manifold.IsImmersion I J n f}` is open
   (`ContMDiffMap.isOpen_setOf_isImmersion`).
2. **Uniform local injectivity**: near any immersion `f₀ : C^n⟮I, M; J, N⟯`, there exists a
   finite open cover `C` of `M` and a weak Whitney neighbourhood `U ∈ 𝓝 f₀` such that every
   `f ∈ U` is injective on every `V ∈ C`
   (`ContMDiffMap.exists_finite_cover_uniform_injOn_of_isImmersion`). Under a metric on `M`, the
   Lebesgue number lemma produces a uniform radius `r > 0` such that every `f ∈ U` is injective
   on every ball `Metric.ball x r` (`ContMDiffMap.exists_mem_nhds_uniform_injOn_of_isImmersion`).
3. **Openness of smooth embeddings**: when `N` is Hausdorff,
   `{f : C^n⟮I, M; J, N⟯ | Manifold.IsSmoothEmbedding I J n f}` is open
   (`ContMDiffMap.isOpen_setOf_isSmoothEmbedding`).
4. **Witnesses and sharpness**: positive smoothness-openness witnesses on `Circle → ℂ` and
   `AddCircle 1 → AddCircle 1`, together with counterexamples showing necessity of compactness
   (`ℝ → ℝ` via polynomial perturbations) and of `1 ≤ n` (`AddCircle 1 → ℂ` at `n = 0`).

The development follows M. Hirsch, *Differential Topology*, Springer GTM 33 (1976),
Chapter 2, Theorems 1.1 and 1.4.

## Main declarations

- `ContMDiffMap.injective_fderiv_extChartAt_iff`
- `ContMDiffMap.isOpen_setOf_isImmersion`
- `ContMDiffMap.exists_finite_cover_uniform_injOn_of_isImmersion`
- `ContMDiffMap.exists_mem_nhds_uniform_injOn_of_isImmersion`
- `ContMDiffMap.isOpen_setOf_isSmoothEmbedding`
- `ContMDiffMap.circleInclusion`
- `ContMDiffMap.setOf_isSmoothEmbedding_mem_nhds_circleVal`
- `ContMDiffMap.setOf_isSmoothEmbedding_mem_nhds_addCircle_id`
- `ContMDiffMap.not_isOpen_setOf_isImmersion_real`
- `ContMDiffMap.not_isOpen_setOf_isSmoothEmbedding_real`
- `ContMDiffMap.not_isOpen_setOf_isImmersion_zero_addCircle`

## References

* Lyudmila Grigoryeva, Allen Hart, Juan-Pablo Ortega, *Learning strange attractors with
  reservoir systems*, arXiv:2108.05024 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Real TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

section ChartDifferential

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]

private lemma injective_fderiv_iff_injective_mfderiv (g : E → E') (w : E) :
    Injective (fderiv 𝕜 g w) ↔ Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') g w) := by
  rw [mfderiv_eq_fderiv]
  let e₁ : TangentSpace 𝓘(𝕜, E) w ≃L[𝕜] E := NormedSpace.fromTangentSpace (𝕜 := 𝕜) w
  let e₂ : TangentSpace 𝓘(𝕜, E') (g w) ≃L[𝕜] E' := NormedSpace.fromTangentSpace (𝕜 := 𝕜) (g w)
  change Injective (fderiv 𝕜 g w) ↔
    Injective ((e₂.symm : E' →L[𝕜] TangentSpace 𝓘(𝕜, E') (g w)).comp
      ((fderiv 𝕜 g w).comp (e₁ : TangentSpace 𝓘(𝕜, E) w →L[𝕜] E)))
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  constructor
  · intro h
    exact e₂.symm.injective.comp (h.comp e₁.injective)
  · intro h u₁ u₂ hu
    have hu' : e₁ (e₁.symm u₁) = e₁ (e₁.symm u₂) := by
      congr 1
      apply h
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, hu]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu'

omit [J.Boundaryless] in
/-- A `C^n` map (`1 ≤ n`) has injective manifold derivative at `z` if and only if its
chart expression has injective Fréchet derivative at `extChartAt I x z`. -/
theorem injective_fderiv_extChartAt_iff (f : C^n⟮I, M; J, N⟯) (hn : 1 ≤ n)
    {x z : M} {y : N} (hz : z ∈ (extChartAt I x).source)
    (hfz : f z ∈ (extChartAt J y).source) :
    Injective (fderiv 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm) (extChartAt I x z)) ↔
      Injective (mfderiv I J f z) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let _ : IsManifold I 1 M := IsManifold.of_le hn
  let _ : IsManifold J 1 N := IsManifold.of_le hn
  rw [injective_fderiv_iff_injective_mfderiv]
  set w := extChartAt I x z
  have hw : (extChartAt I x).symm w = z := (extChartAt I x).left_inv hz
  have hI_symm : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm w := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) ((extChartAt I x).map_source hz)
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hf_at : MDifferentiableAt I J f z := (f.contMDiff.mdifferentiable hn0) z
  have hJ_at : MDifferentiableAt J 𝓘(𝕜, E') (extChartAt J y) (f z) := by
    have hmem : f z ∈ (chartAt G y).source := by simpa [extChartAt_source] using hfz
    exact mdifferentiableAt_extChartAt hmem
  have hcomp1 : MDifferentiableAt 𝓘(𝕜, E) J (f ∘ (extChartAt I x).symm) w :=
    hf_at.comp_of_eq w hI_symm hw
  have happly : ∀ v : TangentSpace 𝓘(𝕜, E) w,
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') (extChartAt J y ∘ f ∘ (extChartAt I x).symm) w v =
        mfderiv J 𝓘(𝕜, E') (extChartAt J y) (f z)
          (mfderiv I J f z (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w v)) := by
    intro v
    rw [mfderiv_comp_apply_of_eq _ hJ_at hcomp1 (congrArg f hw) v,
      mfderiv_comp_apply_of_eq _ hf_at hI_symm hw v]
  have hJ : Injective (mfderiv J 𝓘(𝕜, E') (extChartAt J y) (f z)) :=
    (isInvertible_mfderiv_extChartAt hfz).injective
  have hI_inv : (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w).IsInvertible := by
    simpa only [I.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm ((extChartAt I x).map_source hz)
  have hI : Bijective (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w) := hI_inv.bijective
  constructor
  · intro h u₁ u₂ hu
    let u₁' : TangentSpace I ((extChartAt I x).symm w) := u₁
    let u₂' : TangentSpace I ((extChartAt I x).symm w) := u₂
    obtain ⟨v₁, hv₁⟩ := hI.surjective u₁'
    obtain ⟨v₂, hv₂⟩ := hI.surjective u₂'
    have hveq : v₁ = v₂ := by
      apply h
      rw [happly v₁, happly v₂]
      change mfderiv J 𝓘(𝕜, E') (extChartAt J y) (f z)
          (mfderiv I J f z (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w v₁)) =
        mfderiv J 𝓘(𝕜, E') (extChartAt J y) (f z)
          (mfderiv I J f z (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w v₂))
      rw [hv₁, hv₂]
      exact congrArg (mfderiv J 𝓘(𝕜, E') (extChartAt J y) (f z)) hu
    have hv12 : mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w v₁ =
        mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm w v₂ := by rw [hveq]
    rw [hv₁, hv₂] at hv12
    exact hv12
  · intro h v₁ v₂ hv
    rw [happly v₁, happly v₂] at hv
    exact hI.injective (h (hJ hv))

private lemma curryFin1_iteratedFDerivWithin_eq_fderiv (g : E → E') (x : M) {w : E}
    (hw : w ∈ (extChartAt I x).target) :
    continuousMultilinearCurryFin1 𝕜 E E'
        (iteratedFDerivWithin 𝕜 1 g (extChartAt I x).target w) =
      fderiv 𝕜 g w := by
  have hnhds : (extChartAt I x).target ∈ 𝓝 w := (isOpen_extChartAt_target x).mem_nhds hw
  have hu : UniqueDiffWithinAt 𝕜 (extChartAt I x).target w :=
    uniqueDiffOn_extChartAt_target x w hw
  ext v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply hu,
    Fin.snoc_zero, fderivWithin_of_mem_nhds hnhds]

end ChartDifferential

section MainTheorems

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G}
  {N : Type v} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]

omit [I.Boundaryless] [J.Boundaryless] in
private lemma finiteDimensional_of_isImmersion [Nonempty M]
    {f : C^n⟮I, M; J, N⟯} (hf : Manifold.IsImmersion I J n f) (hn : 1 ≤ n) :
    FiniteDimensional 𝕜 E := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact FiniteDimensional.of_injective (mfderiv I J f x₀).toLinearMap (hf.mfderiv_injective hn0 x₀)

/-- **Openness of immersions (Hirsch, Chapter 2, Theorem 1.1).**
On a compact boundaryless manifold `M`, the set of `C^n` immersions (`1 ≤ n`) into a
boundaryless finite-dimensional manifold `N` is open in the weak Whitney topology. -/
theorem isOpen_setOf_isImmersion [CompactSpace M] (hn : 1 ≤ n) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | Manifold.IsImmersion I J n f} := by
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  rcases isEmpty_or_nonempty M with hM | hM
  · exact Filter.Eventually.of_forall fun f ↦
      Manifold.IsImmersionOfComplement.isImmersion (F := E') fun x ↦ isEmptyElim x
  have : FiniteDimensional 𝕜 E := finiteDimensional_of_isImmersion hf₀ hn
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h1 : ((1 : ℕ) : ℕ∞ω) ≤ n := by simpa using hn
  have hopen_inj : IsOpen {L : E →L[𝕜] E' | Injective L} :=
    ContinuousLinearMap.isOpen_injective
  have hloc : ∀ x : M, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, ∀ z ∈ O, Injective (mfderiv I J f z) := by
    intro x
    set φ := extChartAt I x
    set ψ := extChartAt J (f₀ x)
    set w₀ := φ x
    have hw₀ : w₀ ∈ φ.target := mem_extChartAt_target x
    have hf₀x : f₀ (φ.symm w₀) ∈ ψ.source := by
      rw [extChartAt_to_inv]
      exact mem_extChartAt_source (f₀ x)
    let V : Set (E [×1]→L[𝕜] E') := (continuousMultilinearCurryFin1 𝕜 E E') ⁻¹'
      {L : E →L[𝕜] E' | Injective L}
    have hV_open : IsOpen V := hopen_inj.preimage (continuousMultilinearCurryFin1 𝕜 E E').continuous
    have hV_mem : V ∈ 𝓝 (iteratedFDerivWithin 𝕜 1 (ψ ∘ f₀ ∘ φ.symm) φ.target w₀) := by
      refine hV_open.mem_nhds ?_
      change Injective (continuousMultilinearCurryFin1 𝕜 E E'
        (iteratedFDerivWithin 𝕜 1 (ψ ∘ f₀ ∘ φ.symm) φ.target w₀))
      rw [curryFin1_iteratedFDerivWithin_eq_fderiv (ψ ∘ f₀ ∘ φ.symm) x hw₀]
      exact (injective_fderiv_extChartAt_iff f₀ hn (mem_extChartAt_source x)
        (mem_extChartAt_source (f₀ x))).mpr (hf₀.mfderiv_injective hn0 x)
    have ht1 : ∀ᶠ p : C^n⟮I, M; J, N⟯ × E in 𝓝 f₀ ×ˢ 𝓝[φ.target] w₀,
        p.1 (φ.symm p.2) ∈ ψ.source :=
      eventually_mem_extChartAt_source hw₀ hf₀x
    have ht2 : ∀ᶠ p : C^n⟮I, M; J, N⟯ × E in 𝓝 f₀ ×ˢ 𝓝[φ.target] w₀,
        iteratedFDerivWithin 𝕜 1 (ψ ∘ p.1 ∘ φ.symm) φ.target p.2 ∈ V :=
      (tendsto_iteratedFDerivWithin_extChartAt hw₀ hf₀x h1).eventually hV_mem
    have ht : ∀ᶠ p : C^n⟮I, M; J, N⟯ × E in 𝓝 f₀ ×ˢ 𝓝 w₀,
        p.1 (φ.symm p.2) ∈ ψ.source ∧
        iteratedFDerivWithin 𝕜 1 (ψ ∘ p.1 ∘ φ.symm) φ.target p.2 ∈ V := by
      have heq : 𝓝[φ.target] w₀ = 𝓝 w₀ := (isOpen_extChartAt_target x).nhdsWithin_eq hw₀
      rw [← heq]
      exact ht1.and ht2
    rw [← nhds_prod_eq] at ht
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨W', hW'sub, hW'open, hw₀W'⟩ := _root_.mem_nhds_iff.mp hW
    let O : Set M := φ.source ∩ φ ⁻¹' (φ.target ∩ W')
    have hO_open : IsOpen O :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        ((isOpen_extChartAt_target x).inter hW'open)
    have hO_mem : x ∈ O := ⟨mem_extChartAt_source x, hw₀, hw₀W'⟩
    refine ⟨O, hO_open, hO_mem, Filter.eventually_of_mem hU fun f hfU z hzO ↦ ?_⟩
    have hfz_mem : φ z ∈ φ.target := hzO.2.1
    have hfz_W : φ z ∈ W := hW'sub hzO.2.2
    have hp := hUW (mk_mem_prod hfU hfz_W)
    have hfz_src : f z ∈ ψ.source := by
      simpa only [φ.left_inv hzO.1] using hp.1
    refine (injective_fderiv_extChartAt_iff f hn hzO.1 hfz_src).mp ?_
    rw [← curryFin1_iteratedFDerivWithin_eq_fderiv (ψ ∘ f ∘ φ.symm) x hfz_mem]
    exact hp.2
  choose O hO_open hO_mem hO_ev using hloc
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover O hO_open fun x _ ↦ mem_iUnion.mpr ⟨x, hO_mem x⟩
  have hU : ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, ∀ x ∈ t, ∀ z ∈ O x, Injective (mfderiv I J f z) :=
    (Filter.eventually_all_finset t).mpr fun x _ ↦ hO_ev x
  filter_upwards [hU] with f hf
  refine f.contMDiff.isImmersion_of_injective_mfderiv hn fun z ↦ ?_
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  exact hf x hx z hzx

omit [J.Boundaryless] [FiniteDimensional 𝕜 E'] in
private lemma exists_open_nbhd_uniform_injOn_at [FiniteDimensional 𝕜 E]
    (f₀ : C^n⟮I, M; J, N⟯) (hf₀ : Manifold.IsImmersion I J n f₀) (hn : 1 ≤ n) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, InjOn f V := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : IsScalarTower ℝ 𝕜 E := ⟨fun r c v ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have h1 : ((1 : ℕ) : ℕ∞ω) ≤ n := by simpa using hn
  set φ := extChartAt I x
  set ψ := extChartAt J (f₀ x)
  set w₀ := φ x
  have hw₀ : w₀ ∈ φ.target := mem_extChartAt_target x
  have hL₀_inj : Injective (fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w₀) :=
    (injective_fderiv_extChartAt_iff f₀ hn (mem_extChartAt_source x)
      (mem_extChartAt_source (f₀ x))).mpr (hf₀.mfderiv_injective hn0 x)
  set L₀ := fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w₀
  obtain ⟨K, hKpos, hKanti⟩ :=
    L₀.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL₀_inj)
  set c : ℝ := (K : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hKpos
  have hc_bound : ∀ v : E, c * ‖v‖ ≤ ‖L₀ v‖ := by
    intro v
    have hdist := hKanti.le_mul_dist v 0
    simp only [dist_zero_right, map_zero] at hdist
    calc c * ‖v‖ = (K : ℝ)⁻¹ * ‖v‖ := rfl
      _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖L₀ v‖) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = ‖L₀ v‖ := by field_simp [hKpos.ne']
  have hcont_f₀ : ContinuousOn (f₀ ∘ φ.symm) φ.target :=
    f₀.contMDiff.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  have hf₀_mem : ∀ᶠ w in 𝓝 w₀, w ∈ φ.target ∧ f₀ (φ.symm w) ∈ ψ.source := by
    have h1' : φ.target ∈ 𝓝 w₀ := (isOpen_extChartAt_target x).mem_nhds hw₀
    have h2' : (f₀ ∘ φ.symm) ⁻¹' ψ.source ∈ 𝓝[φ.target] w₀ :=
      (hcont_f₀ w₀ hw₀).preimage_mem_nhdsWithin ((isOpen_extChartAt_source (f₀ x)).mem_nhds
        (by rw [Function.comp_apply, extChartAt_to_inv]; exact mem_extChartAt_source (f₀ x)))
    rw [(isOpen_extChartAt_target x).nhdsWithin_eq hw₀] at h2'
    exact Filter.inter_mem h1' h2'
  have hcont_deriv : ContinuousAt (fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm)) w₀ := by
    have hcd : ContDiffWithinAt 𝕜 1 (ψ ∘ f₀ ∘ φ.symm) φ.target w₀ :=
      (f₀.contDiffWithinAt_extChartAt hw₀ (by
        rw [extChartAt_to_inv]; exact mem_extChartAt_source (f₀ x))).of_le h1
    have hcd_at : ContDiffAt 𝕜 1 (ψ ∘ f₀ ∘ φ.symm) w₀ :=
      hcd.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hw₀)
    exact hcd_at.continuousAt_fderiv (by simp)
  have hderiv_close : ∀ᶠ w in 𝓝 w₀, ‖fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w - L₀‖ < c / 4 :=
    (hcont_deriv.eventually (Metric.ball_mem_nhds L₀ (by positivity : 0 < c / 4))).mono
      fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨δ, hδpos, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf₀_mem.and hderiv_close)
  set C : Set E := closedBall w₀ δ
  have hC_compact : IsCompact C := isCompact_closedBall w₀ δ
  have hC_convex : Convex ℝ C := convex_closedBall w₀ δ
  have hCx : C ⊆ φ.target := fun w hw ↦ (hδ hw).1.1
  have hCy : ∀ w ∈ C, f₀ (φ.symm w) ∈ ψ.source := fun w hw ↦ (hδ hw).1.2
  have hCf₀_deriv : ∀ w ∈ C, ‖fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w - L₀‖ < c / 4 := fun w hw ↦ (hδ hw).2
  have hev_src : ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, ∀ w ∈ C, f (φ.symm w) ∈ ψ.source := by
    have hpt : ∀ w ∈ C, ∀ᶠ p : C^n⟮I, M; J, N⟯ × E in 𝓝 f₀ ×ˢ 𝓝 w,
        p.1 (φ.symm p.2) ∈ ψ.source := by
      intro w hw
      have h :=
        eventually_mem_extChartAt_source (f₀ := f₀) (x := x) (y := f₀ x) (hCx hw) (hCy w hw)
      rwa [(isOpen_extChartAt_target x).nhdsWithin_eq (hCx hw)] at h
    have hcov : ∀ w, ∃ U ∈ 𝓝 f₀, ∃ W ∈ 𝓝 w,
        w ∈ C → ∀ f ∈ U, ∀ v ∈ W, f (φ.symm v) ∈ ψ.source := by
      intro w
      by_cases hw : w ∈ C
      · have hptw := hpt w hw
        rw [← nhds_prod_eq] at hptw
        obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hptw
        exact ⟨U, hU, W, hW, fun _ f hf v hv ↦ hUW (mk_mem_prod hf hv)⟩
      · exact ⟨univ, univ_mem, univ, univ_mem, fun h ↦ absurd h hw⟩
    choose U hU W hW hUW using hcov
    obtain ⟨s, hs⟩ := hC_compact.elim_nhds_subcover W fun w _ ↦ hW w
    have hU_inter : ∀ᶠ f in 𝓝 f₀, ∀ i ∈ s, f ∈ U i :=
      (Filter.eventually_all_finset s).mpr fun i _ ↦ hU i
    filter_upwards [hU_inter] with f hf w hw
    obtain ⟨i, his, hwi⟩ := mem_iUnion₂.mp (hs.2 hw)
    exact hUW i (hs.1 i his) f (hf i his) w hwi
  have hev_unif : ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, ∀ w ∈ C,
      dist (iteratedFDerivWithin 𝕜 1 (ψ ∘ f₀ ∘ φ.symm) φ.target w)
        (iteratedFDerivWithin 𝕜 1 (ψ ∘ f ∘ φ.symm) φ.target w) < c / 4 :=
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_iteratedFDerivWithin_extChartAt hC_compact hCx hCy h1)
      (c / 4) (by positivity)
  let V : Set M := φ.source ∩ φ ⁻¹' (φ.target ∩ ball w₀ δ)
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      ((isOpen_extChartAt_target x).inter isOpen_ball)
  have hxV : x ∈ V := ⟨mem_extChartAt_source x, hw₀, mem_ball_self hδpos⟩
  refine ⟨V, hV_open, hxV, ?_⟩
  filter_upwards [hev_src, hev_unif] with f hf_src hf_unif z₁ hz₁ z₂ hz₂ hfz
  have hw₁ : φ z₁ ∈ C := ball_subset_closedBall hz₁.2.2
  have hw₂ : φ z₂ ∈ C := ball_subset_closedBall hz₂.2.2
  have hdiff : ∀ w ∈ C, HasFDerivWithinAt (ψ ∘ f ∘ φ.symm) (fderiv 𝕜 (ψ ∘ f ∘ φ.symm) w) C w := by
    intro w hw
    have hcd : ContDiffWithinAt 𝕜 n (ψ ∘ f ∘ φ.symm) φ.target w :=
      f.contDiffWithinAt_extChartAt (hCx hw) (hf_src w hw)
    have hda : DifferentiableAt 𝕜 (ψ ∘ f ∘ φ.symm) w :=
      (hcd.contDiffAt ((isOpen_extChartAt_target x).mem_nhds (hCx hw))).differentiableAt hn0
    exact hda.hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ w ∈ C, ‖fderiv 𝕜 (ψ ∘ f ∘ φ.symm) w - L₀‖ ≤ c / 2 := by
    intro w hw
    have h12 : ‖fderiv 𝕜 (ψ ∘ f ∘ φ.symm) w - fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w‖ < c / 4 := by
      have hd := hf_unif w hw
      rw [dist_iteratedFDerivWithin_one _ _ (uniqueDiffOn_extChartAt_target x w (hCx hw))
          (uniqueDiffOn_extChartAt_target x w (hCx hw)),
        fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds (hCx hw)),
        fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds (hCx hw)),
        dist_comm, dist_eq_norm] at hd
      exact hd
    calc ‖fderiv 𝕜 (ψ ∘ f ∘ φ.symm) w - L₀‖
        ≤ ‖fderiv 𝕜 (ψ ∘ f ∘ φ.symm) w - fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w‖ +
            ‖fderiv 𝕜 (ψ ∘ f₀ ∘ φ.symm) w - L₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ c / 4 + c / 4 := add_le_add h12.le (hCf₀_deriv w hw).le
      _ = c / 2 := by ring
  have hmvt := hC_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hdiff hbound hw₁ hw₂
  have heq : (ψ ∘ f ∘ φ.symm) (φ z₂) - (ψ ∘ f ∘ φ.symm) (φ z₁) = 0 := by
    simp only [Function.comp_apply, φ.left_inv hz₁.1, φ.left_inv hz₂.1, hfz, sub_self]
  rw [heq, zero_sub, norm_neg] at hmvt
  have hle : c * ‖φ z₂ - φ z₁‖ ≤ (c / 2) * ‖φ z₂ - φ z₁‖ := (hc_bound _).trans hmvt
  have hnorm0 : ‖φ z₂ - φ z₁‖ = 0 := by nlinarith [norm_nonneg (φ z₂ - φ z₁)]
  have hw_eq : φ z₂ = φ z₁ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact φ.injOn hz₁.1 hz₂.1 hw_eq.symm

omit [J.Boundaryless] in
/-- **Uniform local injectivity via finite open cover.**
Near any `C^n` immersion `f₀ : C^n⟮I, M; J, N⟯` (`1 ≤ n`) from a compact boundaryless manifold
`M` into a finite-dimensional boundaryless manifold `N`, there exist a finite open cover `C` of
`M` and a weak Whitney neighbourhood `U ∈ 𝓝 f₀` such that every `f ∈ U` is injective on every
member `V ∈ C`. -/
theorem exists_finite_cover_uniform_injOn_of_isImmersion [CompactSpace M]
    (f₀ : C^n⟮I, M; J, N⟯) (hf₀ : Manifold.IsImmersion I J n f₀) (hn : 1 ≤ n) :
    ∃ C : Finset (Set M), (∀ V ∈ C, IsOpen V) ∧ (⋃ V ∈ C, V) = Set.univ ∧
      ∃ U ∈ 𝓝 f₀, ∀ f ∈ U, ∀ V ∈ C, InjOn f V := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨∅, by simp, ?_, univ, univ_mem, by simp⟩
    ext x
    exact isEmptyElim x
  have : FiniteDimensional 𝕜 E := finiteDimensional_of_isImmersion hf₀ hn
  choose V hV_open hxV hV_ev using
    fun x : M ↦ exists_open_nbhd_uniform_injOn_at f₀ hf₀ hn x
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover V hV_open fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  refine ⟨t.image V, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hW
    exact hV_open x
  · ext z
    simp only [mem_iUnion, exists_prop, Finset.mem_image, mem_univ, iff_true]
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    exact ⟨V x, ⟨x, hx, rfl⟩, hzx⟩
  · refine ⟨{f | ∀ x ∈ t, InjOn f (V x)}, ?_, fun f hf W hW ↦ ?_⟩
    · exact (Filter.eventually_all_finset t).mpr fun x _ ↦ hV_ev x
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hW
      exact hf x hx

omit [J.Boundaryless] in
/-- **Uniform local injectivity on metric balls (Hirsch, Chapter 2, Theorem 1.4, local part).**
Under a metric on the compact source manifold `M`, near any `C^n` immersion `f₀ : C^n⟮I, M; J, N⟯`
(`1 ≤ n`) into a finite-dimensional boundaryless manifold `N`, there exist `r > 0` and
`U ∈ 𝓝 f₀` such that every `f ∈ U` is injective on every ball `Metric.ball x r`. -/
theorem exists_mem_nhds_uniform_injOn_of_isImmersion
    {M' : Type u} [PseudoMetricSpace M'] [ChartedSpace H M'] [CompactSpace M'] [IsManifold I n M']
    (f₀ : C^n⟮I, M'; J, N⟯) (hf₀ : Manifold.IsImmersion I J n f₀) (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∃ U ∈ 𝓝 f₀, ∀ f ∈ U, ∀ x : M', InjOn f (Metric.ball x r) := by
  obtain ⟨C, hC_open, hC_cov, U, hU, hU_inj⟩ :=
    exists_finite_cover_uniform_injOn_of_isImmersion f₀ hf₀ hn
  obtain ⟨r, hr_pos, hr⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (s := Set.univ) (c := (C : Set (Set M'))) (fun V hV ↦ hC_open V hV)
    (by rw [sUnion_eq_biUnion]; exact hC_cov.symm.subset)
  refine ⟨r, hr_pos, U, hU, fun f hfU x ↦ ?_⟩
  obtain ⟨V, hVC, hball⟩ := hr x (mem_univ x)
  exact (hU_inj f hfU V hVC).mono hball

/-- **Openness of smooth embeddings (Hirsch, Chapter 2, Theorem 1.4).**
On a compact boundaryless manifold `M`, the set of `C^n` smooth embeddings (`1 ≤ n`) into a
Hausdorff boundaryless finite-dimensional manifold `N` is open in the weak Whitney topology. -/
theorem isOpen_setOf_isSmoothEmbedding [CompactSpace M] [T2Space N] (hn : 1 ≤ n) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | Manifold.IsSmoothEmbedding I J n f} := by
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  rcases isEmpty_or_nonempty M with hM | hM
  · refine Filter.Eventually.of_forall fun f ↦
      ⟨Manifold.IsImmersionOfComplement.isImmersion (F := E') fun x ↦ isEmptyElim x, ?_⟩
    exact (f.contMDiff.continuous.isClosedEmbedding fun x ↦ isEmptyElim x).isEmbedding
  have : FiniteDimensional 𝕜 E := finiteDimensional_of_isImmersion hf₀.isImmersion hn
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hU_imm : ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, Manifold.IsImmersion I J n f :=
    (isOpen_setOf_isImmersion (I := I) (J := J) (M := M) (N := N) hn).mem_nhds hf₀.isImmersion
  obtain ⟨C, hC_open, hC_cov, U₁, hU₁, hU₁_inj⟩ :=
    exists_finite_cover_uniform_injOn_of_isImmersion f₀ hf₀.isImmersion hn
  let W : Set (M × M) := ⋃ V ∈ C, V ×ˢ V
  have hW_open : IsOpen W := isOpen_biUnion fun V hV ↦ (hC_open V hV).prod (hC_open V hV)
  let K : Set (M × M) := Wᶜ
  have hK_compact : IsCompact K := hW_open.isClosed_compl.isCompact
  have hK_off : ∀ p ∈ K, p.1 ≠ p.2 := by
    intro ⟨x, y⟩ hp hxy
    dsimp only at hxy
    subst hxy
    have hx : x ∈ ⋃ V ∈ C, V := hC_cov.symm ▸ mem_univ x
    obtain ⟨V, hVC, hxV⟩ := mem_iUnion₂.mp hx
    exact hp (mem_iUnion₂.mpr ⟨V, hVC, hxV, hxV⟩)
  let evalPair : C^n⟮I, M; J, N⟯ × (M × M) → N × N :=
    fun p ↦ (p.1 p.2.1, p.1 p.2.2)
  have heval_cont : Continuous evalPair :=
    (continuous_eval_manifoldWeakWhitney.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      (continuous_eval_manifoldWeakWhitney.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))
  have hD_open : IsOpen (evalPair ⁻¹' (Set.diagonal N)ᶜ) :=
    isClosed_diagonal.isOpen_compl.preimage heval_cont
  have hsub : ({f₀} : Set C^n⟮I, M; J, N⟯) ×ˢ K ⊆ evalPair ⁻¹' (Set.diagonal N)ᶜ := by
    rintro ⟨f, x, y⟩ ⟨rfl, hxy⟩ heq
    exact hK_off (x, y) hxy (hf₀.isEmbedding.injective heq)
  obtain ⟨U₂, V₂, hU₂_open, _, hf₀U₂, hKV₂, hU₂_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_compact hD_open hsub
  have hU₂ : ∀ᶠ f : C^n⟮I, M; J, N⟯ in 𝓝 f₀, ∀ p ∈ K, f p.1 ≠ f p.2 :=
    Filter.eventually_of_mem (hU₂_open.mem_nhds (hf₀U₂ (mem_singleton f₀))) fun f hf p hp ↦
      hU₂_sub (mk_mem_prod hf (hKV₂ hp))
  filter_upwards [hU_imm, hU₁, hU₂] with f hf_imm hf_loc hf_off
  refine ⟨hf_imm, (f.contMDiff.continuous.isClosedEmbedding fun x y hxy ↦ ?_).isEmbedding⟩
  by_cases hWmem : (x, y) ∈ W
  · obtain ⟨V, hVC, hxV, hyV⟩ := mem_iUnion₂.mp hWmem
    exact hU₁_inj f hf_loc V hVC hxV hyV hxy
  · exact False.elim (hf_off (x, y) hWmem hxy)

end MainTheorems

section Witnesses

/-- The canonical analytic inclusion `Circle → ℂ` as a `C^ω` bundled map. -/
def circleInclusion : C^ω⟮𝓡 1, Circle; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨((↑) : Circle → ℂ), @contMDiff_coe_sphere ℂ _ _ ω 1 finrank_real_complex_fact'⟩

/-- **Positive witness on the unit circle `S¹ ↪ ℂ`.**
The smooth inclusion `Circle → ℂ` lies in the interior of the set of `C^ω` smooth embeddings in
the weak Whitney topology. -/
theorem setOf_isSmoothEmbedding_mem_nhds_circleVal :
    {f : C^ω⟮𝓡 1, Circle; 𝓘(ℝ, ℂ), ℂ⟯ | Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ω f} ∈
      𝓝 circleInclusion := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine (isOpen_setOf_isSmoothEmbedding (I := 𝓡 1) (J := 𝓘(ℝ, ℂ))
    (M := Circle) (N := ℂ) le_top).mem_nhds ?_
  refine ⟨ContMDiff.isImmersion_of_injective_mfderiv contMDiff_coe_sphere le_top fun v ↦ ?_,
    IsEmbedding.subtypeVal⟩
  exact injective_mvfderiv_subtypeVal_sphere v

/-- **Positive witness on `AddCircle 1`.**
For every regularity `n ≥ 1`, the identity map on `AddCircle 1` lies in the interior of the set
of `C^n` smooth embeddings `AddCircle 1 → AddCircle 1` in the weak Whitney topology. -/
theorem setOf_isSmoothEmbedding_mem_nhds_addCircle_id {n : ℕ∞ω} (hn : 1 ≤ n) :
    {f : C^n⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ), AddCircle (1 : ℝ)⟯ |
        Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ) n f} ∈
      𝓝 (ContMDiffMap.id : C^n⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ), AddCircle (1 : ℝ)⟯) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact (isOpen_setOf_isSmoothEmbedding (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
    (M := AddCircle (1 : ℝ)) (N := AddCircle (1 : ℝ)) hn).mem_nhds
    Manifold.IsSmoothEmbedding.id

private noncomputable def cubicPerturbMap (n : ℕ∞ω) (t : ℝ) : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x ↦ x - t * x ^ 3,
    (contDiff_id.sub (contDiff_const.mul (contDiff_id.pow 3))).of_le le_top |>.contMDiff⟩

private lemma tendsto_cubicPerturbMap (n : ℕ∞ω) :
    Tendsto (fun k : ℕ ↦ cubicPerturbMap n ((3 * ((k : ℝ) + 1) ^ 2)⁻¹)) atTop
      (𝓝 (ContMDiffMap.id : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)) := by
  have hcont_weak :
      @Continuous ℝ C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ _ weakWhitneyTopology (cubicPerturbMap n) := by
    refine @continuous_weakWhitney_of_continuous_iteratedFDeriv ℝ _ ℝ _ _ ℝ _ _ n ℝ _
      (cubicPerturbMap n) fun m _ ↦ ?_
    have hfun : (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ m (cubicPerturbMap n z.1) z.2) =
        fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ m (_root_.id : ℝ → ℝ) z.2 -
          z.1 • iteratedFDeriv ℝ m (fun x : ℝ ↦ x ^ 3) z.2 := by
      funext ⟨t, x⟩
      dsimp only
      have hcd1 : ContDiff ℝ m (_root_.id : ℝ → ℝ) := contDiff_id
      have hcd2 : ContDiff ℝ m (fun y : ℝ ↦ y ^ 3) := contDiff_id.pow 3
      have hmap : ⇑(cubicPerturbMap n t) =
          (_root_.id : ℝ → ℝ) - (fun y : ℝ ↦ t • y ^ 3) := by
        ext y; simp [cubicPerturbMap, smul_eq_mul]
      have hsmul : iteratedFDeriv ℝ m (fun y : ℝ ↦ t • y ^ 3) x =
          t • iteratedFDeriv ℝ m (fun y : ℝ ↦ y ^ 3) x := by
        simpa only [Pi.smul_def] using
          iteratedFDeriv_const_smul_apply (a := t) (hcd2.contDiffAt.of_le le_rfl)
      rw [hmap, iteratedFDeriv_sub_apply (hcd1.contDiffAt.of_le le_rfl)
        ((hcd2.const_smul t).contDiffAt.of_le le_rfl), hsmul]
    rw [hfun]
    have h1 : Continuous (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ m (_root_.id : ℝ → ℝ) z.2) :=
      (contDiff_id.continuous_iteratedFDeriv le_rfl).comp continuous_snd
    have h2 : Continuous (fun z : ℝ × ℝ ↦ z.1 • iteratedFDeriv ℝ m (fun x : ℝ ↦ x ^ 3) z.2) :=
      continuous_fst.smul
        (((contDiff_id.pow 3).continuous_iteratedFDeriv le_rfl).comp continuous_snd)
    exact h1.sub h2
  have hcont : Continuous (cubicPerturbMap n) := by
    convert hcont_weak
    exact manifoldWeakWhitneyTopology_self
  have h0 : cubicPerturbMap n 0 = ContMDiffMap.id := by
    ext x; change x - 0 * x ^ 3 = x; ring
  have ht : Tendsto (fun k : ℕ ↦ (3 * ((k : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact (h0 ▸ hcont.tendsto 0).comp ht

/-- **Sharpness of compactness for openness of immersions.**
On the non-compact manifold `ℝ`, the set of `C^n` immersions (`1 ≤ n`) is **not** open in the
weak Whitney topology, even though `ContMDiffMap.id` belongs to it. -/
theorem not_isOpen_setOf_isImmersion_real {n : ℕ∞ω} (hn : 1 ≤ n) :
    ¬ IsOpen {f : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ | Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ) n f} := by
  intro hopen
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hid : ContMDiffMap.id ∈
      {f : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ | Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ) n f} :=
    Manifold.IsImmersion.id
  have hev := (tendsto_cubicPerturbMap n).eventually (hopen.mem_nhds hid)
  obtain ⟨k, hk⟩ := hev.exists
  let r : ℝ := (k : ℝ) + 1
  have h_inj := hk.mfderiv_injective hn0 r
  let v : TangentSpace 𝓘(ℝ) r := (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) r) h0
    simp [v] at this
  have hd : HasDerivAt (fun x : ℝ ↦ x - (3 * r ^ 2)⁻¹ * x ^ 3)
      (1 - (3 * r ^ 2)⁻¹ * (3 * r ^ 2)) r := by
    have h1 := hasDerivAt_id r
    have h2 : HasDerivAt (fun x : ℝ ↦ (3 * r ^ 2)⁻¹ * x ^ 3)
        ((3 * r ^ 2)⁻¹ * (3 * r ^ 2)) r := by
      convert (hasDerivAt_pow 3 r).const_mul (3 * r ^ 2)⁻¹
    exact h1.sub h2
  have hcoeff : 1 - (3 * r ^ 2)⁻¹ * (3 * r ^ 2) = 0 := by
    have h3r : 3 * r ^ 2 ≠ 0 := by positivity
    rw [inv_mul_cancel₀ h3r, sub_self]
  have hzero : mfderiv 𝓘(ℝ) 𝓘(ℝ) (cubicPerturbMap n ((3 * r ^ 2)⁻¹)) r v = 0 := by
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    have hfun : ⇑(cubicPerturbMap n ((3 * r ^ 2)⁻¹)) =
        fun x : ℝ ↦ x - (3 * r ^ 2)⁻¹ * x ^ 3 := rfl
    rw [hfun, hd.hasFDerivAt.fderiv, hcoeff]
    simp
  exact hv_ne (h_inj (hzero.trans (map_zero _).symm))

/-- **Sharpness of compactness for openness of smooth embeddings.**
On the non-compact manifold `ℝ`, the set of `C^n` smooth embeddings is **not** open in the weak
Whitney topology for any `n : ℕ∞ω`, even though `ContMDiffMap.id` belongs to it. -/
theorem not_isOpen_setOf_isSmoothEmbedding_real (n : ℕ∞ω) :
    ¬ IsOpen {f : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ | Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ) n f} := by
  intro hopen
  have hid : ContMDiffMap.id ∈
      {f : C^n⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ | Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ) n f} :=
    Manifold.IsSmoothEmbedding.id
  have hev := (tendsto_cubicPerturbMap n).eventually (hopen.mem_nhds hid)
  obtain ⟨k, hk⟩ := hev.exists
  have h_inj := hk.isEmbedding.injective
  let r : ℝ := (k : ℝ) + 1
  let s : ℝ := r * Real.sqrt 3
  have hs_pos : 0 < s := mul_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num))
  have hval : cubicPerturbMap n ((3 * r ^ 2)⁻¹) s = cubicPerturbMap n ((3 * r ^ 2)⁻¹) 0 := by
    change s - (3 * r ^ 2)⁻¹ * s ^ 3 = 0 - (3 * r ^ 2)⁻¹ * (0 : ℝ) ^ 3
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hr0 : r ≠ 0 := by positivity
    calc s - (3 * r ^ 2)⁻¹ * s ^ 3
        = r * Real.sqrt 3 - (3 * r ^ 2)⁻¹ * (r ^ 3 * (Real.sqrt 3 ^ 2 * Real.sqrt 3)) := by
          simp only [s]; ring
      _ = r * Real.sqrt 3 - (3 * r ^ 2)⁻¹ * (r ^ 3 * (3 * Real.sqrt 3)) := by rw [hsq]
      _ = 0 - (3 * r ^ 2)⁻¹ * (0 : ℝ) ^ 3 := by field_simp; ring
  exact hs_pos.ne' (h_inj hval)

/-- **Sharpness of `1 ≤ n` for openness of immersions.**
For `n = 0` on the compact manifold `AddCircle 1`, the set of `C^0` immersions
`AddCircle 1 → ℂ` is **not** open in the weak Whitney topology, even though the canonical circle
embedding belongs to it. -/
theorem not_isOpen_setOf_isImmersion_zero_addCircle :
    ¬ IsOpen {f : C^(0 : ℕ∞ω)⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, ℂ), ℂ⟯ |
      Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℂ) 0 f} := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro hopen
  let emb : AddCircle (1 : ℝ) → ℂ := fun x ↦ (AddCircle.toCircle x : ℂ)
  let lift : ℝ → ℂ := fun u ↦ Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I)
  have hcomp : emb ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = lift := by
    ext u
    simp [emb, lift, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  have hlift_diff : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ω lift := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ω (fun u : ℝ ↦ ((2 * π * u : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    exact Complex.contDiff_exp.comp h1
  have hemb_diff : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ω emb := by
    rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ω).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl, hcomp]
    exact hlift_diff
  have hemb_imm : Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℂ) ω emb := by
    refine hemb_diff.isImmersion_of_injective_mfderiv le_top fun x ↦ ?_
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x
    have hderiv : HasDerivAt lift (lift t * (((2 * π : ℝ) : ℂ) * Complex.I)) t := by
      have hlin1 : HasDerivAt (fun u : ℝ ↦ (2 * π) * u) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have hlin2 : HasDerivAt (fun u : ℝ ↦ ((2 * π * u : ℝ) : ℂ)) ((2 * π : ℝ) : ℂ) t :=
        HasDerivAt.ofReal_comp hlin1
      have hlin3 : HasDerivAt (fun u : ℝ ↦ ((2 * π * u : ℝ) : ℂ) * Complex.I)
          (((2 * π : ℝ) : ℂ) * Complex.I) t :=
        hlin2.mul_const Complex.I
      exact HasDerivAt.cexp hlin3
    have hcoeff_ne : lift t * (((2 * π : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ Complex.I_ne_zero)
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hinj_fderiv : Injective (fderiv ℝ lift t) := by
      rw [hderiv.hasFDerivAt.fderiv]
      intro a b hab
      have h1 : (a : ℝ) • (lift t * (((2 * π : ℝ) : ℂ) * Complex.I)) =
          (b : ℝ) • (lift t * (((2 * π : ℝ) : ℂ) * Complex.I)) := by
        simpa [ContinuousLinearMap.smulRight_apply] using hab
      exact smul_left_injective ℝ hcoeff_ne h1
    have hinj_lift : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) lift t) :=
      (injective_fderiv_iff_injective_mfderiv lift t).mp hinj_fderiv
    have hcoe_eq : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) lift t =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) emb (t : AddCircle (1 : ℝ)) := by
      rw [← hcomp]
      exact AddCircle.mfderiv_comp_coe
    rw [← ht]
    exact hcoe_eq ▸ hinj_lift
  let f₀ : C^(0 : ℕ∞ω)⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨emb, hemb_diff.of_le le_top⟩
  have hf₀_imm : Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℂ) 0 f₀ :=
    hemb_imm.of_le le_top
  let g : ℕ → C^(0 : ℕ∞ω)⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, ℂ), ℂ⟯ := fun k ↦
    let ε : ℝ := ((k : ℝ) + 1)⁻¹
    ⟨fun z ↦ 1 + (max (0 : ℝ) (1 - ε / max ε ‖emb z - 1‖)) • (emb z - 1), by
      rw [contMDiff_zero_iff]
      have hcont_emb : Continuous emb := hemb_diff.continuous
      have hne : ∀ z : AddCircle (1 : ℝ), max ε ‖emb z - 1‖ ≠ 0 := fun z ↦
        (lt_of_lt_of_le (by positivity : 0 < ε) (le_max_left _ _)).ne'
      fun_prop (disch := exact hne)⟩
  have htend : Tendsto g atTop (𝓝 f₀) := by
    rw [tendsto_manifoldWeakWhitney_iff_chartIteratedFDeriv]
    intro x m hm
    have hm0 : m = 0 := by
      have hm_le : (m : ℕ∞ω) ≤ (0 : ℕ∞ω) := hm
      have hm' : m ≤ 0 := by exact_mod_cast hm_le
      omega
    subst hm0
    have : LocallyCompactSpace (extChartAt 𝓘(ℝ) x).target :=
      (isOpen_extChartAt_target x).locallyCompactSpace
    rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
      Metric.tendstoLocallyUniformly_iff]
    intro ε hε _
    refine ⟨univ, univ_mem, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / ε) + 1)] with k hk y _
    let δ : ℝ := ((k : ℝ) + 1)⁻¹
    have hδ_lt : δ < ε := by
      have hk_gt : (1 / ε : ℝ) < (k : ℝ) + 1 := by
        have h1 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ k := by exact_mod_cast hk
        linarith [Nat.le_ceil (1 / ε)]
      exact (inv_lt_comm₀ (by positivity) hε).mpr (by simpa [one_div] using hk_gt)
    have hbound : ‖g k ((extChartAt 𝓘(ℝ) x).symm y) -
        f₀ ((extChartAt 𝓘(ℝ) x).symm y)‖ ≤ δ := by
      set z := (extChartAt 𝓘(ℝ) x).symm y
      change ‖(1 + (max (0 : ℝ) (1 - δ / max δ ‖emb z - 1‖)) • (emb z - 1)) - emb z‖ ≤ δ
      have hδ_pos : 0 < δ := by positivity
      by_cases h : ‖emb z - 1‖ ≤ δ
      · rw [max_eq_left h, div_self hδ_pos.ne', sub_self, max_self, zero_smul,
          add_zero, norm_sub_rev]
        exact h
      · push Not at h
        have hnorm_pos : 0 < ‖emb z - 1‖ := hδ_pos.trans h
        rw [max_eq_right h.le]
        have hpos : 0 ≤ 1 - δ / ‖emb z - 1‖ :=
          sub_nonneg.mpr ((div_le_one hnorm_pos).mpr h.le)
        rw [max_eq_right hpos]
        have hdiff : (1 + (1 - δ / ‖emb z - 1‖) • (emb z - 1)) - emb z =
            (- (δ / ‖emb z - 1‖)) • (emb z - 1) := by
          module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ hnorm_pos.ne']
    have hdist_eq : dist (chartIteratedFDeriv f₀ x 0 hm y) (chartIteratedFDeriv (g k) x 0 hm y) =
        ‖g k ((extChartAt 𝓘(ℝ) x).symm y) - f₀ ((extChartAt 𝓘(ℝ) x).symm y)‖ := by
      rw [dist_comm, dist_eq_norm]
      have hcurry : ∀ A : ℝ [×0]→L[ℝ] ℂ, ‖A‖ = ‖A 0‖ := fun A ↦ by
        simp
      rw [hcurry, sub_apply]
      rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply,
        iteratedFDerivWithin_zero_apply, iteratedFDerivWithin_zero_apply]
      rfl
    rw [hdist_eq]
    exact lt_of_le_of_lt hbound hδ_lt
  obtain ⟨k, hk⟩ := (htend.eventually (hopen.mem_nhds hf₀_imm)).exists
  have himm0 := hk.isImmersionAt (0 : AddCircle (1 : ℝ))
  let φ := himm0.domChart.extend 𝓘(ℝ)
  let ψ := himm0.codChart.extend 𝓘(ℝ, ℂ)
  have hdom_open : IsOpen himm0.domChart.source := himm0.domChart.open_source
  have h0_dom : (0 : AddCircle (1 : ℝ)) ∈ himm0.domChart.source := himm0.mem_domChart_source
  let δ : ℝ := ((k : ℝ) + 1)⁻¹
  have hδpos : 0 < δ := by positivity
  have hcont_t : Continuous (fun t : ℝ ↦ (t : AddCircle (1 : ℝ))) := continuous_quotient_mk'
  have hU₀_open : IsOpen {z : AddCircle (1 : ℝ) | ‖emb z - 1‖ < δ} :=
    isOpen_lt (hemb_diff.continuous.sub continuous_const).norm continuous_const
  have h0_U₀ : (0 : AddCircle (1 : ℝ)) ∈ {z : AddCircle (1 : ℝ) | ‖emb z - 1‖ < δ} := by
    simpa [emb, AddCircle.toCircle_zero] using hδpos
  have h_nhds : (fun t : ℝ ↦ (t : AddCircle (1 : ℝ))) ⁻¹'
      (himm0.domChart.source ∩ {z : AddCircle (1 : ℝ) | ‖emb z - 1‖ < δ}) ∈ 𝓝 (0 : ℝ) :=
    hcont_t.continuousAt.preimage_mem_nhds
      ((hdom_open.inter hU₀_open).mem_nhds ⟨h0_dom, h0_U₀⟩)
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp h_nhds
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hεpos)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_mem : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hεpos)
  have htz_mem := hε ht_mem
  have htz_ne : (t : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    simp only [zsmul_eq_mul, mul_one] at hm
    have hm' : (m : ℝ) ∈ Ioo (0 : ℝ) 1 := hm ▸ ⟨ht_pos, ht_lt1⟩
    have hm0 : 0 < m := by exact_mod_cast hm'.1
    have hm1 : m < 1 := by exact_mod_cast hm'.2
    omega
  have hg_eq : g k (t : AddCircle (1 : ℝ)) = g k (0 : AddCircle (1 : ℝ)) := by
    have hlt1 : ‖emb (t : AddCircle (1 : ℝ)) - 1‖ ≤ δ := htz_mem.2.le
    have hlt2 : ‖emb (0 : AddCircle (1 : ℝ)) - 1‖ ≤ δ := h0_U₀.le
    change 1 + (max (0 : ℝ) (1 - δ / max δ ‖emb (t : AddCircle (1 : ℝ)) - 1‖)) •
        (emb (t : AddCircle (1 : ℝ)) - 1) =
      1 + (max (0 : ℝ) (1 - δ / max δ ‖emb (0 : AddCircle (1 : ℝ)) - 1‖)) •
        (emb (0 : AddCircle (1 : ℝ)) - 1)
    rw [max_eq_left hlt1, max_eq_left hlt2, div_self hδpos.ne', sub_self, max_self,
      zero_smul, zero_smul]
  have hchart_eq : ∀ z ∈ himm0.domChart.source,
      ψ (g k z) = himm0.equiv (φ z, 0) := fun z hz ↦ by
    have hw := himm0.writtenInCharts
      ((himm0.domChart.extend 𝓘(ℝ)).map_source (by simpa using hz))
    change ψ (g k (himm0.domChart.symm (himm0.domChart z))) = himm0.equiv (φ z, 0) at hw
    rwa [himm0.domChart.left_inv hz] at hw
  have heq_chart : himm0.equiv (φ (t : AddCircle (1 : ℝ)), 0) = himm0.equiv (φ 0, 0) := by
    rw [← hchart_eq _ htz_mem.1, ← hchart_eq _ h0_dom, hg_eq]
  have hφ_eq : φ (t : AddCircle (1 : ℝ)) = φ 0 :=
    congrArg Prod.fst (himm0.equiv.injective heq_chart)
  exact htz_ne ((himm0.domChart.extend 𝓘(ℝ)).injOn (by simpa using htz_mem.1)
    (by simpa using h0_dom) hφ_eq)

end Witnesses

end ContMDiffMap
