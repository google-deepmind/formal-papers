/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.RadicalLinearizer

import PaperLib.Geometry.Lie.ComplexGroup.ToroidalHolomorphic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic

/-!
# Unconditional Morimoto Decomposition of Connected Abelian Complex Lie Groups

This module proves the unconditional Morimoto decomposition theorem for connected abelian
finite-dimensional complex analytic Lie groups under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

Every connected abelian finite-dimensional complex analytic Lie group `A` modeled on `E` is
biholomorphically isomorphic (`LieGroup.ComplexLieEquiv`) to
`(morimotoSubgroup E A × (Fin k → ℂˣ)) × Multiplicative (Fin m → ℂ)` for some `k m : ℕ`.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Set Topology TauCeti.Lie
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

namespace LieGroup

/-! ### 1. Auxiliary Stein products, multiplicative carriers, and `ℂ / ℤ ≃ ℂˣ` -/

section SteinAndUnits

private lemma mfderiv_fst_prodModel_eq {E₁ G₁ E₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace G₁] [ChartedSpace E₁ G₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace G₂] [ChartedSpace E₂ G₂]
    (x : G₁ × G₂) (u : TangentSpace 𝓘(ℂ, E₁ × E₂) x) :
    tangentSpaceCastModel 𝓘(ℂ, E₁) x.1
      (mfderiv 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, E₁) (Prod.fst : G₁ × G₂ → G₁) x u) =
      (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x u).1 := by
  let L : TangentSpace 𝓘(ℂ, E₁ × E₂) x →L[ℂ] TangentSpace 𝓘(ℂ, E₁) x.1 :=
    (tangentSpaceCastModel 𝓘(ℂ, E₁) x.1).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.fst ℂ E₁ E₂ ∘L
      (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x).toContinuousLinearMap
  have hmem : ((chartAt E₁ x.1 x.1, chartAt E₂ x.2 x.2) : E₁ × E₂) ∈
      (chartAt E₁ x.1).target ×ˢ (chartAt E₂ x.2).target :=
    ⟨(chartAt E₁ x.1).map_source (mem_chart_source E₁ x.1),
      (chartAt E₂ x.2).map_source (mem_chart_source E₂ x.2)⟩
  have hev : writtenInExtChartAt 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, E₁) x (Prod.fst : G₁ × G₂ → G₁) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, E₁ × E₂) x x)] (Prod.fst : E₁ × E₂ → E₁) := by
    filter_upwards [((chartAt E₁ x.1).open_target.prod (chartAt E₂ x.2).open_target).mem_nhds hmem]
      with q hq
    simp [writtenInExtChartAt, extChartAt, (chartAt E₁ x.1).right_inv hq.1]
  have hL : (tangentSpaceCastModel 𝓘(ℂ, E₁) x.1).toContinuousLinearMap ∘L L ∘L
      (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x).symm.toContinuousLinearMap =
      ContinuousLinearMap.fst ℂ E₁ E₂ := by ext <;> simp [L]
  have hhas : HasMFDerivAt 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, E₁) (Prod.fst : G₁ × G₂ → G₁) x L :=
    ⟨continuous_fst.continuousAt,
      hL ▸ ((ContinuousLinearMap.fst ℂ E₁ E₂).hasFDerivAt.congr_of_eventuallyEq
        hev).hasFDerivWithinAt⟩
  rw [hhas.mfderiv]; simp [L]

private lemma mfderiv_snd_prodModel_eq {E₁ G₁ E₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace G₁] [ChartedSpace E₁ G₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace G₂] [ChartedSpace E₂ G₂]
    (x : G₁ × G₂) (u : TangentSpace 𝓘(ℂ, E₁ × E₂) x) :
    tangentSpaceCastModel 𝓘(ℂ, E₂) x.2
      (mfderiv 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, E₂) (Prod.snd : G₁ × G₂ → G₂) x u) =
      (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x u).2 := by
  let L : TangentSpace 𝓘(ℂ, E₁ × E₂) x →L[ℂ] TangentSpace 𝓘(ℂ, E₂) x.2 :=
    (tangentSpaceCastModel 𝓘(ℂ, E₂) x.2).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.snd ℂ E₁ E₂ ∘L
      (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x).toContinuousLinearMap
  have hmem : ((chartAt E₁ x.1 x.1, chartAt E₂ x.2 x.2) : E₁ × E₂) ∈
      (chartAt E₁ x.1).target ×ˢ (chartAt E₂ x.2).target :=
    ⟨(chartAt E₁ x.1).map_source (mem_chart_source E₁ x.1),
      (chartAt E₂ x.2).map_source (mem_chart_source E₂ x.2)⟩
  have hev : writtenInExtChartAt 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, E₂) x (Prod.snd : G₁ × G₂ → G₂) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, E₁ × E₂) x x)] (Prod.snd : E₁ × E₂ → E₂) := by
    filter_upwards [((chartAt E₁ x.1).open_target.prod (chartAt E₂ x.2).open_target).mem_nhds hmem]
      with q hq
    simp [writtenInExtChartAt, extChartAt, (chartAt E₂ x.2).right_inv hq.2]
  have hL : (tangentSpaceCastModel 𝓘(ℂ, E₂) x.2).toContinuousLinearMap ∘L L ∘L
      (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x).symm.toContinuousLinearMap =
      ContinuousLinearMap.snd ℂ E₁ E₂ := by ext <;> simp [L]
  have hhas : HasMFDerivAt 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, E₂) (Prod.snd : G₁ × G₂ → G₂) x L :=
    ⟨continuous_snd.continuousAt,
      hL ▸ ((ContinuousLinearMap.snd ℂ E₁ E₂).hasFDerivAt.congr_of_eventuallyEq
        hev).hasFDerivWithinAt⟩
  rw [hhas.mfderiv]; simp [L]

private lemma mfderiv_factor_eq_of_comp_eq {E M E' N F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace N] [ChartedSpace E' N]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {Ψ : M → F₁} {π : F₁ →L[ℂ] F₂} {Φ : N → F₂} {p : M → N} {x : M}
    (hΨ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F₁) Ψ) (hΦ : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, F₂) Φ)
    (hp : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') p) (hcomp : (fun y ↦ π (Ψ y)) = fun y ↦ Φ (p y))
    (hΦ_inj : Function.Injective (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, F₂) Φ (p x)))
    {v w : TangentSpace 𝓘(ℂ, E) x}
    (hvw : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₁) Ψ x v = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₁) Ψ x w) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') p x v = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') p x w := by
  apply hΦ_inj
  have h1L := mfderiv_comp_apply x (π.differentiable.mdifferentiable (Ψ x)) (hΨ x) v
  have h2L := mfderiv_comp_apply x (π.differentiable.mdifferentiable (Ψ x)) (hΨ x) w
  have h1R := mfderiv_comp_apply x (hΦ (p x)) (hp x) v
  have h2R := mfderiv_comp_apply x (hΦ (p x)) (hp x) w
  have hcL : tangentSpaceCastModel 𝓘(ℂ, F₂) _
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) (fun y ↦ π (Ψ y)) x v) =
      tangentSpaceCastModel 𝓘(ℂ, F₂) _
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) (fun y ↦ π (Ψ y)) x w) := by
    change tangentSpaceCastModel 𝓘(ℂ, F₂) _ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) (π ∘ Ψ) x v) =
      tangentSpaceCastModel 𝓘(ℂ, F₂) _ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) (π ∘ Ψ) x w)
    rw [h1L, h2L, hvw]
  have hcast : tangentSpaceCastModel 𝓘(ℂ, F₂) _
      (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, F₂) Φ (p x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') p x v)) =
      tangentSpaceCastModel 𝓘(ℂ, F₂) _
      (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, F₂) Φ (p x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') p x w)) := by
    rw [← h1R, ← h2R]
    exact Eq.rec (motive := fun f _ ↦
      tangentSpaceCastModel 𝓘(ℂ, F₂) _ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) f x v) =
      tangentSpaceCastModel 𝓘(ℂ, F₂) _ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F₂) f x w)) hcL hcomp
  exact (tangentSpaceCastModel 𝓘(ℂ, F₂) _).injective hcast

private lemma isSteinManifold_prod {E₁ G₁ E₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace G₁] [ChartedSpace E₁ G₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace G₂] [ChartedSpace E₂ G₂]
    (h₁ : AlgebraicGeometry.IsSteinManifold E₁ G₁)
    (h₂ : AlgebraicGeometry.IsSteinManifold E₂ G₂) :
    AlgebraicGeometry.IsSteinManifold (E₁ × E₂) (G₁ × G₂) := by
  have _ : T2Space G₁ := h₁.t2; have _ : T2Space G₂ := h₂.t2
  have _ : SecondCountableTopology G₁ := h₁.secondCountable
  have _ : SecondCountableTopology G₂ := h₂.secondCountable
  refine ⟨inferInstance, inferInstance, fun K hK ↦ ?_, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hprod_compact := (h₁.isCompact_uniformHolomorphicHull _ (hK.image continuous_fst)).prod
      (h₂.isCompact_uniformHolomorphicHull _ (hK.image continuous_snd))
    have hclosed := AlgebraicGeometry.isClosed_uniformHolomorphicHull
      (fun _ (hf : _ ∈ AlgebraicGeometry.globalHolomorphicFunctions (E₁ × E₂) (G₁ × G₂)) ↦
        (AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).continuous) K
    refine hprod_compact.of_isClosed_subset hclosed fun p hp ↦
      ⟨fun f hf C hC ↦ hp (fun z ↦ f z.1)
          ((AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).comp
            mdifferentiable_fst_prodModel) C fun y hy ↦ hC y.1 (Set.mem_image_of_mem _ hy),
       fun f hf C hC ↦ hp (fun z ↦ f z.2)
          ((AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).comp
            mdifferentiable_snd_prodModel) C fun y hy ↦ hC y.2 (Set.mem_image_of_mem _ hy)⟩
  · by_cases h1 : x.1 ≠ y.1
    · obtain ⟨f, hf, hfg⟩ := h₁.separatesPoints h1
      exact ⟨fun z ↦ f z.1,
        (AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).comp
          mdifferentiable_fst_prodModel, hfg⟩
    · push Not at h1
      obtain ⟨f, hf, hfg⟩ := h₂.separatesPoints (fun h2 ↦ hxy (Prod.ext h1 h2))
      exact ⟨fun z ↦ f z.2,
        (AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).comp
          mdifferentiable_snd_prodModel, hfg⟩
  · obtain ⟨n₁, Φ₁, hΦ₁, hΦ₁_inj⟩ := h₁.exists_immersive_coords x.1
    obtain ⟨n₂, Φ₂, hΦ₂, hΦ₂_inj⟩ := h₂.exists_immersive_coords x.2
    let e := (finSumFinEquiv (m := n₁) (n := n₂)).symm
    let Ψ : G₁ × G₂ → (Fin (n₁ + n₂) → ℂ) := fun p k ↦
      match e k with | Sum.inl i => Φ₁ p.1 i | Sum.inr j => Φ₂ p.2 j
    have hΨ : MDifferentiable 𝓘(ℂ, E₁ × E₂) 𝓘(ℂ, Fin (n₁ + n₂) → ℂ) Ψ := by
      refine mdifferentiable_pi_space_iff.mpr fun k ↦ ?_
      cases h : e k with
      | inl i =>
        have hc : (fun p : G₁ × G₂ ↦ Ψ p k) = (fun z : Fin n₁ → ℂ ↦ z i) ∘ Φ₁ ∘ Prod.fst := by
          ext p; simp [Ψ, h]
        exact hc ▸ ((differentiable_apply i).mdifferentiable).comp
          (hΦ₁.comp mdifferentiable_fst_prodModel)
      | inr j =>
        have hc : (fun p : G₁ × G₂ ↦ Ψ p k) = (fun z : Fin n₂ → ℂ ↦ z j) ∘ Φ₂ ∘ Prod.snd := by
          ext p; simp [Ψ, h]
        exact hc ▸ ((differentiable_apply j).mdifferentiable).comp
          (hΦ₂.comp mdifferentiable_snd_prodModel)
    refine ⟨n₁ + n₂, Ψ, hΨ, fun v w hvw ↦ ?_⟩
    apply (tangentSpaceCastModel 𝓘(ℂ, E₁ × E₂) x).injective
    apply Prod.ext
    · rw [← mfderiv_fst_prodModel_eq x v, ← mfderiv_fst_prodModel_eq x w]
      let π₁ : (Fin (n₁ + n₂) → ℂ) →L[ℂ] (Fin n₁ → ℂ) :=
        ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℂ) (finSumFinEquiv (Sum.inl i))
      exact congrArg _ (mfderiv_factor_eq_of_comp_eq (π := π₁) hΨ hΦ₁ mdifferentiable_fst_prodModel
        (by ext p i; simp [π₁, Ψ, e]) hΦ₁_inj hvw)
    · rw [← mfderiv_snd_prodModel_eq x v, ← mfderiv_snd_prodModel_eq x w]
      let π₂ : (Fin (n₁ + n₂) → ℂ) →L[ℂ] (Fin n₂ → ℂ) :=
        ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.proj (R := ℂ) (finSumFinEquiv (Sum.inr j))
      exact congrArg _ (mfderiv_factor_eq_of_comp_eq (π := π₂) hΨ hΦ₂ mdifferentiable_snd_prodModel
        (by ext p j; simp [π₂, Ψ, e]) hΦ₂_inj hvw)

private lemma isSteinManifold_multiplicative_pi_complex (m : ℕ) :
    AlgebraicGeometry.IsSteinManifold (Fin m → ℂ) (Multiplicative (Fin m → ℂ)) := by
  let _ : AlgebraicGeometry.IsSteinManifold (Fin m → ℂ) (Fin m → ℂ) :=
    AlgebraicGeometry.isSteinManifold_pi_complex m
  refine AlgebraicGeometry.isSteinManifold_closed_holomorphic_immersion
    (ι := Multiplicative.toAdd) mdifferentiable_toAdd
    (multiplicativeToAddHomeomorph (Fin m → ℂ)).isClosedEmbedding fun x v w hvw ↦ ?_
  have h1 := mfderiv_comp_apply x (mdifferentiable_ofAdd (Multiplicative.toAdd x))
    (mdifferentiable_toAdd x) v
  have h2 := mfderiv_comp_apply x (mdifferentiable_ofAdd (Multiplicative.toAdd x))
    (mdifferentiable_toAdd x) w
  have heq : (Multiplicative.ofAdd : (Fin m → ℂ) → Multiplicative (Fin m → ℂ)) ∘
      Multiplicative.toAdd = id := funext ofAdd_toAdd
  have hc (u : TangentSpace 𝓘(ℂ, Fin m → ℂ) x) :
      tangentSpaceCastModel 𝓘(ℂ, Fin m → ℂ) _
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ)
          ((Multiplicative.ofAdd : (Fin m → ℂ) → Multiplicative (Fin m → ℂ)) ∘
            Multiplicative.toAdd) x u) =
        tangentSpaceCastModel 𝓘(ℂ, Fin m → ℂ) x u := by rw [heq, mfderiv_id]; rfl
  exact (tangentSpaceCastModel 𝓘(ℂ, Fin m → ℂ) x).injective
    ((hc v).symm.trans (h1.trans ((congrArg _ hvw).trans (h2.symm.trans (hc w)))))

private lemma mdifferentiable_units_complex_iff {E₀ H₀ M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M] {f : M → ℂˣ} :
    MDifferentiable J 𝓘(ℂ, ℂ) f ↔ MDifferentiable J 𝓘(ℂ, ℂ) (fun x ↦ (f x : ℂ)) := by
  refine ⟨fun hf ↦ ((Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := ω)).mdifferentiable
    (by simp)).comp hf, fun hf x ↦ ?_⟩
  have hfx := hf x
  rw [mdifferentiableAt_iff] at hfx ⊢
  refine ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hfx.1, ?_⟩
  have heq : writtenInExtChartAt J 𝓘(ℂ, ℂ) x f =
      writtenInExtChartAt J 𝓘(ℂ, ℂ) x (fun z ↦ (f z : ℂ)) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt]
  exact heq ▸ hfx.2

private def expTwoPiIMulHom : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * Multiplicative.toAdd z))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' z w := Units.ext (by
    change Complex.exp
        (2 * Real.pi * Complex.I * (Multiplicative.toAdd z + Multiplicative.toAdd w)) =
      Complex.exp (2 * Real.pi * Complex.I * Multiplicative.toAdd z) *
        Complex.exp (2 * Real.pi * Complex.I * Multiplicative.toAdd w)
    rw [mul_add, Complex.exp_add])

private lemma mdifferentiable_expTwoPiIMulHom :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) expTwoPiIMulHom := by
  rw [mdifferentiable_units_complex_iff]
  exact ((differentiable_const (2 * (Real.pi : ℂ) * Complex.I)).mul
    differentiable_id).cexp.mdifferentiable.comp mdifferentiable_toAdd

private lemma surjective_expTwoPiIMulHom : Function.Surjective expTwoPiIMulHom := fun u ↦ by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨Multiplicative.ofAdd (Complex.log (u : ℂ) / (2 * Real.pi * Complex.I)), Units.ext ?_⟩
  change Complex.exp (2 * Real.pi * Complex.I *
    (Complex.log (u : ℂ) / (2 * Real.pi * Complex.I))) = (u : ℂ)
  rw [mul_div_cancel₀ _ h2pi, Complex.exp_log u.ne_zero]

private lemma mem_ker_expTwoPiIMulHom_iff (z : Multiplicative ℂ) :
    z ∈ expTwoPiIMulHom.ker ↔ ∃ n : ℤ, Multiplicative.toAdd z = (n : ℂ) := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [MonoidHom.mem_ker]
  change Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * Multiplicative.toAdd z))
    (Complex.exp_ne_zero _) = 1 ↔ _
  rw [Units.ext_iff, Units.val_mk0, Units.val_one, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, mul_left_cancel₀ h2pi (by simpa [mul_comm] using hn)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn]; ring⟩⟩

private lemma bijective_mfderiv_expTwoPiIMulHom_one :
    Function.Bijective
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (expTwoPiIMulHom : Multiplicative ℂ → ℂˣ) 1) := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let c : ℂ := 2 * Real.pi * Complex.I
  let L : TangentSpace 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ) →L[ℂ]
      TangentSpace 𝓘(ℂ, ℂ) (expTwoPiIMulHom 1) :=
    (tangentSpaceCastModel 𝓘(ℂ, ℂ) (expTwoPiIMulHom 1)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.toSpanSingleton ℂ c ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ)).toContinuousLinearMap
  have hderiv : HasFDerivAt (fun z : ℂ ↦ Complex.exp (c * z))
      (ContinuousLinearMap.toSpanSingleton ℂ c) 0 := by
    simpa [c] using ((by simpa using (hasDerivAt_id (0 : ℂ)).const_mul c :
      HasDerivAt (fun z : ℂ ↦ c * z) c 0).cexp).hasFDerivAt
  have hev : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ)
      (expTwoPiIMulHom : Multiplicative ℂ → ℂˣ) =ᶠ[
        𝓝 (extChartAt 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ) 1)] (fun z : ℂ ↦ Complex.exp (c * z)) := by
    filter_upwards with z
    simp only [writtenInExtChartAt, extChartAt, expTwoPiIMulHom, c, Function.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq]
    have hinv : Multiplicative.toAdd ((chartAt ℂ (1 : Multiplicative ℂ)).symm z) = z :=
      ((multiplicativeToAddHomeomorph ℂ).isOpenEmbedding.toOpenPartialHomeomorph
        (multiplicativeToAddHomeomorph ℂ)).right_inv (by simp)
    change (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I *
        Multiplicative.toAdd ((chartAt ℂ (1 : Multiplicative ℂ)).symm z)))
        (Complex.exp_ne_zero _) : ℂ) = _
    rw [Units.val_mk0, hinv]
  have hL : (tangentSpaceCastModel 𝓘(ℂ, ℂ) (expTwoPiIMulHom 1)).toContinuousLinearMap ∘L L ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ)).symm.toContinuousLinearMap =
      ContinuousLinearMap.toSpanSingleton ℂ c := by ext; simp [L]
  have hhas : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (expTwoPiIMulHom : Multiplicative ℂ → ℂˣ) 1 L := by
    refine ⟨(mdifferentiable_expTwoPiIMulHom 1).continuousAt, ?_⟩
    have h0 : extChartAt 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ) 1 = (0 : ℂ) := rfl
    rw [hL, h0]; exact (hderiv.congr_of_eventuallyEq (h0 ▸ hev)).hasFDerivWithinAt
  rw [hhas.mfderiv]
  have hsmul_bij : Function.Bijective (ContinuousLinearMap.toSpanSingleton ℂ c) :=
    ⟨fun _ _ huv ↦ mul_right_cancel₀ h2pi (by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using huv),
      fun y ↦ ⟨y / c, by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
          div_mul_cancel₀ y h2pi⟩⟩
  exact (tangentSpaceCastModel 𝓘(ℂ, ℂ) (expTwoPiIMulHom 1)).symm.bijective.comp
    (hsmul_bij.comp (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : Multiplicative ℂ)).bijective)

private lemma isComplexLieSubgroup_ker_expTwoPiIMulHom :
    IsComplexLieSubgroup ℂ expTwoPiIMulHom.ker := by
  have hclosed : IsClosed (expTwoPiIMulHom.ker : Set (Multiplicative ℂ)) :=
    isClosed_singleton.preimage mdifferentiable_expTwoPiIMulHom.continuous
  have _ : DiscreteTopology expTwoPiIMulHom.ker := by
    rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨x, hx⟩; rw [isOpen_induced_iff]
    refine ⟨Multiplicative.toAdd ⁻¹' Metric.ball (Multiplicative.toAdd x) 1,
      Metric.isOpen_ball.preimage continuous_toAdd, ?_⟩
    ext ⟨y, hy⟩; simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff,
      Subtype.mk.injEq]
    refine ⟨fun hdist ↦ ?_, fun h ↦ by subst h; simp⟩
    obtain ⟨nx, hnx⟩ := (mem_ker_expTwoPiIMulHom_iff x).mp hx
    obtain ⟨ny, hny⟩ := (mem_ker_expTwoPiIMulHom_iff y).mp hy
    rw [hny, hnx, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at hdist
    have habs := abs_lt.mp (by exact_mod_cast hdist : |(ny - nx : ℤ)| < 1)
    exact Multiplicative.toAdd.injective (by rw [hny, hnx, show ny = nx by omega])
  exact isComplexLieSubgroup_of_discrete hclosed

private def complexLieEquivKerLift {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    (f : G →* G') [f.ker.Normal] (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f)
    (hsurj : Function.Surjective f)
    (hderiv : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f 1))
    (hK : IsComplexLieSubgroup E f.ker) :
    let _ := hK.quotientChartedSpace
    ComplexLieEquiv (E ⧸ hK.modelSubmodule) (G ⧸ f.ker) E' G' := by
  let _ := hK.quotientChartedSpace; let _ := hK.quotientLieGroup
  have hdiff : MDifferentiable 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, E') (QuotientGroup.kerLift f) :=
    hK.mdifferentiable_quotient_iff.mpr hf
  have hd : Function.Bijective
      (mfderiv 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, E') (QuotientGroup.kerLift f) 1) := by
    have hcomp := mfderiv_comp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E ⧸ hK.modelSubmodule)) (I'' := 𝓘(ℂ, E'))
      (f := (QuotientGroup.mk' f.ker : G → _)) (g := QuotientGroup.kerLift f)
      (1 : G) (hdiff 1) (hK.mdifferentiable_quotientMk 1)
    have htot : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E')
        ((QuotientGroup.kerLift f) ∘ (QuotientGroup.mk' f.ker : G → _)) 1) := hderiv
    rw [hcomp] at htot
    refine ⟨fun u v huv ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hK.surjective_mfderiv_quotientMk_one u
      obtain ⟨b, rfl⟩ := hK.surjective_mfderiv_quotientMk_one v
      exact congrArg _ (htot.1 huv)
    · obtain ⟨a, ha⟩ := htot.2 y
      exact ⟨mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hK.modelSubmodule) (QuotientGroup.mk' f.ker) 1 a, ha⟩
  have hbij : Function.Bijective (QuotientGroup.kerLift f) :=
    ⟨QuotientGroup.kerLift_injective _, fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨QuotientGroup.mk x, hx⟩⟩
  exact complexLieEquivOfBijectiveMfderivOne (QuotientGroup.kerLift f) hdiff hbij hd

private lemma complexLieEquivKerLift_apply_mk {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    (f : G →* G') [f.ker.Normal] (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f)
    (hsurj : Function.Surjective f)
    (hderiv : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f 1))
    (hK : IsComplexLieSubgroup E f.ker) (x : G) :
    complexLieEquivKerLift f hf hsurj hderiv hK (QuotientGroup.mk x) = f x := by
  let _ := hK.quotientChartedSpace; let _ := hK.quotientLieGroup
  exact complexLieEquivOfBijectiveMfderivOne_apply (QuotientGroup.kerLift f) _ _ _
    (QuotientGroup.mk x)

private def complexLieEquivExpUnits :
    let hK := isComplexLieSubgroup_ker_expTwoPiIMulHom
    let _ := hK.quotientChartedSpace
    ComplexLieEquiv (ℂ ⧸ hK.modelSubmodule) (Multiplicative ℂ ⧸ expTwoPiIMulHom.ker) ℂ ℂˣ :=
  complexLieEquivKerLift expTwoPiIMulHom mdifferentiable_expTwoPiIMulHom
    surjective_expTwoPiIMulHom bijective_mfderiv_expTwoPiIMulHom_one
    isComplexLieSubgroup_ker_expTwoPiIMulHom

private def complexLieEquivSubgroupOfEq {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H₁ H₂ : Subgroup G} (h₁ : IsComplexLieSubgroup E H₁) (h₂ : IsComplexLieSubgroup E H₂)
    (heq : H₁ = H₂) :
    let _ := h₁.chartedSpace
    let _ := h₂.chartedSpace
    ComplexLieEquiv h₁.modelSubmodule H₁ h₂.modelSubmodule H₂ := by
  subst heq
  let _ := h₁.chartedSpace
  exact ComplexLieEquiv.refl

end SteinAndUnits

/-! ### 2. Exponential homomorphism on connected abelian complex Lie groups -/

section AbelianExp

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace A] [ChartedSpace E A] [Group A] [LieGroup 𝓘(ℂ, E) ω A]

/-- On an abelian finite-dimensional complex analytic Lie group, the complex exponential map is
additive: `complexLieExp (X + Y) = complexLieExp X * complexLieExp Y`. -/
theorem complexLieExp_add [IsMulCommutative A] (X Y : GroupLieAlgebra 𝓘(ℂ, E) A) :
    complexLieExp (E := E) (G := A) (X + Y) =
      complexLieExp (E := E) (G := A) X * complexLieExp (E := E) (G := A) Y := by
  let _ : T2Space A := t2Space_of_complexLieGroup (E := E) (n := ω)
  let _ : LieGroup 𝓘(ℝ, E) ∞ A := lieGroup_real_infty (E := E) (G := A)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : BoundarylessManifold 𝓘(ℝ, E) A := ContMDiffMul.boundarylessManifold
  rw [complexLieExp_def, complexLieExp_def, complexLieExp_def, map_add]
  exact TauCeti.lieExp_add _ _

private def abelianExpHom [IsMulCommutative A] : Multiplicative E →* A where
  toFun x := complexLieExp (E := E) (G := A) (Multiplicative.toAdd x)
  map_one' := complexLieExp_zero
  map_mul' x y := complexLieExp_add (E := E) (A := A) (Multiplicative.toAdd x)
    (Multiplicative.toAdd y)

private lemma mdifferentiable_abelianExpHom [IsMulCommutative A] :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (abelianExpHom (E := E) (A := A)) :=
  (mdifferentiable_complexLieExp (E := E) (G := A)).comp mdifferentiable_toAdd

private lemma surjective_abelianExpHom [IsMulCommutative A] [ConnectedSpace A] :
    Function.Surjective (abelianExpHom (E := E) (A := A)) := fun a ↦ by
  have hrange : Set.range (abelianExpHom (E := E) (A := A)) =
      Set.range (complexLieExp (E := E) (G := A)) := Set.ext fun b ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩, fun ⟨v, hv⟩ ↦ ⟨Multiplicative.ofAdd v, hv⟩⟩
  have htop : (abelianExpHom (E := E) (A := A)).range = ⊤ := by
    rw [← Subgroup.closure_eq (abelianExpHom (E := E) (A := A)).range, MonoidHom.coe_range, hrange]
    exact closure_range_complexLieExp_eq_top
  exact show a ∈ (abelianExpHom (E := E) (A := A)).range from htop ▸ Subgroup.mem_top a

private lemma isLocalDiffeomorphAt_abelianExpHom_one [IsMulCommutative A] :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (abelianExpHom (E := E) (A := A)) 1 :=
  (Diffeomorph.isLocalDiffeomorph (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E)) (n := ω)
    ⟨Multiplicative.toAdd, contMDiff_toAdd, contMDiff_ofAdd⟩ 1).comp
    (hg := isLocalDiffeomorphAt_complexLieExp_zero (E := E) (G := A))

private lemma bijective_mfderiv_abelianExpHom_one [IsMulCommutative A] :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (abelianExpHom (E := E) (A := A)) 1) :=
  ((isLocalDiffeomorphAt_abelianExpHom_one (E := E) (A := A)).mfderivToContinuousLinearEquiv
    (by simp)).bijective

private lemma isClosed_ker_abelianExpHom [IsMulCommutative A] :
    IsClosed ((abelianExpHom (E := E) (A := A)).ker : Set (Multiplicative E)) :=
  let _ : T2Space A := t2Space_of_complexLieGroup (E := E) (n := ω)
  isClosed_singleton.preimage (mdifferentiable_abelianExpHom (E := E) (A := A)).continuous

private lemma discreteTopology_ker_abelianExpHom [IsMulCommutative A] :
    DiscreteTopology (abelianExpHom (E := E) (A := A)).ker := by
  obtain ⟨U, hU_nhds, hU_inj⟩ :=
    (isLocalDiffeomorphAt_abelianExpHom_one (E := E) (A := A)).exists_mem_nhds_injOn
  obtain ⟨V, hVU, hV_open, h1V⟩ := mem_nhds_iff.mp hU_nhds
  rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨x, hx⟩; rw [isOpen_induced_iff]
  refine ⟨(fun y : Multiplicative E ↦ x⁻¹ * y) ⁻¹' V,
    hV_open.preimage (continuous_const.mul continuous_id), ?_⟩
  ext ⟨y, hy⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
  refine ⟨fun hxy ↦ (inv_mul_eq_one.mp (hU_inj (hVU hxy) (hVU h1V) ?_)).symm,
    fun h ↦ by subst h; simpa using h1V⟩
  rw [map_mul, map_inv, hx, hy, inv_one, mul_one, map_one]

end AbelianExp

/-! ### 3. Linear-algebraic Morimoto splitting of `(E, Γa)` -/

section LinearSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma complex_smul_decomp (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz]
  rw [add_smul, mul_smul]
  rfl

private def maxComplexSubmodule (V : Submodule ℝ E) : Submodule ℂ E where
  carrier := {v : E | v ∈ V ∧ Complex.I • v ∈ V}
  zero_mem' := ⟨V.zero_mem, by simp [V.zero_mem]⟩
  add_mem' {u v} hu hv := ⟨V.add_mem hu.1 hv.1, by rw [smul_add]; exact V.add_mem hu.2 hv.2⟩
  smul_mem' z v hv := by
    refine ⟨?_, ?_⟩
    · rw [complex_smul_decomp]
      exact V.add_mem (V.smul_mem z.re hv.1) (V.smul_mem z.im hv.2)
    · have hI : Complex.I • (z • v) = (-z.im) • v + z.re • (Complex.I • v) := by
        rw [smul_smul, complex_smul_decomp (Complex.I * z) v]
        simp [Complex.I_mul]
      rw [hI]
      exact V.add_mem (V.smul_mem (-z.im) hv.1) (V.smul_mem z.re hv.2)

private lemma mem_complexSpan_iff_realSpan_add_I {Γa : AddSubgroup E} {z : E} :
    z ∈ Submodule.span ℂ (Γa : Set E) ↔
      ∃ x y : E, x ∈ Submodule.span ℝ (Γa : Set E) ∧
        y ∈ Submodule.span ℝ (Γa : Set E) ∧ z = x + Complex.I • y := by
  let V_ℝ : Submodule ℝ E := Submodule.span ℝ (Γa : Set E)
  let S : Submodule ℂ E :=
    { carrier := {w : E | ∃ x y : E, x ∈ V_ℝ ∧ y ∈ V_ℝ ∧ w = x + Complex.I • y}
      zero_mem' := ⟨0, 0, V_ℝ.zero_mem, V_ℝ.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, hx₁, hy₁, rfl⟩ ⟨x₂, y₂, hx₂, hy₂, rfl⟩
        exact ⟨x₁ + x₂, y₁ + y₂, V_ℝ.add_mem hx₁ hx₂, V_ℝ.add_mem hy₁ hy₂, by
          rw [smul_add]; abel⟩
      smul_mem' := by
        rintro c _ ⟨x, y, hx, hy, rfl⟩
        refine ⟨c.re • x - c.im • y, c.im • x + c.re • y,
          V_ℝ.sub_mem (V_ℝ.smul_mem c.re hx) (V_ℝ.smul_mem c.im hy),
          V_ℝ.add_mem (V_ℝ.smul_mem c.im hx) (V_ℝ.smul_mem c.re hy), ?_⟩
        rw [smul_add, complex_smul_decomp c x, smul_smul, complex_smul_decomp (c * Complex.I) y,
          sub_eq_add_neg, ← neg_smul, smul_add]
        simp only [Complex.mul_I_re, Complex.mul_I_im]
        have h1 : (c.im : ℝ) • (Complex.I • x) = Complex.I • ((c.im : ℝ) • x) := by
          change ((c.im : ℂ) • (Complex.I • x)) = Complex.I • ((c.im : ℂ) • x)
          rw [smul_smul, smul_smul, mul_comm]
        have h2 : (c.re : ℝ) • (Complex.I • y) = Complex.I • ((c.re : ℝ) • y) := by
          change ((c.re : ℂ) • (Complex.I • y)) = Complex.I • ((c.re : ℂ) • y)
          rw [smul_smul, smul_smul, mul_comm]
        rw [h1, h2]
        abel }
  constructor
  · intro hz
    have hle : Submodule.span ℂ (Γa : Set E) ≤ S := Submodule.span_le.mpr fun g hg ↦
      ⟨g, 0, Submodule.subset_span hg, V_ℝ.zero_mem, by simp⟩
    exact hle hz
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hle : (V_ℝ : Set E) ⊆ (Submodule.span ℂ (Γa : Set E) : Set E) := by
      change V_ℝ ≤ (Submodule.span ℂ (Γa : Set E)).restrictScalars ℝ
      exact Submodule.span_le.mpr Submodule.subset_span
    exact Submodule.add_mem _ (hle hx) (Submodule.smul_mem _ Complex.I (hle hy))

private lemma exists_isZLattice_basis_of_discrete [FiniteDimensional ℂ E]
    (Γa : AddSubgroup E) [DiscreteTopology Γa] :
    let V_ℝ : Submodule ℝ E := Submodule.span ℝ (Γa : Set E)
    let L : Submodule ℤ V_ℝ := Γa.toIntSubmodule.comap (V_ℝ.subtype.restrictScalars ℤ)
    ∃ (r : ℕ) (bL : Module.Basis (Fin r) ℤ L) (bR : Module.Basis (Fin r) ℝ V_ℝ),
      ∀ i, bR i = (bL i : V_ℝ) := by
  intro V_ℝ L
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : FiniteDimensional ℝ V_ℝ := inferInstance
  let _ : ProperSpace V_ℝ := FiniteDimensional.proper ℝ V_ℝ
  have hdisc : DiscreteTopology L :=
    DiscreteTopology.of_continuous_injective
      (f := fun x : L ↦ (⟨x.val.val, x.property⟩ : Γa))
      (continuous_subtypeVal.comp continuous_subtypeVal |>.subtype_mk _)
      fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Γa ↦ z.val) hxy))
  have hspan : Submodule.span ℝ (L : Set V_ℝ) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    have hmem : v ∈ Submodule.span ℝ (V_ℝ.subtype '' (L : Set V_ℝ)) := by
      refine Submodule.span_mono ?_ hv
      intro g hg
      exact ⟨⟨g, Submodule.subset_span hg⟩, hg, rfl⟩
    rw [← Submodule.map_span] at hmem
    rcases Submodule.mem_map.mp hmem with ⟨u, hu, huv⟩
    exact (Subtype.ext huv : u = ⟨v, hv⟩) ▸ hu
  have _ : IsZLattice ℝ L := ⟨hspan⟩
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let bL : Module.Basis (Fin (Module.finrank ℤ L)) ℤ L := Module.finBasis ℤ L
  let bR : Module.Basis (Fin (Module.finrank ℤ L)) ℝ V_ℝ := Module.Basis.ofZLatticeBasis ℝ L bL
  refine ⟨Module.finrank ℤ L, bL, bR, fun i ↦ ?_⟩
  simp [bR, Module.Basis.ofZLatticeBasis_apply]

private lemma exists_dual_splitting_of_basis {V_ℝ : Submodule ℝ E} {L : Submodule ℤ V_ℝ}
    {r : ℕ} (bL : Module.Basis (Fin r) ℤ L) (bR : Module.Basis (Fin r) ℝ V_ℝ)
    (W : Submodule ℂ E) (hWV : ∀ w ∈ W, w ∈ V_ℝ) :
    let extR : Module.Dual ℤ L →ₗ[ℤ] (V_ℝ →ₗ[ℝ] ℝ) :=
      { toFun := fun χ ↦ bR.constr ℝ (fun i ↦ (χ (bL i) : ℝ))
        map_add' := fun χ₁ χ₂ ↦ bR.ext fun i ↦ by
          simp only [LinearMap.add_apply, Module.Basis.constr_basis, Int.cast_add]
        map_smul' := fun n χ ↦ bR.ext fun i ↦ by
          simp only [LinearMap.smul_apply, Module.Basis.constr_basis, RingHom.id_apply,
            smul_eq_mul, zsmul_eq_mul, Int.cast_mul] }
    ∃ (k : ℕ) (χ : Fin k → Module.Dual ℤ L) (γ : Fin k → L),
      (∀ i w (hw : w ∈ W), extR (χ i) ⟨w, hWV w hw⟩ = 0) ∧
      (∀ i j, χ i (γ j) = if i = j then 1 else 0) ∧
      (∀ ψ : Module.Dual ℤ L, (∀ w (hw : w ∈ W), extR ψ ⟨w, hWV w hw⟩ = 0) →
        ∃ c : Fin k → ℤ, ψ = ∑ i, c i • χ i) := by
  intro extR
  let _ : Module.Free ℤ L := Module.Free.of_basis bL
  let _ : Module.Finite ℤ L := Module.Finite.of_basis bL
  let _ : Module.Free ℤ (Module.Dual ℤ L) := Module.Free.of_basis bL.dualBasis
  let _ : Module.Finite ℤ (Module.Dual ℤ L) := Module.Finite.of_basis bL.dualBasis
  let Λ₀ : Submodule ℤ (Module.Dual ℤ L) :=
    { carrier := {χ | ∀ w : E, (hw : w ∈ W) → extR χ ⟨w, hWV w hw⟩ = 0}
      zero_mem' := fun w hw ↦ by simp
      add_mem' := fun {χ₁ χ₂} h₁ h₂ w hw ↦ by simp [map_add, h₁ w hw, h₂ w hw]
      smul_mem' := fun n {χ} h w hw ↦ by simp [map_smul, h w hw] }
  let Q := Module.Dual ℤ L ⧸ Λ₀
  have hQ_tf : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n q hnq
    obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective Λ₀ q
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      rw [Submodule.Quotient.mk_eq_zero]
      intro w hw
      have hmem : n • χ ∈ Λ₀ := by
        rwa [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      have h0 := hmem w hw
      simp only [map_smul, LinearMap.smul_apply, zsmul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hn)
  have hQ_fin : Module.Finite ℤ Q := Module.Finite.quotient ℤ Λ₀
  have hQ_free : Module.Free ℤ Q := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := Q)
    exact Module.free_of_finite_type_torsion_free hs
  have hΛ₀_fin : Module.Finite ℤ Λ₀ :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Λ₀)
  have hΛ₀_tf : Module.IsTorsionFree ℤ Λ₀ := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n x hnx
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      ext y
      have hy : (n • x.val) y = 0 := congrArg (fun f : Λ₀ ↦ f.val y) hnx
      simp only [LinearMap.smul_apply, smul_eq_mul] at hy
      exact (mul_eq_zero.mp hy).resolve_left hn
  have hΛ₀_free : Module.Free ℤ Λ₀ := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := Λ₀)
    exact Module.free_of_finite_type_torsion_free hs
  let k := Module.finrank ℤ Λ₀
  let l := Module.finrank ℤ Q
  let b₀ : Module.Basis (Fin k) ℤ Λ₀ := Module.finBasis ℤ Λ₀
  let bQ : Module.Basis (Fin l) ℤ Q := Module.finBasis ℤ Q
  choose liftQ hliftQ using fun j : Fin l ↦ Submodule.Quotient.mk_surjective Λ₀ (bQ j)
  let sec : Q →ₗ[ℤ] Module.Dual ℤ L := bQ.constr ℤ liftQ
  have hsec_mkQ : Λ₀.mkQ.comp sec = LinearMap.id := bQ.ext fun j ↦ by
    simp [sec, hliftQ]
  let eDualSplit : (Λ₀ × Q) ≃ₗ[ℤ] Module.Dual ℤ L :=
    LinearEquiv.ofLinearMap
      (Λ₀.subtype.coprod sec)
      (LinearMap.prod
        { toFun := fun χ ↦ ⟨χ - sec (Λ₀.mkQ χ), by
            rw [← Submodule.Quotient.mk_eq_zero]
            change Λ₀.mkQ (χ - sec (Λ₀.mkQ χ)) = 0
            rw [map_sub, ← LinearMap.comp_apply, hsec_mkQ, LinearMap.id_apply, sub_self]⟩
          map_add' := fun χ₁ χ₂ ↦ Subtype.ext (by simp [map_add]; abel)
          map_smul' := fun n χ ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
        Λ₀.mkQ)
      (LinearMap.ext fun χ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype, LinearMap.id_apply]
        exact sub_add_cancel χ (sec (Λ₀.mkQ χ)))
      (LinearMap.ext fun ⟨⟨χ, hχ⟩, q⟩ ↦ by
        have h1 : Λ₀.mkQ χ = 0 := (Submodule.Quotient.mk_eq_zero Λ₀).mpr hχ
        have h2 : Λ₀.mkQ (sec q) = q := LinearMap.congr_fun hsec_mkQ q
        apply Prod.ext
        · apply Subtype.ext
          change (χ + sec q) - sec (Λ₀.mkQ (χ + sec q)) = χ
          rw [map_add, h1, zero_add, h2, add_sub_cancel_right]
        · change Λ₀.mkQ (χ + sec q) = q
          rw [map_add, h1, zero_add, h2])
  let bDual : Module.Basis (Fin k ⊕ Fin l) ℤ (Module.Dual ℤ L) :=
    (b₀.prod bQ).map eDualSplit
  let evalEquiv : L ≃ₗ[ℤ] Module.Dual ℤ (Module.Dual ℤ L) :=
    bL.equiv bL.dualBasis.dualBasis (Equiv.refl (Fin r))
  have hevalEquiv (x : L) (χ : Module.Dual ℤ L) : evalEquiv x χ = χ x := by
    have hx : x = ∑ i : Fin r, (bL.repr x i) • bL i := (bL.sum_repr x).symm
    have hχ : χ = ∑ j : Fin r, (bL.dualBasis.repr χ j) • bL.dualBasis j :=
      (bL.dualBasis.sum_repr χ).symm
    conv_lhs => rw [hx, hχ]
    conv_rhs => rw [hx, hχ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      evalEquiv, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.dualBasis_apply_self]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let χ : Fin k → Module.Dual ℤ L := fun i ↦ (b₀ i : Module.Dual ℤ L)
  let γ : Fin k → L := fun j ↦ evalEquiv.symm (bDual.dualBasis (Sum.inl j))
  refine ⟨k, χ, γ, fun i ↦ (b₀ i).property, fun i j ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have h1 : χ i = bDual (Sum.inl i) := by simp [bDual, eDualSplit, χ]
    rw [← hevalEquiv (γ j) (χ i), show evalEquiv (γ j) = bDual.dualBasis (Sum.inl j) from
      evalEquiv.apply_symm_apply _, h1, Module.Basis.dualBasis_apply_self]
    simp
  · refine ⟨fun i ↦ b₀.repr ⟨ψ, hψ⟩ i, ?_⟩
    have hsum := congrArg Subtype.val (b₀.sum_repr ⟨ψ, hψ⟩).symm
    rw [Submodule.coe_sum] at hsum
    exact hsum

private def extendComplexFunctional {Γa : AddSubgroup E}
    (fR : Submodule.span ℝ (Γa : Set E) →ₗ[ℝ] ℝ)
    (hfW : ∀ w : E, (hw : w ∈ maxComplexSubmodule (Submodule.span ℝ (Γa : Set E))) →
      fR ⟨w, hw.1⟩ = 0) :
    Submodule.span ℂ (Γa : Set E) →ₗ[ℂ] ℂ :=
  let V_ℝ : Submodule ℝ E := Submodule.span ℝ (Γa : Set E)
  let W : Submodule ℂ E := maxComplexSubmodule V_ℝ
  have hwd : ∀ {x₁ y₁ x₂ y₂ : E} (hx₁ : x₁ ∈ V_ℝ) (hy₁ : y₁ ∈ V_ℝ)
      (hx₂ : x₂ ∈ V_ℝ) (hy₂ : y₂ ∈ V_ℝ),
      x₁ + Complex.I • y₁ = x₂ + Complex.I • y₂ →
      (fR ⟨x₁, hx₁⟩ : ℂ) + Complex.I * (fR ⟨y₁, hy₁⟩ : ℂ) =
      (fR ⟨x₂, hx₂⟩ : ℂ) + Complex.I * (fR ⟨y₂, hy₂⟩ : ℂ) := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ heq
    have hsub : x₁ - x₂ = -(Complex.I • (y₁ - y₂)) := by
      rw [smul_sub]; exact sub_eq_of_eq_add' (by have := eq_sub_of_add_eq heq; rw [this]; abel)
    have hxW : x₁ - x₂ ∈ W := ⟨V_ℝ.sub_mem hx₁ hx₂, by
      have : Complex.I • (x₁ - x₂) = y₁ - y₂ := by
        rw [hsub, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      rw [this]; exact V_ℝ.sub_mem hy₁ hy₂⟩
    have hyW : y₁ - y₂ ∈ W := ⟨V_ℝ.sub_mem hy₁ hy₂, by
      have : Complex.I • (y₁ - y₂) = -(x₁ - x₂) := by rw [hsub, neg_neg]
      rw [this]; exact V_ℝ.neg_mem (V_ℝ.sub_mem hx₁ hx₂)⟩
    have hx_eq : fR ⟨x₁, hx₁⟩ = fR ⟨x₂, hx₂⟩ := sub_eq_zero.mp (by
      rw [← map_sub]; exact hfW (x₁ - x₂) hxW)
    have hy_eq : fR ⟨y₁, hy₁⟩ = fR ⟨y₂, hy₂⟩ := sub_eq_zero.mp (by
      rw [← map_sub]; exact hfW (y₁ - y₂) hyW)
    rw [hx_eq, hy_eq]
  { toFun := fun z ↦
      let h := mem_complexSpan_iff_realSpan_add_I.mp z.property
      (fR ⟨h.choose, h.choose_spec.choose_spec.1⟩ : ℂ) +
        Complex.I * (fR ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1⟩ : ℂ)
    map_add' := fun z₁ z₂ ↦ by
      rcases mem_complexSpan_iff_realSpan_add_I.mp z₁.property with ⟨x₁, y₁, hx₁, hy₁, hz₁⟩
      rcases mem_complexSpan_iff_realSpan_add_I.mp z₂.property with ⟨x₂, y₂, hx₂, hy₂, hz₂⟩
      have h12 : (z₁ + z₂ : Submodule.span ℂ (Γa : Set E)).val =
          (x₁ + x₂) + Complex.I • (y₁ + y₂) := by
        change z₁.val + z₂.val = _; rw [hz₁, hz₂, smul_add]; abel
      have e1 := hwd (mem_complexSpan_iff_realSpan_add_I.mp z₁.property).choose_spec.choose_spec.1
        (mem_complexSpan_iff_realSpan_add_I.mp z₁.property).choose_spec.choose_spec.2.1 hx₁ hy₁
        ((mem_complexSpan_iff_realSpan_add_I.mp z₁.property).choose_spec.choose_spec.2.2.symm.trans
          hz₁)
      have e2 := hwd (mem_complexSpan_iff_realSpan_add_I.mp z₂.property).choose_spec.choose_spec.1
        (mem_complexSpan_iff_realSpan_add_I.mp z₂.property).choose_spec.choose_spec.2.1 hx₂ hy₂
        ((mem_complexSpan_iff_realSpan_add_I.mp z₂.property).choose_spec.choose_spec.2.2.symm.trans
          hz₂)
      have h12p := mem_complexSpan_iff_realSpan_add_I.mp (z₁ + z₂).property
      have e12 := hwd
        h12p.choose_spec.choose_spec.1
        h12p.choose_spec.choose_spec.2.1
        (V_ℝ.add_mem hx₁ hx₂) (V_ℝ.add_mem hy₁ hy₂)
        (h12p.choose_spec.choose_spec.2.2.symm.trans h12)
      dsimp only
      rw [e1, e2, e12]
      have ha : fR ⟨x₁ + x₂, V_ℝ.add_mem hx₁ hx₂⟩ = fR ⟨x₁, hx₁⟩ + fR ⟨x₂, hx₂⟩ :=
        map_add fR ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      have hb : fR ⟨y₁ + y₂, V_ℝ.add_mem hy₁ hy₂⟩ = fR ⟨y₁, hy₁⟩ + fR ⟨y₂, hy₂⟩ :=
        map_add fR ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      rw [ha, hb]; push_cast; ring
    map_smul' := fun c z ↦ by
      rcases mem_complexSpan_iff_realSpan_add_I.mp z.property with ⟨x, y, hx, hy, hz⟩
      have hx' : c.re • x - c.im • y ∈ V_ℝ :=
        V_ℝ.sub_mem (V_ℝ.smul_mem c.re hx) (V_ℝ.smul_mem c.im hy)
      have hy' : c.im • x + c.re • y ∈ V_ℝ :=
        V_ℝ.add_mem (V_ℝ.smul_mem c.im hx) (V_ℝ.smul_mem c.re hy)
      have hcz : (c • z : Submodule.span ℂ (Γa : Set E)).val =
          (c.re • x - c.im • y) + Complex.I • (c.im • x + c.re • y) := by
        change c • z.val = _
        rw [hz, smul_add, complex_smul_decomp c x, smul_smul,
          complex_smul_decomp (c * Complex.I) y, sub_eq_add_neg, ← neg_smul, smul_add]
        simp only [Complex.mul_I_re, Complex.mul_I_im]
        have h1 : (c.im : ℝ) • (Complex.I • x) = Complex.I • ((c.im : ℝ) • x) := by
          change ((c.im : ℂ) • (Complex.I • x)) = Complex.I • ((c.im : ℂ) • x)
          rw [smul_smul, smul_smul, mul_comm]
        have h2 : (c.re : ℝ) • (Complex.I • y) = Complex.I • ((c.re : ℝ) • y) := by
          change ((c.re : ℂ) • (Complex.I • y)) = Complex.I • ((c.re : ℂ) • y)
          rw [smul_smul, smul_smul, mul_comm]
        rw [h1, h2]; abel
      have hzp := mem_complexSpan_iff_realSpan_add_I.mp z.property
      have hczp := mem_complexSpan_iff_realSpan_add_I.mp (c • z).property
      have ez := hwd hzp.choose_spec.choose_spec.1 hzp.choose_spec.choose_spec.2.1 hx hy
        (hzp.choose_spec.choose_spec.2.2.symm.trans hz)
      have ecz := hwd hczp.choose_spec.choose_spec.1 hczp.choose_spec.choose_spec.2.1 hx' hy'
        (hczp.choose_spec.choose_spec.2.2.symm.trans hcz)
      dsimp only [RingHom.id_apply, smul_eq_mul]
      rw [ez, ecz]
      have ha : fR ⟨c.re • x - c.im • y, hx'⟩ = c.re * fR ⟨x, hx⟩ - c.im * fR ⟨y, hy⟩ := by
        have h1 : (⟨c.re • x - c.im • y, hx'⟩ : V_ℝ) =
            c.re • (⟨x, hx⟩ : V_ℝ) - c.im • (⟨y, hy⟩ : V_ℝ) := rfl
        rw [h1, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hb : fR ⟨c.im • x + c.re • y, hy'⟩ = c.im * fR ⟨x, hx⟩ + c.re * fR ⟨y, hy⟩ := by
        have h1 : (⟨c.im • x + c.re • y, hy'⟩ : V_ℝ) =
            c.im • (⟨x, hx⟩ : V_ℝ) + c.re • (⟨y, hy⟩ : V_ℝ) := rfl
        rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [ha, hb, ← Complex.re_add_im c]
      push_cast; ring_nf; simp [Complex.I_sq]; ring }

private lemma extendComplexFunctional_real {Γa : AddSubgroup E}
    (fR : Submodule.span ℝ (Γa : Set E) →ₗ[ℝ] ℝ)
    (hfW : ∀ w : E, (hw : w ∈ maxComplexSubmodule (Submodule.span ℝ (Γa : Set E))) →
      fR ⟨w, hw.1⟩ = 0)
    (x : Submodule.span ℝ (Γa : Set E)) (hxC : (x : E) ∈ Submodule.span ℂ (Γa : Set E)) :
    extendComplexFunctional fR hfW ⟨x, hxC⟩ = (fR x : ℂ) := by
  let V_ℝ : Submodule ℝ E := Submodule.span ℝ (Γa : Set E)
  let h := mem_complexSpan_iff_realSpan_add_I.mp hxC
  let a : E := h.choose
  let b : E := h.choose_spec.choose
  have haV : a ∈ V_ℝ := h.choose_spec.choose_spec.1
  have hbV : b ∈ V_ℝ := h.choose_spec.choose_spec.2.1
  have hab : x.val = a + Complex.I • b := h.choose_spec.choose_spec.2.2
  have hsub : a - x.val = -(Complex.I • b) := by rw [hab]; abel
  have hxW : a - x.val ∈ maxComplexSubmodule V_ℝ := ⟨V_ℝ.sub_mem haV x.property, by
    have : Complex.I • (a - x.val) = b := by
      rw [hsub, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [this]; exact hbV⟩
  have hyW : b ∈ maxComplexSubmodule V_ℝ := ⟨hbV, by
    have : Complex.I • b = -(a - x.val) := by rw [hsub, neg_neg]
    rw [this]; exact V_ℝ.neg_mem (V_ℝ.sub_mem haV x.property)⟩
  have hx_eq : fR ⟨a, haV⟩ = fR x := sub_eq_zero.mp (by rw [← map_sub]; exact hfW _ hxW)
  have hy_eq : fR ⟨b, hbV⟩ = 0 := hfW _ hyW
  change (fR ⟨a, haV⟩ : ℂ) + Complex.I * (fR ⟨b, hbV⟩ : ℂ) = (fR x : ℂ)
  rw [hx_eq, hy_eq]; simp

/-- Linear-algebraic Morimoto splitting of a discrete additive subgroup `Γa` in a finite-dimensional
complex normed space `E`. -/
private structure MorimotoLinearSplit (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (Γa : AddSubgroup E') where
  k : ℕ
  m : ℕ
  V₀ : Submodule ℂ E'
  Γ₀ : AddSubgroup V₀
  discrete_Γ₀ : DiscreteTopology Γ₀
  eE : E' ≃L[ℂ] (V₀ × (Fin k → ℂ)) × (Fin m → ℂ)
  mem_Γa_iff : ∀ v : E', v ∈ Γa ↔
    (eE v).1.1 ∈ Γ₀ ∧ (∀ j : Fin k, ∃ n : ℤ, (eE v).1.2 j = (n : ℂ)) ∧ (eE v).2 = 0
  span_ℂ_Γ₀ : Submodule.span ℂ (Γ₀ : Set V₀) = ⊤
  no_real_char : ∀ (ψ : Γ₀ →ₗ[ℤ] ℤ) (ψR : Submodule.span ℝ (Γ₀ : Set V₀) →ₗ[ℝ] ℝ),
    (∀ g : Γ₀, ψR ⟨g.val, Submodule.subset_span g.property⟩ = (ψ g : ℝ)) →
    (∀ w : V₀, ∀ hw : w ∈ Submodule.span ℝ (Γ₀ : Set V₀),
      Complex.I • w ∈ Submodule.span ℝ (Γ₀ : Set V₀) → ψR ⟨w, hw⟩ = 0) →
    ψ = 0

private lemma exists_morimotoLinearSplit [FiniteDimensional ℂ E]
    (Γa : AddSubgroup E) [DiscreteTopology Γa] :
    Nonempty (MorimotoLinearSplit E Γa) := by
  let V_ℝ : Submodule ℝ E := Submodule.span ℝ (Γa : Set E)
  let V_ℂ : Submodule ℂ E := Submodule.span ℂ (Γa : Set E)
  let W : Submodule ℂ E := maxComplexSubmodule V_ℝ
  let L : Submodule ℤ V_ℝ := Γa.toIntSubmodule.comap (V_ℝ.subtype.restrictScalars ℤ)
  obtain ⟨r, bL, bR, hbR⟩ := exists_isZLattice_basis_of_discrete Γa
  let extR : Module.Dual ℤ L →ₗ[ℤ] (V_ℝ →ₗ[ℝ] ℝ) :=
    { toFun := fun χ ↦ bR.constr ℝ (fun i ↦ (χ (bL i) : ℝ))
      map_add' := fun χ₁ χ₂ ↦ bR.ext fun i ↦ by
        simp only [LinearMap.add_apply, Module.Basis.constr_basis, Int.cast_add]
      map_smul' := fun n χ ↦ bR.ext fun i ↦ by
        simp only [LinearMap.smul_apply, Module.Basis.constr_basis, RingHom.id_apply,
          smul_eq_mul, zsmul_eq_mul, Int.cast_mul] }
  have hextR_mem (χ : Module.Dual ℤ L) (x : L) : extR χ (x : V_ℝ) = (χ x : ℝ) := by
    have hx : x = ∑ i : Fin r, (bL.repr x i) • bL i := (bL.sum_repr x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, Submodule.coe_sum, AddSubgroupClass.coe_zsmul, map_zsmul,
      extR, LinearMap.coe_mk, AddHom.coe_mk, ← hbR, Module.Basis.constr_basis,
      zsmul_eq_mul, Int.cast_sum, Int.cast_mul]
    rfl
  obtain ⟨k, χ, γ, hχW, hχ_γ, hΛ₀_span⟩ :=
    exists_dual_splitting_of_basis bL bR W (fun _ hw ↦ hw.1)
  let χC : Fin k → (V_ℂ →ₗ[ℂ] ℂ) := fun i ↦ extendComplexFunctional (extR (χ i)) (hχW i)
  have hχC_real (i : Fin k) (x : V_ℝ) (hxC : (x : E) ∈ V_ℂ) :
      χC i ⟨x, hxC⟩ = (extR (χ i) x : ℂ) :=
    extendComplexFunctional_real (extR (χ i)) (hχW i) x hxC
  have hγ_mem_Vℂ (j : Fin k) : ((γ j : V_ℝ) : E) ∈ V_ℂ := Submodule.subset_span (γ j).property
  have hχC_γ (i j : Fin k) : χC i ⟨(γ j : V_ℝ), hγ_mem_Vℂ j⟩ = if i = j then 1 else 0 := by
    rw [hχC_real i (γ j : V_ℝ) (hγ_mem_Vℂ j), hextR_mem, hχ_γ i j]
    split_ifs <;> simp
  let V₀ : Submodule ℂ E := (⨅ i : Fin k, LinearMap.ker (χC i)).map V_ℂ.subtype
  have hV₀_le : V₀ ≤ V_ℂ := by rintro v ⟨z, _, rfl⟩; exact z.property
  have hmem_V₀ (v : E) : v ∈ V₀ ↔ ∃ hv : v ∈ V_ℂ, ∀ i : Fin k, χC i ⟨v, hv⟩ = 0 := by
    simp only [V₀, Submodule.mem_map, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.coe_subtype]
    exact ⟨fun ⟨z, hz, hzv⟩ ↦ ⟨hzv ▸ z.property, fun i ↦ by
        have hz_eq : (⟨v, hzv ▸ z.property⟩ : V_ℂ) = z := Subtype.ext hzv.symm
        rw [hz_eq]; exact hz i⟩,
      fun ⟨hv, h0⟩ ↦ ⟨⟨v, hv⟩, h0, rfl⟩⟩
  let Γ₀ : AddSubgroup V₀ := Γa.comap V₀.subtype.toAddMonoidHom
  have hdisc_Γ₀ : DiscreteTopology Γ₀ :=
    DiscreteTopology.of_continuous_injective
      (f := fun x : Γ₀ ↦ (⟨x.val.val, x.property⟩ : Γa))
      (continuous_subtypeVal.comp continuous_subtypeVal |>.subtype_mk _)
      fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Γa ↦ z.val) hxy))
  obtain ⟨U, hcomplU⟩ := Submodule.exists_isCompl V_ℂ
  let m := Module.finrank ℂ U
  let eU : U ≃L[ℂ] (Fin m → ℂ) := (Module.finBasis ℂ U).equivFun.toContinuousLinearEquiv
  let eVU : E ≃ₗ[ℂ] V_ℂ × U := (Submodule.prodEquivOfIsCompl V_ℂ U hcomplU).symm
  have heVU_left (z : V_ℂ) : eVU z.val = (z, 0) :=
    eVU.symm.injective (by
      rw [LinearEquiv.symm_apply_apply]; change z.val = z.val + 0; rw [add_zero])
  let projV₀ : V_ℂ →ₗ[ℂ] V₀ :=
    { toFun := fun z ↦ ⟨z.val - ∑ j : Fin k, χC j z • ((γ j : V_ℝ) : E),
        (hmem_V₀ _).mpr
          ⟨V_ℂ.sub_mem z.property (V_ℂ.sum_mem fun j _ ↦ V_ℂ.smul_mem _ (hγ_mem_Vℂ j)),
          fun i ↦ by
            have hsub : (⟨z.val - ∑ j : Fin k, χC j z • ((γ j : V_ℝ) : E),
                V_ℂ.sub_mem z.property
                  (V_ℂ.sum_mem fun j _ ↦ V_ℂ.smul_mem _ (hγ_mem_Vℂ j))⟩ : V_ℂ) =
                z - ∑ j : Fin k, χC j z • (⟨(γ j : V_ℝ), hγ_mem_Vℂ j⟩ : V_ℂ) :=
              Subtype.ext (by simp)
            rw [hsub, map_sub, map_sum]
            have hterm (j : Fin k) :
                χC i (χC j z • (⟨(γ j : V_ℝ), hγ_mem_Vℂ j⟩ : V_ℂ)) =
                  if i = j then χC j z else 0 := by
              rw [LinearMap.map_smul, hχC_γ i j, smul_eq_mul]
              split_ifs <;> simp
            simp_rw [hterm]
            simp⟩⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add, add_smul, Finset.sum_add_distrib]; abel)
      map_smul' := fun c z ↦ Subtype.ext (by
        simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_sub]) }
  let eLinear : E ≃ₗ[ℂ] (V₀ × (Fin k → ℂ)) × (Fin m → ℂ) :=
    LinearEquiv.ofLinearMap
      { toFun := fun v ↦
          let p := eVU v
          ((projV₀ p.1, fun j ↦ χC j p.1), eU p.2)
        map_add' := fun v₁ v₂ ↦ by
          simp only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; rfl
        map_smul' := fun c v ↦ by
          simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]; rfl }
      { toFun := fun q ↦
          q.1.1.val + (∑ j : Fin k, q.1.2 j • ((γ j : V_ℝ) : E)) + (eU.symm q.2).val
        map_add' := fun q₁ q₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib, map_add]; abel
        map_smul' := fun c q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
            mul_smul, ← Finset.smul_sum, map_smul, smul_add, RingHom.id_apply] }
      (LinearMap.ext fun q ↦ by
        rcases q with ⟨⟨v₀, c⟩, w⟩
        have hv₀ : v₀.val ∈ V_ℂ := hV₀_le v₀.property
        have hv₀_ker : ∀ i, χC i ⟨v₀.val, hv₀⟩ = 0 := ((hmem_V₀ v₀.val).mp v₀.property).2
        let z : V_ℂ := ⟨v₀.val + ∑ j : Fin k, c j • ((γ j : V_ℝ) : E),
          V_ℂ.add_mem hv₀ (V_ℂ.sum_mem fun j _ ↦ V_ℂ.smul_mem _ (hγ_mem_Vℂ j))⟩
        have hevu : eVU (z.val + (eU.symm w).val) = (z, eU.symm w) :=
          eVU.symm.injective (by rw [LinearEquiv.symm_apply_apply]; rfl)
        have hχz (i : Fin k) : χC i z = c i := by
          have hz_eq : z = ⟨v₀.val, hv₀⟩ +
              ∑ j : Fin k, c j • (⟨(γ j : V_ℝ), hγ_mem_Vℂ j⟩ : V_ℂ) := Subtype.ext (by simp [z])
          rw [hz_eq, map_add, hv₀_ker i, zero_add, map_sum]
          have hterm (j : Fin k) :
              χC i (c j • (⟨(γ j : V_ℝ), hγ_mem_Vℂ j⟩ : V_ℂ)) = if i = j then c j else 0 := by
            rw [LinearMap.map_smul, hχC_γ i j, smul_eq_mul]
            split_ifs <;> simp
          simp_rw [hterm]
          simp
        dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        change ((projV₀ (eVU (z.val + (eU.symm w).val)).1,
            fun j ↦ χC j (eVU (z.val + (eU.symm w).val)).1),
          eU (eVU (z.val + (eU.symm w).val)).2) = ((v₀, c), w)
        rw [hevu]
        refine Prod.ext (Prod.ext (Subtype.ext (by simp [projV₀, z, hχz])) (funext hχz))
          (eU.apply_symm_apply w))
      (LinearMap.ext fun v ↦ by
        dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          projV₀]
        have hv : (eVU v).1.val + (eVU v).2.val = v := eVU.symm_apply_apply v
        rw [sub_add_cancel, eU.symm_apply_apply, hv])
  let eE : E ≃L[ℂ] (V₀ × (Fin k → ℂ)) × (Fin m → ℂ) := eLinear.toContinuousLinearEquiv
  have hmem_Γa : ∀ v : E, v ∈ Γa ↔
      (eE v).1.1 ∈ Γ₀ ∧ (∀ j : Fin k, ∃ n : ℤ, (eE v).1.2 j = (n : ℂ)) ∧ (eE v).2 = 0 := by
    intro v; constructor
    · intro hv
      have hv_Vℝ : v ∈ V_ℝ := Submodule.subset_span hv
      have hv_Vℂ : v ∈ V_ℂ := Submodule.subset_span hv
      let xL : L := ⟨⟨v, hv_Vℝ⟩, hv⟩
      have hevu : eVU v = (⟨v, hv_Vℂ⟩, 0) := heVU_left ⟨v, hv_Vℂ⟩
      have hχv (j : Fin k) : χC j ⟨v, hv_Vℂ⟩ = (χ j xL : ℂ) := by
        rw [hχC_real j xL.val hv_Vℂ, hextR_mem (χ j) xL, Complex.ofReal_intCast]
      change projV₀ (eVU v).1 ∈ Γ₀ ∧ (∀ j, ∃ n : ℤ, χC j (eVU v).1 = (n : ℂ)) ∧ eU (eVU v).2 = 0
      rw [hevu]
      refine ⟨?_, fun j ↦ ⟨χ j xL, hχv j⟩, map_zero eU⟩
      change v - ∑ j : Fin k, χC j ⟨v, hv_Vℂ⟩ • ((γ j : V_ℝ) : E) ∈ Γa
      refine Γa.sub_mem hv (Γa.sum_mem fun j _ ↦ ?_)
      rw [hχv j, Int.cast_smul_eq_zsmul]
      exact Γa.zsmul_mem (γ j).property _
    · rintro ⟨hv₀, hc, hw⟩
      have hv_eq : v = eE.symm ((eE v).1, 0) := by
        conv_lhs => rw [← eE.symm_apply_apply v]
        congr 1; exact Prod.ext rfl hw
      rw [hv_eq]
      change (eE v).1.1.val + (∑ j : Fin k, (eE v).1.2 j • ((γ j : V_ℝ) : E)) +
        (eU.symm 0).val ∈ Γa
      rw [map_zero, Submodule.coe_zero, add_zero]
      refine Γa.add_mem hv₀ (Γa.sum_mem fun j _ ↦ ?_)
      obtain ⟨n, hn⟩ := hc j
      rw [hn, Int.cast_smul_eq_zsmul]
      exact Γa.zsmul_mem (γ j).property n
  have hspan_Γ₀ : Submodule.span ℂ (Γ₀ : Set V₀) = ⊤ := by
    rw [eq_top_iff]; intro v₀ _
    have hv₀_mem : v₀.val ∈ V_ℂ := hV₀_le v₀.property
    have hv₀_eq : projV₀ ⟨v₀.val, hv₀_mem⟩ = v₀ :=
      Subtype.ext (by simp [projV₀, ((hmem_V₀ v₀.val).mp v₀.property).2])
    rw [← hv₀_eq]
    have hVℂ_span : (⟨v₀.val, hv₀_mem⟩ : V_ℂ) ∈ Submodule.span ℂ {z : V_ℂ | (z : E) ∈ Γa} := by
      have hsub : (Γa : Set E) ⊆ V_ℂ.subtype '' {z : V_ℂ | (z : E) ∈ Γa} := fun g hg ↦
        ⟨⟨g, Submodule.subset_span hg⟩, hg, rfl⟩
      have h1 : v₀.val ∈ Submodule.span ℂ (V_ℂ.subtype '' {z : V_ℂ | (z : E) ∈ Γa}) :=
        Submodule.span_mono hsub hv₀_mem
      rw [← Submodule.map_span] at h1
      rcases Submodule.mem_map.mp h1 with ⟨u, hu, huv⟩
      exact (Subtype.ext huv : u = ⟨v₀.val, hv₀_mem⟩) ▸ hu
    have himg : projV₀ '' {z : V_ℂ | (z : E) ∈ Γa} ⊆ (Γ₀ : Set V₀) := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [eE, eLinear, heVU_left z] using ((hmem_Γa z.val).mp hz).1
    have hmap := Submodule.mem_map_of_mem (f := projV₀) hVℂ_span
    rw [Submodule.map_span] at hmap
    exact Submodule.span_mono himg hmap
  have hno_char : ∀ (ψ : Γ₀ →ₗ[ℤ] ℤ) (ψR : Submodule.span ℝ (Γ₀ : Set V₀) →ₗ[ℝ] ℝ),
      (∀ g : Γ₀, ψR ⟨g.val, Submodule.subset_span g.property⟩ = (ψ g : ℝ)) →
      (∀ w : V₀, ∀ hw : w ∈ Submodule.span ℝ (Γ₀ : Set V₀),
        Complex.I • w ∈ Submodule.span ℝ (Γ₀ : Set V₀) → ψR ⟨w, hw⟩ = 0) →
      ψ = 0 := by
    intro ψ ψR hψR hψW₀
    let V₀_ℝ : Submodule ℝ V₀ := Submodule.span ℝ (Γ₀ : Set V₀)
    let pL : L →ₗ[ℤ] Γ₀ :=
      { toFun := fun x ↦ ⟨(eE (x : E)).1.1, ((hmem_Γa x.val.val).mp x.property).1⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (by
          change (eE (x₁.val.val + x₂.val.val)).1.1 =
            (eE x₁.val.val).1.1 + (eE x₂.val.val).1.1
          rw [map_add]; rfl)
        map_smul' := fun n x ↦ Subtype.ext (by
          change (eE (n • x.val.val)).1.1 = n • (eE x.val.val).1.1
          rw [map_zsmul]; rfl) }
    let ψhat : Module.Dual ℤ L := ψ.comp pL
    have hpL_val (x : L) :
        ((pL x : V₀) : E) = (x : E) - ∑ j : Fin k, (χ j x) • ((γ j : V_ℝ) : E) := by
      have hx_Vℂ : (x : E) ∈ V_ℂ := Submodule.subset_span x.property
      have hχx (j : Fin k) : χC j ⟨x.val.val, hx_Vℂ⟩ = (χ j x : ℂ) := by
        rw [hχC_real j x.val hx_Vℂ, hextR_mem (χ j) x, Complex.ofReal_intCast]
      change (projV₀ (eVU (x : E)).1 : E) = _
      rw [heVU_left ⟨x.val.val, hx_Vℂ⟩]; simp [projV₀, hχx, Int.cast_smul_eq_zsmul]
    let projR : V_ℝ →ₗ[ℝ] V₀_ℝ :=
      bR.constr ℝ fun i ↦ ⟨(pL (bL i) : V₀), Submodule.subset_span (pL (bL i)).property⟩
    have hprojR_val (u : V_ℝ) :
        ((projR u).val : E) = u.val - ∑ j : Fin k, (extR (χ j) u) • ((γ j : V_ℝ) : E) := by
      have hu : u = ∑ i : Fin r, (bR.repr u i) • bR i := (bR.sum_repr u).symm
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, projR, Module.Basis.constr_basis, Submodule.coe_sum,
        SetLike.val_smul]
      change ∑ i : Fin r, (bR.repr u i) • ((pL (bL i) : V₀) : E) = _
      have hsum (i : Fin r) : ((pL (bL i) : V₀) : E) =
          (bR i : E) - ∑ j : Fin k, (extR (χ j) (bR i)) • ((γ j : V_ℝ) : E) := by
        rw [hpL_val (bL i), hbR i]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hextR_mem (χ j) (bL i), ← Int.cast_smul_eq_zsmul ℝ]
      simp_rw [hsum, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have h1 : ∑ i : Fin r, bR.repr u i • (bR i : E) = u.val := by
        have h' := congrArg Subtype.val hu.symm
        rw [Submodule.coe_sum] at h'
        exact h'
      rw [h1]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1
      conv_rhs => rw [hu]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hlin_eq : extR ψhat = ψR.comp projR := bR.ext fun i ↦ by
      rw [LinearMap.comp_apply, hbR i, hextR_mem ψhat (bL i), ← hbR i]
      simp only [projR, Module.Basis.constr_basis, hψR]
      rfl
    have hψhat_mem : ∀ w (hw : w ∈ W), extR ψhat ⟨w, hw.1⟩ = 0 := by
      intro w hw
      let w₀ : V₀_ℝ := projR ⟨w, hw.1⟩
      let iw₀ : V₀_ℝ := projR ⟨Complex.I • w, hw.2⟩
      have hw_kill (j : Fin k) : extR (χ j) ⟨w, hw.1⟩ = 0 := hχW j w hw
      have hiw_kill (j : Fin k) : extR (χ j) ⟨Complex.I • w, hw.2⟩ = 0 :=
        hχW j (Complex.I • w) (W.smul_mem Complex.I hw)
      have hw₀_val : (w₀.val : E) = w := by simpa [w₀, hw_kill] using hprojR_val ⟨w, hw.1⟩
      have hiw₀_val : (iw₀.val : E) = Complex.I • w := by
        simpa [iw₀, hiw_kill] using hprojR_val ⟨Complex.I • w, hw.2⟩
      have hiw₀_eq : Complex.I • w₀.val = iw₀.val := Subtype.ext (by simp [hw₀_val, hiw₀_val])
      rw [LinearMap.congr_fun hlin_eq ⟨w, hw.1⟩, LinearMap.comp_apply]
      exact hψW₀ w₀.val w₀.property (hiw₀_eq ▸ iw₀.property)
    obtain ⟨c, hc⟩ := hΛ₀_span ψhat hψhat_mem
    ext g
    let x : L := ⟨⟨(g.val : E), Submodule.subset_span g.property⟩, g.property⟩
    have hχx (j : Fin k) : χ j x = 0 := by
      have h1' := hχC_real j x.val (hV₀_le g.val.property)
      rw [((hmem_V₀ g.val.val).mp g.val.property).2 j, hextR_mem] at h1'
      exact_mod_cast h1'.symm
    have hpx : pL x = g := Subtype.ext (Subtype.ext (by rw [hpL_val x]; simp [x, hχx]))
    have h1 : ψ g = ψhat x := by simp [ψhat, hpx]
    rw [h1, hc, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hχx]
  exact ⟨⟨k, m, V₀, Γ₀, hdisc_Γ₀, eE, hmem_Γa, hspan_Γ₀, hno_char⟩⟩

end LinearSplitting

/-! ### 4. Assembly of the unconditional abelian Morimoto decomposition -/

section MorimotoAssembly

private lemma mdifferentiable_mul_lie {E₀ H₀ M E A : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace A] [ChartedSpace E A]
    [Group A] [LieGroup 𝓘(ℂ, E) ω A] {f g : M → A}
    (hf : MDifferentiable J 𝓘(ℂ, E) f) (hg : MDifferentiable J 𝓘(ℂ, E) g) :
    MDifferentiable J 𝓘(ℂ, E) (fun x ↦ f x * g x) :=
  ((contMDiff_mul (I := 𝓘(ℂ, E)) (n := ω) (G := A)).mdifferentiable (by simp)).comp (hf.prodMk hg)

private lemma mdifferentiable_finset_prod_lie {E₀ H₀ M E A ι : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace A] [ChartedSpace E A]
    [CommGroup A] [LieGroup 𝓘(ℂ, E) ω A] (s : Finset ι) {f : ι → M → A}
    (hf : ∀ i ∈ s, MDifferentiable J 𝓘(ℂ, E) (f i)) :
    MDifferentiable J 𝓘(ℂ, E) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (mdifferentiable_const : MDifferentiable J 𝓘(ℂ, E) (fun _ : M ↦ (1 : A)))
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact mdifferentiable_mul_lie (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section AssemblyHelpers

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace A] [ChartedSpace E A] [Group A] [LieGroup 𝓘(ℂ, E) ω A]

private def abelianExpCompCLM [IsMulCommutative A] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : F →L[ℂ] E) : Multiplicative F →* A where
  toFun x := abelianExpHom (E := E) (A := A) (Multiplicative.ofAdd (L (Multiplicative.toAdd x)))
  map_one' := by
    change abelianExpHom (E := E) (A := A) (Multiplicative.ofAdd (L 0)) = 1
    rw [map_zero, ofAdd_zero, map_one]
  map_mul' x y := by
    change abelianExpHom (E := E) (A := A)
      (Multiplicative.ofAdd (L (Multiplicative.toAdd x + Multiplicative.toAdd y))) = _
    rw [map_add, ofAdd_add, map_mul]

private lemma mdifferentiable_abelianExpCompCLM [IsMulCommutative A] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : F →L[ℂ] E) :
    MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) (abelianExpCompCLM (E := E) (A := A) L) :=
  mdifferentiable_abelianExpHom.comp
    (mdifferentiable_ofAdd.comp (L.differentiable.mdifferentiable.comp mdifferentiable_toAdd))

private lemma isComplexLieSubgroup_Γ₀_toSubgroup [IsMulCommutative A]
    (S : MorimotoLinearSplit E (AddSubgroup.toSubgroup.symm
      (abelianExpHom (E := E) (A := A)).ker)) : IsComplexLieSubgroup S.V₀ S.Γ₀.toSubgroup := by
  let _ := S.discrete_Γ₀
  have _ : DiscreteTopology S.Γ₀.toSubgroup := DiscreteTopology.of_continuous_injective
    (f := fun x : S.Γ₀.toSubgroup ↦ (⟨Multiplicative.toAdd x.val, x.property⟩ : S.Γ₀))
    (continuous_toAdd.comp continuous_subtypeVal |>.subtype_mk _)
    fun _ _ h ↦ Subtype.ext (Multiplicative.toAdd.injective (congrArg Subtype.val h))
  have hpre : (S.Γ₀.toSubgroup : Set (Multiplicative S.V₀)) =
      (fun x : Multiplicative S.V₀ ↦ Multiplicative.ofAdd (S.eE.symm ((Multiplicative.toAdd x, 0),
        0))) ⁻¹' ((abelianExpHom (E := E) (A := A)).ker : Set (Multiplicative E)) := by
    ext x; have h := S.mem_Γa_iff (S.eE.symm ((Multiplicative.toAdd x, 0), 0))
    rw [S.eE.apply_symm_apply] at h; exact (and_iff_left ⟨fun _ ↦ ⟨0, by simp⟩,
      rfl⟩).symm.trans h.symm
  exact isComplexLieSubgroup_of_discrete (hpre ▸ (isClosed_ker_abelianExpHom (E := E) (A :=
    A)).preimage
    (continuous_ofAdd.comp (S.eE.symm.continuous.comp
      ((continuous_toAdd.prodMk continuous_const).prodMk continuous_const))))

private def toroidalCLM {Γa : AddSubgroup E} (S : MorimotoLinearSplit E Γa) : S.V₀ →L[ℂ] E :=
  S.eE.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℂ (S.V₀ × (Fin S.k → ℂ)) (Fin S.m → ℂ)).comp
      (ContinuousLinearMap.inl ℂ S.V₀ (Fin S.k → ℂ)))

private lemma abelianExpCompCLM_toroidal_eq_one [IsMulCommutative A]
    (S : MorimotoLinearSplit E (AddSubgroup.toSubgroup.symm
      (abelianExpHom (E := E) (A := A)).ker)) {x : Multiplicative S.V₀} (hx : x ∈ S.Γ₀.toSubgroup) :
    abelianExpCompCLM (E := E) (A := A) (toroidalCLM S) x = 1 := by
  refine (S.mem_Γa_iff _).mpr ?_
  have hv : toroidalCLM S (Multiplicative.toAdd x) = S.eE.symm ((Multiplicative.toAdd x, 0), 0) :=
    rfl
  rw [hv, S.eE.apply_symm_apply]; exact ⟨hx, fun _ ↦ ⟨0, by simp⟩, rfl⟩

private lemma exists_morimotoModelEquiv [ConnectedSpace A] [IsMulCommutative A]
    (S : MorimotoLinearSplit E (AddSubgroup.toSubgroup.symm
      (abelianExpHom (E := E) (A := A)).ker)) :
    let hΓ₀ := isComplexLieSubgroup_Γ₀_toSubgroup (E := E) (A := A) S
    let _ := hΓ₀.quotientChartedSpace
    ∃ e₁ : ComplexLieEquiv E A
      (((S.V₀ ⧸ hΓ₀.modelSubmodule) × (Fin S.k → ℂ)) × (Fin S.m → ℂ))
      (((Multiplicative S.V₀ ⧸ S.Γ₀.toSubgroup) × (Fin S.k → ℂˣ)) × Multiplicative (Fin S.m → ℂ)),
      ∀ v₀ : S.V₀, e₁ (abelianExpHom (E := E) (A := A) (Multiplicative.ofAdd
        (S.eE.symm ((v₀, 0), 0)))) = ((QuotientGroup.mk (Multiplicative.ofAdd v₀), 1), 1) := by
  classical
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm :=
    IsMulCommutative.is_comm.comm }
  let φ := abelianExpHom (E := E) (A := A); let Γ := φ.ker
  let _ : DiscreteTopology Γ := discreteTopology_ker_abelianExpHom
  let hΓ : IsComplexLieSubgroup E Γ := isComplexLieSubgroup_of_discrete isClosed_ker_abelianExpHom
  let _ := hΓ.quotientChartedSpace; let _ := hΓ.quotientLieGroup
  let hΓ₀ := isComplexLieSubgroup_Γ₀_toSubgroup (E := E) (A := A) S
  let _ := hΓ₀.quotientChartedSpace; let _ := hΓ₀.quotientLieGroup
  let eCover := complexLieEquivKerLift φ mdifferentiable_abelianExpHom
    surjective_abelianExpHom bijective_mfderiv_abelianExpHom_one hΓ
  let T := ((Multiplicative S.V₀ ⧸ S.Γ₀.toSubgroup) × (Fin S.k → ℂˣ)) × Multiplicative (Fin S.m → ℂ)
  let MT := ((S.V₀ ⧸ hΓ₀.modelSubmodule) × (Fin S.k → ℂ)) × (Fin S.m → ℂ)
  let Ψ : Multiplicative E →* T :=
    { toFun := fun x ↦ let p := S.eE (Multiplicative.toAdd x)
        ((QuotientGroup.mk (Multiplicative.ofAdd p.1.1),
          fun j ↦ expTwoPiIMulHom (Multiplicative.ofAdd (p.1.2 j))), Multiplicative.ofAdd p.2)
      map_one' := Prod.ext (Prod.ext
        (by change QuotientGroup.mk (Multiplicative.ofAdd (S.eE 0).1.1) = 1; rw [map_zero]; rfl)
        (funext fun j ↦ by change expTwoPiIMulHom (Multiplicative.ofAdd ((S.eE 0).1.2 j)) = 1
                           rw [map_zero]; exact map_one expTwoPiIMulHom))
        (by change Multiplicative.ofAdd (S.eE 0).2 = 1; rw [map_zero]; rfl)
      map_mul' := fun x y ↦ by
        have hadd := map_add S.eE (Multiplicative.toAdd x) (Multiplicative.toAdd y)
        exact Prod.ext (Prod.ext
          (by change QuotientGroup.mk (Multiplicative.ofAdd (S.eE _).1.1) = _
              rw [toAdd_mul, hadd]; rfl)
          (funext fun j ↦ by change expTwoPiIMulHom (Multiplicative.ofAdd ((S.eE _).1.2 j)) = _
                             rw [toAdd_mul, hadd]; exact map_mul expTwoPiIMulHom _ _))
          (by change Multiplicative.ofAdd (S.eE _).2 = _; rw [toAdd_mul, hadd]; rfl) }
  have hΨ_diff : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, MT) Ψ := by
    have heE := S.eE.differentiable.mdifferentiable.comp mdifferentiable_toAdd
    have h12 := (ContinuousLinearMap.fst ℂ (S.V₀ × (Fin S.k → ℂ))
      (Fin S.m → ℂ)).differentiable.mdifferentiable.comp heE
    exact mdifferentiable_prodMk_prodModel (mdifferentiable_prodMk_prodModel
      (hΓ₀.mdifferentiable_quotientMk.comp (mdifferentiable_ofAdd.comp
        ((ContinuousLinearMap.fst ℂ S.V₀ (Fin S.k → ℂ)).differentiable.mdifferentiable.comp h12)))
      (mdifferentiable_pi_piFin fun j ↦ mdifferentiable_expTwoPiIMulHom.comp
        (mdifferentiable_ofAdd.comp ((differentiable_apply j).mdifferentiable.comp
          ((ContinuousLinearMap.snd ℂ S.V₀ (Fin S.k → ℂ)).differentiable.mdifferentiable.comp
            h12)))))
      (mdifferentiable_ofAdd.comp ((ContinuousLinearMap.snd ℂ (S.V₀ × (Fin S.k → ℂ))
        (Fin S.m → ℂ)).differentiable.mdifferentiable.comp heE))
  have hΨ_ker : ∀ x ∈ Γ, Ψ x = 1 := fun x hx ↦ by
    have hmem := (S.mem_Γa_iff (Multiplicative.toAdd x)).mp hx
    exact Prod.ext (Prod.ext ((QuotientGroup.eq_one_iff _).mpr hmem.1)
      (funext fun j ↦ (mem_ker_expTwoPiIMulHom_iff _).mpr (hmem.2.1 j)))
      (by change Multiplicative.ofAdd (S.eE (Multiplicative.toAdd x)).2 = 1; rw [hmem.2.2]; rfl)
  have hΨ_surj : Function.Surjective Ψ := fun ⟨⟨q, u⟩, w⟩ ↦ by
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
    choose z hz using fun j : Fin S.k ↦ surjective_expTwoPiIMulHom (u j)
    refine ⟨Multiplicative.ofAdd (S.eE.symm
      ((Multiplicative.toAdd x₀, fun j ↦ Multiplicative.toAdd (z j)), Multiplicative.toAdd w)), ?_⟩
    have hx := S.eE.apply_symm_apply
      ((Multiplicative.toAdd x₀, fun j ↦ Multiplicative.toAdd (z j)), Multiplicative.toAdd w)
    exact Prod.ext (Prod.ext
      (by change QuotientGroup.mk (Multiplicative.ofAdd (S.eE (Multiplicative.toAdd _)).1.1) = _
          rw [toAdd_ofAdd, hx]; simp)
      (funext fun j ↦ by
        change expTwoPiIMulHom (Multiplicative.ofAdd ((S.eE (Multiplicative.toAdd _)).1.2 j)) = _
        rw [toAdd_ofAdd, hx]; simpa using hz j))
      (by change Multiplicative.ofAdd (S.eE (Multiplicative.toAdd _)).2 = _; rw [toAdd_ofAdd, hx]
          simp)
  let Ψbar : Multiplicative E ⧸ Γ →* T := QuotientGroup.lift Γ Ψ hΨ_ker
  let fwd : A →* T := Ψbar.comp eCover.symm.toMonoidHom
  let LUnit (j : Fin S.k) : ℂ →L[ℂ] E := S.eE.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℂ (S.V₀ × (Fin S.k → ℂ)) (Fin S.m → ℂ)).comp
      ((ContinuousLinearMap.inr ℂ S.V₀ (Fin S.k → ℂ)).comp
        (ContinuousLinearMap.single ℂ (fun _ : Fin S.k ↦ ℂ) j)))
  let LVec : (Fin S.m → ℂ) →L[ℂ] E := S.eE.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ (S.V₀ × (Fin S.k → ℂ)) (Fin S.m → ℂ))
  let ι₀ : Multiplicative S.V₀ ⧸ S.Γ₀.toSubgroup →* A := QuotientGroup.lift S.Γ₀.toSubgroup
    (abelianExpCompCLM (toroidalCLM S)) fun _ hx ↦ abelianExpCompCLM_toroidal_eq_one S hx
  let hK := isComplexLieSubgroup_ker_expTwoPiIMulHom; let _ := hK.quotientChartedSpace
  have hgUnit_ker (j : Fin S.k) : ∀ z ∈ expTwoPiIMulHom.ker,
      abelianExpCompCLM (E := E) (A := A) (LUnit j) z = 1 := fun z hz ↦ by
    obtain ⟨n, hn⟩ := (mem_ker_expTwoPiIMulHom_iff z).mp hz; refine (S.mem_Γa_iff _).mpr ?_
    have hv : LUnit j (Multiplicative.toAdd z) =
        S.eE.symm ((0, Pi.single j (Multiplicative.toAdd z)), 0) := rfl
    rw [hv, S.eE.apply_symm_apply]; refine ⟨S.Γ₀.zero_mem, fun i ↦ ?_, rfl⟩
    by_cases hij : i = j
    · subst hij; exact ⟨n, by simp [Pi.single_eq_same, hn]⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hij]⟩
  let ιUnit (j : Fin S.k) : ℂˣ →* A := (QuotientGroup.lift expTwoPiIMulHom.ker
    (abelianExpCompCLM (LUnit j)) (hgUnit_ker j)).comp complexLieEquivExpUnits.symm.toMonoidHom
  let ιUnits : (Fin S.k → ℂˣ) →* A :=
    { toFun := fun u ↦ ∏ j : Fin S.k, ιUnit j (u j)
      map_one' := Finset.prod_eq_one fun j _ ↦ map_one (ιUnit j)
      map_mul' := fun u v ↦ by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  let Φ : T →* A :=
    { toFun := fun t ↦ ι₀ t.1.1 * ιUnits t.1.2 * abelianExpCompCLM LVec t.2
      map_one' := by
        change ι₀ 1 * ιUnits 1 * abelianExpCompCLM LVec 1 = 1
        rw [map_one, map_one, map_one, one_mul, one_mul]
      map_mul' := fun t₁ t₂ ↦ by
        change ι₀ (t₁.1.1 * t₂.1.1) * ιUnits (t₁.1.2 * t₂.1.2) *
          abelianExpCompCLM LVec (t₁.2 * t₂.2) = _
        rw [map_mul ι₀, map_mul ιUnits, map_mul (abelianExpCompCLM LVec)]; ac_rfl }
  have hΦΨ (x : Multiplicative E) : Φ (Ψ x) = φ x := by
    let p := S.eE (Multiplicative.toAdd x)
    have hunit (j : Fin S.k) : ιUnit j (expTwoPiIMulHom (Multiplicative.ofAdd (p.1.2 j))) =
        φ (Multiplicative.ofAdd (LUnit j (p.1.2 j))) := by
      have hsymm : complexLieEquivExpUnits.symm (expTwoPiIMulHom (Multiplicative.ofAdd (p.1.2 j))) =
          QuotientGroup.mk (Multiplicative.ofAdd (p.1.2 j)) :=
        EquivLike.injective complexLieEquivExpUnits (by
          rw [complexLieEquivExpUnits.apply_symm_apply]
          exact (complexLieEquivKerLift_apply_mk expTwoPiIMulHom mdifferentiable_expTwoPiIMulHom
            surjective_expTwoPiIMulHom bijective_mfderiv_expTwoPiIMulHom_one
            isComplexLieSubgroup_ker_expTwoPiIMulHom _).symm)
      change QuotientGroup.lift _ _ (hgUnit_ker j) (complexLieEquivExpUnits.symm _) = _
      rw [hsymm]; rfl
    have hprod : ιUnits (fun j ↦ expTwoPiIMulHom (Multiplicative.ofAdd (p.1.2 j))) =
        φ (Multiplicative.ofAdd (S.eE.symm ((0, p.1.2), 0))) := by
      change ∏ j : Fin S.k, ιUnit j (expTwoPiIMulHom (Multiplicative.ofAdd (p.1.2 j))) = _
      simp_rw [hunit]; rw [← map_prod φ]; congr 1
      rw [show (∏ j : Fin S.k, Multiplicative.ofAdd (LUnit j (p.1.2 j))) =
        Multiplicative.ofAdd (∑ j : Fin S.k, S.eE.symm ((0, Pi.single j (p.1.2 j)), 0)) from
        (ofAdd_sum _ _).symm, ← map_sum S.eE.symm]
      congr 2; exact Prod.ext (Prod.ext (by simp [Prod.fst_sum])
        (by simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single])) (by simp [Prod.snd_sum])
    change φ (Multiplicative.ofAdd (S.eE.symm ((p.1.1, 0), 0))) *
        ιUnits (fun j ↦ expTwoPiIMulHom (Multiplicative.ofAdd (p.1.2 j))) *
        φ (Multiplicative.ofAdd (S.eE.symm ((0, 0), p.2))) = φ x
    rw [hprod, ← map_mul φ, ← map_mul φ]; congr 1; apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, ← map_add S.eE.symm]
    rw [show ((p.1.1, (0 : Fin S.k → ℂ)), (0 : Fin S.m → ℂ)) + ((0, p.1.2), 0) + ((0, 0), p.2) = p
      by ext <;> simp]
    exact S.eE.symm_apply_apply (Multiplicative.toAdd x)
  have hec (x : Multiplicative E) : eCover.symm (φ x) = QuotientGroup.mk x :=
    EquivLike.injective eCover (by
      rw [eCover.apply_symm_apply]
      exact (complexLieEquivKerLift_apply_mk φ mdifferentiable_abelianExpHom
        surjective_abelianExpHom bijective_mfderiv_abelianExpHom_one hΓ x).symm)
  refine ⟨
    { toFun := fwd
      invFun := Φ
      map_mul' := map_mul fwd
      left_inv := fun a ↦ by
        obtain ⟨x, rfl⟩ := surjective_abelianExpHom (E := E) (A := A) a
        change Φ (Ψbar (eCover.symm (φ x))) = φ x; rw [hec x]; exact hΦΨ x
      right_inv := fun t ↦ by
        obtain ⟨x, rfl⟩ := hΨ_surj t
        change Ψbar (eCover.symm (Φ (Ψ x))) = Ψ x; rw [hΦΨ x, hec x]; rfl
      mdifferentiable_toFun := (hΓ.mdifferentiable_quotient_iff.mpr hΨ_diff).comp
        eCover.mdifferentiable_symm
      mdifferentiable_invFun := mdifferentiable_mul_lie (mdifferentiable_mul_lie
        ((hΓ₀.mdifferentiable_quotient_iff.mpr
          (mdifferentiable_abelianExpCompCLM (toroidalCLM S))).comp
          (mdifferentiable_fst_prodModel.comp mdifferentiable_fst_prodModel))
        ((mdifferentiable_finset_prod_lie Finset.univ fun j _ ↦
          ((hK.mdifferentiable_quotient_iff.mpr (mdifferentiable_abelianExpCompCLM (LUnit j))).comp
            complexLieEquivExpUnits.mdifferentiable_symm).comp (mdifferentiable_apply_piFin j)).comp
          (mdifferentiable_snd_prodModel.comp mdifferentiable_fst_prodModel)))
        ((mdifferentiable_abelianExpCompCLM LVec).comp mdifferentiable_snd_prodModel) },
    fun v₀ ↦ by
      let x : Multiplicative E := Multiplicative.ofAdd (S.eE.symm ((v₀, 0), 0))
      change Ψbar (eCover.symm (φ x)) = _; rw [hec x]
      have hx : S.eE (Multiplicative.toAdd x) = ((v₀, 0), 0) := S.eE.apply_symm_apply _
      exact Prod.ext (Prod.ext
        (by change QuotientGroup.mk (Multiplicative.ofAdd (S.eE (Multiplicative.toAdd x)).1.1) = _
            rw [hx])
        (funext fun j ↦ by
          change expTwoPiIMulHom (Multiplicative.ofAdd ((S.eE (Multiplicative.toAdd x)).1.2 j)) = 1
          rw [hx]; exact map_one expTwoPiIMulHom))
        (by change Multiplicative.ofAdd (S.eE (Multiplicative.toAdd x)).2 = 1; rw [hx]; rfl)⟩

private lemma morimotoSubgroup_le_ker_proj {k m : ℕ}
    {V₀ Q : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [TopologicalSpace Q]
    [ChartedSpace V₀ Q] [Group Q]
    (e₁ : ComplexLieEquiv E A ((V₀ × (Fin k → ℂ)) × (Fin m → ℂ))
      ((Q × (Fin k → ℂˣ)) × Multiplicative (Fin m → ℂ)))
    (π : A →* (Fin k → ℂˣ) × Multiplicative (Fin m → ℂ))
    (hπ_eq : ∀ a : A, π a = ((e₁ a).1.2, (e₁ a).2))
    (hπ_diff : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin k → ℂ) × (Fin m → ℂ)) π) :
    morimotoSubgroup E A ≤ π.ker := by
  have hH : IsComplexLieSubgroup E π.ker := isComplexLieSubgroup_ker π hπ_diff
  let _ := hH.quotientChartedSpace
  let eQuot : ComplexLieEquiv (E ⧸ hH.modelSubmodule) (A ⧸ π.ker)
      ((Fin k → ℂ) × (Fin m → ℂ)) ((Fin k → ℂˣ) × Multiplicative (Fin m → ℂ)) :=
    { toFun := QuotientGroup.kerLift π
      invFun := fun p ↦ QuotientGroup.mk (e₁.symm ((1, p.1), p.2))
      left_inv := fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        rw [QuotientGroup.kerLift_mk, QuotientGroup.eq, MonoidHom.mem_ker, hπ_eq, hπ_eq]
        simp [map_mul, map_inv]
      right_inv := fun p ↦ by rw [QuotientGroup.kerLift_mk, hπ_eq, e₁.apply_symm_apply]
      map_mul' := map_mul (QuotientGroup.kerLift π)
      mdifferentiable_toFun := hH.mdifferentiable_quotient_iff.mpr hπ_diff
      mdifferentiable_invFun := hH.mdifferentiable_quotientMk.comp (e₁.mdifferentiable_symm.comp
        (mdifferentiable_prodMk_prodModel
          (mdifferentiable_prodMk_prodModel mdifferentiable_const mdifferentiable_fst_prodModel)
          mdifferentiable_snd_prodModel)) }
  have _ := isSteinManifold_prod (AlgebraicGeometry.isSteinManifold_pi_units_complex k)
    (isSteinManifold_multiplicative_pi_complex m)
  exact morimotoSubgroup_le hH (AlgebraicGeometry.isSteinManifold_of_complexLieEquiv eQuot)

private lemma ker_proj_le_morimotoSubgroup [IsMulCommutative A]
    (S : MorimotoLinearSplit E (AddSubgroup.toSubgroup.symm
      (abelianExpHom (E := E) (A := A)).ker))
    {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]
    [ChartedSpace V₀ (Multiplicative S.V₀ ⧸ S.Γ₀.toSubgroup)]
    (e₁ : ComplexLieEquiv E A ((V₀ × (Fin S.k → ℂ)) × (Fin S.m → ℂ))
      (((Multiplicative S.V₀ ⧸ S.Γ₀.toSubgroup) × (Fin S.k → ℂˣ)) × Multiplicative (Fin S.m → ℂ)))
    (he₁_tor : ∀ v₀ : S.V₀, e₁ (abelianExpHom (E := E) (A := A) (Multiplicative.ofAdd
      (S.eE.symm ((v₀, 0), 0)))) = ((QuotientGroup.mk (Multiplicative.ofAdd v₀), 1), 1))
    (π : A →* (Fin S.k → ℂˣ) × Multiplicative (Fin S.m → ℂ))
    (hπ_eq : ∀ a : A, π a = ((e₁ a).1.2, (e₁ a).2)) : π.ker ≤ morimotoSubgroup E A := by
  rw [morimotoSubgroup_def]; refine le_sInf fun N ⟨_, hN, hSteinN⟩ a ha ↦ ?_
  let _ := hN.quotientChartedSpace; rw [← QuotientGroup.eq_one_iff]; by_contra hne
  obtain ⟨f, hf, hfg⟩ := hSteinN.separatesPoints hne
  let g : S.V₀ → ℂ := fun v ↦ f (QuotientGroup.mk' N
    (abelianExpCompCLM (E := E) (A := A) (toroidalCLM S) (Multiplicative.ofAdd v)))
  have hg_diff : Differentiable ℂ g := mdifferentiable_iff_differentiable.mp
    ((AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).comp
      (hN.mdifferentiable_quotientMk.comp
        ((mdifferentiable_abelianExpCompCLM (toroidalCLM S)).comp mdifferentiable_ofAdd)))
  have hg_per : ∀ z : S.V₀, ∀ γ : S.Γ₀, g (z + γ.val) = g z := fun z γ ↦ by
    dsimp only [g]
    rw [ofAdd_add, map_mul,
      abelianExpCompCLM_toroidal_eq_one S (x := Multiplicative.ofAdd γ.val) γ.property,
      mul_one]
  let _ := S.discrete_Γ₀
  have hg_const := eq_const_of_holomorphic_periodic S.Γ₀ S.span_ℂ_Γ₀ S.no_real_char hg_diff hg_per
  obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk_surjective (e₁ a).1.1
  have hπa : ((e₁ a).1.2, (e₁ a).2) = (1, 1) := (hπ_eq a).symm.trans ha
  have h12 : (e₁ a).1.2 = 1 := congrArg Prod.fst hπa
  have h2 : (e₁ a).2 = 1 := congrArg Prod.snd hπa
  have ha_eq : a = abelianExpHom (E := E) (A := A)
      (Multiplicative.ofAdd (S.eE.symm ((Multiplicative.toAdd x₀, 0), 0))) :=
    EquivLike.injective e₁ ((Prod.ext (Prod.ext (by simp [hx₀]) h12) h2).trans
      (he₁_tor (Multiplicative.toAdd x₀)).symm)
  have hg0 : g 0 = f 1 := by dsimp only [g]; rw [ofAdd_zero, map_one, map_one]
  exact hfg (by rw [ha_eq]; exact (hg_const (Multiplicative.toAdd x₀)).trans hg0)

end AssemblyHelpers

/-- **Unconditional Morimoto decomposition for connected abelian complex Lie groups**: every
connected abelian finite-dimensional complex analytic Lie group `A` modeled on `E` is
biholomorphically isomorphic to `(morimotoSubgroup E A × (Fin k → ℂˣ)) × Multiplicative
(Fin m → ℂ)` for some `k m : ℕ`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). -/
theorem morimoto_abelian_decomposition_unconditional {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace A] [ChartedSpace E A] [Group A] [LieGroup 𝓘(ℂ, E) ω A]
    [ConnectedSpace A] [IsMulCommutative A] :
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := A)
    let _ := hM.chartedSpace
    ∃ (k m : ℕ), Nonempty
      (ComplexLieEquiv E A
        ((hM.modelSubmodule × (Fin k → ℂ)) × (Fin m → ℂ))
        ((morimotoSubgroup E A × (Fin k → ℂˣ)) × Multiplicative (Fin m → ℂ))) := by
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := A); let _ := hM.chartedSpace
  let Γ := (abelianExpHom (E := E) (A := A)).ker
  let _ : DiscreteTopology Γ := discreteTopology_ker_abelianExpHom
  let Γa : AddSubgroup E := AddSubgroup.toSubgroup.symm Γ
  have _ : DiscreteTopology Γa := DiscreteTopology.of_continuous_injective
    (f := fun x : Γa ↦ (⟨Multiplicative.ofAdd x.val, x.property⟩ : Γ))
    (continuous_ofAdd.comp continuous_subtypeVal |>.subtype_mk _)
    fun _ _ h ↦ Subtype.ext (Multiplicative.ofAdd.injective (congrArg Subtype.val h))
  obtain ⟨S⟩ := exists_morimotoLinearSplit Γa
  let hΓ₀ := isComplexLieSubgroup_Γ₀_toSubgroup (E := E) (A := A) S
  let _ := hΓ₀.quotientChartedSpace
  obtain ⟨e₁, he₁_tor⟩ := exists_morimotoModelEquiv (E := E) (A := A) S
  let π : A →* (Fin S.k → ℂˣ) × Multiplicative (Fin S.m → ℂ) :=
    { toFun := fun a ↦ ((e₁ a).1.2, (e₁ a).2)
      map_one' := by simp [map_one]
      map_mul' := fun a b ↦ by simp [map_mul] }
  have hπ_diff : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin S.k → ℂ) × (Fin S.m → ℂ)) π :=
    mdifferentiable_prodMk_prodModel
      ((mdifferentiable_snd_prodModel.comp mdifferentiable_fst_prodModel).comp e₁.mdifferentiable)
      (mdifferentiable_snd_prodModel.comp e₁.mdifferentiable)
  have hH : IsComplexLieSubgroup E π.ker := isComplexLieSubgroup_ker π hπ_diff
  let _ := hH.chartedSpace
  have hHM : π.ker = morimotoSubgroup E A := le_antisymm
    (ker_proj_le_morimotoSubgroup S e₁ he₁_tor π fun _ ↦ rfl)
    (morimotoSubgroup_le_ker_proj e₁ π (fun _ ↦ rfl) hπ_diff)
  let eH : ComplexLieEquiv (S.V₀ ⧸ hΓ₀.modelSubmodule) (Multiplicative S.V₀ ⧸ S.Γ₀.toSubgroup)
      hH.modelSubmodule π.ker :=
    { toFun := fun q ↦ ⟨e₁.symm ((q, 1), 1), by
        change ((e₁ (e₁.symm ((q, 1), 1))).1.2, (e₁ (e₁.symm ((q, 1), 1))).2) = (1, 1)
        rw [e₁.apply_symm_apply]⟩
      invFun := fun a ↦ (e₁ a.val).1.1
      left_inv := fun q ↦ by change (e₁ (e₁.symm ((q, 1), 1))).1.1 = q; rw [e₁.apply_symm_apply]
      right_inv := fun a ↦ Subtype.ext (by
        have hπa : ((e₁ a.val).1.2, (e₁ a.val).2) = (1, 1) := a.property
        have he1a : (((e₁ a.val).1.1, 1), 1) = e₁ a.val :=
          Prod.ext (Prod.ext rfl (congrArg Prod.fst hπa).symm) (congrArg Prod.snd hπa).symm
        change e₁.symm (((e₁ a.val).1.1, 1), 1) = a.val; rw [he1a, e₁.symm_apply_apply])
      map_mul' := fun q₁ q₂ ↦ Subtype.ext (by
        change e₁.symm ((q₁ * q₂, 1), 1) = e₁.symm ((q₁, 1), 1) * e₁.symm ((q₂, 1), 1)
        rw [← map_mul e₁.symm]; congr 1; simp)
      mdifferentiable_toFun := hH.mdifferentiable_into_iff.mpr (e₁.mdifferentiable_symm.comp
        (mdifferentiable_prodMk_prodModel
          (mdifferentiable_prodMk_prodModel mdifferentiable_id mdifferentiable_const)
          mdifferentiable_const))
      mdifferentiable_invFun :=
        (mdifferentiable_fst_prodModel.comp mdifferentiable_fst_prodModel).comp
        (e₁.mdifferentiable.comp hH.mdifferentiable_subtypeVal) }
  let e₀ := eH.trans (complexLieEquivSubgroupOfEq hH hM hHM)
  exact ⟨S.k, S.m, ⟨e₁.trans ((e₀.prodCongr ComplexLieEquiv.refl).prodCongr
    ComplexLieEquiv.refl)⟩⟩

end MorimotoAssembly

end LieGroup

