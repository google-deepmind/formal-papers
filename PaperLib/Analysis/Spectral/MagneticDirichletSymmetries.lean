/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.MagneticDirichletForm
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Symmetries and Infinite-Dimensionality of the Magnetic Dirichlet Form Domain

This module establishes the geometric symmetries and infinite-dimensionality of the
two-dimensional magnetic Dirichlet Sobolev form domain `MagneticDirichlet.FormDomain Ω B`
under a constant perpendicular magnetic field `B ∈ ℝ` on arbitrary open subsets `Ω ⊆ ℝ²`:

1. **Domain Inclusion Isometry**: extension-by-zero linear isometries `embedL2` and
   `embedDomain` for open subsets `Ω' ≤ Ω`, together with disjoint-domain orthogonality
   (`inner_embedL2_eq_zero_of_disjoint`, `energyForm_embedDomain_eq_zero_of_disjoint`).
2. **Magnetic Gauge Translation Unitary Equivalence**: translated open sets `translateOpen`,
   pointwise magnetic gauge translations `magTranslateFun`, covariance of `magGrad`, and
   unitary equivalences `magTranslateL2` and `magTranslateDomain`.
3. **Field Reversal Equivalence**: pointwise complex conjugation `conjL2` and conjugate-linear
   isometric equivalence `conjDomain : FormDomain Ω B ≃ₗᵢ⋆[ℂ] FormDomain Ω (-B)`.
4. **Infinite-Dimensionality**: `not_finiteDimensional_Lp_of_nonempty` and
   `not_finiteDimensional_formDomain_of_nonempty` for any nonempty open subset `Ω ⊆ ℝ²`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MagneticDirichlet.embedL2`, `MagneticDirichlet.embedL2_def`,
  `MagneticDirichlet.embedL2_toLp_of_isTestFunOn`,
  `MagneticDirichlet.inner_embedL2_eq_zero_of_disjoint`,
  `MagneticDirichlet.embedDomain`, `MagneticDirichlet.valueCLM_embedDomain`,
  `MagneticDirichlet.embedDomain_ofTestFun`, `MagneticDirichlet.energyForm_embedDomain`,
  `MagneticDirichlet.energy_embedDomain`,
  `MagneticDirichlet.energyForm_embedDomain_eq_zero_of_disjoint`
* `MagneticDirichlet.translateOpen`, `MagneticDirichlet.coe_translateOpen`,
  `MagneticDirichlet.magTranslateFun`, `MagneticDirichlet.magTranslateFun_def`,
  `MagneticDirichlet.magTranslateFun_apply`, `MagneticDirichlet.IsTestFunOn.magTranslate`,
  `MagneticDirichlet.magGrad_magTranslateFun`, `MagneticDirichlet.magTranslateL2`,
  `MagneticDirichlet.magTranslateL2_toLp_of_isTestFunOn`,
  `MagneticDirichlet.magTranslateDomain`, `MagneticDirichlet.valueCLM_magTranslateDomain`,
  `MagneticDirichlet.magTranslateDomain_ofTestFun`,
  `MagneticDirichlet.energyForm_magTranslateDomain`,
  `MagneticDirichlet.energy_magTranslateDomain`
* `MagneticDirichlet.conjL2`, `MagneticDirichlet.conjL2_conjL2`,
  `MagneticDirichlet.conjL2_toLp_of_isTestFunOn`, `MagneticDirichlet.conjDomain`,
  `MagneticDirichlet.valueCLM_conjDomain`, `MagneticDirichlet.norm_valueCLM_conjDomain`,
  `MagneticDirichlet.conjDomain_ofTestFun`, `MagneticDirichlet.energyForm_conjDomain`,
  `MagneticDirichlet.energy_conjDomain`
* `MagneticDirichlet.not_finiteDimensional_Lp_of_nonempty`,
  `MagneticDirichlet.not_finiteDimensional_formDomain_of_nonempty`

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MagneticDirichlet

private theorem norm_clm_sub_eq
    {σ : ℂ →+* ℂ}
    {A B E₁ E₂ : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (T₁ : A →L[ℂ] E₁) (T₂ : B →L[ℂ] E₂) (L : E₁ →ₛₗᵢ[σ] E₂)
    {w₁ w₂ : B} {u₁ u₂ : A}
    (h₁ : T₂ w₁ = L (T₁ u₁)) (h₂ : T₂ w₂ = L (T₁ u₂)) :
    ‖T₂ (w₁ - w₂)‖ = ‖T₁ (u₁ - u₂)‖ := by
  have heq : T₂ (w₁ - w₂) = L (T₁ (u₁ - u₂)) :=
    calc T₂ (w₁ - w₂)
        = T₂ w₁ - T₂ w₂ := T₂.map_sub w₁ w₂
      _ = L (T₁ u₁) - L (T₁ u₂) := by rw [h₁, h₂]
      _ = L (T₁ u₁ - T₁ u₂) := (L.map_sub (T₁ u₁) (T₁ u₂)).symm
      _ = L (T₁ (u₁ - u₂)) := congrArg L (T₁.map_sub u₁ u₂).symm
  rw [heq]
  exact L.norm_map (T₁ (u₁ - u₂))

private theorem dist_eq_of_value_magGrad
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    {w₁ w₂ : FormDomain Ω₂ B₂} {u₁ u₂ : FormDomain Ω₁ B₁}
    (hv₁ : valueCLM Ω₂ B₂ w₁ = L₀ (valueCLM Ω₁ B₁ u₁))
    (hv₂ : valueCLM Ω₂ B₂ w₂ = L₀ (valueCLM Ω₁ B₁ u₂))
    (hg₁ : magGradCLM Ω₂ B₂ w₁ = L₁ (magGradCLM Ω₁ B₁ u₁))
    (hg₂ : magGradCLM Ω₂ B₂ w₂ = L₁ (magGradCLM Ω₁ B₁ u₂)) :
    dist w₁ w₂ = dist u₁ u₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hval : ‖valueCLM Ω₂ B₂ (w₁ - w₂)‖ = ‖valueCLM Ω₁ B₁ (u₁ - u₂)‖ :=
    norm_clm_sub_eq (valueCLM Ω₁ B₁) (valueCLM Ω₂ B₂) L₀ hv₁ hv₂
  have hgrad : ‖magGradCLM Ω₂ B₂ (w₁ - w₂)‖ = ‖magGradCLM Ω₁ B₁ (u₁ - u₂)‖ :=
    norm_clm_sub_eq (magGradCLM Ω₁ B₁) (magGradCLM Ω₂ B₂) L₁ hg₁ hg₂
  refine (sq_eq_sq₀ (norm_nonneg (w₁ - w₂)) (norm_nonneg (u₁ - u₂))).mp ?_
  rw [norm_sq_formDomain (w₁ - w₂), norm_sq_formDomain (u₁ - u₂), hval, hgrad]

private theorem exists_formDomain_of_testMap
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) :
    ∃ w : FormDomain Ω₂ B₂,
      valueCLM Ω₂ B₂ w = L₀ (valueCLM Ω₁ B₁ u) ∧
      magGradCLM Ω₂ B₂ w = L₁ (magGradCLM Ω₁ B₁ u) := by
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  choose ψ hψ hψ_val hψ_grad using fun k ↦ htest (φ k) (hφ k)
  let wk : ℕ → FormDomain Ω₂ B₂ := fun k ↦ ofTestFun B₂ (ψ k) (hψ k)
  have hwk_val : ∀ k, valueCLM Ω₂ B₂ (wk k) =
      L₀ (valueCLM Ω₁ B₁ (ofTestFun B₁ (φ k) (hφ k))) := fun k ↦ by
    simp only [wk, valueCLM_ofTestFun, hψ_val k]
  have hwk_grad : ∀ k, magGradCLM Ω₂ B₂ (wk k) =
      L₁ (magGradCLM Ω₁ B₁ (ofTestFun B₁ (φ k) (hφ k))) := fun k ↦ by
    simp only [wk, magGradCLM_ofTestFun, hψ_grad k]
  have hdist : ∀ k l, dist (wk k) (wk l) =
      dist (ofTestFun B₁ (φ k) (hφ k)) (ofTestFun B₁ (φ l) (hφ l)) := fun k l ↦
    dist_eq_of_value_magGrad L₀ L₁ (hwk_val k) (hwk_val l) (hwk_grad k) (hwk_grad l)
  have hcauchy : CauchySeq wk :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      exact ⟨N, fun k hk l hl ↦ (hdist k l).trans_lt (hN k hk l hl)⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, ?_, ?_⟩
  · have hL : Tendsto (fun k ↦ valueCLM Ω₂ B₂ (wk k)) atTop (𝓝 (valueCLM Ω₂ B₂ w)) :=
      ((valueCLM Ω₂ B₂).continuous.tendsto w).comp hw
    have hR : Tendsto (fun k ↦ L₀ (valueCLM Ω₁ B₁ (ofTestFun B₁ (φ k) (hφ k)))) atTop
        (𝓝 (L₀ (valueCLM Ω₁ B₁ u))) :=
      (L₀.continuous.tendsto _).comp (((valueCLM Ω₁ B₁).continuous.tendsto u).comp hlim)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hwk_val k).symm)
  · have hL : Tendsto (fun k ↦ magGradCLM Ω₂ B₂ (wk k)) atTop (𝓝 (magGradCLM Ω₂ B₂ w)) :=
      ((magGradCLM Ω₂ B₂).continuous.tendsto w).comp hw
    have hR : Tendsto (fun k ↦ L₁ (magGradCLM Ω₁ B₁ (ofTestFun B₁ (φ k) (hφ k)))) atTop
        (𝓝 (L₁ (magGradCLM Ω₁ B₁ u))) :=
      (L₁.continuous.tendsto _).comp (((magGradCLM Ω₁ B₁).continuous.tendsto u).comp hlim)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hwk_grad k).symm)

private def liftFormDomainFun
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) : FormDomain Ω₂ B₂ :=
  (exists_formDomain_of_testMap L₀ L₁ htest u).choose

private theorem valueCLM_liftFormDomainFun
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) :
    valueCLM Ω₂ B₂ (liftFormDomainFun L₀ L₁ htest u) = L₀ (valueCLM Ω₁ B₁ u) :=
  (exists_formDomain_of_testMap L₀ L₁ htest u).choose_spec.1

private theorem magGradCLM_liftFormDomainFun
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) :
    magGradCLM Ω₂ B₂ (liftFormDomainFun L₀ L₁ htest u) = L₁ (magGradCLM Ω₁ B₁ u) :=
  (exists_formDomain_of_testMap L₀ L₁ htest u).choose_spec.2

private theorem liftFormDomainFun_add
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u v : FormDomain Ω₁ B₁) :
    liftFormDomainFun L₀ L₁ htest (u + v) =
      liftFormDomainFun L₀ L₁ htest u + liftFormDomainFun L₀ L₁ htest v :=
  valueCLM_injective Ω₂ B₂ (by
    rw [valueCLM_liftFormDomainFun, (valueCLM Ω₁ B₁).map_add u v,
      L₀.map_add (valueCLM Ω₁ B₁ u) (valueCLM Ω₁ B₁ v),
      ← valueCLM_liftFormDomainFun L₀ L₁ htest u,
      ← valueCLM_liftFormDomainFun L₀ L₁ htest v,
      ← (valueCLM Ω₂ B₂).map_add])

private theorem liftFormDomainFun_smul
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (c : ℂ) (u : FormDomain Ω₁ B₁) :
    liftFormDomainFun L₀ L₁ htest (c • u) = σ c • liftFormDomainFun L₀ L₁ htest u :=
  valueCLM_injective Ω₂ B₂ (by
    rw [valueCLM_liftFormDomainFun, (valueCLM Ω₁ B₁).map_smul c u,
      L₀.map_smulₛₗ c (valueCLM Ω₁ B₁ u),
      ← valueCLM_liftFormDomainFun L₀ L₁ htest u,
      ← (valueCLM Ω₂ B₂).map_smul])

private theorem norm_liftFormDomainFun
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) :
    ‖liftFormDomainFun L₀ L₁ htest u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg (liftFormDomainFun L₀ L₁ htest u)) (norm_nonneg u)).mp (by
    rw [norm_sq_formDomain (liftFormDomainFun L₀ L₁ htest u), norm_sq_formDomain u,
      valueCLM_liftFormDomainFun, magGradCLM_liftFormDomainFun, L₀.norm_map, L₁.norm_map])

private def liftFormDomainSemilinearIsometry
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ))) :
    FormDomain Ω₁ B₁ →ₛₗᵢ[σ] FormDomain Ω₂ B₂ where
  toFun := liftFormDomainFun L₀ L₁ htest
  map_add' := liftFormDomainFun_add L₀ L₁ htest
  map_smul' := liftFormDomainFun_smul L₀ L₁ htest
  norm_map' := norm_liftFormDomainFun L₀ L₁ htest

private theorem valueCLM_liftFormDomainSemilinearIsometry
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) :
    valueCLM Ω₂ B₂ (liftFormDomainSemilinearIsometry L₀ L₁ htest u) =
      L₀ (valueCLM Ω₁ B₁ u) :=
  valueCLM_liftFormDomainFun L₀ L₁ htest u

private theorem magGradCLM_liftFormDomainSemilinearIsometry
    {σ : ℂ →+* ℂ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (L₀ : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (L₁ : Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))) →ₛₗᵢ[σ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (htest : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω₁ φ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω₂ ψ),
        (hψ.memLp 2).toLp ψ = L₀ ((hφ.memLp 2).toLp φ) ∧
        (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
          L₁ ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)))
    (u : FormDomain Ω₁ B₁) :
    magGradCLM Ω₂ B₂ (liftFormDomainSemilinearIsometry L₀ L₁ htest u) =
      L₁ (magGradCLM Ω₁ B₁ u) :=
  magGradCLM_liftFormDomainFun L₀ L₁ htest u

/-! ### Section 1: Domain Inclusion Isometry -/

/-- Extension-by-zero `ℂ`-linear isometry `L²(Ω'; ℂ) →ₗᵢ[ℂ] L²(Ω; ℂ)` for open sets `Ω' ≤ Ω`. -/
def embedL2 {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) :
    Lp ℂ 2 (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin 2)))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.extendByZeroLpₗᵢ ℂ volume Ω'.isOpen.measurableSet.nullMeasurableSet h

theorem embedL2_def {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) :
    embedL2 h =
      TauCeti.extendByZeroLpₗᵢ ℂ volume Ω'.isOpen.measurableSet.nullMeasurableSet h := by
  unfold embedL2; rfl

/-- Action of `embedL2` on smooth test functions supported in `Ω'`. -/
theorem embedL2_toLp_of_isTestFunOn {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω' φ) :
    embedL2 h ((hφ.memLp 2).toLp φ) = ((hφ.mono h).memLp 2).toLp φ := by
  obtain ⟨_, _, hts⟩ := isTestFunOn_iff.mp hφ
  rw [embedL2_def]
  exact TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq ℂ Ω'.isOpen.measurableSet.nullMeasurableSet h
    ((subset_tsupport φ).trans hts) (hφ.memLp 2).coeFn_toLp ((hφ.mono h).memLp 2).coeFn_toLp

/-- Orthogonality of `embedL2` images from disjoint open subsets `Ω₁, Ω₂ ≤ Ω`. -/
theorem inner_embedL2_eq_zero_of_disjoint {Ω₁ Ω₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (h₁ : Ω₁ ≤ Ω) (h₂ : Ω₂ ≤ Ω) (hdisj : Disjoint Ω₁ Ω₂)
    (f : Lp ℂ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))))
    (g : Lp ℂ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪embedL2 h₁ f, embedL2 h₂ g⟫_ℂ = 0 := by
  rw [L2.inner_def, embedL2_def, embedL2_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem (𝕜 := ℂ) (μ := volume)
    Ω₁.isOpen.measurableSet.nullMeasurableSet h₁ f,
    TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem (𝕜 := ℂ) (μ := volume)
      Ω₂.isOpen.measurableSet.nullMeasurableSet h₂ g] with x hx1 hx2
  by_cases hx : x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))
  · have hxnot : x ∉ (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
      Set.disjoint_left.mp (Opens.coe_disjoint.mpr hdisj) hx
    change ⟪_, _⟫_ℂ = 0
    rw [hx2 hxnot, inner_zero_right]
  · change ⟪_, _⟫_ℂ = 0
    rw [hx1 hx, inner_zero_left]

private def embedVecL2 {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) :
    Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin 2)))) →ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.extendByZeroLpₗᵢ ℂ volume Ω'.isOpen.measurableSet.nullMeasurableSet h

private theorem embedDomain_test {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω)
    (B : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω' φ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω ψ),
      (hψ.memLp 2).toLp ψ = embedL2 h ((hφ.memLp 2).toLp φ) ∧
      (hψ.memLp_magGrad B 2).toLp (magGrad B ψ) =
        embedVecL2 h ((hφ.memLp_magGrad B 2).toLp (magGrad B φ)) := by
  obtain ⟨_, _, hts⟩ := isTestFunOn_iff.mp hφ
  refine ⟨φ, hφ.mono h, (embedL2_toLp_of_isTestFunOn h hφ).symm, ?_⟩
  have hsupp : Function.support (magGrad B φ) ⊆ (Ω' : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [mem_support] at hx
    by_contra hxΩ
    refine hx ?_
    ext j
    have hnot : x ∉ tsupport φ := fun hts' ↦ hxΩ (hts hts')
    rw [magGrad_apply, partialDeriv_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq,
      hφ.eq_zero_of_notMem hxΩ]
    simp
  exact (TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq ℂ Ω'.isOpen.measurableSet.nullMeasurableSet h hsupp
    (hφ.memLp_magGrad B 2).coeFn_toLp ((hφ.mono h).memLp_magGrad B 2).coeFn_toLp).symm

/-- Extension-by-zero `ℂ`-linear isometry `FormDomain Ω' B →ₗᵢ[ℂ] FormDomain Ω B` for `Ω' ≤ Ω`. -/
def embedDomain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) (B : ℝ) :
    FormDomain Ω' B →ₗᵢ[ℂ] FormDomain Ω B :=
  liftFormDomainSemilinearIsometry (embedL2 h) (embedVecL2 h) (embedDomain_test h B)

@[simp, grind =]
theorem valueCLM_embedDomain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) (B : ℝ)
    (u : FormDomain Ω' B) :
    valueCLM Ω B (embedDomain h B u) = embedL2 h (valueCLM Ω' B u) :=
  valueCLM_liftFormDomainSemilinearIsometry (embedL2 h) (embedVecL2 h) (embedDomain_test h B) u

private theorem magGradCLM_embedDomain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω)
    (B : ℝ) (u : FormDomain Ω' B) :
    magGradCLM Ω B (embedDomain h B u) = embedVecL2 h (magGradCLM Ω' B u) :=
  magGradCLM_liftFormDomainSemilinearIsometry (embedL2 h) (embedVecL2 h) (embedDomain_test h B) u

@[simp, grind =]
theorem embedDomain_ofTestFun {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) (B : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω' φ) :
    embedDomain h B (ofTestFun B φ hφ) = ofTestFun B φ (hφ.mono h) :=
  valueCLM_injective Ω B (by
    rw [valueCLM_embedDomain, valueCLM_ofTestFun, valueCLM_ofTestFun,
      embedL2_toLp_of_isTestFunOn h hφ])

@[simp, grind =]
theorem energyForm_embedDomain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) (B : ℝ)
    (u v : FormDomain Ω' B) :
    energyForm Ω B (embedDomain h B u) (embedDomain h B v) = energyForm Ω' B u v := by
  rw [energyForm_def, energyForm_def, magGradCLM_embedDomain, magGradCLM_embedDomain,
    (embedVecL2 h).inner_map_map]

@[simp, grind =]
theorem energy_embedDomain {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω' ≤ Ω) (B : ℝ)
    (u : FormDomain Ω' B) :
    energy Ω B (embedDomain h B u) = energy Ω' B u := by
  rw [energy_def, energy_def, magGradCLM_embedDomain, (embedVecL2 h).norm_map]

/-- Orthogonality of `energyForm` on `embedDomain` images from disjoint open subsets. -/
theorem energyForm_embedDomain_eq_zero_of_disjoint
    {Ω₁ Ω₂ Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h₁ : Ω₁ ≤ Ω) (h₂ : Ω₂ ≤ Ω)
    (hdisj : Disjoint Ω₁ Ω₂) (B : ℝ) (u : FormDomain Ω₁ B) (v : FormDomain Ω₂ B) :
    energyForm Ω B (embedDomain h₁ B u) (embedDomain h₂ B v) = 0 := by
  rw [energyForm_def, magGradCLM_embedDomain, magGradCLM_embedDomain, L2.inner_def]
  dsimp only [embedVecL2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem (𝕜 := ℂ) (μ := volume)
    Ω₁.isOpen.measurableSet.nullMeasurableSet h₁ (magGradCLM Ω₁ B u),
    TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem (𝕜 := ℂ) (μ := volume)
      Ω₂.isOpen.measurableSet.nullMeasurableSet h₂ (magGradCLM Ω₂ B v)] with x hx1 hx2
  by_cases hx : x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))
  · have hxnot : x ∉ (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
      Set.disjoint_left.mp (Opens.coe_disjoint.mpr hdisj) hx
    change ⟪_, _⟫_ℂ = 0
    rw [hx2 hxnot, inner_zero_right]
  · change ⟪_, _⟫_ℂ = 0
    rw [hx1 hx, inner_zero_left]

/-! ### Section 2: Magnetic Gauge Translation Unitary Equivalence -/

/-- Open set `Ω + x₀ = {x ∈ ℝ² | x - x₀ ∈ Ω}` obtained by translating `Ω` by `x₀`. -/
def translateOpen (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := (fun x ↦ x - x₀) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  is_open' := Ω.isOpen.preimage (continuous_id.sub continuous_const)

@[simp, grind =]
theorem mem_translateOpen_iff {x₀ x : EuclideanSpace ℝ (Fin 2)}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    x ∈ translateOpen x₀ Ω ↔ x - x₀ ∈ Ω := Iff.rfl

theorem coe_translateOpen (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun x ↦ x - x₀) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  unfold translateOpen; rfl

@[simp, grind =]
theorem translateOpen_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    translateOpen 0 Ω = Ω := by
  ext x; simp

@[simp, grind =]
theorem translateOpen_translateOpen (x₀ y₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    translateOpen x₀ (translateOpen y₀ Ω) = translateOpen (x₀ + y₀) Ω := by
  ext x; simp [sub_sub]

/-- Lebesgue measure invariance of `translateOpen x₀ Ω`. -/
@[simp, grind =]
theorem volume_translateOpen (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    volume (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_translateOpen]
  have hsub : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - x₀) = fun x ↦ x + (-x₀) := by
    funext x; abel
  rw [hsub, measure_preimage_add_right]

/-- Nonemptiness invariance of `translateOpen x₀ Ω`. -/
@[simp, grind =]
theorem nonempty_translateOpen_iff (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ↔
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y - x₀, hy⟩
  · rintro ⟨x, hx⟩; refine ⟨x + x₀, ?_⟩; simpa using hx

/-- Magnetic gauge translation `(U_{B, x₀} φ)(x) = exp(-i ⟪A_B(x₀), x⟫) φ(x - x₀)`. -/
def magTranslateFun (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) * φ (x - x₀)

theorem magTranslateFun_def (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    magTranslateFun B x₀ φ = fun x ↦
      Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) * φ (x - x₀) := by
  unfold magTranslateFun; rfl

@[simp, grind =]
theorem magTranslateFun_apply (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magTranslateFun B x₀ φ x =
      Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) * φ (x - x₀) := by
  unfold magTranslateFun; rfl

private theorem norm_gaugePhase (B : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ))‖ = 1 := by
  have heq : -Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ) =
      ((-⟪vecPotential B x₀, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem magTranslateFun_neg_comp (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    magTranslateFun B (-x₀) (magTranslateFun B x₀ φ) x = φ x := by
  rw [magTranslateFun_apply, magTranslateFun_apply, sub_neg_eq_add, add_sub_cancel_right,
    ← mul_assoc, ← Complex.exp_add]
  have hexp0 : -Complex.I * (⟪vecPotential B (-x₀), x⟫_ℝ : ℂ) +
      -Complex.I * (⟪vecPotential B x₀, x + x₀⟫_ℝ : ℂ) = 0 := by
    have h1 : vecPotential B (-x₀) = -vecPotential B x₀ := by
      simpa using vecPotential_smul B (-1) x₀
    rw [h1, inner_neg_left, inner_add_right, inner_vecPotential_self, add_zero]
    push_cast; ring
  rw [hexp0, Complex.exp_zero, one_mul]

/-- Magnetic gauge translation preserves smooth compactly supported test functions. -/
theorem IsTestFunOn.magTranslate {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IsTestFunOn Ω φ) :
    IsTestFunOn (translateOpen x₀ Ω) (magTranslateFun B x₀ φ) := by
  rw [isTestFunOn_iff] at hφ ⊢
  have hphase_cd : ContDiff ℝ (∞ : ℕ∞ω)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp ((innerSL ℝ (vecPotential B x₀)).contDiff)))
  have hsh_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ φ (x - x₀)) :=
    hφ.1.comp (contDiff_id.sub contDiff_const)
  have hsupp_eq : Function.support (magTranslateFun B x₀ φ) =
      (fun x ↦ x - x₀) ⁻¹' Function.support φ := by
    ext x
    simp [magTranslateFun_apply, Complex.exp_ne_zero]
  have hts_eq : tsupport (magTranslateFun B x₀ φ) =
      (Homeomorph.subRight x₀) ⁻¹' tsupport φ := by
    dsimp only [tsupport]
    rw [hsupp_eq]
    exact ((Homeomorph.subRight x₀).preimage_closure (Function.support φ)).symm
  refine ⟨hphase_cd.mul hsh_cd, ?_, ?_⟩
  · rw [HasCompactSupport, hts_eq, ← Homeomorph.image_symm]
    exact hφ.2.1.image (Homeomorph.subRight x₀).symm.continuous
  · rw [hts_eq, coe_translateOpen]
    exact preimage_mono hφ.2.2

/-- Gauge covariance of `magGrad` under magnetic translations. -/
theorem magGrad_magTranslateFun (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    magGrad B (magTranslateFun B x₀ φ) x =
      Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) • magGrad B φ (x - x₀) := by
  ext j
  rw [magGrad_apply, PiLp.smul_apply, smul_eq_mul, magGrad_apply, magTranslateFun_apply]
  set E : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun y ↦ Complex.exp (-Complex.I * (⟪vecPotential B x₀, y⟫_ℝ : ℂ))
  have hd_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -Complex.I * (⟪vecPotential B x₀, y⟫_ℝ : ℂ))
      ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (vecPotential B x₀)))) x :=
    ((Complex.ofRealCLM.comp (innerSL ℝ (vecPotential B x₀))).hasFDerivAt).const_mul (-Complex.I)
  have hd_E : HasFDerivAt E
      (E x • ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (vecPotential B x₀))))) x :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt x hd_lin
  have hd_sh : HasFDerivAt (fun y ↦ φ (y - x₀)) (fderiv ℝ φ (x - x₀)) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x₀)
        (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const x₀
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      ((hφ.differentiable (by simp) (x - x₀)).hasFDerivAt.comp x hsub)
  have hd_prod : HasFDerivAt (fun y ↦ E y * φ (y - x₀))
      (E x • fderiv ℝ φ (x - x₀) +
        φ (x - x₀) • (E x • ((-Complex.I) •
          (Complex.ofRealCLM.comp (innerSL ℝ (vecPotential B x₀)))))) x :=
    hd_E.mul hd_sh
  have hp : partialDeriv j (magTranslateFun B x₀ φ) x =
      E x * (-Complex.I * (vecPotential B x₀ j : ℂ)) * φ (x - x₀) +
        E x * partialDeriv j φ (x - x₀) := by
    rw [partialDeriv_def, magTranslateFun_def, hd_prod.fderiv]
    have hinn : ⟪vecPotential B x₀, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = vecPotential B x₀ j := by
      fin_cases j <;> simp [PiLp.inner_apply]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, hinn, smul_eq_mul, ← partialDeriv_def]
    ring
  have hA : (vecPotential B (x - x₀) j : ℂ) =
      (vecPotential B x j : ℂ) - (vecPotential B x₀ j : ℂ) := by
    rw [vecPotential_sub, PiLp.sub_apply, Complex.ofReal_sub]
  rw [hp, hA]
  calc -Complex.I * (E x * (-Complex.I * (vecPotential B x₀ j : ℂ)) * φ (x - x₀) +
          E x * partialDeriv j φ (x - x₀)) + (vecPotential B x j : ℂ) * (E x * φ (x - x₀))
      = E x * (Complex.I ^ 2 * (vecPotential B x₀ j : ℂ) * φ (x - x₀) +
          -Complex.I * partialDeriv j φ (x - x₀) + (vecPotential B x j : ℂ) * φ (x - x₀)) := by
        ring
    _ = E x * (-Complex.I * partialDeriv j φ (x - x₀) +
          ((vecPotential B x j : ℂ) - (vecPotential B x₀ j : ℂ)) * φ (x - x₀)) := by
        rw [Complex.I_sq]; ring

private theorem measurePreserving_sub_translateOpen (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    MeasurePreserving (fun y ↦ y - x₀)
      (volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmp : MeasurePreserving (Homeomorph.subRight x₀) volume volume := by
    have heq : (Homeomorph.subRight x₀ : EuclideanSpace ℝ (Fin 2) → _) = fun y ↦ y + (-x₀) := by
      funext y; exact sub_eq_add_neg y x₀
    rw [heq]
    exact measurePreserving_add_right volume (-x₀)
  simpa [coe_translateOpen] using
    hmp.restrict_preimage_emb (Homeomorph.subRight x₀).measurableEmbedding
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))

private theorem memLp_magTranslate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (fun x ↦ Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) • f (x - x₀))
      2 (volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmp := measurePreserving_sub_translateOpen x₀ Ω
  have hf_sh : MemLp (fun x ↦ f (x - x₀)) 2 (volume.restrict (translateOpen x₀ Ω : Set _)) :=
    (Lp.memLp f).comp_measurePreserving hmp
  have hg_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.ofRealCLM.continuous.comp (innerSL ℝ (vecPotential B x₀)).continuous))
  exact hf_sh.mono (hg_cont.aestronglyMeasurable.smul hf_sh.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_smul, norm_gaugePhase, one_mul])

private def magTranslateLpFwd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ[ℂ]
      Lp F 2 (volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2)))) where
  toFun f := (memLp_magTranslate B x₀ Ω f).toLp _
  map_add' f₁ f₂ := by
    apply Lp.ext
    have hmp := measurePreserving_sub_translateOpen x₀ Ω
    filter_upwards [(memLp_magTranslate B x₀ Ω (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_magTranslate B x₀ Ω f₁).toLp _)
        ((memLp_magTranslate B x₀ Ω f₂).toLp _),
      (memLp_magTranslate B x₀ Ω f₁).coeFn_toLp,
      (memLp_magTranslate B x₀ Ω f₂).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f₁ f₂)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    dsimp only [Function.comp_def] at h5
    rw [h5, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply Lp.ext
    have hmp := measurePreserving_sub_translateOpen x₀ Ω
    filter_upwards [(memLp_magTranslate B x₀ Ω (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_magTranslate B x₀ Ω f).toLp _),
      (memLp_magTranslate B x₀ Ω f).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    dsimp only [Function.comp_def] at h4
    rw [h4, Pi.smul_apply, smul_comm]

private theorem coeFn_magTranslateLpFwd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    (magTranslateLpFwd B x₀ Ω f : EuclideanSpace ℝ (Fin 2) → F) =ᵐ[
        volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) • f (x - x₀) :=
  (memLp_magTranslate B x₀ Ω f).coeFn_toLp

private theorem norm_magTranslateLpFwd_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖magTranslateLpFwd B x₀ Ω f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  have hmp := measurePreserving_sub_translateOpen x₀ Ω
  have hmem := memLp_magTranslate B x₀ Ω f
  calc eLpNorm (magTranslateLpFwd B x₀ Ω f) 2 _
      = eLpNorm (fun x ↦
          Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) • f (x - x₀)) 2 _ :=
        eLpNorm_congr_ae (coeFn_magTranslateLpFwd B x₀ Ω f)
    _ ≤ eLpNorm (fun x ↦ f (x - x₀)) 2 _ :=
        eLpNorm_mono hmem.aestronglyMeasurable fun x ↦ by
          rw [norm_smul, norm_gaugePhase, one_mul]
    _ = eLpNorm f 2 _ :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp

private theorem magTranslateLpFwd_left_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.castLpₗᵢ (𝕜 := ℂ)
        (by rw [translateOpen_translateOpen, neg_add_cancel, translateOpen_zero])
        (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) (magTranslateLpFwd B x₀ Ω f)) = f := by
  apply Lp.ext
  have hcast_eq : volume.restrict
      (translateOpen (-x₀) (translateOpen x₀ Ω) : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [translateOpen_translateOpen, neg_add_cancel, translateOpen_zero]
  have hae1 := coeFn_magTranslateLpFwd B x₀ Ω f
  have hmp := measurePreserving_sub_translateOpen (-x₀) (translateOpen x₀ Ω)
  have hae2 := hmp.quasiMeasurePreserving.ae_eq_comp hae1
  have hae3 := coeFn_magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) (magTranslateLpFwd B x₀ Ω f)
  have hae_comb : (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω)
      (magTranslateLpFwd B x₀ Ω f) : EuclideanSpace ℝ (Fin 2) → F) =ᵐ[
      volume.restrict (Ω : Set _)] f := by
    rw [show ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
        ae (volume.restrict (translateOpen (-x₀) (translateOpen x₀ Ω) : Set _)) from
        congrArg ae hcast_eq.symm]
    filter_upwards [hae3, hae2] with x hx3 hx2
    dsimp only [Function.comp_def] at hx2
    rw [hx3, hx2, sub_neg_eq_add, add_sub_cancel_right, smul_smul, ← Complex.exp_add]
    have hexp0 : -Complex.I * (⟪vecPotential B (-x₀), x⟫_ℝ : ℂ) +
        -Complex.I * (⟪vecPotential B x₀, x + x₀⟫_ℝ : ℂ) = 0 := by
      have h1 : vecPotential B (-x₀) = -vecPotential B x₀ := by
        simpa using vecPotential_smul B (-1) x₀
      rw [h1, inner_neg_left, inner_add_right, inner_vecPotential_self, add_zero]
      push_cast; ring
    rw [hexp0, Complex.exp_zero, one_smul]
  filter_upwards [hae_comb] with x hx
  exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) hcast_eq _ x).trans hx

private def magTranslateLpEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ[ℂ]
      Lp F 2 (volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2)))) where
  toLinearMap := magTranslateLpFwd B x₀ Ω
  invFun g :=
    TauCeti.castLpₗᵢ (𝕜 := ℂ)
      (by rw [translateOpen_translateOpen, neg_add_cancel, translateOpen_zero])
      (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g)
  left_inv := magTranslateLpFwd_left_inv B x₀ Ω
  right_inv g := by
    have hcast1 : volume.restrict
        (translateOpen (-x₀) (translateOpen x₀ Ω) : Set (EuclideanSpace ℝ (Fin 2))) =
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [translateOpen_translateOpen, neg_add_cancel, translateOpen_zero]
    have hcast2 : volume.restrict
        (translateOpen (- -x₀) (translateOpen (-x₀) (translateOpen x₀ Ω)) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [neg_neg, translateOpen_translateOpen, add_neg_cancel, translateOpen_zero]
    have hinv := magTranslateLpFwd_left_inv B (-x₀) (translateOpen x₀ Ω) g
    apply Lp.ext
    have haeL : (magTranslateLpFwd B x₀ Ω (TauCeti.castLpₗᵢ (𝕜 := ℂ) hcast1
        (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g)) : EuclideanSpace ℝ (Fin 2) → F) =ᵐ[
        volume.restrict (translateOpen x₀ Ω : Set _)]
        fun x ↦ Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) •
          magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g (x - x₀) := by
      filter_upwards [coeFn_magTranslateLpFwd B x₀ Ω (TauCeti.castLpₗᵢ (𝕜 := ℂ) hcast1
        (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g))] with x hx
      rw [hx, TauCeti.coeFn_castLpₗᵢ]
    have haeR : (magTranslateLpFwd B (- -x₀) (translateOpen (-x₀) (translateOpen x₀ Ω))
        (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g) : EuclideanSpace ℝ (Fin 2) → F) =ᵐ[
        volume.restrict (translateOpen x₀ Ω : Set _)]
        fun x ↦ Complex.exp (-Complex.I * (⟪vecPotential B x₀, x⟫_ℝ : ℂ)) •
          magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g (x - x₀) := by
      rw [show ae (volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
          ae (volume.restrict (translateOpen (- -x₀)
            (translateOpen (-x₀) (translateOpen x₀ Ω)) : Set _)) from congrArg ae hcast2.symm]
      filter_upwards [coeFn_magTranslateLpFwd B (- -x₀) (translateOpen (-x₀) (translateOpen x₀ Ω))
        (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) g)] with x hx
      rw [hx, neg_neg]
    refine haeL.trans (haeR.symm.trans ?_)
    conv_rhs => rw [← hinv]
    exact Eventually.of_forall fun x ↦ (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) hcast2 _ x).symm
  norm_map' f := le_antisymm (norm_magTranslateLpFwd_le B x₀ Ω f) (by
    calc ‖f‖
        = ‖TauCeti.castLpₗᵢ (𝕜 := ℂ) (by rw [translateOpen_translateOpen, neg_add_cancel,
            translateOpen_zero]) (magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω)
            (magTranslateLpFwd B x₀ Ω f))‖ := by
          rw [magTranslateLpFwd_left_inv]
      _ = ‖magTranslateLpFwd B (-x₀) (translateOpen x₀ Ω) (magTranslateLpFwd B x₀ Ω f)‖ :=
          LinearIsometryEquiv.norm_map _ _
      _ ≤ ‖magTranslateLpFwd B x₀ Ω f‖ :=
          norm_magTranslateLpFwd_le B (-x₀) (translateOpen x₀ Ω) _)

/-- Unitary `L²` magnetic gauge translation `L²(Ω; ℂ) ≃ₗᵢ[ℂ] L²(Ω + x₀; ℂ)`. -/
def magTranslateL2 (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (translateOpen x₀ Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  magTranslateLpEquiv B x₀ Ω

/-- Evaluation of `magTranslateL2` on smooth compactly supported test functions. -/
theorem magTranslateL2_toLp_of_isTestFunOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IsTestFunOn Ω φ) :
    magTranslateL2 B x₀ Ω ((hφ.memLp 2).toLp φ) =
      ((hφ.magTranslate B x₀).memLp 2).toLp (magTranslateFun B x₀ φ) := by
  apply Lp.ext
  have hmp := measurePreserving_sub_translateOpen x₀ Ω
  filter_upwards [coeFn_magTranslateLpFwd B x₀ Ω ((hφ.memLp 2).toLp φ),
    hmp.quasiMeasurePreserving.ae_eq_comp (hφ.memLp 2).coeFn_toLp,
    ((hφ.magTranslate B x₀).memLp 2).coeFn_toLp] with x hx1 hx2 hx3
  dsimp only [Function.comp_def] at hx2
  dsimp only [magTranslateL2, magTranslateLpEquiv, LinearIsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_mk]
  rw [hx1, hx2, hx3, smul_eq_mul, magTranslateFun_apply]

private theorem magTranslate_test {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hφ : IsTestFunOn Ω φ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn (translateOpen x₀ Ω) ψ),
      (hψ.memLp 2).toLp ψ = magTranslateL2 B x₀ Ω ((hφ.memLp 2).toLp φ) ∧
      (hψ.memLp_magGrad B 2).toLp (magGrad B ψ) =
        magTranslateLpEquiv B x₀ Ω ((hφ.memLp_magGrad B 2).toLp (magGrad B φ)) := by
  refine ⟨magTranslateFun B x₀ φ, hφ.magTranslate B x₀,
    (magTranslateL2_toLp_of_isTestFunOn B x₀ hφ).symm, ?_⟩
  apply Lp.ext
  have hmp := measurePreserving_sub_translateOpen x₀ Ω
  filter_upwards [((hφ.magTranslate B x₀).memLp_magGrad B 2).coeFn_toLp,
    coeFn_magTranslateLpFwd B x₀ Ω ((hφ.memLp_magGrad B 2).toLp (magGrad B φ)),
    hmp.quasiMeasurePreserving.ae_eq_comp (hφ.memLp_magGrad B 2).coeFn_toLp] with x hx1 hx2 hx3
  dsimp only [Function.comp_def] at hx3
  dsimp only [magTranslateLpEquiv, LinearIsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_mk]
  rw [hx1, hx2, hx3, magGrad_magTranslateFun B x₀ (isTestFunOn_iff.mp hφ).1 x]

private def magTranslateDomainFwd (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    FormDomain Ω B →ₗᵢ[ℂ] FormDomain (translateOpen x₀ Ω) B :=
  liftFormDomainSemilinearIsometry (magTranslateL2 B x₀ Ω).toLinearIsometry
    (magTranslateLpEquiv B x₀ Ω).toLinearIsometry (magTranslate_test B x₀)

private def castFormDomain {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))} (h : Ω₁ = Ω₂) (B : ℝ) :
    FormDomain Ω₁ B →ₗᵢ[ℂ] FormDomain Ω₂ B :=
  embedDomain (le_of_eq h) B

private theorem valueCLM_castFormDomain {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (h : Ω₁ = Ω₂) (B : ℝ) (u : FormDomain Ω₁ B) :
    valueCLM Ω₂ B (castFormDomain h B u) =
      TauCeti.castLpₗᵢ (𝕜 := ℂ) (by rw [h]) (valueCLM Ω₁ B u) := by
  subst h
  rw [castFormDomain, valueCLM_embedDomain, embedL2_def, TauCeti.extendByZeroLpₗᵢ_self]
  apply Lp.ext
  exact Eventually.of_forall fun x ↦ (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) rfl _ x).symm

/-- Unitary magnetic gauge translation equivalence `FormDomain Ω B ≃ₗᵢ[ℂ] FormDomain (Ω + x₀) B`. -/
def magTranslateDomain (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    FormDomain Ω B ≃ₗᵢ[ℂ] FormDomain (translateOpen x₀ Ω) B :=
  LinearIsometryEquiv.ofLinearIsometry
    (magTranslateDomainFwd B x₀ Ω)
    ((castFormDomain
      (by rw [translateOpen_translateOpen, neg_add_cancel, translateOpen_zero]) B).toLinearMap ∘ₗ
      (magTranslateDomainFwd B (-x₀) (translateOpen x₀ Ω)).toLinearMap)
    (LinearMap.ext fun u ↦ valueCLM_injective (translateOpen x₀ Ω) B (by
      have h1 : ∀ w, valueCLM (translateOpen x₀ Ω) B (magTranslateDomainFwd B x₀ Ω w) =
          magTranslateL2 B x₀ Ω (valueCLM Ω B w) := fun w ↦
        valueCLM_liftFormDomainSemilinearIsometry _ _ (magTranslate_test B x₀) w
      have h2 : ∀ w, valueCLM _ B (magTranslateDomainFwd B (-x₀) (translateOpen x₀ Ω) w) =
          magTranslateL2 B (-x₀) (translateOpen x₀ Ω) (valueCLM (translateOpen x₀ Ω) B w) :=
        fun w ↦ valueCLM_liftFormDomainSemilinearIsometry _ _ (magTranslate_test B (-x₀)) w
      simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
        LinearMap.id_apply, h1, valueCLM_castFormDomain, h2]
      exact (magTranslateL2 B x₀ Ω).apply_symm_apply (valueCLM (translateOpen x₀ Ω) B u)))
    (LinearMap.ext fun u ↦ valueCLM_injective Ω B (by
      have h1 : ∀ w, valueCLM (translateOpen x₀ Ω) B (magTranslateDomainFwd B x₀ Ω w) =
          magTranslateL2 B x₀ Ω (valueCLM Ω B w) := fun w ↦
        valueCLM_liftFormDomainSemilinearIsometry _ _ (magTranslate_test B x₀) w
      have h2 : ∀ w, valueCLM _ B (magTranslateDomainFwd B (-x₀) (translateOpen x₀ Ω) w) =
          magTranslateL2 B (-x₀) (translateOpen x₀ Ω) (valueCLM (translateOpen x₀ Ω) B w) :=
        fun w ↦ valueCLM_liftFormDomainSemilinearIsometry _ _ (magTranslate_test B (-x₀)) w
      simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
        LinearMap.id_apply, valueCLM_castFormDomain, h2, h1]
      exact (magTranslateL2 B x₀ Ω).symm_apply_apply (valueCLM Ω B u)))

@[simp, grind =]
theorem valueCLM_magTranslateDomain (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : FormDomain Ω B) :
    valueCLM (translateOpen x₀ Ω) B (magTranslateDomain B x₀ Ω u) =
      magTranslateL2 B x₀ Ω (valueCLM Ω B u) :=
  valueCLM_liftFormDomainSemilinearIsometry _ _ (magTranslate_test B x₀) u

private theorem magGradCLM_magTranslateDomain (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : FormDomain Ω B) :
    magGradCLM (translateOpen x₀ Ω) B (magTranslateDomain B x₀ Ω u) =
      magTranslateLpEquiv B x₀ Ω (magGradCLM Ω B u) :=
  magGradCLM_liftFormDomainSemilinearIsometry _ _ (magTranslate_test B x₀) u

@[simp, grind =]
theorem magTranslateDomain_ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hφ : IsTestFunOn Ω φ) :
    magTranslateDomain B x₀ Ω (ofTestFun B φ hφ) =
      ofTestFun B (magTranslateFun B x₀ φ) (hφ.magTranslate B x₀) :=
  valueCLM_injective (translateOpen x₀ Ω) B (by
    rw [valueCLM_magTranslateDomain, valueCLM_ofTestFun, valueCLM_ofTestFun,
      magTranslateL2_toLp_of_isTestFunOn B x₀ hφ])

@[simp, grind =]
theorem energyForm_magTranslateDomain (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u v : FormDomain Ω B) :
    energyForm (translateOpen x₀ Ω) B
        (magTranslateDomain B x₀ Ω u) (magTranslateDomain B x₀ Ω v) =
      energyForm Ω B u v := by
  rw [energyForm_def, energyForm_def, magGradCLM_magTranslateDomain,
    magGradCLM_magTranslateDomain]
  exact (magTranslateLpEquiv B x₀ Ω).toLinearIsometry.inner_map_map
    (magGradCLM Ω B u) (magGradCLM Ω B v)

@[simp, grind =]
theorem energy_magTranslateDomain (B : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : FormDomain Ω B) :
    energy (translateOpen x₀ Ω) B (magTranslateDomain B x₀ Ω u) = energy Ω B u := by
  rw [energy_def, energy_def, magGradCLM_magTranslateDomain,
    (magTranslateLpEquiv B x₀ Ω).norm_map]

/-! ### Section 3: Field Reversal (`B ↦ -B`) Conjugate-Linear Equivalence -/

private theorem memLp_conj {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (fun x ↦ starRingEnd ℂ (f x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (Lp.memLp f).mono
    (Complex.conjCLE.continuous.aestronglyMeasurable.comp_aemeasurable
      (Lp.aestronglyMeasurable f).aemeasurable)
    (Eventually.of_forall fun x ↦ by simp)

private theorem norm_conjL2Fun {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖(memLp_conj f).toLp (fun x ↦ starRingEnd ℂ (f x))‖ = ‖f‖ := by
  rw [Lp.norm_def ((memLp_conj f).toLp _), Lp.norm_def f]
  refine congrArg ENNReal.toReal ?_
  refine (eLpNorm_congr_ae (memLp_conj f).coeFn_toLp).trans ?_
  exact eLpNorm_congr_norm_ae (memLp_conj f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
    (Eventually.of_forall fun x ↦ by simp)

/-- Pointwise complex conjugation conjugate-linear isometric involution on `L²(Ω; ℂ)`. -/
def conjL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ⋆[ℂ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) where
  toFun f := (memLp_conj f).toLp (fun x ↦ starRingEnd ℂ (f x))
  invFun f := (memLp_conj f).toLp (fun x ↦ starRingEnd ℂ (f x))
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_conj (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_conj f₁).toLp _) ((memLp_conj f₂).toLp _),
      (memLp_conj f₁).coeFn_toLp, (memLp_conj f₂).coeFn_toLp,
      Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_conj (c • f)).coeFn_toLp,
      Lp.coeFn_smul (starRingEnd ℂ c) ((memLp_conj f).toLp _),
      (memLp_conj f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  left_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_conj ((memLp_conj f).toLp _)).coeFn_toLp,
      (memLp_conj f).coeFn_toLp] with x h1 h2
    rw [h1, h2, Complex.conj_conj]
  right_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_conj ((memLp_conj f).toLp _)).coeFn_toLp,
      (memLp_conj f).coeFn_toLp] with x h1 h2
    rw [h1, h2, Complex.conj_conj]
  norm_map' f := norm_conjL2Fun f

@[simp, grind =]
theorem conjL2_conjL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    conjL2 Ω (conjL2 Ω f) = f :=
  (conjL2 Ω).left_inv f

/-- Evaluation of `conjL2` on smooth compactly supported test functions. -/
theorem conjL2_toLp_of_isTestFunOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    conjL2 Ω ((hφ.memLp 2).toLp φ) =
      (hφ.star.memLp 2).toLp (fun x ↦ starRingEnd ℂ (φ x)) := by
  apply Lp.ext
  filter_upwards [(memLp_conj ((hφ.memLp 2).toLp φ)).coeFn_toLp,
    (hφ.memLp 2).coeFn_toLp, (hφ.star.memLp 2).coeFn_toLp] with x h1 h2 h3
  dsimp only [conjL2, LinearIsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2, h3]

private def negConjVec (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ -starRingEnd ℂ (v j)

private theorem norm_negConjVec (v : EuclideanSpace ℂ (Fin 2)) : ‖negConjVec v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [negConjVec]; simp

private theorem inner_negConjVec (v w : EuclideanSpace ℂ (Fin 2)) :
    ⟪negConjVec v, negConjVec w⟫_ℂ = starRingEnd ℂ ⟪v, w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [negConjVec]
  simp [mul_comm]

private theorem continuous_negConjVec : Continuous negConjVec := by
  have heq : negConjVec = fun v ↦
      (-starRingEnd ℂ (v 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        (-starRingEnd ℂ (v 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    funext v; ext j; fin_cases j <;> simp [negConjVec]
  rw [heq]
  exact (((Complex.conjCLE.continuous.comp (EuclideanSpace.proj 0).continuous).neg).smul
    continuous_const).add
    (((Complex.conjCLE.continuous.comp (EuclideanSpace.proj 1).continuous).neg).smul
      continuous_const)

private theorem memLp_negConjVec {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (G : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (fun x ↦ negConjVec (G x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (Lp.memLp G).mono
    (continuous_negConjVec.aestronglyMeasurable.comp_aemeasurable
      (Lp.aestronglyMeasurable G).aemeasurable)
    (Eventually.of_forall fun x ↦ (norm_negConjVec (G x)).le)

private theorem norm_negConjVecL2Fun {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (G : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖(memLp_negConjVec G).toLp (fun x ↦ negConjVec (G x))‖ = ‖G‖ := by
  rw [Lp.norm_def ((memLp_negConjVec G).toLp _), Lp.norm_def G]
  refine congrArg ENNReal.toReal ?_
  refine (eLpNorm_congr_ae (memLp_negConjVec G).coeFn_toLp).trans ?_
  exact eLpNorm_congr_norm_ae (memLp_negConjVec G).aestronglyMeasurable
    (Lp.aestronglyMeasurable G) (Eventually.of_forall fun x ↦ norm_negConjVec (G x))

private def negConjVecL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≃ₗᵢ⋆[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) where
  toFun G := (memLp_negConjVec G).toLp (fun x ↦ negConjVec (G x))
  invFun G := (memLp_negConjVec G).toLp (fun x ↦ negConjVec (G x))
  map_add' G₁ G₂ := by
    apply Lp.ext
    filter_upwards [(memLp_negConjVec (G₁ + G₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_negConjVec G₁).toLp _) ((memLp_negConjVec G₂).toLp _),
      (memLp_negConjVec G₁).coeFn_toLp, (memLp_negConjVec G₂).coeFn_toLp,
      Lp.coeFn_add G₁ G₂] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
    ext j; simp [negConjVec, map_add, neg_add_rev, add_comm]
  map_smul' c G := by
    apply Lp.ext
    filter_upwards [(memLp_negConjVec (c • G)).coeFn_toLp,
      Lp.coeFn_smul (starRingEnd ℂ c) ((memLp_negConjVec G).toLp _),
      (memLp_negConjVec G).coeFn_toLp, Lp.coeFn_smul c G] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4]
    ext j; simp [negConjVec, smul_eq_mul, map_mul]
  left_inv G := by
    apply Lp.ext
    filter_upwards [(memLp_negConjVec ((memLp_negConjVec G).toLp _)).coeFn_toLp,
      (memLp_negConjVec G).coeFn_toLp] with x h1 h2
    rw [h1, h2]; ext j; simp [negConjVec]
  right_inv G := by
    apply Lp.ext
    filter_upwards [(memLp_negConjVec ((memLp_negConjVec G).toLp _)).coeFn_toLp,
      (memLp_negConjVec G).coeFn_toLp] with x h1 h2
    rw [h1, h2]; ext j; simp [negConjVec]
  norm_map' G := norm_negConjVecL2Fun G

private theorem inner_negConjVecL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (G₁ G₂ : Lp (EuclideanSpace ℂ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪negConjVecL2 Ω G₁, negConjVecL2 Ω G₂⟫_ℂ = starRingEnd ℂ ⟪G₁, G₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_negConjVec G₁).coeFn_toLp, (memLp_negConjVec G₂).coeFn_toLp] with
    x hx1 hx2
  dsimp only [negConjVecL2, LinearIsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx1, hx2, inner_negConjVec]

private theorem magGrad_neg_field_star (B : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (x : EuclideanSpace ℝ (Fin 2)) :
    magGrad (-B) (fun y ↦ starRingEnd ℂ (φ y)) x = negConjVec (magGrad B φ x) := by
  ext j
  dsimp only [negConjVec]
  rw [magGrad_apply, magGrad_apply, vecPotential_neg_field, PiLp.neg_apply]
  have hd : HasFDerivAt (fun y ↦ starRingEnd ℂ (φ y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x ((hφ.differentiable (by simp) x).hasFDerivAt)
  rw [partialDeriv_def, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, ← partialDeriv_def]
  simp only [Complex.ofReal_neg, map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem conjDomain_test {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B₁ B₂ : ℝ}
    (hB : B₂ = -B₁) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (hψ : IsTestFunOn Ω ψ),
      (hψ.memLp 2).toLp ψ = conjL2 Ω ((hφ.memLp 2).toLp φ) ∧
      (hψ.memLp_magGrad B₂ 2).toLp (magGrad B₂ ψ) =
        negConjVecL2 Ω ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ)) := by
  subst hB
  refine ⟨fun x ↦ starRingEnd ℂ (φ x), hφ.star, (conjL2_toLp_of_isTestFunOn hφ).symm, ?_⟩
  apply Lp.ext
  filter_upwards [(hφ.star.memLp_magGrad (-B₁) 2).coeFn_toLp,
    (memLp_negConjVec ((hφ.memLp_magGrad B₁ 2).toLp (magGrad B₁ φ))).coeFn_toLp,
    (hφ.memLp_magGrad B₁ 2).coeFn_toLp] with x h1 h2 h3
  dsimp only [negConjVecL2, LinearIsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2, h3, magGrad_neg_field_star B₁ (isTestFunOn_iff.mp hφ).1 x]

private def conjDomainFwd (Ω : Opens (EuclideanSpace ℝ (Fin 2))) {B₁ B₂ : ℝ} (hB : B₂ = -B₁) :
    FormDomain Ω B₁ →ₛₗᵢ[starRingEnd ℂ] FormDomain Ω B₂ :=
  liftFormDomainSemilinearIsometry (conjL2 Ω).toLinearIsometry
    (negConjVecL2 Ω).toLinearIsometry (conjDomain_test hB)

private theorem valueCLM_conjDomainFwd (Ω : Opens (EuclideanSpace ℝ (Fin 2))) {B₁ B₂ : ℝ}
    (hB : B₂ = -B₁) (u : FormDomain Ω B₁) :
    valueCLM Ω B₂ (conjDomainFwd Ω hB u) = conjL2 Ω (valueCLM Ω B₁ u) :=
  valueCLM_liftFormDomainSemilinearIsometry (conjL2 Ω).toLinearIsometry
    (negConjVecL2 Ω).toLinearIsometry (conjDomain_test hB) u

/-- Field-reversal conjugate-linear isometric equivalence
`FormDomain Ω B ≃ₗᵢ⋆[ℂ] FormDomain Ω (-B)`. -/
def conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    FormDomain Ω B ≃ₗᵢ⋆[ℂ] FormDomain Ω (-B) where
  toLinearMap := (conjDomainFwd Ω rfl).toLinearMap
  invFun := conjDomainFwd Ω (neg_neg B).symm
  left_inv u := valueCLM_injective Ω B (by
    change valueCLM Ω B (conjDomainFwd Ω (neg_neg B).symm (conjDomainFwd Ω rfl u)) =
      valueCLM Ω B u
    rw [valueCLM_conjDomainFwd, valueCLM_conjDomainFwd, conjL2_conjL2])
  right_inv v := valueCLM_injective Ω (-B) (by
    change valueCLM Ω (-B) (conjDomainFwd Ω rfl (conjDomainFwd Ω (neg_neg B).symm v)) =
      valueCLM Ω (-B) v
    rw [valueCLM_conjDomainFwd, valueCLM_conjDomainFwd, conjL2_conjL2])
  norm_map' u := (conjDomainFwd Ω rfl).norm_map u

@[simp, grind =]
theorem valueCLM_conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (u : FormDomain Ω B) :
    valueCLM Ω (-B) (conjDomain Ω B u) = conjL2 Ω (valueCLM Ω B u) :=
  valueCLM_conjDomainFwd Ω rfl u

@[grind =]
theorem norm_valueCLM_conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (u : FormDomain Ω B) :
    ‖valueCLM Ω (-B) (conjDomain Ω B u)‖ = ‖valueCLM Ω B u‖ := by
  rw [valueCLM_conjDomain, (conjL2 Ω).norm_map]

private theorem magGradCLM_conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (u : FormDomain Ω B) :
    magGradCLM Ω (-B) (conjDomain Ω B u) = negConjVecL2 Ω (magGradCLM Ω B u) :=
  magGradCLM_liftFormDomainSemilinearIsometry (conjL2 Ω).toLinearIsometry
    (negConjVecL2 Ω).toLinearIsometry (conjDomain_test rfl) u

@[simp, grind =]
theorem conjDomain_ofTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ) :
    conjDomain Ω B (ofTestFun B φ hφ) =
      ofTestFun (-B) (fun x ↦ starRingEnd ℂ (φ x)) hφ.star :=
  valueCLM_injective Ω (-B) (by
    rw [valueCLM_conjDomain, valueCLM_ofTestFun, valueCLM_ofTestFun,
      conjL2_toLp_of_isTestFunOn hφ])

@[simp, grind =]
theorem energyForm_conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (u v : FormDomain Ω B) :
    energyForm Ω (-B) (conjDomain Ω B u) (conjDomain Ω B v) =
      starRingEnd ℂ (energyForm Ω B u v) := by
  rw [energyForm_def, energyForm_def, magGradCLM_conjDomain, magGradCLM_conjDomain,
    inner_negConjVecL2]

@[simp, grind =]
theorem energy_conjDomain (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B : ℝ)
    (u : FormDomain Ω B) :
    energy Ω (-B) (conjDomain Ω B u) = energy Ω B u := by
  rw [energy_def, energy_def, magGradCLM_conjDomain, (negConjVecL2 Ω).norm_map]

/-! ### Section 4: Infinite-Dimensionality on Nonempty Open Sets -/

/-- Infinite-dimensionality of `L²(Ω; ℂ)` for any nonempty open subset `Ω ⊆ ℝ²`. -/
theorem not_finiteDimensional_Lp_of_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ¬ FiniteDimensional ℂ
      (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
  MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen volume Ω.isOpen hΩ

/-- Infinite-dimensionality of `FormDomain Ω B` for any nonempty open subset `Ω ⊆ ℝ²` and
any magnetic field `B ∈ ℝ`. -/
theorem not_finiteDimensional_formDomain_of_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) :
    ¬ FiniteDimensional ℂ (FormDomain Ω B) := by
  intro hfin
  let R : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
    LinearMap.range (valueCLM Ω B).toLinearMap
  have hR_fd : FiniteDimensional ℂ R := LinearMap.finiteDimensional_range (valueCLM Ω B).toLinearMap
  have hR_cl : IsClosed (R : Set (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :=
    R.isClosed_of_finiteDimensional
  have hR_dense : Dense (R : Set (Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :=
    denseRange_valueCLM Ω B
  have hR_top : R = ⊤ :=
    SetLike.coe_injective (by rw [Submodule.top_coe, ← hR_cl.closure_eq, hR_dense.closure_eq])
  have hsurj : Function.Surjective (valueCLM Ω B).toLinearMap :=
    LinearMap.range_eq_top.mp hR_top
  exact not_finiteDimensional_Lp_of_nonempty hΩ
    (Module.Finite.of_surjective (valueCLM Ω B).toLinearMap hsurj)

end MagneticDirichlet
