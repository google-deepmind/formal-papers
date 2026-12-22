/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DiagonalHyperbolic.CoefficientBounds
public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiated Characteristic Duhamel Transport for Diagonal Hyperbolic PDEs

Spatial differentiation of the characteristic Duhamel representation and forward-characteristic
transport laws for the spatial derivative `∂_x u_i` of classical `C^1_b` slab solutions of
`n × n` diagonal quasilinear hyperbolic systems
`∂_t u_i(t, x) + λ_i(t, x, u(t, x)) ∂_x u_i(t, x) = g_i(t, x, u(t, x))`, proved under standard
Lean axioms without requiring `C^2` regularity of `u`.

All declarations live in `namespace PaperLib.DiagonalHyperbolic`.

## Main results

- `IsClassicalDiagSolOn.deriv_space_eq_charIntegral`: differentiated characteristic Duhamel
  formula along backward characteristics for any classical `C^1_b` slab solution taking values in
  a subset `K ⊆ U` with uniform `C^1` bounds on `K`.
- `IsClassicalDiagSolOn.deriv_space_along_charFlow`: integrating-factor Duhamel identity
  for `∂_x u_i` along forward characteristics.
- `IsClassicalDiagSolOn.hasDerivWithinAt_deriv_space_along_charFlow`: relative derivative
  transport ODE for `τ ↦ ∂_x u_i(τ, γ(τ))` within `[t₀, t₁]`.
- `IsCompactlyEnclosedDiagSolOn.deriv_space_eq_charIntegral`,
  `IsCompactlyEnclosedDiagSolOn.deriv_space_along_charFlow`,
  `IsCompactlyEnclosedDiagSolOn.hasDerivWithinAt_deriv_space_along_charFlow`: convenience wrappers
  for compactly enclosed `C^1_b` slab solutions.

## References

- R. Courant and P. Lax, *On nonlinear partial differential equations with two independent
  variables*, Communications on Pure and Applied Mathematics (1949), doi:10.1002/cpa.3160020206.
- P. Hartman and A. Wintner, *On Hyperbolic Partial Differential Equations*, American Journal of
  Mathematics (1952), doi:10.2307/2372229.
- P. D. Lax, *Development of Singularities of Solutions of Nonlinear Hyperbolic Partial
  Differential Equations*, Journal of Mathematical Physics (1964), doi:10.1063/1.1704154.
- F. John, *Formation of singularities in one-dimensional nonlinear wave propagation*,
  Communications on Pure and Applied Mathematics (1974), doi:10.1002/cpa.3160270307.
- A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
  Springer-Verlag, New York (1984), doi:10.1007/978-1-4612-1116-7.
- A. Bressan, *Hyperbolic Systems of Conservation Laws*, Oxford University Press, Oxford (2000),
  doi:10.1093/oso/9780198507000.001.0001.
- C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer-Verlag, Berlin
  (2009), doi:10.1007/978-3-642-04048-1.
* Yuusuke Sugiyama, *Global existence and Blow-up for the 1D damped compressible Euler equations
  with time and space dependent perturbation*, arXiv:2212.11072 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

open DiagonalHyperbolic

namespace PaperLib.DiagonalHyperbolic

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval Topology

section DifferentiatedDuhamel

variable {n : ℕ} {U K : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ : ℝ → (Fin n → ℝ)} {t₀ t₁ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ} {u : ℝ → ℝ → (Fin n → ℝ)}

private lemma continuousOn_deriv_space_slab (ht₀₁ : t₀ < t₁)
    (hu : ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁)) :
    ContinuousOn (uncurry fun s y (j : Fin n) ↦ deriv (fun z ↦ u s z j) y) (Icc t₀ t₁ ×ˢ univ) := by
  rw [spaceTimeSlab_def] at hu
  refine continuousOn_pi.mpr fun j ↦ ?_
  have hc : ContDiffOn ℝ 1 (uncurry fun s y ↦ u s y j) (Icc t₀ t₁ ×ˢ univ) :=
    ((ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp_contDiffOn hu).congr fun _ _ ↦ rfl
  refine ((hc.continuousOn_fderivWithin ((uniqueDiffOn_Icc ht₀₁).prod uniqueDiffOn_univ)
    le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun q hq ↦ ?_
  have hmap : MapsTo (fun y : ℝ ↦ (q.1, y)) univ (Icc t₀ t₁ ×ˢ univ) :=
    fun y _ ↦ ⟨hq.1, mem_univ y⟩
  have hslice := (hc.differentiableOn one_ne_zero q hq).hasFDerivWithinAt.comp_hasDerivWithinAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ u q.1 y j) _ univ q.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma continuousOn_diagCharFlow {i : Fin n} {t Kv : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hv_cont : ContinuousOn (uncurry fun σ y ↦ lam σ y (u σ y) i) (Icc t₀ t₁ ×ˢ univ))
    (hv_lip : ∀ σ ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
      ‖lam σ y₁ (u σ y₁) i - lam σ y₂ (u σ y₂) i‖ ≤ Kv * ‖y₁ - y₂‖)
    (y : ℝ) : ContinuousOn (diagCharFlow lam u i t₀ t₁ t y) (Icc t₀ t₁) := by
  have hEq : diagCharFlow lam u i t₀ t₁ t y =
      ODE.nonautFlow (fun σ z ↦ lam σ z (u σ z) i) t₀ t₁ t y :=
    funext fun _ ↦ diagCharFlow_def _ _ _ _ _ _ _ _
  rw [hEq]
  exact ODE.continuousOn_nonautFlow ht hv_cont hv_lip y

private lemma compactlyEnclosed_charSetup (ht₀₁ : t₀ < t₁)
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w) (i : Fin n) :
    ∃ Kv ≥ 0, ∃ Kg ≥ 0,
      ContinuousOn (uncurry fun σ y ↦ lam σ y (u σ y) i) (Icc t₀ t₁ ×ˢ univ) ∧
      ContinuousOn (uncurry fun σ y ↦ g σ y (u σ y) i) (Icc t₀ t₁ ×ˢ univ) ∧
      ContinuousOn (uncurry fun σ y ↦ deriv (fun z ↦ lam σ z (u σ z) i) y) (Icc t₀ t₁ ×ˢ univ) ∧
      ContinuousOn (uncurry fun σ y ↦ deriv (fun z ↦ g σ z (u σ z) i) y) (Icc t₀ t₁ ×ˢ univ) ∧
      (∀ σ ∈ Icc t₀ t₁, ∀ y : ℝ,
        HasDerivAt (fun z ↦ lam σ z (u σ z) i) (deriv (fun z ↦ lam σ z (u σ z) i) y) y ∧
        HasDerivAt (fun z ↦ g σ z (u σ z) i) (deriv (fun z ↦ g σ z (u σ z) i) y) y ∧
        |deriv (fun z ↦ lam σ z (u σ z) i) y| ≤ Kv ∧ |deriv (fun z ↦ g σ z (u σ z) i) y| ≤ Kg) ∧
      ∀ σ ∈ Icc t₀ t₁, ∀ y₁ y₂ : ℝ,
        ‖lam σ y₁ (u σ y₁) i - lam σ y₂ (u σ y₂) i‖ ≤ Kv * ‖y₁ - y₂‖ := by
  obtain ⟨M, hM0, hM⟩ := hu.isBoundedC1Slab.exists_bound
  let p : ℝ → ℝ → (Fin n → ℝ) := fun s y j ↦ deriv (fun z ↦ u s z j) y
  have hp_deriv (s : ℝ) (hs : s ∈ Icc t₀ t₁) (y : ℝ) : HasDerivAt (u s) (p s y) y :=
    hasDerivAt_pi.mpr fun j ↦ hu.isClassicalDiagSolOn.hasDerivAt_space hs y j
  have hp_norm (s : ℝ) (hs : s ∈ Icc t₀ t₁) (y : ℝ) : ‖p s y‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM0).mpr fun j ↦ by
      simpa only [p, Real.norm_eq_abs] using (hM s hs y j).2.2
  have hp_cont := continuousOn_deriv_space_slab ht₀₁ hu.isClassicalDiagSolOn.contDiffOn
  have hu_cont : ContinuousOn (uncurry u) (Icc t₀ t₁ ×ˢ univ) := by
    simpa only [spaceTimeSlab_def] using hu.isClassicalDiagSolOn.contDiffOn.continuousOn
  have hgraph : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, u q.1 q.2)) (Icc t₀ t₁ ×ˢ univ) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk hu_cont)
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2, u q.1 q.2)) (Icc t₀ t₁ ×ˢ univ)
      (Icc t₀ t₁ ×ˢ (univ : Set ℝ) ×ˢ U) :=
    fun q hq ↦ ⟨hq.1, mem_univ q.2, hKU (hmem q.1 hq.1 q.2)⟩
  have hv_d (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :=
    hb.hasDerivAt_lam_comp hU hσ (hKU (hmem σ hσ y)) (hp_deriv σ hσ y) i
  have hh_d (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :=
    hb.hasDerivAt_g_comp hU hσ (hKU (hmem σ hσ y)) (hp_deriv σ hσ y) i
  obtain ⟨⟨_, _, hLlam_x0, hLlam_w0, _, hLg_x0, hLg_w0⟩,
    hlam_cont, hg_cont, _, hpart_cont, hbounds⟩ := hasUniformDiagC1Bounds_iff.mp hb
  obtain ⟨hlam_x_cont, hlam_w_cont, hg_x_cont, hg_w_cont⟩ := hpart_cont i
  have hvx_b (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :
      |deriv (fun z ↦ lam σ z (u σ z) i) y| ≤ Llam_x + Llam_w * M := by
    obtain ⟨_, hlam_x_le, hlam_w_le, _, _, _⟩ := hbounds σ hσ y (u σ y) (hmem σ hσ y) i
    rw [(hv_d σ hσ y).deriv]
    refine (abs_add_le _ _).trans (add_le_add hlam_x_le ?_)
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hlam_w_le (hp_norm σ hσ y) (norm_nonneg _) hLlam_w0)
  have hhx_b (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :
      |deriv (fun z ↦ g σ z (u σ z) i) y| ≤ Lg_x + Lg_w * M := by
    obtain ⟨_, _, _, _, hg_x_le, hg_w_le⟩ := hbounds σ hσ y (u σ y) (hmem σ hσ y) i
    rw [(hh_d σ hσ y).deriv]
    refine (abs_add_le _ _).trans (add_le_add hg_x_le ?_)
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hg_w_le (hp_norm σ hσ y) (norm_nonneg _) hLg_w0)
  refine ⟨Llam_x + Llam_w * M, add_nonneg hLlam_x0 (mul_nonneg hLlam_w0 hM0),
    Lg_x + Lg_w * M, add_nonneg hLg_x0 (mul_nonneg hLg_w0 hM0),
    ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hlam_cont).comp hgraph
      hmaps,
    ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hg_cont).comp hgraph hmaps,
    ((hlam_x_cont.comp hgraph hmaps).add
      ((hlam_w_cont.comp hgraph hmaps).clm_apply hp_cont)).congr
      (fun q hq ↦ (hv_d q.1 hq.1 q.2).deriv),
    ((hg_x_cont.comp hgraph hmaps).add
      ((hg_w_cont.comp hgraph hmaps).clm_apply hp_cont)).congr
      (fun q hq ↦ (hh_d q.1 hq.1 q.2).deriv),
    fun σ hσ y ↦ ⟨(hv_d σ hσ y).deriv ▸ hv_d σ hσ y, (hh_d σ hσ y).deriv ▸ hh_d σ hσ y,
      hvx_b σ hσ y, hhx_b σ hσ y⟩,
    fun σ hσ y₁ y₂ ↦ convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ ((hv_d σ hσ y).deriv ▸ hv_d σ hσ y).hasDerivWithinAt)
      (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hvx_b σ hσ y) (mem_univ y₂) (mem_univ y₁)⟩

/-- Differentiated characteristic Duhamel formula for any classical compactly enclosed `C^1_b`
slab solution `u` enclosed in `K ⊆ U` (`IsOpen U`) with uniform `C^1` bounds on `K`. -/
theorem IsCompactlyEnclosedDiagSolOn.deriv_space_eq_charIntegral
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
    deriv (fun y ↦ u t y i) x =
      deriv (fun y ↦ u₀ y i) (diagCharFlow lam u i t₀ t₁ t x t₀) *
        Real.exp (∫ σ in t..t₀,
          deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t x σ)) +
      ∫ τ in t₀..t,
        deriv (fun z ↦ g τ z (u τ z) i) (diagCharFlow lam u i t₀ t₁ t x τ) *
          Real.exp (∫ σ in t..τ,
            deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t x σ)) := by
  -- Step 1: Handle the degenerate slab `t₀ = t₁` and extract uniform `C^1` characteristic data.
  rcases eq_or_lt_of_le hu.isClassicalDiagSolOn.le with rfl | ht₀₁
  · obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    simp only [diagCharFlow_self _ _ _ ht, integral_same, Real.exp_zero, mul_one, add_zero]
    exact congrArg (deriv · x) (funext fun y ↦ congrFun (hu.isClassicalDiagSolOn.init y) i)
  obtain ⟨Kv, hKv0, Kg, hKg0, hv_cont, hg_cont, hvx_cont, hhx_cont, hpt, hv_lip⟩ :=
    compactlyEnclosed_charSetup ht₀₁ hu hU hKU hmem hb i
  let vx : ℝ → ℝ → ℝ := fun σ y ↦ deriv (fun z ↦ lam σ z (u σ z) i) y
  let hx : ℝ → ℝ → ℝ := fun σ y ↦ deriv (fun z ↦ g σ z (u σ z) i) y
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁.le
  -- Step 2: Differentiate the characteristic flow in space via the Liouville–Jacobi formula.
  have hflow_deriv (y τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) :
      HasDerivAt (fun z ↦ diagCharFlow lam u i t₀ t₁ t z τ)
        (Real.exp (∫ σ in t..τ, vx σ (diagCharFlow lam u i t₀ t₁ t y σ))) y := by
    simpa only [diagCharFlow_def] using hasDerivAt_nonautFlow_space_scalar ht hτ hv_cont hvx_cont
      (fun s hs z ↦ (hpt s hs z).1) (fun s hs z ↦ (hpt s hs z).2.2.1) y
  have hu₀_deriv (z : ℝ) : HasDerivAt (fun y ↦ u₀ y i) (deriv (fun y ↦ u₀ y i) z) z := by
    simpa only [hu.isClassicalDiagSolOn.init] using
      hu.isClassicalDiagSolOn.hasDerivAt_space ht₀_mem z i
  -- Step 3: Differentiate the Duhamel source integral under the integral sign via uniform bounds.
  let Fp : ℝ → ℝ → ℝ := fun y τ ↦
    g τ (diagCharFlow lam u i t₀ t₁ t y τ) (u τ (diagCharFlow lam u i t₀ t₁ t y τ)) i
  let Fp' : ℝ → ℝ → ℝ := fun y τ ↦
    hx τ (diagCharFlow lam u i t₀ t₁ t y τ) *
      Real.exp (∫ σ in t..τ, vx σ (diagCharFlow lam u i t₀ t₁ t y σ))
  have hΦ_c (y : ℝ) : ContinuousOn (diagCharFlow lam u i t₀ t₁ t y) (Icc t₀ t₁) :=
    continuousOn_diagCharFlow ht hv_cont hv_lip y
  have hFp_int (y : ℝ) : IntervalIntegrable (Fp y) volume t₀ t :=
    ((hg_cont.comp (continuousOn_id.prodMk (hΦ_c y)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono
      (uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
  have hFp'_int : IntervalIntegrable (Fp' x) volume t₀ t := by
    have hvx_on : ContinuousOn (fun σ ↦ vx σ (diagCharFlow lam u i t₀ t₁ t x σ)) (Icc t₀ t₁) :=
      hvx_cont.comp (continuousOn_id.prodMk (hΦ_c x)) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' (a := t)
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁.le |>.mpr
        (hvx_on.integrableOn_Icc (μ := volume))) (by rwa [uIcc_of_le ht₀₁.le])
    exact (((hhx_cont.comp (continuousOn_id.prodMk (hΦ_c x)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
      (Real.continuous_exp.comp_continuousOn (by simpa only [uIcc_of_le ht₀₁.le] using hprim))).mono
      (uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
  have hsub_t₀t : Ι t₀ t ⊆ Icc t₀ t₁ := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀_mem ht)
  have h_bound : ∀ᵐ τ ∂volume, τ ∈ Ι t₀ t → ∀ y ∈ (univ : Set ℝ),
      ‖Fp' y τ‖ ≤ Kg * Real.exp (Kv * (t₁ - t₀)) := Eventually.of_forall fun τ hτ y _ ↦ by
    have hτ_mem := hsub_t₀t hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hpt τ hτ_mem _).2.2.2 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hKg0
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
      simpa only [Real.norm_eq_abs] using
        (hpt σ (uIcc_subset_Icc ht hτ_mem (uIoc_subset_uIcc hσ)) _).2.2.1).trans
      (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hτ_mem.1, ht.2], by linarith [hτ_mem.2, ht.1]⟩) hKv0)
  have hterm2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (bound := fun _ ↦ Kg * Real.exp (Kv * (t₁ - t₀))) univ_mem
    (Eventually.of_forall fun y ↦ (intervalIntegrable_iff.mp (hFp_int y)).aestronglyMeasurable)
    (hFp_int x) (intervalIntegrable_iff.mp hFp'_int).aestronglyMeasurable h_bound
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun τ hτ y _ ↦
      ((hpt τ (hsub_t₀t hτ) _).2.1).comp y (hflow_deriv y τ (hsub_t₀t hτ)))).2
  -- Step 4: Match the derivative of the characteristic Duhamel identity against `∂_x u_i(t, x)`.
  obtain ⟨_, hlam_cont_raw, hg_cont_raw, _, _, _⟩ := hasUniformDiagC1Bounds_iff.mp hb
  have hduhamel (y : ℝ) : u t y i = u₀ (diagCharFlow lam u i t₀ t₁ t y t₀) i +
      ∫ τ in t₀..t, Fp y τ := hu.isClassicalDiagSolOn.eq_u₀_add_charIntegral i
    ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hlam_cont_raw)
    ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hg_cont_raw)
    (fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using hv_lip s hs y₁ y₂) ht y
  exact (hu.isClassicalDiagSolOn.hasDerivAt_space ht x i).unique
    ((((hu₀_deriv _).comp x (hflow_deriv x t₀ ht₀_mem)).add hterm2).congr_of_eventuallyEq
      (Eventually.of_forall hduhamel))

/-- Forward-characteristic integrating-factor identity for `∂_x u_i` along
`γ(τ) := diagCharFlow lam u i t₀ t₁ t₀ x₀ τ`. -/
theorem IsCompactlyEnclosedDiagSolOn.deriv_space_along_charFlow
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x₀ : ℝ) (i : Fin n) :
    Real.exp (∫ σ in t₀..t,
        deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ σ)) *
      deriv (fun y ↦ u t y i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t) =
      deriv (fun y ↦ u₀ y i) x₀ +
        ∫ τ in t₀..t,
          Real.exp (∫ σ in t₀..τ,
            deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ σ)) *
          deriv (fun z ↦ g τ z (u τ z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ τ) := by
  -- Step 1: Handle the degenerate slab `t₀ = t₁` and establish the flow cocycle identity.
  rcases eq_or_lt_of_le hu.isClassicalDiagSolOn.le with rfl | ht₀₁
  · obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    simp only [diagCharFlow_self _ _ _ ht, integral_same, Real.exp_zero, one_mul, add_zero]
    exact congrArg (deriv · x₀) (funext fun y ↦ congrFun (hu.isClassicalDiagSolOn.init y) i)
  obtain ⟨_, _, _, _, hv_cont, _, hvx_cont, _, _, hv_lip⟩ :=
    compactlyEnclosed_charSetup ht₀₁ hu hU hKU hmem hb i
  let γ := diagCharFlow lam u i t₀ t₁ t₀ x₀
  let vx : ℝ → ℝ → ℝ := fun σ y ↦ deriv (fun z ↦ lam σ z (u σ z) i) y
  let hx : ℝ → ℝ → ℝ := fun σ y ↦ deriv (fun z ↦ g σ z (u σ z) i) y
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁.le
  have hcocycle (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) : diagCharFlow lam u i t₀ t₁ t (γ t) τ = γ τ := by
    simp only [γ, diagCharFlow_def]
    exact ODE.nonautFlow_comp ht₀_mem ht hτ hv_cont hv_lip x₀
  have hγ_cont : ContinuousOn γ (Icc t₀ t₁) :=
    continuousOn_diagCharFlow ht₀_mem hv_cont hv_lip x₀
  -- Step 2: Combine the forward integrating factor with the backward Liouville–Jacobi weight.
  have hvx_int (a b : ℝ) (ha : a ∈ Icc t₀ t₁) (hb' : b ∈ Icc t₀ t₁) :
      IntervalIntegrable (fun σ ↦ vx σ (γ σ)) volume a b :=
    ((hvx_cont.comp (continuousOn_id.prodMk hγ_cont) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mono
      (uIcc_subset_Icc ha hb')).intervalIntegrable
  have hexp_mul (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) :
      Real.exp (∫ σ in t₀..t, vx σ (γ σ)) *
        Real.exp (∫ σ in t..τ, vx σ (diagCharFlow lam u i t₀ t₁ t (γ t) σ)) =
      Real.exp (∫ σ in t₀..τ, vx σ (γ σ)) := by
    have hcongr : ∫ σ in t..τ, vx σ (diagCharFlow lam u i t₀ t₁ t (γ t) σ) =
        ∫ σ in t..τ, vx σ (γ σ) :=
      integral_congr fun σ hσ ↦ by rw [hcocycle σ (uIcc_subset_Icc ht hτ hσ)]
    rw [hcongr, ← Real.exp_add,
      integral_add_adjacent_intervals (hvx_int t₀ t ht₀_mem ht) (hvx_int t τ ht hτ)]
  have hinit : Real.exp (∫ σ in t₀..t, vx σ (γ σ)) *
      (deriv (fun y ↦ u₀ y i) (diagCharFlow lam u i t₀ t₁ t (γ t) t₀) *
        Real.exp (∫ σ in t..t₀, vx σ (diagCharFlow lam u i t₀ t₁ t (γ t) σ))) =
      deriv (fun y ↦ u₀ y i) x₀ := by
    rw [← mul_assoc, mul_comm (Real.exp _) (deriv (fun y ↦ u₀ y i) _), mul_assoc,
      hexp_mul t₀ ht₀_mem, integral_same, Real.exp_zero, mul_one, hcocycle t₀ ht₀_mem]
    dsimp only [γ]
    rw [diagCharFlow_self _ _ _ ht₀_mem]
  -- Step 3: Evaluate the differentiated Duhamel formula at `x = γ(t)` and simplify the integrand.
  rw [IsCompactlyEnclosedDiagSolOn.deriv_space_eq_charIntegral hu hU hKU hmem hb ht (γ t) i,
    mul_add, hinit, ← intervalIntegral.integral_const_mul]
  refine congrArg (deriv (fun y ↦ u₀ y i) x₀ + ·) (integral_congr fun τ hτ ↦ ?_)
  have hτ_mem := uIcc_subset_Icc ht₀_mem ht hτ
  calc Real.exp (∫ σ in t₀..t, vx σ (γ σ)) *
        (hx τ (diagCharFlow lam u i t₀ t₁ t (γ t) τ) *
          Real.exp (∫ σ in t..τ, vx σ (diagCharFlow lam u i t₀ t₁ t (γ t) σ)))
    _ = hx τ (diagCharFlow lam u i t₀ t₁ t (γ t) τ) * (Real.exp (∫ σ in t₀..t, vx σ (γ σ)) *
          Real.exp (∫ σ in t..τ, vx σ (diagCharFlow lam u i t₀ t₁ t (γ t) σ))) := by ring
    _ = Real.exp (∫ σ in t₀..τ, vx σ (γ σ)) * hx τ (γ τ) := by
        rw [hexp_mul τ hτ_mem, hcocycle τ hτ_mem, mul_comm]

/-- Forward-characteristic transport ODE for `τ ↦ ∂_x u_i(τ, γ(τ))` within `[t₀, t₁]`. -/
theorem IsCompactlyEnclosedDiagSolOn.hasDerivWithinAt_deriv_space_along_charFlow
    (hu : IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ t₁ u) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x₀ : ℝ) (i : Fin n) :
    HasDerivWithinAt
      (fun τ ↦ deriv (fun y ↦ u τ y i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ τ))
      (-deriv (fun z ↦ lam t z (u t z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t) *
          deriv (fun y ↦ u t y i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t) +
        deriv (fun z ↦ g t z (u t z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t)) (Icc t₀ t₁) t := by
  -- Step 1: Handle the degenerate slab `t₀ = t₁` and extend `vx ∘ γ`, `hx ∘ γ` continuously to `ℝ`.
  rcases eq_or_lt_of_le hu.isClassicalDiagSolOn.le with rfl | ht₀₁
  · obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
    rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
    simp [nhdsWithin]
  obtain ⟨_, _, _, _, hv_cont, _, hvx_cont, hhx_cont, _, hv_lip⟩ :=
    compactlyEnclosed_charSetup ht₀₁ hu hU hKU hmem hb i
  let γ := diagCharFlow lam u i t₀ t₁ t₀ x₀
  let vx : ℝ → ℝ → ℝ := fun σ y ↦ deriv (fun z ↦ lam σ z (u σ z) i) y
  let hx : ℝ → ℝ → ℝ := fun σ y ↦ deriv (fun z ↦ g σ z (u σ z) i) y
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁.le
  have hγ_cont : ContinuousOn γ (Icc t₀ t₁) :=
    continuousOn_diagCharFlow ht₀_mem hv_cont hv_lip x₀
  let v_ext : ℝ → ℝ := fun r ↦ vx (projIcc t₀ t₁ ht₀₁.le r) (γ (projIcc t₀ t₁ ht₀₁.le r))
  let h_ext : ℝ → ℝ := fun r ↦ hx (projIcc t₀ t₁ ht₀₁.le r) (γ (projIcc t₀ t₁ ht₀₁.le r))
  have hv_ext_c : Continuous v_ext :=
    (hvx_cont.comp (continuousOn_id.prodMk hγ_cont) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).comp_continuous
      (continuous_subtypeVal.comp (continuous_projIcc (h := ht₀₁.le)))
      fun r ↦ (projIcc t₀ t₁ ht₀₁.le r).property
  have hh_ext_c : Continuous h_ext :=
    (hhx_cont.comp (continuousOn_id.prodMk hγ_cont) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).comp_continuous
      (continuous_subtypeVal.comp (continuous_projIcc (h := ht₀₁.le)))
      fun r ↦ (projIcc t₀ t₁ ht₀₁.le r).property
  -- Step 2: Differentiate the primitives `V(τ) = ∫ v_ext` and `W(τ) = u₀'(x₀) + ∫ exp(V) h_ext`.
  let V : ℝ → ℝ := fun τ ↦ ∫ σ in t₀..τ, v_ext σ
  let W : ℝ → ℝ := fun τ ↦ deriv (fun y ↦ u₀ y i) x₀ + ∫ σ in t₀..τ, Real.exp (V σ) * h_ext σ
  have hV_deriv : HasDerivAt V (vx t (γ t)) t := by
    simpa only [v_ext, projIcc_of_mem ht₀₁.le ht] using
      (hv_ext_c.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hW_c : Continuous fun σ ↦ Real.exp (V σ) * h_ext σ :=
    (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hv_ext_c.intervalIntegrable a b) t₀)).mul
      hh_ext_c
  have hW_deriv : HasDerivAt W (Real.exp (V t) * hx t (γ t)) t := by
    simpa only [W, h_ext, projIcc_of_mem ht₀₁.le ht] using
      (hW_c.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add (deriv (fun y ↦ u₀ y i) x₀)
  -- Step 3: Match `∂_x u_i(τ, γ(τ)) = exp(-V(τ)) * W(τ)` on `[t₀, t₁]` and apply the product rule.
  have hV_eq (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) : V τ = ∫ σ in t₀..τ, vx σ (γ σ) :=
    integral_congr fun σ hσ ↦ by
      dsimp only [v_ext]
      rw [projIcc_of_mem ht₀₁.le (uIcc_subset_Icc ht₀_mem hτ hσ)]
  have hW_eq (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) :
      W τ = Real.exp (V τ) * deriv (fun y ↦ u τ y i) (γ τ) := by
    rw [hV_eq τ hτ,
      IsCompactlyEnclosedDiagSolOn.deriv_space_along_charFlow hu hU hKU hmem hb hτ x₀ i]
    refine congrArg (deriv (fun y ↦ u₀ y i) x₀ + ·) (integral_congr fun σ hσ ↦ ?_)
    have hσ_mem := uIcc_subset_Icc ht₀_mem hτ hσ
    dsimp only [h_ext]
    rw [hV_eq σ hσ_mem, projIcc_of_mem ht₀₁.le hσ_mem]
  have hEq (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) :
      deriv (fun y ↦ u τ y i) (γ τ) = Real.exp (-V τ) * W τ := by
    rw [hW_eq τ hτ, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine (((hV_deriv.neg.exp.mul hW_deriv).hasDerivWithinAt (s := Icc t₀ t₁)).congr hEq
    (hEq t ht)).congr_deriv ?_
  rw [hW_eq t ht]
  have hexp_c : Real.exp (-V t) * Real.exp (V t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-V t) * -vx t (γ t) * (Real.exp (V t) * deriv (fun y ↦ u t y i) (γ t)) +
        Real.exp (-V t) * (Real.exp (V t) * hx t (γ t))
    _ = (Real.exp (-V t) * Real.exp (V t)) * (-vx t (γ t) * deriv (fun y ↦ u t y i) (γ t)) +
        (Real.exp (-V t) * Real.exp (V t)) * hx t (γ t) := by ring
    _ = -vx t (γ t) * deriv (fun y ↦ u t y i) (γ t) + hx t (γ t) := by rw [hexp_c]; ring

/-- Classical-solution wrapper for `IsCompactlyEnclosedDiagSolOn.deriv_space_eq_charIntegral`
given `IsBoundedC1Slab` and enclosure in `K ⊆ U`. -/
theorem IsClassicalDiagSolOn.deriv_space_eq_charIntegral
    (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) (hbd : IsBoundedC1Slab u t₀ t₁)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
    deriv (fun y ↦ u t y i) x =
      deriv (fun y ↦ u₀ y i) (diagCharFlow lam u i t₀ t₁ t x t₀) *
        Real.exp (∫ σ in t..t₀,
          deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t x σ)) +
      ∫ τ in t₀..t,
        deriv (fun z ↦ g τ z (u τ z) i) (diagCharFlow lam u i t₀ t₁ t x τ) *
          Real.exp (∫ σ in t..τ,
            deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t x σ)) :=
  IsCompactlyEnclosedDiagSolOn.deriv_space_eq_charIntegral
    (isCompactlyEnclosedDiagSolOn_iff.mpr ⟨hu, hbd, K, hK, hKU, hmem⟩) hU hKU hmem hb ht x i

/-- Classical-solution wrapper for `IsCompactlyEnclosedDiagSolOn.deriv_space_along_charFlow`. -/
theorem IsClassicalDiagSolOn.deriv_space_along_charFlow
    (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) (hbd : IsBoundedC1Slab u t₀ t₁)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x₀ : ℝ) (i : Fin n) :
    Real.exp (∫ σ in t₀..t,
        deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ σ)) *
      deriv (fun y ↦ u t y i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t) =
      deriv (fun y ↦ u₀ y i) x₀ +
        ∫ τ in t₀..t,
          Real.exp (∫ σ in t₀..τ,
            deriv (fun z ↦ lam σ z (u σ z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ σ)) *
          deriv (fun z ↦ g τ z (u τ z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ τ) :=
  IsCompactlyEnclosedDiagSolOn.deriv_space_along_charFlow
    (isCompactlyEnclosedDiagSolOn_iff.mpr ⟨hu, hbd, K, hK, hKU, hmem⟩) hU hKU hmem hb ht x₀ i

/-- Classical-solution wrapper for
`IsCompactlyEnclosedDiagSolOn.hasDerivWithinAt_deriv_space_along_charFlow`. -/
theorem IsClassicalDiagSolOn.hasDerivWithinAt_deriv_space_along_charFlow
    (hu : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u) (hbd : IsBoundedC1Slab u t₀ t₁)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hmem : ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, u t x ∈ K)
    (hb : HasUniformDiagC1Bounds U K t₀ t₁ lam g Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x₀ : ℝ) (i : Fin n) :
    HasDerivWithinAt
      (fun τ ↦ deriv (fun y ↦ u τ y i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ τ))
      (-deriv (fun z ↦ lam t z (u t z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t) *
          deriv (fun y ↦ u t y i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t) +
        deriv (fun z ↦ g t z (u t z) i) (diagCharFlow lam u i t₀ t₁ t₀ x₀ t)) (Icc t₀ t₁) t :=
  IsCompactlyEnclosedDiagSolOn.hasDerivWithinAt_deriv_space_along_charFlow
    (isCompactlyEnclosedDiagSolOn_iff.mpr ⟨hu, hbd, K, hK, hKU, hmem⟩) hU hKU hmem hb ht x₀ i

end DifferentiatedDuhamel

end PaperLib.DiagonalHyperbolic
