/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Two-Dimensional Shell Elasticity Tensor, `C¹` Sobolev Multipliers, and First-Order PDE Rigidity

Foundational functional-analytic ingredients for linear and nonlinear thin elastic shells
parametrized by an immersion $\theta : \mathbb{R}^2 \to \mathbb{R}^3$ over a bounded open domain
$\Omega \subset \mathbb{R}^2$:

1. **`C¹` coefficient multiplication on `W^{1,2}(Ω)` and `W^{1,2}_0(Ω)`**: constructs the
   bounded linear multiplication operator `ParametricSurface.c1SMulW1pL` for a `C¹` function `ψ`
   on `Ω` with bounded value and derivative, and proves that it preserves `W^{1,2}_0(Ω)`.
2. **First-order linear PDE multiplier rigidity on `W^{1,2}_0(Ω)`**: proves
   `ParametricSurface.firstOrderLinearPDE_eq_zero_of_w1p0` via exponential multiplier integration by
   parts, showing that any $u \in (W^{1,2}_0(\Omega))^m$ solving $\partial_0 u = M_0 u$ with
   bounded measurable $M_0$ vanishes identically.
3. **Ellipticity of the 2D shell elasticity tensor (Ciarlet, Vol. III, Theorem 3.3-2)**: defines
   `ParametricSurface.shellElasticTensor`
   $$a^{\alpha\beta\sigma\tau}(y) = \frac{4\lambda\mu}{\lambda+2\mu} a^{\alpha\beta} a^{\sigma\tau}
     + 2\mu (a^{\alpha\sigma} a^{\beta\tau} + a^{\alpha\tau} a^{\beta\sigma})$$
   and proves uniform positive definiteness on symmetric $2 \times 2$ matrices over compact subsets
   of regular immersion points when $\lambda \ge 0$ and $\mu > 0$.

## Main declarations

* `ParametricSurface.lpMulBound`, `ParametricSurface.c1SMulW1pL`,
  `ParametricSurface.value_c1SMulW1pL_ae`, `ParametricSurface.w1pPartialDerivL_c1SMulW1pL_ae`,
  `ParametricSurface.c1SMulW1pL_mem_w1p0Submodule`,
  `ParametricSurface.firstOrderLinearPDE_eq_zero_of_w1p0`.
* `ParametricSurface.shellElasticTensor`, `ParametricSurface.shellElasticTensor_symm_eq`,
  `ParametricSurface.shellElasticTensor_pointwise_nonneg`,
  `ParametricSurface.shellElasticTensor_uniform_coercive`.

## References

* Trung Hieu Giang, *Existence and uniqueness results for a nonlinear Budiansky-Sanders shell
  model*, arXiv:2411.17405 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace ParametricSurface

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: `C¹` Coefficient Multiplication and `L∞` Multiplication on `L²` -/

section C1Multiplication

variable {Ω : Opens ℝ²}

private lemma memLp_lpMulBound (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set ℝ²)))
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |g x| ≤ M)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    MemLp (fun x ↦ g x * u x) 2 (volume.restrict (Ω : Set ℝ²)) := by
  refine MemLp.of_le ((Lp.memLp u).const_smul M) (hg_meas.smul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hgM] with x hx
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Bounded pointwise multiplication by an `L∞` (or bounded measurable) scalar function on
`L²(Ω)`. -/
def lpMulBound (g : ℝ² → ℝ) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set ℝ²)))
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |g x| ≤ M) :
    Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  let mkMul (u : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :=
    (memLp_lpMulBound g hg_meas hM hgM u).toLp (fun x ↦ g x * u x)
  LinearMap.mkContinuous
    { toFun := mkMul
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_lpMulBound g hg_meas hM hgM (u + v)).coeFn_toLp,
          (memLp_lpMulBound g hg_meas hM hgM u).coeFn_toLp,
          (memLp_lpMulBound g hg_meas hM hgM v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (mkMul u) (mkMul v)] with x h1 h2 h3 h4 h5
        change mkMul (u + v) x = (mkMul u + mkMul v) x
        dsimp only [mkMul] at h1 h2 h3 ⊢
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
        ring
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_lpMulBound g hg_meas hM hgM (c • u)).coeFn_toLp,
          (memLp_lpMulBound g hg_meas hM hgM u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (mkMul u)] with x h1 h2 h3 h4
        rw [RingHom.id_apply]
        change mkMul (c • u) x = (c • mkMul u) x
        dsimp only [mkMul] at h1 h2 ⊢
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    M
    fun u ↦ by
      refine (Lp.norm_le_norm_of_ae_le (f := mkMul u) (g := M • u) ?_).trans
        ((norm_smul_le M u).trans_eq (by rw [Real.norm_of_nonneg hM]))
      filter_upwards [(memLp_lpMulBound g hg_meas hM hgM u).coeFn_toLp,
        Lp.coeFn_smul (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := volume.restrict (Ω : Set ℝ²)) M u,
        hgM] with x h1 h2 hx
      change ‖mkMul u x‖ ≤ _
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

@[simp]
theorem lpMulBound_apply_ae (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set ℝ²)))
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |g x| ≤ M)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    lpMulBound g hg_meas hM hgM u =ᵐ[volume.restrict (Ω : Set ℝ²)] fun x ↦ g x * u x :=
  (memLp_lpMulBound g hg_meas hM hgM u).coeFn_toLp

private lemma memLp_c1_smul_value {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M) (u : W1p volume Ω 2) :
    MemLp (fun x ↦ ψ x • W1p.value u x) 2 (volume.restrict (Ω : Set ℝ²)) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_smul M)
    ((hψ.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).smul (Lp.aestronglyMeasurable _))
    ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hψM x hx) (abs_nonneg _)

private lemma memLp_c1_smul_fderiv {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    MemLp (fun x ↦ ψ x • (innerSL ℝ (W1p.gradient u x)) +
      (fderiv ℝ ψ x).smulRight (W1p.value u x)) 2 (volume.restrict (Ω : Set ℝ²)) := by
  have hcontD : ContinuousOn (fderiv ℝ ψ) (Ω : Set ℝ²) :=
    hψ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M)
      ((hψ.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).smul
        ((innerSL ℝ (E := ℝ²)).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hM, innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_right (hψM x hx) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_smul M)
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ² ℝ).aestronglyMeasurable_comp₂
        (hcontD.aestronglyMeasurable Ω.isOpen.measurableSet) (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp only [Pi.smul_apply, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
      Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hgradM x hx) (abs_nonneg _)

private def c1SMulW1pFun (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    W1p volume Ω 2 :=
  let D := (memLp_c1_smul_fderiv hψ hM hψM hgradM u).toLp _
  let G : Lp ℝ² 2 (volume.restrict (Ω : Set ℝ²)) :=
    ((InnerProductSpace.toDual ℝ ℝ²).symm.toContinuousLinearMap).compLp D
  W1p.mk ((memLp_c1_smul_value hψ hM hψM u).toLp _) G (by
    have hv := (memLp_c1_smul_value hψ hM hψM u).coeFn_toLp
    have hD := (memLp_c1_smul_fderiv hψ hM hψM hgradM u).coeFn_toLp
    have hG := ((InnerProductSpace.toDual ℝ ℝ²).symm.toContinuousLinearMap).coeFn_compLp D
    refine (((W1p.hasWeakFDerivOn u).contDiffOn_smul_of_ne_zero hψ one_ne_zero).congr_ae
      hv.symm).congr_ae_deriv ?_
    filter_upwards [hD, hG] with x hDx hGx
    rw [hGx]
    ext v
    have hinner : innerSL ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm (D x)) v = D x v := by
      rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
    change (ψ x • innerSL ℝ (W1p.gradient u x) + (fderiv ℝ ψ x).smulRight (W1p.value u x)) v =
      innerSL ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm (D x)) v
    rw [hinner, hDx])

private lemma value_c1SMulW1pFun (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    W1p.value (c1SMulW1pFun ψ hψ hM hψM hgradM u) =
      (memLp_c1_smul_value hψ hM hψM u).toLp _ :=
  W1p.value_mk _ _ _

private lemma gradient_c1SMulW1pFun (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    W1p.gradient (c1SMulW1pFun ψ hψ hM hψM hgradM u) =
      ((InnerProductSpace.toDual ℝ ℝ²).symm.toContinuousLinearMap).compLp
        ((memLp_c1_smul_fderiv hψ hM hψM hgradM u).toLp _) :=
  W1p.gradient_mk _ _ _

private lemma c1SMulW1pFun_add (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u v : W1p volume Ω 2) :
    c1SMulW1pFun ψ hψ hM hψM hgradM (u + v) =
      c1SMulW1pFun ψ hψ hM hψM hgradM u + c1SMulW1pFun ψ hψ hM hψM hgradM v := by
  refine W1p.ext_value ?_
  have hv_add : W1p.value (u + v) = W1p.value u + W1p.value v := map_add W1p.value u v
  rw [map_add, value_c1SMulW1pFun, value_c1SMulW1pFun, value_c1SMulW1pFun]
  refine Lp.ext ?_
  filter_upwards [(memLp_c1_smul_value hψ hM hψM (u + v)).coeFn_toLp,
    (memLp_c1_smul_value hψ hM hψM u).coeFn_toLp,
    (memLp_c1_smul_value hψ hM hψM v).coeFn_toLp,
    Lp.coeFn_add ((memLp_c1_smul_value hψ hM hψM u).toLp (fun x ↦ ψ x • W1p.value u x))
      ((memLp_c1_smul_value hψ hM hψM v).toLp (fun x ↦ ψ x • W1p.value v x)),
    Lp.coeFn_add (W1p.value u) (W1p.value v)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, hv_add, h5, Pi.add_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma c1SMulW1pFun_smul (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (c : ℝ) (u : W1p volume Ω 2) :
    c1SMulW1pFun ψ hψ hM hψM hgradM (c • u) =
      c • c1SMulW1pFun ψ hψ hM hψM hgradM u := by
  refine W1p.ext_value ?_
  have hv_smul : W1p.value (c • u) = c • W1p.value u := map_smul W1p.value c u
  rw [map_smul, value_c1SMulW1pFun, value_c1SMulW1pFun]
  refine Lp.ext ?_
  filter_upwards [(memLp_c1_smul_value hψ hM hψM (c • u)).coeFn_toLp,
    (memLp_c1_smul_value hψ hM hψM u).coeFn_toLp,
    Lp.coeFn_smul (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := volume.restrict (Ω : Set ℝ²)) c
      ((memLp_c1_smul_value hψ hM hψM u).toLp (fun x ↦ ψ x • W1p.value u x)),
    Lp.coeFn_smul (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := volume.restrict (Ω : Set ℝ²)) c
      (W1p.value u)] with x h1 h2 h3 h4
  have hv_x : W1p.value (c • u) x = c * W1p.value u x := by
    have := congrFun (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦
      (f : ℝ² → ℝ)) hv_smul) x
    rw [this, h4, Pi.smul_apply, smul_eq_mul]
  symm
  calc (c • (memLp_c1_smul_value hψ hM hψM u).toLp
          (fun x ↦ ψ x • W1p.value u x)) x
      = c * ((memLp_c1_smul_value hψ hM hψM u).toLp (fun x ↦ ψ x • W1p.value u x) x) := by
        rw [h3, Pi.smul_apply, smul_eq_mul]
    _ = c * (ψ x * W1p.value u x) := by rw [h2, smul_eq_mul]
    _ = ψ x * (c * W1p.value u x) := by ring
    _ = ψ x • W1p.value (c • u) x := by rw [hv_x, smul_eq_mul]
    _ = ((memLp_c1_smul_value hψ hM hψM (c • u)).toLp
          (fun x ↦ ψ x • W1p.value (c • u) x)) x := h1.symm

private lemma norm_c1SMulW1pFun_le (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    ‖c1SMulW1pFun ψ hψ hM hψM hgradM u‖ ≤ 2 * M * ‖u‖ := by
  have hle : ‖(c1SMulW1pFun ψ hψ hM hψM hgradM u : Sobolev1JetLp volume Ω 2)‖ ≤
      ‖(2 * M) • (u : Sobolev1JetLp volume Ω 2)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hae_val := (memLp_c1_smul_value hψ hM hψM u).coeFn_toLp
    have hae_der := (memLp_c1_smul_fderiv hψ hM hψM hgradM u).coeFn_toLp
    have hae_dual := ((InnerProductSpace.toDual ℝ ℝ²).symm.toContinuousLinearMap).coeFn_compLp
      ((memLp_c1_smul_fderiv hψ hM hψM hgradM u).toLp
        (fun x ↦ ψ x • innerSL ℝ (W1p.gradient u x) + (fderiv ℝ ψ x).smulRight (W1p.value u x)))
    have hae_smul := Lp.coeFn_smul (2 * M) (u : Sobolev1JetLp volume Ω 2)
    filter_upwards [W1p.norm_apply_sq_ae (c1SMulW1pFun ψ hψ hM hψM hgradM u),
      W1p.norm_apply_sq_ae u, hae_val, hae_der, hae_dual, hae_smul,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hsq hsq' hv hD hG hsmul hx
    have hv_eq : W1p.value (c1SMulW1pFun ψ hψ hM hψM hgradM u) x = ψ x • W1p.value u x := by
      rw [value_c1SMulW1pFun]; exact hv
    have hg_norm : ‖W1p.gradient (c1SMulW1pFun ψ hψ hM hψM hgradM u) x‖ ≤
        M * ‖W1p.gradient u x‖ + M * ‖W1p.value u x‖ := by
      have hGx : W1p.gradient (c1SMulW1pFun ψ hψ hM hψM hgradM u) x =
          (InnerProductSpace.toDual ℝ ℝ²).symm
            (ψ x • innerSL ℝ (W1p.gradient u x) + (fderiv ℝ ψ x).smulRight (W1p.value u x)) := by
        rw [gradient_c1SMulW1pFun, hG, hD]; rfl
      rw [hGx, LinearIsometryEquiv.norm_map]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
        exact mul_le_mul_of_nonneg_right (hψM x hx) (norm_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (hgradM x hx) (norm_nonneg (W1p.value u x))
    have hv_norm : ‖W1p.value (c1SMulW1pFun ψ hψ hM hψM hgradM u) x‖ ≤ M * ‖W1p.value u x‖ := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hψM x hx) (norm_nonneg _)
    have hv_sq : ‖W1p.value (c1SMulW1pFun ψ hψ hM hψM hgradM u) x‖ ^ 2 ≤
        (M * ‖W1p.value u x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    have hg_sq : ‖W1p.gradient (c1SMulW1pFun ψ hψ hM hψM hgradM u) x‖ ^ 2 ≤
        (M * ‖W1p.gradient u x‖ + M * ‖W1p.value u x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
    have h1 : ‖(c1SMulW1pFun ψ hψ hM hψM hgradM u : Sobolev1JetLp volume Ω 2) x‖ ^ 2 ≤
        (2 * M * ‖(u : Sobolev1JetLp volume Ω 2) x‖) ^ 2 := by
      calc ‖(c1SMulW1pFun ψ hψ hM hψM hgradM u : Sobolev1JetLp volume Ω 2) x‖ ^ 2
          = ‖W1p.value (c1SMulW1pFun ψ hψ hM hψM hgradM u) x‖ ^ 2 +
              ‖W1p.gradient (c1SMulW1pFun ψ hψ hM hψM hgradM u) x‖ ^ 2 := hsq
        _ ≤ (M * ‖W1p.value u x‖) ^ 2 +
              (M * ‖W1p.gradient u x‖ + M * ‖W1p.value u x‖) ^ 2 := add_le_add hv_sq hg_sq
        _ ≤ 4 * M ^ 2 * (‖W1p.value u x‖ ^ 2 + ‖W1p.gradient u x‖ ^ 2) := by
              nlinarith [sq_nonneg (M * (‖W1p.gradient u x‖ - ‖W1p.value u x‖)),
                sq_nonneg M, sq_nonneg ‖W1p.value u x‖]
        _ = 4 * M ^ 2 * ‖(u : Sobolev1JetLp volume Ω 2) x‖ ^ 2 := by rw [hsq']
        _ = (2 * M * ‖(u : Sobolev1JetLp volume Ω 2) x‖) ^ 2 := by ring
    have hBnn : (0 : ℝ) ≤ 2 * M * ‖(u : Sobolev1JetLp volume Ω 2) x‖ := by positivity
    have hfinal := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hBnn] at hfinal
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hfinal
  calc ‖c1SMulW1pFun ψ hψ hM hψM hgradM u‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp volume Ω 2)‖ := hle
    _ = 2 * M * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)]
        rfl

/-- Multiplication by a `C¹(Ω)` function `ψ` with `|ψ| ≤ M` and `‖Dψ‖ ≤ M` on `Ω`, as a
continuous linear operator `W^{1,2}(Ω) →L[ℝ] W^{1,2}(Ω)`. -/
def c1SMulW1pL (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
  LinearMap.mkContinuous
    { toFun := c1SMulW1pFun ψ hψ hM hψM hgradM
      map_add' := c1SMulW1pFun_add ψ hψ hM hψM hgradM
      map_smul' := fun c u ↦ by
        change c1SMulW1pFun ψ hψ hM hψM hgradM (c • u) = c • c1SMulW1pFun ψ hψ hM hψM hgradM u
        exact c1SMulW1pFun_smul ψ hψ hM hψM hgradM c u }
    (2 * M)
    (norm_c1SMulW1pFun_le ψ hψ hM hψM hgradM)

theorem value_c1SMulW1pL_ae {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    W1p.value (c1SMulW1pL ψ hψ hM hψM hgradM u) =ᵐ[volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψ x * W1p.value u x := by
  change W1p.value (c1SMulW1pFun ψ hψ hM hψM hgradM u) =ᵐ[_] _
  rw [value_c1SMulW1pFun]
  filter_upwards [(memLp_c1_smul_value hψ hM hψM u).coeFn_toLp] with x hx
  simpa only [smul_eq_mul] using hx

theorem w1pPartialDerivL_c1SMulW1pL_ae {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) (α : Fin 2) (u : W1p volume Ω 2) :
    w1pPartialDerivL α (c1SMulW1pL ψ hψ hM hψM hgradM u) =ᵐ[volume.restrict (Ω : Set ℝ²)]
      fun x ↦ ψ x * w1pPartialDerivL α u x +
        fderiv ℝ ψ x (EuclideanSpace.single α 1) * W1p.value u x := by
  let D := (memLp_c1_smul_fderiv hψ hM hψM hgradM u).toLp _
  filter_upwards [w1pPartialDerivL_apply_ae α (c1SMulW1pL ψ hψ hM hψM hgradM u),
    w1pPartialDerivL_apply_ae α u,
    ((InnerProductSpace.toDual ℝ ℝ²).symm.toContinuousLinearMap).coeFn_compLp D,
    (memLp_c1_smul_fderiv hψ hM hψM hgradM u).coeFn_toLp] with x hx1 hx2 hG hD
  have hgrad : W1p.gradient (c1SMulW1pL ψ hψ hM hψM hgradM u) x =
      (InnerProductSpace.toDual ℝ ℝ²).symm (D x) := by
    change W1p.gradient (c1SMulW1pFun ψ hψ hM hψM hgradM u) x = _
    rw [gradient_c1SMulW1pFun]
    exact hG
  rw [hx1, hgrad, InnerProductSpace.toDual_symm_apply, hD]
  simp [hx2, real_inner_comm]

/-- Multiplication by a bounded `C¹(Ω)` function with bounded derivative preserves
`W^{1,2}_0(Ω)`. -/
theorem c1SMulW1pL_mem_w1p0Submodule {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M)
    (hgradM : ∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) {u : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Ω 2) :
    c1SMulW1pL ψ hψ hM hψM hgradM u ∈ w1p0Submodule volume Ω 2 := by
  have hclosed : IsClosed {v : W1p volume Ω 2 |
      c1SMulW1pL ψ hψ hM hψM hgradM v ∈ w1p0Submodule volume Ω 2} :=
    (w1p0Submodule volume Ω 2).isClosed.preimage (c1SMulW1pL ψ hψ hM hψM hgradM).continuous
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
  have hcomp : IsCompact (tsupport (φ : ℝ² → ℝ)) := φ.hasCompactSupport
  have hsub : tsupport (φ : ℝ² → ℝ) ⊆ (Ω : Set ℝ²) := φ.tsupport_subset
  refine W1p.mem_w1p0Submodule_of_isCompact (by simp) hcomp hsub ?_
  filter_upwards [value_c1SMulW1pL_ae hψ hM hψM hgradM (W1p.ofTestFunctionₗ volume Ω 2 φ),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with x hx1 hx2 hxK
  rw [hx1, hx2, image_eq_zero_of_notMem_tsupport hxK, mul_zero]

end C1Multiplication

/-! ### Section 2: First-Order Linear PDE Multiplier Rigidity on `W^{1,2}_0(Ω)` -/

section FirstOrderRigidity

variable {Ω : Opens ℝ²}

private lemma expWeight_F_continuous
    (Mdw Mw : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    Continuous (fun z : W1p volume Ω 2 ↦
      ⟪Mdw (W1p.value z), W1p.value z⟫_ℝ + 2 * ⟪Mw (W1p.value z), w1pPartialDerivL 0 z⟫_ℝ) := by
  have hc1 : Continuous (fun z : W1p volume Ω 2 ↦ Mdw (W1p.value z)) :=
    Mdw.continuous.comp W1p.value.continuous
  have hc2 : Continuous (fun z : W1p volume Ω 2 ↦ Mw (W1p.value z)) :=
    Mw.continuous.comp W1p.value.continuous
  have hc3 : Continuous (fun z : W1p volume Ω 2 ↦ w1pPartialDerivL 0 z) :=
    (w1pPartialDerivL 0).continuous
  exact (Continuous.inner (𝕜 := ℝ) hc1 W1p.value.continuous).add
    (continuous_const.mul (Continuous.inner (𝕜 := ℝ) hc2 hc3))

private lemma expWeight_ibp_test (R K : ℝ) (φ : 𝓓(Ω, ℝ)) :
    let w : ℝ² → ℝ := fun x ↦ (R - x 0) * Real.exp (-2 * K * x 0)
    let dw : ℝ² → ℝ := fun x ↦ (-1 - 2 * K * (R - x 0)) * Real.exp (-2 * K * x 0)
    ∫ x in (Ω : Set ℝ²), (dw x * (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2 +
      2 * w x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x *
        w1pPartialDerivL 0 (W1p.ofTestFunctionₗ volume Ω 2 φ) x) = 0 := by
  intro w dw
  have hw_deriv : ∀ x : ℝ², fderiv ℝ w x (EuclideanSpace.single 0 1) = dw x := by
    intro x
    let p0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : HasFDerivAt (fun y : ℝ² ↦ R - p0 y) (-p0) x := by
      have hsub := (hasFDerivAt_const R x).sub (p0.hasFDerivAt (x := x))
      rw [zero_sub] at hsub
      exact hsub
    have h2 : HasFDerivAt (fun y : ℝ² ↦ Real.exp (-2 * K * p0 y))
        ((Real.exp (-2 * K * p0 x) * (-2 * K)) • p0) x := by
      have hlin : HasFDerivAt (fun y : ℝ² ↦ (-2 * K) * p0 y) ((-2 * K) • p0) x :=
        (p0.hasFDerivAt (x := x)).const_mul (-2 * K)
      have hcomp := (Real.hasDerivAt_exp (-2 * K * p0 x)).comp_hasFDerivAt x hlin
      rw [smul_smul] at hcomp
      exact hcomp
    have hprod := h1.mul h2
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) hprod.fderiv
    change fderiv ℝ w x (EuclideanSpace.single 0 1) = _ at hval
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, p0, PiLp.proj_apply,
      PiLp.single_apply, ↓reduceIte] at hval
    rw [hval]
    dsimp only [dw]
    ring
  have hw_cont : ContDiff ℝ ∞ w := by
    let p0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    exact (contDiff_const.sub p0.contDiff).mul
      (Real.contDiff_exp.comp (contDiff_const.mul p0.contDiff))
  let e0 : ℝ² := EuclideanSpace.single 0 1
  let ψ : 𝓓(Ω, ℝ) := ⟨fun x ↦ w x * φ x, hw_cont.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have hline_fderiv (η : 𝓓(Ω, ℝ)) (x : ℝ²) :
      (LineDeriv.lineDerivOp e0 η : 𝓓(Ω, ℝ)) x = fderiv ℝ (η : ℝ² → ℝ) x e0 :=
    TestFunction.lineDerivOp_apply_eq_fderiv η e0 x
  have hψ_deriv : ∀ x : ℝ², (LineDeriv.lineDerivOp e0 ψ : 𝓓(Ω, ℝ)) x =
      dw x * φ x + w x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x := by
    intro x
    rw [hline_fderiv ψ x, hline_fderiv φ x]
    have hd := (hw_cont.differentiable (by simp) x).hasFDerivAt.mul
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L e0) hd.fderiv
    change fderiv ℝ (w * (φ : ℝ² → ℝ)) x e0 = _
    rw [hval, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hw_deriv]
    ring
  have hibp_test : ∫ x, (LineDeriv.lineDerivOp e0 ψ : 𝓓(Ω, ℝ)) x * φ x =
      -∫ x, ψ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x := by
    have hweak := (hasWeakFDerivOn_testFunction (μ := volume) φ).hasWeakLineDerivOn e0
    have h1 := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hL : ∀ x, lineDeriv ℝ (ψ : ℝ² → ℝ) x e0 • φ x =
        (LineDeriv.lineDerivOp e0 ψ : 𝓓(Ω, ℝ)) x * φ x :=
      fun x ↦ by rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
    have hR : ∀ x, ψ x • innerSL ℝ (∇ (φ : ℝ² → ℝ) x) e0 =
        ψ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x := fun x ↦ by
      rw [smul_eq_mul, hline_fderiv φ x, innerSL_apply_apply]
      have h := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L e0)
        (toDual_gradient (f := (φ : ℝ² → ℝ)) (x := x))
      simpa only [InnerProductSpace.toDual_apply_apply] using congrArg (ψ x * ·) h
    simpa only [hL, hR] using h1
  have htest_zero : ∫ x, (dw x * (φ x) ^ 2 +
      2 * w x * φ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x) = 0 := by
    have hi1 : Integrable (fun x ↦ (LineDeriv.lineDerivOp e0 ψ : 𝓓(Ω, ℝ)) x * φ x) volume :=
      ((LineDeriv.lineDerivOp e0 ψ : 𝓓(Ω, ℝ)).contDiff.continuous.mul
        φ.contDiff.continuous).integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
    have hi2 : Integrable (fun x ↦ ψ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x) volume :=
      (ψ.contDiff.continuous.mul
        (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)).contDiff.continuous).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mul_right)
    have hsum_int : ∫ x, ((LineDeriv.lineDerivOp e0 ψ : 𝓓(Ω, ℝ)) x * φ x +
        ψ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x) = 0 := by
      rw [integral_add hi1 hi2, hibp_test, neg_add_cancel]
    refine (congrArg _ (funext fun x ↦ ?_)).trans hsum_int
    rw [hψ_deriv x]
    change dw x * φ x ^ 2 + 2 * w x * φ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x =
      (dw x * φ x + w x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x) * φ x +
        (w x * φ x) * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x
    ring
  have hae : (fun x ↦ dw x * (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2 +
      2 * w x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x *
        w1pPartialDerivL 0 (W1p.ofTestFunctionₗ volume Ω 2 φ) x) =ᵐ[
      volume.restrict (Ω : Set ℝ²)]
      fun x ↦ dw x * (φ x) ^ 2 + 2 * w x * φ x * (LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) x := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
      w1pPartialDerivL_apply_ae 0 (W1p.ofTestFunctionₗ volume Ω 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hv hg1 hg2
    rw [hv, hg1, W1p.gradient_ofTestFunctionₗ, hg2, hline_fderiv φ x]
    have hgrad : ⟪∇ (φ : ℝ² → ℝ) x, e0⟫_ℝ = fderiv ℝ (φ : ℝ² → ℝ) x e0 := by
      have h := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L e0)
        (toDual_gradient (f := (φ : ℝ² → ℝ)) (x := x))
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    rw [hgrad]
  rw [integral_congr_ae hae]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : ℝ² → ℝ) := fun hmem ↦ hx (φ.tsupport_subset hmem)
    simp [image_eq_zero_of_notMem_tsupport hnot]).trans htest_zero

private lemma expWeight_F_eval
    (Mdw Mw : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
    {w dw : ℝ² → ℝ}
    (hMdw_ae : ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)),
      Mdw f =ᵐ[volume.restrict (Ω : Set ℝ²)] fun x ↦ dw x * f x)
    (hMw_ae : ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)),
      Mw f =ᵐ[volume.restrict (Ω : Set ℝ²)] fun x ↦ w x * f x)
    (z : W1p volume Ω 2) :
    ⟪Mdw (W1p.value z), W1p.value z⟫_ℝ + 2 * ⟪Mw (W1p.value z), w1pPartialDerivL 0 z⟫_ℝ =
      ∫ x in (Ω : Set ℝ²), (dw x * (W1p.value z x) ^ 2 +
        2 * w x * W1p.value z x * w1pPartialDerivL 0 z x) := by
  have h1 : ⟪Mdw (W1p.value z), W1p.value z⟫_ℝ =
      ∫ x in (Ω : Set ℝ²), inner ℝ (Mdw (W1p.value z) x) (W1p.value z x) :=
    L2.inner_def (Mdw (W1p.value z)) (W1p.value z)
  have h2 : ⟪Mw (W1p.value z), w1pPartialDerivL 0 z⟫_ℝ =
      ∫ x in (Ω : Set ℝ²), inner ℝ (Mw (W1p.value z) x) (w1pPartialDerivL 0 z x) :=
    L2.inner_def (Mw (W1p.value z)) (w1pPartialDerivL 0 z)
  rw [h1, h2, ← integral_const_mul,
    ← integral_add (L2.integrable_inner (Mdw (W1p.value z)) (W1p.value z))
      ((L2.integrable_inner (Mw (W1p.value z)) (w1pPartialDerivL 0 z)).const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [hMdw_ae (W1p.value z), hMw_ae (W1p.value z)] with x hx1 hx2
  simp only [RCLike.inner_apply, conj_trivial, hx1, hx2]
  ring

private def expWeightTerm (R K : ℝ) (v : W1p volume Ω 2) (x : ℝ²) : ℝ :=
  ((-1 - 2 * K * (R - x 0)) * Real.exp (-2 * K * x 0)) *
      (W1p.value v x) ^ 2 +
    2 * ((R - x 0) * Real.exp (-2 * K * x 0)) *
      W1p.value v x * w1pPartialDerivL 0 v x

private lemma expWeight_ibp_w1p0 {R K : ℝ} (hRpos : 0 < R) (hΩR : (Ω : Set ℝ²) ⊆ Metric.ball 0 R)
    (v : W1p volume Ω 2) (hv : v ∈ w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set ℝ²), expWeightTerm R K v x = 0 := by
  let w : ℝ² → ℝ := fun x ↦ (R - x 0) * Real.exp (-2 * K * x 0)
  let dw : ℝ² → ℝ := fun x ↦ (-1 - 2 * K * (R - x 0)) * Real.exp (-2 * K * x 0)
  have hw_cont : Continuous w := by
    let p0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    exact (continuous_const.sub p0.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul p0.continuous))
  have hdw_cont : Continuous dw := by
    let p0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    exact (continuous_const.sub (continuous_const.mul (continuous_const.sub p0.continuous))).mul
      (Real.continuous_exp.comp (continuous_const.mul p0.continuous))
  have hx0_bound : ∀ x ∈ (Ω : Set ℝ²), |x 0| ≤ R := fun x hx ↦ by
    have hdist : dist x 0 ≤ R := (Metric.mem_ball.mp (hΩR hx)).le
    rw [dist_zero_right] at hdist
    exact (PiLp.norm_apply_le x 0).trans hdist
  let Cw : ℝ := (2 * R) * Real.exp (2 * |K| * R) + (1 + 4 * |K| * R) * Real.exp (2 * |K| * R)
  have hCw : 0 ≤ Cw := by positivity
  have hw_le : ∀ x ∈ (Ω : Set ℝ²), |w x| ≤ Cw := fun x hx ↦ by
    have hx0 := abs_le.mp (hx0_bound x hx)
    have h1 : |R - x 0| ≤ 2 * R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hk_le : -2 * K * x 0 ≤ 2 * |K| * R := by
      calc -2 * K * x 0 ≤ |-2 * K * x 0| := le_abs_self _
        _ = 2 * |K| * |x 0| := by rw [abs_mul, abs_mul]; norm_num
        _ ≤ 2 * |K| * R := mul_le_mul_of_nonneg_left (hx0_bound x hx) (by positivity)
    have h2 : Real.exp (-2 * K * x 0) ≤ Real.exp (2 * |K| * R) :=
      Real.exp_le_exp.mpr hk_le
    calc |w x| = |R - x 0| * Real.exp (-2 * K * x 0) := by
          rw [abs_mul, Real.abs_exp]
      _ ≤ (2 * R) * Real.exp (2 * |K| * R) :=
          mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
      _ ≤ Cw := le_add_of_nonneg_right (by positivity)
  have hdw_le : ∀ x ∈ (Ω : Set ℝ²), |dw x| ≤ Cw := fun x hx ↦ by
    have hx0 := abs_le.mp (hx0_bound x hx)
    have h1 : |-1 - 2 * K * (R - x 0)| ≤ 1 + 4 * |K| * R := by
      calc |-1 - 2 * K * (R - x 0)| = |(-1) + (-(2 * K * (R - x 0)))| := by ring_nf
        _ ≤ |-1| + |-(2 * K * (R - x 0))| := abs_add_le _ _
        _ = 1 + 2 * |K| * |R - x 0| := by
            rw [abs_neg (2 * K * (R - x 0)), abs_mul, abs_mul]; norm_num
        _ ≤ 1 + 2 * |K| * (2 * R) := by
            gcongr; exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = 1 + 4 * |K| * R := by ring
    have hk_le : -2 * K * x 0 ≤ 2 * |K| * R := by
      calc -2 * K * x 0 ≤ |-2 * K * x 0| := le_abs_self _
        _ = 2 * |K| * |x 0| := by rw [abs_mul, abs_mul]; norm_num
        _ ≤ 2 * |K| * R := mul_le_mul_of_nonneg_left (hx0_bound x hx) (by positivity)
    have h2 : Real.exp (-2 * K * x 0) ≤ Real.exp (2 * |K| * R) :=
      Real.exp_le_exp.mpr hk_le
    calc |dw x| = |-1 - 2 * K * (R - x 0)| * Real.exp (-2 * K * x 0) := by
          rw [abs_mul, Real.abs_exp]
      _ ≤ (1 + 4 * |K| * R) * Real.exp (2 * |K| * R) :=
          mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
      _ ≤ Cw := le_add_of_nonneg_left (by positivity)
  have hw_ae : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |w x| ≤ Cw :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono hw_le
  have hdw_ae : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |dw x| ≤ Cw :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono hdw_le
  obtain ⟨Mw, hMw⟩ : ∃ T : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)),
      T = lpMulBound w hw_cont.aestronglyMeasurable hCw hw_ae := ⟨_, rfl⟩
  obtain ⟨Mdw, hMdw⟩ : ∃ T : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)),
      T = lpMulBound dw hdw_cont.aestronglyMeasurable hCw hdw_ae := ⟨_, rfl⟩
  have hMw_ae (f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
      Mw f =ᵐ[volume.restrict (Ω : Set ℝ²)] fun x ↦ w x * f x := by
    rw [hMw]; exact lpMulBound_apply_ae w hw_cont.aestronglyMeasurable hCw hw_ae f
  have hMdw_ae (f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
      Mdw f =ᵐ[volume.restrict (Ω : Set ℝ²)] fun x ↦ dw x * f x := by
    rw [hMdw]; exact lpMulBound_apply_ae dw hdw_cont.aestronglyMeasurable hCw hdw_ae f
  dsimp only [expWeightTerm]
  rw [← expWeight_F_eval Mdw Mw hMdw_ae hMw_ae v]
  refine w1p0Submodule_subset_of_isClosed
    (isClosed_eq (expWeight_F_continuous Mdw Mw) continuous_const) (fun φ ↦ ?_) hv
  rw [mem_ofPred_eq, expWeight_F_eval Mdw Mw hMdw_ae hMw_ae]
  exact expWeight_ibp_test R K φ

private lemma expWeight_integrable {R K : ℝ} (hRpos : 0 < R)
    (hΩR : (Ω : Set ℝ²) ⊆ Metric.ball 0 R) (hK : 0 ≤ K) (v : W1p volume Ω 2) :
    Integrable (expWeightTerm R K v) (volume.restrict (Ω : Set ℝ²)) := by
  let w : ℝ² → ℝ := fun x ↦ (R - x 0) * Real.exp (-2 * K * x 0)
  let dw : ℝ² → ℝ := fun x ↦ (-1 - 2 * K * (R - x 0)) * Real.exp (-2 * K * x 0)
  have hx0_bound : ∀ x ∈ (Ω : Set ℝ²), |x 0| ≤ R := fun x hx ↦ by
    have hdist : dist x 0 ≤ R := (Metric.mem_ball.mp (hΩR hx)).le
    rw [dist_zero_right] at hdist
    exact (PiLp.norm_apply_le x 0).trans hdist
  have hR_le : ∀ x ∈ (Ω : Set ℝ²), |R - x 0| ≤ 2 * R := fun x hx ↦ by
    have := abs_le.mp (hx0_bound x hx); exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_le : ∀ x ∈ (Ω : Set ℝ²), Real.exp (-2 * K * x 0) ≤ Real.exp (2 * K * R) := fun x hx ↦ by
    have := abs_le.mp (hx0_bound x hx); exact Real.exp_le_exp.mpr (by nlinarith)
  have hdom1 : Integrable (fun x ↦
      ((1 + 4 * K * R) * Real.exp (2 * K * R)) *
        (W1p.value v x) ^ 2) (volume.restrict (Ω : Set ℝ²)) :=
    (((Lp.memLp (W1p.value v)).norm.integrable_sq).congr
      (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])).const_mul _
  have hdom2 : Integrable (fun x ↦
      (2 * (2 * R) * Real.exp (2 * K * R)) *
        (|W1p.value v x| * |w1pPartialDerivL 0 v x|)) (volume.restrict (Ω : Set ℝ²)) :=
    ((Lp.memLp (W1p.value v)).norm.integrable_mul
      (Lp.memLp (w1pPartialDerivL 0 v)).norm).const_mul _
  refine (hdom1.add hdom2).mono' ?_ ?_
  · have hw_cont : Continuous w := by
      let p0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
      exact (continuous_const.sub p0.continuous).mul
        (Real.continuous_exp.comp (continuous_const.mul p0.continuous))
    have hdw_cont : Continuous dw := by
      let p0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
      exact (continuous_const.sub (continuous_const.mul (continuous_const.sub p0.continuous))).mul
        (Real.continuous_exp.comp (continuous_const.mul p0.continuous))
    exact ((hdw_cont.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).pow 2)).add
      (((aestronglyMeasurable_const.mul hw_cont.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)))
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    have hx0 := abs_le.mp (hx0_bound x hxΩ)
    have h1 : |dw x * (W1p.value v x) ^ 2| ≤
        ((1 + 4 * K * R) * Real.exp (2 * K * R)) * (W1p.value v x) ^ 2 := by
      rw [abs_mul, abs_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc |dw x| = |-1 - 2 * K * (R - x 0)| * Real.exp (-2 * K * x 0) := by
            rw [abs_mul, Real.abs_exp]
        _ ≤ (1 + 4 * K * R) * Real.exp (2 * K * R) :=
            mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (hexp_le x hxΩ)
              (Real.exp_nonneg _) (by positivity)
    have h2 : |2 * w x * W1p.value v x * w1pPartialDerivL 0 v x| ≤
        (2 * (2 * R) * Real.exp (2 * K * R)) *
          (|W1p.value v x| * |w1pPartialDerivL 0 v x|) := by
      have habs : |2 * w x * W1p.value v x * w1pPartialDerivL 0 v x| =
          (2 * (|R - x 0| * Real.exp (-2 * K * x 0))) *
            (|W1p.value v x| * |w1pPartialDerivL 0 v x|) := by
        simp only [w, abs_mul, Real.abs_exp, Nat.abs_ofNat]; ring
      rw [habs]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hm := mul_le_mul (hR_le x hxΩ) (hexp_le x hxΩ) (Real.exp_nonneg _) (by positivity)
      linarith
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma expWeight_pointwise_nonpos {m : ℕ} {R K M x0 : ℝ} (hM : 0 ≤ M)
    (hK_ge : (m : ℝ) * M + 1 ≤ K) (hx0 : |x0| ≤ R)
    (A : Fin m → Fin m → ℝ) (hA : ∀ i j, |A i j| ≤ M) (U V : Fin m → ℝ)
    (hV : ∀ i, V i = ∑ j : Fin m, A i j * U j) :
    ∑ i : Fin m, (((-1 - 2 * K * (R - x0)) * Real.exp (-2 * K * x0)) * (U i) ^ 2 +
      2 * ((R - x0) * Real.exp (-2 * K * x0)) * U i * V i) ≤
      -Real.exp (-2 * K * R) * ∑ i : Fin m, (U i) ^ 2 := by
  let w : ℝ² → ℝ := fun x ↦ (R - x 0) * Real.exp (-2 * K * x 0)
  let dw : ℝ² → ℝ := fun x ↦ (-1 - 2 * K * (R - x 0)) * Real.exp (-2 * K * x 0)
  have hx0_bounds := abs_le.mp hx0
  have hRx : 0 ≤ R - x0 := by linarith
  have hK : 0 < K := by linarith [show (0 : ℝ) ≤ (m : ℝ) * M by positivity]
  have hexp_pos : 0 < Real.exp (-2 * K * x0) := Real.exp_pos _
  have hexp_ge : Real.exp (-2 * K * R) ≤ Real.exp (-2 * K * x0) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hquad : ∑ i : Fin m, ∑ j : Fin m, 2 * A i j * U i * U j ≤
      2 * (m : ℝ) * M * ∑ i : Fin m, (U i) ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin m, 2 * A i j * U i * U j
        ≤ ∑ i : Fin m, ∑ j : Fin m, M * ((U i) ^ 2 + (U j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : 2 * A i j * U i * U j ≤ 2 * |A i j| * |U i| * |U j| := by
            have habs : A i j * U i * U j ≤ |A i j * U i * U j| := le_abs_self _
            rw [abs_mul, abs_mul] at habs
            linarith
          have h2 : |A i j| * (2 * |U i| * |U j|) ≤ M * ((U i) ^ 2 + (U j) ^ 2) := by
            have hsq : 2 * |U i| * |U j| ≤ (U i) ^ 2 + (U j) ^ 2 := by
              nlinarith [sq_nonneg (|U i| - |U j|), sq_abs (U i), sq_abs (U j)]
            exact mul_le_mul (hA i j) hsq (by positivity) hM
          linarith
      _ = 2 * (m : ℝ) * M * ∑ i : Fin m, (U i) ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          ring
  have hexpand : ∑ i : Fin m, (((-1 - 2 * K * (R - x0)) * Real.exp (-2 * K * x0)) * (U i) ^ 2 +
      2 * ((R - x0) * Real.exp (-2 * K * x0)) * U i * V i) =
      Real.exp (-2 * K * x0) * (-(∑ i : Fin m, (U i) ^ 2) +
        (R - x0) * (-2 * K * (∑ i : Fin m, (U i) ^ 2) +
          ∑ i : Fin m, ∑ j : Fin m, 2 * A i j * U i * U j)) := by
    have hsum_ij : ∑ i : Fin m, 2 * ((R - x0) * Real.exp (-2 * K * x0)) * U i * V i =
        ((R - x0) * Real.exp (-2 * K * x0)) *
          ∑ i : Fin m, ∑ j : Fin m, 2 * A i j * U i * U j := by
      simp_rw [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_add_distrib, hsum_ij, ← Finset.mul_sum]
    ring
  calc ∑ i : Fin m, (((-1 - 2 * K * (R - x0)) * Real.exp (-2 * K * x0)) * (U i) ^ 2 +
        2 * ((R - x0) * Real.exp (-2 * K * x0)) * U i * V i)
      = Real.exp (-2 * K * x0) * (-(∑ i : Fin m, (U i) ^ 2) +
          (R - x0) * (-2 * K * (∑ i : Fin m, (U i) ^ 2) +
            ∑ i : Fin m, ∑ j : Fin m, 2 * A i j * U i * U j)) := hexpand
    _ ≤ Real.exp (-2 * K * x0) * (-(∑ i : Fin m, (U i) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hexp_pos.le
        have hsum_nonneg : 0 ≤ ∑ i : Fin m, (U i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hbracket : -2 * K * (∑ i : Fin m, (U i) ^ 2) +
            ∑ i : Fin m, ∑ j : Fin m, 2 * A i j * U i * U j ≤ 0 := by
          nlinarith
        nlinarith
    _ ≤ -Real.exp (-2 * K * R) * ∑ i : Fin m, (U i) ^ 2 := by
        have hsum_nonneg : 0 ≤ ∑ i : Fin m, (U i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith

private lemma firstOrderLinearPDE_ae {m : ℕ}
    (A : Fin m → Fin m → ℝ² → ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (A i j) (volume.restrict (Ω : Set ℝ²)))
    {M : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ i j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |A i j x| ≤ M)
    (u : Fin m → W1p0 volume Ω 2)
    (hpde : ∀ i : Fin m,
      w1pPartialDerivL 0 (u i : W1p volume Ω 2) =
        ∑ j : Fin m,
          lpMulBound (A i j) (hA_meas i j) hM (hAM i j)
            (W1p.value (u j : W1p volume Ω 2))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²),
      x ∈ (Ω : Set ℝ²) ∧
      (∀ i j, |A i j x| ≤ M) ∧
      (∀ i, w1pPartialDerivL 0 (u i : W1p volume Ω 2) x =
        ∑ j : Fin m, A i j x * W1p.value (u j : W1p volume Ω 2) x) := by
  refine (ae_restrict_mem Ω.isOpen.measurableSet).and
    ((ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hAM i j).and ?_)
  refine ae_all_iff.2 fun i ↦ ?_
  have hpde_i := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦ (f : ℝ² → ℝ)) (hpde i)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin m ↦ lpMulBound (A i j) (hA_meas i j) hM (hAM i j)
        (W1p.value (u j : W1p volume Ω 2))),
    ae_all_iff.2 fun j ↦ lpMulBound_apply_ae (A i j) (hA_meas i j) hM (hAM i j)
      (W1p.value (u j : W1p volume Ω 2))] with x hsum_x hmul_x
  rw [congrFun hpde_i x, hsum_x]
  exact Finset.sum_congr rfl fun j _ ↦ hmul_x j

private lemma l2_sum_sq_eq_zero {m : ℕ}
    (f : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
    (h : ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, (f i x) ^ 2 = 0) :
    ∀ i : Fin m, f i = 0 := by
  have hint_sq : Integrable (fun x ↦ ∑ i : Fin m, (f i x) ^ 2)
      (volume.restrict (Ω : Set ℝ²)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((Lp.memLp (f i)).norm.integrable_sq).congr
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hae_sum_zero := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hint_sq).mp h
  intro i
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hae_sum_zero] with x hx
  have hle_i : (f i x) ^ 2 ≤ ∑ j : Fin m, (f j x) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin m ↦ (f j x) ^ 2)
      (fun j _ ↦ sq_nonneg (f j x)) (Finset.mem_univ i)
  rw [hx] at hle_i
  exact sq_eq_zero_iff.mp (le_antisymm hle_i (sq_nonneg _))

private lemma expWeight_l2_system_eq_zero {m : ℕ} {R K : ℝ}
    (U : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
    (F : Fin m → ℝ² → ℝ)
    (hint : ∀ i : Fin m, Integrable (F i) (volume.restrict (Ω : Set ℝ²)))
    (hibp : ∀ i : Fin m, ∫ x in (Ω : Set ℝ²), F i x = 0)
    (hnonpos : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²),
      ∑ i : Fin m, F i x ≤ -Real.exp (-2 * K * R) * ∑ i : Fin m, (U i x) ^ 2) :
    ∀ i : Fin m, U i = 0 := by
  have hsum_int : ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, F i x = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
    exact Finset.sum_eq_zero fun i _ ↦ hibp i
  have hint_sq : Integrable (fun x ↦ ∑ i : Fin m, (U i x) ^ 2)
      (volume.restrict (Ω : Set ℝ²)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((Lp.memLp (U i)).norm.integrable_sq).congr
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hint_lhs : Integrable (fun x ↦ ∑ i : Fin m, F i x)
      (volume.restrict (Ω : Set ℝ²)) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint i
  have hle_int := integral_mono_ae hint_lhs (hint_sq.const_mul (-Real.exp (-2 * K * R))) hnonpos
  have hle_zero : (0 : ℝ) ≤ -Real.exp (-2 * K * R) *
      ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, (U i x) ^ 2 := by
    calc (0 : ℝ) = ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, F i x := hsum_int.symm
      _ ≤ ∫ x in (Ω : Set ℝ²), -Real.exp (-2 * K * R) * ∑ i : Fin m, (U i x) ^ 2 := hle_int
      _ = -Real.exp (-2 * K * R) * ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, (U i x) ^ 2 :=
          integral_const_mul _ _
  have hpos_exp : 0 < Real.exp (-2 * K * R) := Real.exp_pos _
  have hint_sq_nonneg : 0 ≤ ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, (U i x) ^ 2 :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hint_sq_zero : ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, (U i x) ^ 2 = 0 := by
    have hmul_nonpos : Real.exp (-2 * K * R) *
        ∫ x in (Ω : Set ℝ²), ∑ i : Fin m, (U i x) ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul_nonpos hpos_exp) hint_sq_nonneg
  exact l2_sum_sq_eq_zero U hint_sq_zero

private lemma firstOrderLinearPDE_expWeight_nonpos {m : ℕ} {R M K : ℝ}
    (hΩR : (Ω : Set ℝ²) ⊆ Metric.ball 0 R)
    (A : Fin m → Fin m → ℝ² → ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (A i j) (volume.restrict (Ω : Set ℝ²)))
    (hM : 0 ≤ M) (hK : (m : ℝ) * M + 1 ≤ K)
    (hAM : ∀ i j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |A i j x| ≤ M)
    (u : Fin m → W1p0 volume Ω 2)
    (hpde : ∀ i : Fin m,
      w1pPartialDerivL 0 (u i : W1p volume Ω 2) =
        ∑ j : Fin m,
          lpMulBound (A i j) (hA_meas i j) hM (hAM i j)
            (W1p.value (u j : W1p volume Ω 2))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²),
      ∑ i : Fin m, expWeightTerm R K (u i : W1p volume Ω 2) x ≤
      -Real.exp (-2 * K * R) * ∑ i : Fin m, (W1p.value (u i : W1p volume Ω 2) x) ^ 2 := by
  have hx0_bound : ∀ x ∈ (Ω : Set ℝ²), |x 0| ≤ R := fun x hx ↦ by
    have hdist : dist x 0 ≤ R := (Metric.mem_ball.mp (hΩR hx)).le
    rw [dist_zero_right] at hdist
    exact (PiLp.norm_apply_le x 0).trans hdist
  have hae_pde := firstOrderLinearPDE_ae A hA_meas hM hAM u hpde
  refine hae_pde.mono fun x h ↦ ?_
  dsimp only [expWeightTerm]
  exact expWeight_pointwise_nonpos hM hK (hx0_bound x h.1) (fun i j ↦ A i j x) h.2.1
    (fun i ↦ W1p.value (u i : W1p volume Ω 2) x)
    (fun i ↦ w1pPartialDerivL 0 (u i : W1p volume Ω 2) x) h.2.2

private lemma w1p0_eq_zero_of_value_eq_zero {w : W1p0 volume Ω 2}
    (h : W1p.value (w : W1p volume Ω 2) = 0) : w = 0 := by
  apply Subtype.ext
  apply W1p.ext_value
  rw [h]
  change (0 : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) = W1p.value (0 : W1p volume Ω 2)
  rw [map_zero]

/-- **Exponential multiplier rigidity for first-order linear systems on `W^{1,2}_0(Ω)`**: on any
bounded open set `Ω ⊆ ℝ²`, if `u : Fin m → W1p0 volume Ω 2` satisfies
`∂₀ u_i = ∑_j A_{ij} u_j` in `L²(Ω)` with bounded measurable coefficients `|A_{ij}| ≤ M`, then
`u = 0`. -/
theorem firstOrderLinearPDE_eq_zero_of_w1p0 (hb : IsBounded (Ω : Set ℝ²)) {m : ℕ}
    (A : Fin m → Fin m → ℝ² → ℝ)
    (hA_meas : ∀ i j, AEStronglyMeasurable (A i j) (volume.restrict (Ω : Set ℝ²)))
    {M : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ i j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |A i j x| ≤ M)
    (u : Fin m → W1p0 volume Ω 2)
    (hpde : ∀ i : Fin m,
      w1pPartialDerivL 0 (u i : W1p volume Ω 2) =
        ∑ j : Fin m,
          lpMulBound (A i j) (hA_meas i j) hM (hAM i j)
            (W1p.value (u j : W1p volume Ω 2))) :
    u = 0 := by
  obtain ⟨R, hRpos, hΩR⟩ := hb.subset_ball_lt 0 0
  obtain ⟨K, hK_eq⟩ : ∃ K : ℝ, K = (m : ℝ) * M + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hK_eq]; positivity
  have hnonpos := firstOrderLinearPDE_expWeight_nonpos hΩR A hA_meas hM hK_eq.ge hAM u hpde
  have hval_zero := expWeight_l2_system_eq_zero (R := R) (K := K)
    (fun i ↦ W1p.value (u i : W1p volume Ω 2))
    (fun i ↦ expWeightTerm R K (u i : W1p volume Ω 2))
    (fun i ↦ expWeight_integrable hRpos hΩR hK.le (u i : W1p volume Ω 2))
    (fun i ↦ expWeight_ibp_w1p0 hRpos hΩR (u i) (u i).property)
    hnonpos
  exact funext fun i ↦ w1p0_eq_zero_of_value_eq_zero (hval_zero i)

end FirstOrderRigidity

/-! ### Section 3: Two-Dimensional Shell Elasticity Tensor Ellipticity (Ciarlet Theorem 3.3-2) -/

/-- The contravariant components of the two-dimensional isotropic shell elasticity tensor
`a^{αβστ}(p) = (4 λ μ / (λ + 2 μ)) I^{αβ}(p) I^{στ}(p) +
  2 μ (I^{ασ}(p) I^{βτ}(p) + I^{ατ}(p) I^{βσ}(p))`. -/
@[expose] def shellElasticTensor (θ : ℝ² → ℝ³) (lam mu : ℝ) (p : ℝ²) (α β σ τ : Fin 2) : ℝ :=
  (4 * lam * mu / (lam + 2 * mu)) * invFirstFundForm θ p α β * invFirstFundForm θ p σ τ +
    2 * mu * (invFirstFundForm θ p α σ * invFirstFundForm θ p β τ +
      invFirstFundForm θ p α τ * invFirstFundForm θ p β σ)

theorem shellElasticTensor_def (θ : ℝ² → ℝ³) (lam mu : ℝ) (p : ℝ²) (α β σ τ : Fin 2) :
    shellElasticTensor θ lam mu p α β σ τ =
      (4 * lam * mu / (lam + 2 * mu)) * invFirstFundForm θ p α β * invFirstFundForm θ p σ τ +
        2 * mu * (invFirstFundForm θ p α σ * invFirstFundForm θ p β τ +
          invFirstFundForm θ p α τ * invFirstFundForm θ p β σ) := rfl

/-- Exact trace-Frobenius decomposition of the shell elasticity quadratic form on symmetric
`2 × 2` matrices `T`:
`∑_{α,β,σ,τ} a^{αβστ}(p) T_{στ} T_{αβ} =
  (4 λ μ / (λ + 2 μ)) (tr(I⁻¹(p) T))² + 4 μ tr((I⁻¹(p) T)²)`. -/
theorem shellElasticTensor_symm_eq (θ : ℝ² → ℝ³) (lam mu : ℝ) (p : ℝ²)
    {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.IsSymm) :
    ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      shellElasticTensor θ lam mu p α β σ τ * T σ τ * T α β =
      (4 * lam * mu / (lam + 2 * mu)) * (Matrix.trace (invFirstFundForm θ p * T)) ^ 2 +
        4 * mu * Matrix.trace ((invFirstFundForm θ p * T) * (invFirstFundForm θ p * T)) := by
  have hI : (invFirstFundForm θ p).IsSymm := invFirstFundForm_isSymm θ p
  have hIsym : ∀ i j, invFirstFundForm θ p i j = invFirstFundForm θ p j i :=
    fun i j ↦ congrFun (congrFun hI j) i
  have hTsym : ∀ i j, T i j = T j i := fun i j ↦ congrFun (congrFun hT j) i
  simp only [shellElasticTensor_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    hIsym, hTsym]
  ring

/-- Pointwise nonnegativity of the shell elasticity quadratic form for `λ ≥ 0` and `μ > 0`. -/
theorem shellElasticTensor_pointwise_nonneg (θ : ℝ² → ℝ³) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (p : ℝ²)
    {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.IsSymm) :
    0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      shellElasticTensor θ lam mu p α β σ τ * T σ τ * T α β := by
  rw [shellElasticTensor_symm_eq θ lam mu p hT]
  have hcoeff : 0 ≤ 4 * lam * mu / (lam + 2 * mu) := by positivity
  have hI : (invFirstFundForm θ p).IsSymm := invFirstFundForm_isSymm θ p
  have hIsym : ∀ i j, invFirstFundForm θ p i j = invFirstFundForm θ p j i :=
    fun i j ↦ congrFun (congrFun hI j) i
  have hTsym : ∀ i j, T i j = T j i := fun i j ↦ congrFun (congrFun hT j) i
  have htr2 : 0 ≤ Matrix.trace ((invFirstFundForm θ p * T) * (invFirstFundForm θ p * T)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hIsym, hTsym]
    set a := invFirstFundForm θ p 0 0
    set b := invFirstFundForm θ p 0 1
    set c := invFirstFundForm θ p 1 1
    set x := T 0 0
    set y := T 0 1
    set z := T 1 1
    have hid : (a * x + b * y) * (a * x + b * y) + (a * y + b * z) * (b * x + c * y) +
        ((b * x + c * y) * (a * y + b * z) + (b * y + c * z) * (b * y + c * z)) =
        (a * x + b * y) ^ 2 + (b * y + c * z) ^ 2 + 2 * (a * y + b * z) * (b * x + c * y) := by
      ring
    have hpsd := (firstFundForm_posSemidef θ p).inv
    have ha0 : 0 ≤ a := by
      dsimp only [a]; rw [invFirstFundForm_def]; exact hpsd.diag_nonneg
    have hc0 : 0 ≤ c := by
      dsimp only [c]; rw [invFirstFundForm_def]; exact hpsd.diag_nonneg
    have hdet : 0 ≤ a * c - b ^ 2 := by
      have hd := hpsd.det_nonneg
      simp only [Matrix.det_fin_two] at hd
      have hsym10 : (firstFundForm θ p)⁻¹ 1 0 = (firstFundForm θ p)⁻¹ 0 1 := by
        simpa only [invFirstFundForm_def] using hIsym 1 0
      rw [hsym10] at hd
      dsimp only [a, b, c]
      rw [invFirstFundForm_def]
      linarith
    rw [hid]
    rcases eq_or_ne a 0 with ha | ha
    · rw [ha] at hdet ⊢
      have hb0 : b = 0 := by nlinarith
      rw [hb0]
      nlinarith [sq_nonneg (c * z)]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hsq_id : a ^ 2 * ((a * x + b * y) ^ 2 + (b * y + c * z) ^ 2 +
          2 * (a * y + b * z) * (b * x + c * y)) =
          (a ^ 2 * x + 2 * a * b * y + b ^ 2 * z) ^ 2 +
            2 * (a * c - b ^ 2) * (a * y + b * z) ^ 2 +
            (a * c - b ^ 2) ^ 2 * z ^ 2 := by ring
      have hnonneg : 0 ≤ a ^ 2 * ((a * x + b * y) ^ 2 + (b * y + c * z) ^ 2 +
          2 * (a * y + b * z) * (b * x + c * y)) := by
        rw [hsq_id]
        nlinarith [sq_nonneg (a ^ 2 * x + 2 * a * b * y + b ^ 2 * z),
          sq_nonneg (a * y + b * z), sq_nonneg ((a * c - b ^ 2) * z)]
      exact nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos ha_pos)
  nlinarith [sq_nonneg (Matrix.trace (invFirstFundForm θ p * T))]

private lemma shellElastic_poly_bound {i00 i01 i11 x y z : ℝ}
    (hi00 : 0 ≤ i00) (hi11 : 0 ≤ i11) (hd : 0 < i00 * i11 - i01 ^ 2) :
    (i00 * i11 - i01 ^ 2) ^ 4 * (x ^ 2 + 2 * y ^ 2 + z ^ 2) ≤
      4 * (i00 + i11) ^ 6 * ((i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
        2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y)) := by
  let d := i00 * i11 - i01 ^ 2
  let tr := i00 + i11
  let u₁ := i11 * x - i01 * y
  let v₁ := i00 * z - i01 * y
  let u₂ := i11 * y - i01 * z
  let v₂ := i00 * y - i01 * x
  let Q := u₁ ^ 2 + v₁ ^ 2 + 2 * u₂ * v₂
  have hi00i11 : 0 < i00 * i11 := by
    have : 0 ≤ i01 ^ 2 := sq_nonneg i01
    linarith
  have hi00_pos : 0 < i00 := pos_of_mul_pos_left hi00i11 hi11
  have hi11_pos : 0 < i11 := pos_of_mul_pos_right hi00i11 hi00
  have hQ_id1 : i11 ^ 2 * Q = (i11 * u₁ - i01 * u₂) ^ 2 + 2 * d * u₂ ^ 2 + d ^ 2 * z ^ 2 := by
    dsimp only [Q, u₁, v₁, u₂, v₂, d]; ring
  have hQ_nonneg : 0 ≤ Q := by
    have hnonneg : 0 ≤ i11 ^ 2 * Q := by
      rw [hQ_id1]
      nlinarith [sq_nonneg (i11 * u₁ - i01 * u₂), sq_nonneg u₂, sq_nonneg (d * z)]
    exact nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos hi11_pos)
  have hQ_tr : tr ^ 2 * Q = (i11 * u₁ - i01 * u₂) ^ 2 + (i00 * v₁ - i01 * v₂) ^ 2 +
      d ^ 2 * (x ^ 2 + z ^ 2) + 2 * d * (u₂ ^ 2 + v₂ ^ 2) + 2 * i00 * i11 * Q := by
    dsimp only [tr, Q, u₁, v₁, u₂, v₂, d]; ring
  let cx := i00 * i11 ^ 3 + d * i01 ^ 2
  let cz := i11 * i00 ^ 3 + d * i01 ^ 2
  have hcx_pos : 0 < cx := by
    have h1 : 0 < i00 * i11 ^ 3 := by positivity
    have h2 : 0 ≤ d * i01 ^ 2 := by positivity
    dsimp only [cx]; linarith
  have hcz_pos : 0 < cz := by
    have h1 : 0 < i11 * i00 ^ 3 := by positivity
    have h2 : 0 ≤ d * i01 ^ 2 := by positivity
    dsimp only [cz]; linarith
  have hcx_le : cx ≤ i00 * i11 * tr ^ 2 := by
    have hid : i00 * i11 * tr ^ 2 - cx =
        i00 * i11 * (i00 ^ 2 + i00 * i11 + d) + i01 ^ 4 := by
      dsimp only [tr, cx, d]; ring
    have : 0 ≤ i00 * i11 * (i00 ^ 2 + i00 * i11 + d) + i01 ^ 4 := by positivity
    linarith
  have hcz_le : cz ≤ i00 * i11 * tr ^ 2 := by
    have hid : i00 * i11 * tr ^ 2 - cz =
        i00 * i11 * (i11 ^ 2 + i00 * i11 + d) + i01 ^ 4 := by
      dsimp only [tr, cz, d]; ring
    have : 0 ≤ i00 * i11 * (i11 ^ 2 + i00 * i11 + d) + i01 ^ 4 := by positivity
    linarith
  have hy_x : d ^ 3 * y ^ 2 ≤ tr ^ 2 * (i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) := by
    have hmir : cx * (i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) =
        (cx * x - i00 * i01 * (i11 ^ 2 + d) * y) ^ 2 + d ^ 3 * i00 * i11 * y ^ 2 := by
      dsimp only [cx, u₁, v₂, d]; ring
    have h1 : d ^ 3 * i00 * i11 * y ^ 2 ≤ cx * (i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) := by
      nlinarith [sq_nonneg (cx * x - i00 * i01 * (i11 ^ 2 + d) * y)]
    have h2 : cx * (i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) ≤
        (i00 * i11 * tr ^ 2) * (i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) :=
      mul_le_mul_of_nonneg_right hcx_le (by positivity)
    have h3 : (i00 * i11) * (d ^ 3 * y ^ 2) ≤
        (i00 * i11) * (tr ^ 2 * (i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2)) := by linarith
    exact le_of_mul_le_mul_left h3 hi00i11
  have hy_z : d ^ 3 * y ^ 2 ≤ tr ^ 2 * (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2) := by
    have hmir : cz * (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2) =
        (cz * z - i11 * i01 * (i00 ^ 2 + d) * y) ^ 2 + d ^ 3 * i00 * i11 * y ^ 2 := by
      dsimp only [cz, v₁, u₂, d]; ring
    have h1 : d ^ 3 * i00 * i11 * y ^ 2 ≤ cz * (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2) := by
      nlinarith [sq_nonneg (cz * z - i11 * i01 * (i00 ^ 2 + d) * y)]
    have h2 : cz * (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2) ≤
        (i00 * i11 * tr ^ 2) * (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2) :=
      mul_le_mul_of_nonneg_right hcz_le (by positivity)
    have h3 : (i00 * i11) * (d ^ 3 * y ^ 2) ≤
        (i00 * i11) * (tr ^ 2 * (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2)) := by linarith
    exact le_of_mul_le_mul_left h3 hi00i11
  have hQ_uv : d * ((i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) + (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2)) ≤
      2 * d * i00 * i11 * (Q + u₂ ^ 2 + v₂ ^ 2) := by
    have hid : 2 * d * i00 * i11 * (Q + u₂ ^ 2 + v₂ ^ 2) -
        d * ((i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) + (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2)) =
        d * (i00 * i11 * Q + i00 * i11 * (u₂ + v₂) ^ 2 + i01 ^ 2 * (u₂ ^ 2 + v₂ ^ 2)) := by
      dsimp only [Q, d]; ring
    have : 0 ≤ d * (i00 * i11 * Q + i00 * i11 * (u₂ + v₂) ^ 2 + i01 ^ 2 * (u₂ ^ 2 + v₂ ^ 2)) := by
      positivity
    linarith
  have hd_tr2 : d ≤ tr ^ 2 := by
    have hid : tr ^ 2 - d = i00 ^ 2 + i00 * i11 + i11 ^ 2 + i01 ^ 2 := by dsimp only [tr, d]; ring
    have : 0 ≤ i00 ^ 2 + i00 * i11 + i11 ^ 2 + i01 ^ 2 := by positivity
    linarith
  have hi00i11_tr2 : i00 * i11 ≤ tr ^ 2 := by
    have hid : tr ^ 2 - i00 * i11 = i00 ^ 2 + i00 * i11 + i11 ^ 2 := by dsimp only [tr]; ring
    have : 0 ≤ i00 ^ 2 + i00 * i11 + i11 ^ 2 := by positivity
    linarith
  have htr2Q_1 : d ^ 2 * (x ^ 2 + z ^ 2) ≤ tr ^ 2 * Q := by
    have : 0 ≤ (i11 * u₁ - i01 * u₂) ^ 2 + (i00 * v₁ - i01 * v₂) ^ 2 +
        2 * d * (u₂ ^ 2 + v₂ ^ 2) + 2 * i00 * i11 * Q := by positivity
    linarith
  have htr2Q_2 : 2 * d * (u₂ ^ 2 + v₂ ^ 2) ≤ tr ^ 2 * Q := by
    have : 0 ≤ (i11 * u₁ - i01 * u₂) ^ 2 + (i00 * v₁ - i01 * v₂) ^ 2 +
        d ^ 2 * (x ^ 2 + z ^ 2) + 2 * i00 * i11 * Q := by positivity
    linarith
  have htr2Q_3 : 2 * i00 * i11 * Q ≤ tr ^ 2 * Q := by
    have : 0 ≤ (i11 * u₁ - i01 * u₂) ^ 2 + (i00 * v₁ - i01 * v₂) ^ 2 +
        d ^ 2 * (x ^ 2 + z ^ 2) + 2 * d * (u₂ ^ 2 + v₂ ^ 2) := by positivity
    linarith
  have hxz : d ^ 4 * (x ^ 2 + z ^ 2) ≤ tr ^ 6 * Q := by
    have h1 : d ^ 4 * (x ^ 2 + z ^ 2) = d ^ 2 * (d ^ 2 * (x ^ 2 + z ^ 2)) := by ring
    have h2 : d ^ 2 ≤ tr ^ 4 := by
      have hp := pow_le_pow_left₀ hd.le hd_tr2 2
      have hpow : (tr ^ 2) ^ 2 = tr ^ 4 := by ring
      rwa [hpow] at hp
    rw [h1]
    exact (mul_le_mul h2 htr2Q_1 (by positivity) (by positivity)).trans (by ring_nf; rfl)
  have hy2 : 2 * d ^ 4 * y ^ 2 ≤ 2 * tr ^ 6 * Q := by
    have h1 : 2 * d ^ 4 * y ^ 2 = d * (d ^ 3 * y ^ 2 + d ^ 3 * y ^ 2) := by ring
    have h2 : d * (d ^ 3 * y ^ 2 + d ^ 3 * y ^ 2) ≤
        tr ^ 2 * (d * ((i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) +
          (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2))) := by
      have : d * (tr ^ 2 * ((i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) +
          (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2))) =
          tr ^ 2 * (d * ((i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) +
            (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2))) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h3 : 2 * d * i00 * i11 * (Q + u₂ ^ 2 + v₂ ^ 2) ≤ 2 * tr ^ 4 * Q := by
      have h3a : (i00 * i11) * (2 * d * (u₂ ^ 2 + v₂ ^ 2)) ≤ tr ^ 2 * (tr ^ 2 * Q) :=
        mul_le_mul hi00i11_tr2 htr2Q_2 (by positivity) (by positivity)
      have h3b : d * (2 * i00 * i11 * Q) ≤ tr ^ 2 * (tr ^ 2 * Q) :=
        mul_le_mul hd_tr2 htr2Q_3 (by positivity) (by positivity)
      have h3c : 2 * d * i00 * i11 * (Q + u₂ ^ 2 + v₂ ^ 2) =
          (i00 * i11) * (2 * d * (u₂ ^ 2 + v₂ ^ 2)) + d * (2 * i00 * i11 * Q) := by ring
      have h3d : tr ^ 2 * (tr ^ 2 * Q) + tr ^ 2 * (tr ^ 2 * Q) = 2 * tr ^ 4 * Q := by ring
      linarith
    have h4 : tr ^ 2 * (2 * tr ^ 4 * Q) = 2 * tr ^ 6 * Q := by ring
    calc 2 * d ^ 4 * y ^ 2
        = d * (d ^ 3 * y ^ 2 + d ^ 3 * y ^ 2) := h1
      _ ≤ tr ^ 2 * (d * ((i00 * i11 * u₁ ^ 2 + d * v₂ ^ 2) +
            (i00 * i11 * v₁ ^ 2 + d * u₂ ^ 2))) := h2
      _ ≤ tr ^ 2 * (2 * tr ^ 4 * Q) :=
          mul_le_mul_of_nonneg_left (hQ_uv.trans h3) (sq_nonneg tr)
      _ = 2 * tr ^ 6 * Q := h4
  have htotal : d ^ 4 * (x ^ 2 + 2 * y ^ 2 + z ^ 2) ≤ 3 * tr ^ 6 * Q := by
    have : d ^ 4 * (x ^ 2 + 2 * y ^ 2 + z ^ 2) =
        d ^ 4 * (x ^ 2 + z ^ 2) + 2 * d ^ 4 * y ^ 2 := by ring
    linarith
  have h3le4 : 3 * tr ^ 6 * Q ≤ 4 * (i00 + i11) ^ 6 *
      ((i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
        2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y)) := by
    have hnonneg : 0 ≤ tr ^ 6 * Q := mul_nonneg (by positivity) hQ_nonneg
    have hrew : 4 * (i00 + i11) ^ 6 *
        ((i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
          2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y)) = 4 * tr ^ 6 * Q := by
      dsimp only [tr, Q, u₁, v₁, u₂, v₂]; ring
    rw [hrew]
    linarith
  exact htotal.trans h3le4

/-- **Uniform ellipticity of the 2D shell elasticity tensor (Ciarlet, Vol. III, Theorem 3.3-2)**:
if `K ⊆ ℝ²` is compact and `θ` is `C¹` on an open neighborhood `U ⊇ K` with
`normalCross θ p ≠ 0` for every `p ∈ K`, and if `λ ≥ 0` and `μ > 0`, then there exists
`c_e > 0` such that for every `p ∈ K` and every symmetric `2 × 2` matrix `T`,
`c_e * ∑_{α,β} (T_{αβ})² ≤ ∑_{α,β,σ,τ} a^{αβστ}(p) T_{στ} T_{αβ}`. -/
theorem shellElasticTensor_uniform_coercive {θ : ℝ² → ℝ³} {K U : Set ℝ²}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hθ : ContDiffOn ℝ 1 θ U)
    (hnc : ∀ p ∈ K, normalCross θ p ≠ 0) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ c_e : ℝ, 0 < c_e ∧ ∀ p ∈ K, ∀ {T : Matrix (Fin 2) (Fin 2) ℝ}, T.IsSymm →
      c_e * ∑ α : Fin 2, ∑ β : Fin 2, (T α β) ^ 2 ≤
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          shellElasticTensor θ lam mu p α β σ τ * T σ τ * T α β := by
  have hcont_tan : ∀ i : Fin 2, ContinuousOn (fun p ↦ paramTangent θ p i) U := fun i ↦ by
    have hf := hθ.continuousOn_fderiv_of_isOpen hU le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      hf
  have hcont_I : ∀ i j : Fin 2, ContinuousOn (fun p ↦ firstFundForm θ p i j) U := fun i j ↦
    (hcont_tan i).inner (hcont_tan j)
  have hcont_det : ContinuousOn (fun p ↦ (firstFundForm θ p).det) U := by
    simp_rw [Matrix.det_fin_two]
    exact ((hcont_I 0 0).mul (hcont_I 1 1)).sub ((hcont_I 0 1).mul (hcont_I 1 0))
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hp ↦ False.elim hp⟩
  obtain ⟨p₀, hp₀K, hp₀max⟩ := hK.exists_isMaxOn hKne
    (((hcont_I 0 0).mono hKU).add ((hcont_I 1 1).mono hKU))
  obtain ⟨p₁, hp₁K, hp₁min⟩ := hK.exists_isMinOn hKne (hcont_det.mono hKU)
  let trMax : ℝ := max 1 (firstFundForm θ p₀ 0 0 + firstFundForm θ p₀ 1 1)
  let dMin : ℝ := min 1 (firstFundForm θ p₁).det
  have htrMax : 0 < trMax := by positivity
  have hdMin : 0 < dMin := lt_min zero_lt_one ((firstFundForm_det_pos_iff θ p₁).mpr (hnc p₁ hp₁K))
  refine ⟨mu * dMin ^ 2 / trMax ^ 6, by positivity, fun p hpK T hT ↦ ?_⟩
  rw [shellElasticTensor_symm_eq θ lam mu p hT]
  have hcoeff : 0 ≤ 4 * lam * mu / (lam + 2 * mu) := by positivity
  have htr_nonneg : 0 ≤ (Matrix.trace (invFirstFundForm θ p * T)) ^ 2 := sq_nonneg _
  have hI : (invFirstFundForm θ p).IsSymm := invFirstFundForm_isSymm θ p
  have hIsym : ∀ i j, invFirstFundForm θ p i j = invFirstFundForm θ p j i :=
    fun i j ↦ congrFun (congrFun hI j) i
  have hTsym : ∀ i j, T i j = T j i := fun i j ↦ congrFun (congrFun hT j) i
  have hdetI_pos : 0 < (firstFundForm θ p).det := (firstFundForm_det_pos_iff θ p).mpr (hnc p hpK)
  have htr_le : firstFundForm θ p 0 0 + firstFundForm θ p 1 1 ≤ trMax :=
    (hp₀max hpK).trans (le_max_right _ _)
  have hd_ge : dMin ≤ (firstFundForm θ p).det := (min_le_right _ _).trans (hp₁min hpK)
  have hI00 : 0 ≤ firstFundForm θ p 0 0 := (firstFundForm_posSemidef θ p).diag_nonneg
  have hI11 : 0 ≤ firstFundForm θ p 1 1 := (firstFundForm_posSemidef θ p).diag_nonneg
  have hI_sym : firstFundForm θ p 1 0 = firstFundForm θ p 0 1 :=
    congrFun (congrFun (firstFundForm_isSymm θ p) 0) 1
  have hinv_mat : invFirstFundForm θ p =
      ((firstFundForm θ p).det)⁻¹ • (firstFundForm θ p).adjugate := by
    rw [invFirstFundForm_def, Matrix.inv_def, Ring.inverse_eq_inv]
  set d := (firstFundForm θ p).det
  set i00 := firstFundForm θ p 0 0
  set i01 := firstFundForm θ p 0 1
  set i11 := firstFundForm θ p 1 1
  have hd_eq : d = i00 * i11 - i01 ^ 2 := by
    dsimp only [d, i00, i01, i11]; rw [Matrix.det_fin_two, hI_sym]; ring
  have ha_eq : invFirstFundForm θ p 0 0 = d⁻¹ * i11 := by
    rw [hinv_mat]; simp [Matrix.adjugate_fin_two, d, i11]
  have hb_eq : invFirstFundForm θ p 0 1 = d⁻¹ * (-i01) := by
    rw [hinv_mat]; simp [Matrix.adjugate_fin_two, d, i01]
  have hc_eq : invFirstFundForm θ p 1 1 = d⁻¹ * i00 := by
    rw [hinv_mat]; simp [Matrix.adjugate_fin_two, d, i00]
  set x := T 0 0
  set y := T 0 1
  set z := T 1 1
  have htr_expand : Matrix.trace ((invFirstFundForm θ p * T) * (invFirstFundForm θ p * T)) =
      d⁻¹ ^ 2 * ((i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
        2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hIsym, hTsym,
      ha_eq, hb_eq, hc_eq]
    ring
  have hsumT : ∑ α : Fin 2, ∑ β : Fin 2, (T α β) ^ 2 = x ^ 2 + 2 * y ^ 2 + z ^ 2 := by
    simp only [Fin.sum_univ_two, hTsym]; dsimp only [x, y, z]; ring
  have hd_pos' : 0 < i00 * i11 - i01 ^ 2 := hd_eq ▸ hdetI_pos
  have hpoly := shellElastic_poly_bound (x := x) (y := y) (z := z) hI00 hI11 hd_pos'
  rw [← hd_eq] at hpoly
  have htr6_le : 4 * (i00 + i11) ^ 6 ≤ 4 * trMax ^ 6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htr_le 6) (by positivity)
  have hQ_nonneg : 0 ≤ (i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
      2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y) := by
    have hpos : 0 ≤ d ^ 4 * (x ^ 2 + 2 * y ^ 2 + z ^ 2) := by positivity
    have htr6_pos : 0 < 4 * (i00 + i11) ^ 6 := by
      have : 0 < i00 + i11 := by
        have : 0 ≤ i01 ^ 2 := sq_nonneg i01
        nlinarith [sq_nonneg (i00 - i11)]
      positivity
    exact nonneg_of_mul_nonneg_right (hpos.trans hpoly) htr6_pos
  have hdMin_d2 : dMin ^ 2 * (d ^ 2 * (x ^ 2 + 2 * y ^ 2 + z ^ 2)) ≤
      d ^ 4 * (x ^ 2 + 2 * y ^ 2 + z ^ 2) := by
    have h1 : dMin ^ 2 * (d ^ 2 * (x ^ 2 + 2 * y ^ 2 + z ^ 2)) ≤
        d ^ 2 * (d ^ 2 * (x ^ 2 + 2 * y ^ 2 + z ^ 2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdMin.le hd_ge 2) (by positivity)
    have h2 : d ^ 2 * (d ^ 2 * (x ^ 2 + 2 * y ^ 2 + z ^ 2)) =
        d ^ 4 * (x ^ 2 + 2 * y ^ 2 + z ^ 2) := by ring
    linarith
  have hcore : (d ^ 2 * dMin ^ 2 / (4 * trMax ^ 6)) * (x ^ 2 + 2 * y ^ 2 + z ^ 2) ≤
      (i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
        2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (4 * trMax ^ 6)]
    have hmul : (d ^ 2 * dMin ^ 2) * (x ^ 2 + 2 * y ^ 2 + z ^ 2) =
        dMin ^ 2 * (d ^ 2 * (x ^ 2 + 2 * y ^ 2 + z ^ 2)) := by ring
    rw [hmul]
    exact hdMin_d2.trans (hpoly.trans (mul_le_mul_of_nonneg_right htr6_le hQ_nonneg))
  rw [htr_expand, hsumT]
  have hd_ne : d ≠ 0 := hdetI_pos.ne'
  have hmul_cancel : d⁻¹ ^ 2 * (d ^ 2 * dMin ^ 2 / (4 * trMax ^ 6)) =
      dMin ^ 2 / (4 * trMax ^ 6) := by
    field_simp [hd_ne]
  calc mu * dMin ^ 2 / trMax ^ 6 * (x ^ 2 + 2 * y ^ 2 + z ^ 2)
      = 4 * mu * ((dMin ^ 2 / (4 * trMax ^ 6)) * (x ^ 2 + 2 * y ^ 2 + z ^ 2)) := by ring
    _ ≤ 4 * mu * (d⁻¹ ^ 2 * ((i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
          2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hmul_cancel, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcore (sq_nonneg _)
    _ ≤ (4 * lam * mu / (lam + 2 * mu)) * (Matrix.trace (invFirstFundForm θ p * T)) ^ 2 +
          4 * mu * (d⁻¹ ^ 2 * ((i11 * x - i01 * y) ^ 2 + (-i01 * y + i00 * z) ^ 2 +
            2 * (i11 * y - i01 * z) * (-i01 * x + i00 * y))) :=
        le_add_of_nonneg_left (mul_nonneg hcoeff htr_nonneg)

end ParametricSurface

end
