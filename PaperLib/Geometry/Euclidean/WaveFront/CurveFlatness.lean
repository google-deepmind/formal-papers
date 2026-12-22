/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.BorelLemma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Curve $\mathcal{A}$-Equivalence and Flat-Perturbation Elimination

Local differential-topological foundations for singular planar curve germs $f : \mathbb{R} \to
\mathbb{R}^2$:

1. The alternating planar $2 \times 2$ determinant `PaperLib.WaveFront.curveDet2` on
   `EuclideanSpace ℝ (Fin 2)` together with its bilinearity, skew-symmetry, linear-map determinant
   equivariance `PaperLib.WaveFront.curveDet2_linearMap`, and linear isomorphism constructor
   `PaperLib.WaveFront.continuousLinearEquivOfCurveDet2NeZero`.
2. Local $C^r$ and $C^\infty$ $\mathcal{A}$-equivalence of planar curve germs
   (`PaperLib.WaveFront.IsCurveCrEquivAt`, `PaperLib.WaveFront.IsCurveAEquivAt`), their
   equivalence-relation, germ-congruence, and regularity-pullback properties, and
   inverse-function-theorem builders and destructors (`PaperLib.WaveFront.IsCurveCrEquivAt.of_maps`,
   `PaperLib.WaveFront.IsCurveAEquivAt.of_maps`,
   `PaperLib.WaveFront.IsCurveCrEquivAt.exists_diffeo_data`).
3. Canonical polynomial normal forms `PaperLib.WaveFront.cuspModel`,
   `PaperLib.WaveFront.cuspFiveFourPlusModel`, and `PaperLib.WaveFront.cuspFiveFourMinusModel`,
   plus smooth $m$-th root source reparametrization
   `PaperLib.WaveFront.exists_contDiffAt_pow_reparam`.
4. Elimination of flat perturbations along polynomially non-stationary monotone coordinates
   (`PaperLib.WaveFront.exists_contDiffAt_isFlatDerivAt_comp_eq`,
   `PaperLib.WaveFront.exists_contDiff_isFlatDerivAt_comp_eq`,
   `PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_snd`,
   `PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_fst`).
5. Concrete positive and negative examples separating the ordinary $(2, 3)$-cusp from immersions
   at $C^1$ regularity while eliminating a genuinely nonzero `expNegInvGlue` flat perturbation at
   $C^\infty$ regularity.

## Main declarations

* `PaperLib.WaveFront.curveDet2`, `PaperLib.WaveFront.curveDet2_linearMap`,
  `PaperLib.WaveFront.continuousLinearEquivOfCurveDet2NeZero`.
* `PaperLib.WaveFront.IsCurveCrEquivAt`, `PaperLib.WaveFront.IsCurveAEquivAt`,
  `PaperLib.WaveFront.IsCurveCrEquivAt.of_maps`, `PaperLib.WaveFront.IsCurveAEquivAt.of_maps`,
  `PaperLib.WaveFront.IsCurveCrEquivAt.exists_diffeo_data`,
  `PaperLib.WaveFront.IsCurveCrEquivAt.contDiffAt_left`,
  `PaperLib.WaveFront.IsCurveAEquivAt.contDiffAt_left`.
* `PaperLib.WaveFront.cuspModel`, `PaperLib.WaveFront.cuspFiveFourPlusModel`,
  `PaperLib.WaveFront.cuspFiveFourMinusModel`, `PaperLib.WaveFront.exists_contDiffAt_pow_reparam`.
* `PaperLib.WaveFront.exists_contDiffAt_isFlatDerivAt_comp_eq`,
  `PaperLib.WaveFront.exists_contDiff_isFlatDerivAt_comp_eq`,
  `PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_snd`,
  `PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_fst`.
* `PaperLib.WaveFront.not_isCurveCrEquivAt_one_cusp32_immersion`,
  `PaperLib.WaveFront.isCurveAEquivAt_cusp32_add_expNegInvGlue`.
-/

public section

noncomputable section

open Filter Set Topology WithLp
open scoped ContDiff

namespace PaperLib.WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar 2D alternating determinant -/

section CurveDet2

/-- Alternating $2 \times 2$ determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def curveDet2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_def : curveDet2 = fun u v : ℝ² ↦ u 0 * v 1 - u 1 * v 0 := by
  ext u v
  rw [curveDet2]

/-- Coordinate evaluation of `PaperLib.WaveFront.curveDet2`. -/
@[simp, grind =]
theorem curveDet2_apply (u v : ℝ²) : curveDet2 u v = u 0 * v 1 - u 1 * v 0 := by
  rw [curveDet2]

/-- Alternation of `PaperLib.WaveFront.curveDet2` on equal arguments. -/
theorem curveDet2_self (u : ℝ²) : curveDet2 u u = 0 := by
  rw [curveDet2_apply]
  ring

/-- Skew-symmetry of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_antisymm (u v : ℝ²) : curveDet2 u v = -curveDet2 v u := by simp; ring

/-- Left additivity of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_add_left (u₁ u₂ v : ℝ²) :
    curveDet2 (u₁ + u₂) v = curveDet2 u₁ v + curveDet2 u₂ v := by simp; ring

/-- Right additivity of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_add_right (u v₁ v₂ : ℝ²) :
    curveDet2 u (v₁ + v₂) = curveDet2 u v₁ + curveDet2 u v₂ := by simp; ring

/-- Left subtractivity of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_sub_left (u₁ u₂ v : ℝ²) :
    curveDet2 (u₁ - u₂) v = curveDet2 u₁ v - curveDet2 u₂ v := by simp; ring

/-- Right subtractivity of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_sub_right (u v₁ v₂ : ℝ²) :
    curveDet2 u (v₁ - v₂) = curveDet2 u v₁ - curveDet2 u v₂ := by simp; ring

/-- Left scalar linearity of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_smul_left (c : ℝ) (u v : ℝ²) :
    curveDet2 (c • u) v = c * curveDet2 u v := by simp; ring

/-- Right scalar linearity of `PaperLib.WaveFront.curveDet2`. -/
theorem curveDet2_smul_right (c : ℝ) (u v : ℝ²) :
    curveDet2 u (c • v) = c * curveDet2 u v := by simp; ring

/-- Evaluation of `PaperLib.WaveFront.curveDet2` on `WithLp.toLp 2` pairs. -/
theorem curveDet2_toLp (a b c d : ℝ) :
    curveDet2 (toLp 2 ![a, b]) (toLp 2 ![c, d]) = a * d - b * c := by simp

/-- Any linear endomorphism $L : \mathbb{R}^2 \to \mathbb{R}^2$ scales
`PaperLib.WaveFront.curveDet2` by
`LinearMap.det L`. -/
theorem curveDet2_linearMap (L : ℝ² →ₗ[ℝ] ℝ²) (u v : ℝ²) :
    curveDet2 (L u) (L v) = LinearMap.det L * curveDet2 u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hu : u = u 0 • b 0 + u 1 • b 1 := by
    ext i
    fin_cases i <;> simp [b]
  have hv : v = v 0 • b 0 + v 1 • b 1 := by
    ext i
    fin_cases i <;> simp [b]
  have hdet : LinearMap.det L = (L (b 0)) 0 * (L (b 1)) 1 - (L (b 0)) 1 * (L (b 1)) 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b]
    ring
  have hLu : L u = u 0 • L (b 0) + u 1 • L (b 1) := by
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
  have hLv : L v = v 0 • L (b 0) + v 1 • L (b 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [hLu, hLv, hdet]
  simp only [curveDet2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Upgrades a continuous linear map $A : \mathbb{R}^2 \to \mathbb{R}^2$ with nonvanishing
determinant on the standard basis to a continuous linear equivalence $\mathbb{R}^2 \simeq_L
\mathbb{R}^2$. -/
def continuousLinearEquivOfCurveDet2NeZero (A : ℝ² →L[ℝ] ℝ²)
    (hdet : curveDet2 (A (toLp 2 ![1, 0])) (A (toLp 2 ![0, 1])) ≠ 0) : ℝ² ≃L[ℝ] ℝ² :=
  have hdetA : LinearMap.det A.toLinearMap ≠ 0 := by
    have h := curveDet2_linearMap A.toLinearMap (toLp 2 ![1, 0]) (toLp 2 ![0, 1])
    simp only [ContinuousLinearMap.coe_coe, curveDet2_toLp, mul_one, mul_zero, sub_zero] at h
    rwa [← h]
  (LinearMap.equivOfDetNeZero A.toLinearMap hdetA).toContinuousLinearEquiv

@[simp]
theorem continuousLinearEquivOfCurveDet2NeZero_apply (A : ℝ² →L[ℝ] ℝ²)
    (hdet : curveDet2 (A (toLp 2 ![1, 0])) (A (toLp 2 ![0, 1])) ≠ 0) (v : ℝ²) :
    continuousLinearEquivOfCurveDet2NeZero A hdet v = A v := by
  rw [continuousLinearEquivOfCurveDet2NeZero]
  rfl

@[simp]
theorem toContinuousLinearMap_continuousLinearEquivOfCurveDet2NeZero (A : ℝ² →L[ℝ] ℝ²)
    (hdet : curveDet2 (A (toLp 2 ![1, 0])) (A (toLp 2 ![0, 1])) ≠ 0) :
    (continuousLinearEquivOfCurveDet2NeZero A hdet : ℝ² →L[ℝ] ℝ²) = A :=
  ContinuousLinearMap.ext fun v ↦ continuousLinearEquivOfCurveDet2NeZero_apply A hdet v

end CurveDet2

/-! ### 2. Local $C^r$ and $C^\infty$ $\mathcal{A}$-equivalence of planar curve germs -/

section CurveAEquiv

/-- Local $C^r$ $\mathcal{A}$-equivalence of planar curve germs $f, g : \mathbb{R} \to
\mathbb{R}^2$ at $(t_1, t_2)$: there exist local $C^r$ diffeomorphisms $\sigma$ of $\mathbb{R}$
sending $t_1 \mapsto t_2$ and $\Psi$ of $\mathbb{R}^2$ sending $f(t_1) \mapsto g(t_2)$ such that
$\Psi \circ f = g \circ \sigma$ near $t_1$. -/
def IsCurveCrEquivAt (r : WithTop ℕ∞) (f g : ℝ → ℝ²) (t₁ t₂ : ℝ) : Prop :=
  ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
    t₁ ∈ σ.source ∧ σ t₁ = t₂ ∧ ContDiffAt ℝ r σ t₁ ∧ ContDiffAt ℝ r σ.symm t₂ ∧
    f t₁ ∈ Ψ.source ∧ Ψ (f t₁) = g t₂ ∧ ContDiffAt ℝ r Ψ (f t₁) ∧
      ContDiffAt ℝ r Ψ.symm (g t₂) ∧
    ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t)

/-- Definitional unfolding of `PaperLib.WaveFront.IsCurveCrEquivAt`. -/
theorem isCurveCrEquivAt_def (r : WithTop ℕ∞) (f g : ℝ → ℝ²) (t₁ t₂ : ℝ) :
    IsCurveCrEquivAt r f g t₁ t₂ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₁ ∈ σ.source ∧ σ t₁ = t₂ ∧ ContDiffAt ℝ r σ t₁ ∧ ContDiffAt ℝ r σ.symm t₂ ∧
        f t₁ ∈ Ψ.source ∧ Ψ (f t₁) = g t₂ ∧ ContDiffAt ℝ r Ψ (f t₁) ∧
          ContDiffAt ℝ r Ψ.symm (g t₂) ∧
        ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t) := by
  rw [IsCurveCrEquivAt]

/-- Characterization of `PaperLib.WaveFront.IsCurveCrEquivAt`. -/
@[grind =]
theorem isCurveCrEquivAt_iff (r : WithTop ℕ∞) (f g : ℝ → ℝ²) (t₁ t₂ : ℝ) :
    IsCurveCrEquivAt r f g t₁ t₂ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₁ ∈ σ.source ∧ σ t₁ = t₂ ∧ ContDiffAt ℝ r σ t₁ ∧ ContDiffAt ℝ r σ.symm t₂ ∧
        f t₁ ∈ Ψ.source ∧ Ψ (f t₁) = g t₂ ∧ ContDiffAt ℝ r Ψ (f t₁) ∧
          ContDiffAt ℝ r Ψ.symm (g t₂) ∧
        ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t) := by
  rw [IsCurveCrEquivAt]

/-- Local smooth ($C^\infty$) $\mathcal{A}$-equivalence of planar curve germs $f, g : \mathbb{R}
\to \mathbb{R}^2$ at $(t_1, t_2)$. -/
def IsCurveAEquivAt (f g : ℝ → ℝ²) (t₁ t₂ : ℝ) : Prop :=
  IsCurveCrEquivAt ∞ f g t₁ t₂

/-- Definitional unfolding of `PaperLib.WaveFront.IsCurveAEquivAt` via `IsCurveCrEquivAt ∞`. -/
theorem isCurveAEquivAt_def (f g : ℝ → ℝ²) (t₁ t₂ : ℝ) :
    IsCurveAEquivAt f g t₁ t₂ ↔ IsCurveCrEquivAt ∞ f g t₁ t₂ := by
  rw [IsCurveAEquivAt]

/-- Characterization of `PaperLib.WaveFront.IsCurveAEquivAt`. -/
@[grind =]
theorem isCurveAEquivAt_iff (f g : ℝ → ℝ²) (t₁ t₂ : ℝ) :
    IsCurveAEquivAt f g t₁ t₂ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₁ ∈ σ.source ∧ σ t₁ = t₂ ∧ ContDiffAt ℝ ∞ σ t₁ ∧ ContDiffAt ℝ ∞ σ.symm t₂ ∧
        f t₁ ∈ Ψ.source ∧ Ψ (f t₁) = g t₂ ∧ ContDiffAt ℝ ∞ Ψ (f t₁) ∧
          ContDiffAt ℝ ∞ Ψ.symm (g t₂) ∧
        ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t) := by
  rw [IsCurveAEquivAt, IsCurveCrEquivAt]

/-- Local $C^r$ $\mathcal{A}$-equivalence of planar curves is reflexive. -/
theorem IsCurveCrEquivAt.refl (r : WithTop ℕ∞) (f : ℝ → ℝ²) (t : ℝ) :
    IsCurveCrEquivAt r f f t t :=
  ⟨OpenPartialHomeomorph.refl ℝ, OpenPartialHomeomorph.refl ℝ²,
    mem_univ t, rfl, contDiffAt_id, contDiffAt_id,
    mem_univ (f t), rfl, contDiffAt_id, contDiffAt_id, Eventually.of_forall fun _ ↦ rfl⟩

/-- Local $C^r$ $\mathcal{A}$-equivalence of continuous planar curves is symmetric. -/
theorem IsCurveCrEquivAt.symm {r : WithTop ℕ∞} {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hf : ContinuousAt f t₁) (h : IsCurveCrEquivAt r f g t₁ t₂) :
    IsCurveCrEquivAt r g f t₂ t₁ := by
  obtain ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, hΨft, hΨ, hΨs, heq⟩ := h
  have ht₂ : t₂ ∈ σ.symm.source := hσt ▸ σ.map_source ht₁
  have hσst : σ.symm t₂ = t₁ := hσt ▸ σ.left_inv ht₁
  have hgt₂ : g t₂ ∈ Ψ.symm.source := hΨft ▸ Ψ.map_source hft₁
  have hΨst : Ψ.symm (g t₂) = f t₁ := hΨft ▸ Ψ.left_inv hft₁
  refine ⟨σ.symm, Ψ.symm, ht₂, hσst, hσs, hσ, hgt₂, hΨst, hΨs, hΨ, ?_⟩
  have hpull := (σ.symm.continuousAt ht₂).tendsto.eventually (hσst ▸ heq)
  have hsrc : ∀ᶠ s in 𝓝 t₂, f (σ.symm s) ∈ Ψ.source :=
    ((hσst ▸ hf).comp (σ.symm.continuousAt ht₂)).eventually
      (Ψ.open_source.mem_nhds (by simpa [hσst] using hft₁))
  filter_upwards [σ.open_target.mem_nhds ht₂, hpull, hsrc] with s hst hs hfsrc
  have hs' : Ψ (f (σ.symm s)) = g s := by rwa [σ.right_inv hst] at hs
  rw [← hs', Ψ.left_inv hfsrc]

/-- Local $C^r$ $\mathcal{A}$-equivalence of continuous planar curves is transitive. -/
theorem IsCurveCrEquivAt.trans {r : WithTop ℕ∞} {f g k : ℝ → ℝ²} {t₁ t₂ t₃ : ℝ}
    (hf : ContinuousAt f t₁)
    (h₁ : IsCurveCrEquivAt r f g t₁ t₂) (h₂ : IsCurveCrEquivAt r g k t₂ t₃) :
    IsCurveCrEquivAt r f k t₁ t₃ := by
  obtain ⟨σ₁, Ψ₁, ht₁, hσ₁t, hσ₁, hσ₁s, hft₁, hΨ₁ft, hΨ₁, hΨ₁s, heq₁⟩ := h₁
  obtain ⟨σ₂, Ψ₂, ht₂, hσ₂t, hσ₂, hσ₂s, hgt₂, hΨ₂gt, hΨ₂, hΨ₂s, heq₂⟩ := h₂
  have hσ₂st : σ₂.symm t₃ = t₂ := hσ₂t ▸ σ₂.left_inv ht₂
  have hΨ₂st : Ψ₂.symm (k t₃) = g t₂ := hΨ₂gt ▸ Ψ₂.left_inv hgt₂
  refine ⟨σ₁.trans σ₂, Ψ₁.trans Ψ₂, ⟨ht₁, by simpa [hσ₁t] using ht₂⟩, by simp [hσ₁t, hσ₂t],
    (hσ₁t ▸ hσ₂).comp t₁ hσ₁, (hσ₂st ▸ hσ₁s).comp t₃ hσ₂s,
    ⟨hft₁, by simpa [hΨ₁ft] using hgt₂⟩, by simp [hΨ₁ft, hΨ₂gt],
    (hΨ₁ft ▸ hΨ₂).comp (f t₁) hΨ₁, (hΨ₂st ▸ hΨ₁s).comp (k t₃) hΨ₂s, ?_⟩
  have hpull := (σ₁.continuousAt ht₁).tendsto.eventually (hσ₁t ▸ heq₂)
  filter_upwards [heq₁, hpull, hf.eventually (Ψ₁.open_source.mem_nhds hft₁)] with t ht₁' ht₂' _
  simp only [OpenPartialHomeomorph.trans_apply]
  rw [ht₁', ht₂']

/-- Monotonicity of `PaperLib.WaveFront.IsCurveCrEquivAt` in the smoothness order $r$. -/
theorem IsCurveCrEquivAt.of_le {r₁ r₂ : WithTop ℕ∞} {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (h : IsCurveCrEquivAt r₂ f g t₁ t₂) (hr : r₁ ≤ r₂) :
    IsCurveCrEquivAt r₁ f g t₁ t₂ := by
  obtain ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, hΨft, hΨ, hΨs, heq⟩ := h
  exact ⟨σ, Ψ, ht₁, hσt, hσ.of_le hr, hσs.of_le hr, hft₁, hΨft, hΨ.of_le hr, hΨs.of_le hr, heq⟩

/-- Left germ-congruence invariance of `PaperLib.WaveFront.IsCurveCrEquivAt`. -/
theorem IsCurveCrEquivAt.congr_left {r : WithTop ℕ∞} {f f' g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₁] f) (h : IsCurveCrEquivAt r f g t₁ t₂) :
    IsCurveCrEquivAt r f' g t₁ t₂ := by
  obtain ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, hΨft, hΨ, hΨs, heq⟩ := h
  have h0 : f' t₁ = f t₁ := hff'.eq_of_nhds
  refine ⟨σ, Ψ, ht₁, hσt, hσ, hσs, h0.symm ▸ hft₁, h0.symm ▸ hΨft, h0.symm ▸ hΨ, hΨs, ?_⟩
  filter_upwards [hff', heq] with t ht₁' ht₂'
  rw [ht₁', ht₂']

/-- Right germ-congruence invariance of `PaperLib.WaveFront.IsCurveCrEquivAt`. -/
theorem IsCurveCrEquivAt.congr_right {r : WithTop ℕ∞} {f g g' : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hgg' : g =ᶠ[𝓝 t₂] g') (h : IsCurveCrEquivAt r f g t₁ t₂) :
    IsCurveCrEquivAt r f g' t₁ t₂ := by
  obtain ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, hΨft, hΨ, hΨs, heq⟩ := h
  have h0 : g t₂ = g' t₂ := hgg'.eq_of_nhds
  refine ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, h0 ▸ hΨft, hΨ, h0 ▸ hΨs, ?_⟩
  have hpull := (σ.continuousAt ht₁).tendsto.eventually (hσt ▸ hgg')
  filter_upwards [heq, hpull] with t ht₁' ht₂'
  exact ht₁'.trans ht₂'

/-- Local smooth $\mathcal{A}$-equivalence of planar curves is reflexive. -/
theorem IsCurveAEquivAt.refl (f : ℝ → ℝ²) (t : ℝ) : IsCurveAEquivAt f f t t :=
  IsCurveCrEquivAt.refl ∞ f t

/-- Local smooth $\mathcal{A}$-equivalence of continuous planar curves is symmetric. -/
theorem IsCurveAEquivAt.symm {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hf : ContinuousAt f t₁) (h : IsCurveAEquivAt f g t₁ t₂) :
    IsCurveAEquivAt g f t₂ t₁ :=
  IsCurveCrEquivAt.symm hf h

/-- Local smooth $\mathcal{A}$-equivalence of continuous planar curves is transitive. -/
theorem IsCurveAEquivAt.trans {f g k : ℝ → ℝ²} {t₁ t₂ t₃ : ℝ}
    (hf : ContinuousAt f t₁)
    (h₁ : IsCurveAEquivAt f g t₁ t₂) (h₂ : IsCurveAEquivAt g k t₂ t₃) :
    IsCurveAEquivAt f k t₁ t₃ :=
  IsCurveCrEquivAt.trans hf h₁ h₂

/-- Left germ-congruence invariance of `PaperLib.WaveFront.IsCurveAEquivAt`. -/
theorem IsCurveAEquivAt.congr_left {f f' g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₁] f) (h : IsCurveAEquivAt f g t₁ t₂) :
    IsCurveAEquivAt f' g t₁ t₂ :=
  IsCurveCrEquivAt.congr_left hff' h

/-- Right germ-congruence invariance of `PaperLib.WaveFront.IsCurveAEquivAt`. -/
theorem IsCurveAEquivAt.congr_right {f g g' : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hgg' : g =ᶠ[𝓝 t₂] g') (h : IsCurveAEquivAt f g t₁ t₂) :
    IsCurveAEquivAt f g' t₁ t₂ :=
  IsCurveCrEquivAt.congr_right hgg' h

/-- Smooth $\mathcal{A}$-equivalence implies $C^1$ $\mathcal{A}$-equivalence. -/
theorem IsCurveAEquivAt.isCurveCrEquivAt_one {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (h : IsCurveAEquivAt f g t₁ t₂) : IsCurveCrEquivAt 1 f g t₁ t₂ :=
  IsCurveCrEquivAt.of_le h (by simp)

/-- **Inverse-function-theorem builder for `IsCurveCrEquivAt`**: $C^r$ maps $\sigma : \mathbb{R}
\to \mathbb{R}$ (with $\sigma'(t_1) \neq 0$) and $\Psi : \mathbb{R}^2 \to \mathbb{R}^2$ (with
invertible Fréchet derivative $L$ at $f(t_1)$) satisfying $\Psi \circ f = g \circ \sigma$ near
$t_1$ upgrade via the $C^r$ inverse function theorem to `IsCurveCrEquivAt r f g t₁ t₂`. -/
theorem IsCurveCrEquivAt.of_maps {r : WithTop ℕ∞} {f g : ℝ → ℝ²} {t₁ t₂ : ℝ} (hr : 1 ≤ r)
    {σ : ℝ → ℝ} (hσt : σ t₁ = t₂) (hσ : ContDiffAt ℝ r σ t₁) (hσ' : deriv σ t₁ ≠ 0)
    {Ψ : ℝ² → ℝ²} (hΨft : Ψ (f t₁) = g t₂) (hΨ : ContDiffAt ℝ r Ψ (f t₁))
    (L : ℝ² ≃L[ℝ] ℝ²) (hΨ' : HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) (f t₁))
    (heq : ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t)) :
    IsCurveCrEquivAt r f g t₁ t₂ := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  let Lσ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv σ t₁) hσ')
  have hσ_diff : DifferentiableAt ℝ σ t₁ := (hσ.of_le hr).differentiableAt one_ne_zero
  have hσ_fderiv : HasFDerivAt σ (Lσ : ℝ →L[ℝ] ℝ) t₁ := by
    refine hσ_diff.hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp [Lσ, ContinuousLinearEquiv.unitsEquivAut_apply]
  let σ_oph := hσ.toOpenPartialHomeomorph σ hσ_fderiv hr0
  let Ψ_oph := hΨ.toOpenPartialHomeomorph Ψ hΨ' hr0
  have hσ_symm : ContDiffAt ℝ r σ_oph.symm t₂ := by
    have h := hσ.to_localInverse hσ_fderiv hr0
    rw [hσt] at h
    exact h
  have hΨ_symm : ContDiffAt ℝ r Ψ_oph.symm (g t₂) := by
    have h := hΨ.to_localInverse hΨ' hr0
    rw [hΨft] at h
    exact h
  exact ⟨σ_oph, Ψ_oph, hσ.mem_toOpenPartialHomeomorph_source hσ_fderiv hr0, hσt, hσ, hσ_symm,
    hΨ.mem_toOpenPartialHomeomorph_source hΨ' hr0, hΨft, hΨ, hΨ_symm, heq⟩

/-- Smooth ($r = \infty$) specialization of `PaperLib.WaveFront.IsCurveCrEquivAt.of_maps`. -/
theorem IsCurveAEquivAt.of_maps {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    {σ : ℝ → ℝ} (hσt : σ t₁ = t₂) (hσ : ContDiffAt ℝ ∞ σ t₁) (hσ' : deriv σ t₁ ≠ 0)
    {Ψ : ℝ² → ℝ²} (hΨft : Ψ (f t₁) = g t₂) (hΨ : ContDiffAt ℝ ∞ Ψ (f t₁))
    (L : ℝ² ≃L[ℝ] ℝ²) (hΨ' : HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) (f t₁))
    (heq : ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t)) :
    IsCurveAEquivAt f g t₁ t₂ :=
  IsCurveCrEquivAt.of_maps (by simp) hσt hσ hσ' hΨft hΨ L hΨ' heq

/-- **Diffeomorphism destructor for `IsCurveCrEquivAt`**: when $1 \le r$, the local
homeomorphisms realizing `IsCurveCrEquivAt r f g t₁ t₂` have nonvanishing source derivative
$\sigma'(t_1) \neq 0$ and invertible target Fréchet derivative $L : \mathbb{R}^2 \simeq_L
\mathbb{R}^2$ at $f(t_1)$. -/
theorem IsCurveCrEquivAt.exists_diffeo_data {r : WithTop ℕ∞} {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hr : 1 ≤ r) (h : IsCurveCrEquivAt r f g t₁ t₂) :
    ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²) (L : ℝ² ≃L[ℝ] ℝ²),
      t₁ ∈ σ.source ∧ σ t₁ = t₂ ∧ ContDiffAt ℝ r σ t₁ ∧ ContDiffAt ℝ r σ.symm t₂ ∧
      deriv σ t₁ ≠ 0 ∧
      f t₁ ∈ Ψ.source ∧ Ψ (f t₁) = g t₂ ∧ ContDiffAt ℝ r Ψ (f t₁) ∧
        ContDiffAt ℝ r Ψ.symm (g t₂) ∧
      HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) (f t₁) ∧
      ∀ᶠ t in 𝓝 t₁, Ψ (f t) = g (σ t) := by
  obtain ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, hΨft, hΨ, hΨs, heq⟩ := h
  have hσ_d : DifferentiableAt ℝ σ t₁ := (hσ.of_le hr).differentiableAt one_ne_zero
  have hσs_d : DifferentiableAt ℝ σ.symm t₂ := (hσs.of_le hr).differentiableAt one_ne_zero
  have hσ_id : (σ.symm ∘ σ) =ᶠ[𝓝 t₁] id := by
    filter_upwards [σ.open_source.mem_nhds ht₁] with t ht
    exact σ.left_inv ht
  have hσ_mul : deriv σ.symm t₂ * deriv σ t₁ = 1 := by
    have hd := hσ_id.deriv_eq
    rw [deriv_id] at hd
    rw [← hd, deriv_comp t₁ (hσt ▸ hσs_d) hσ_d, hσt]
  have hσ' : deriv σ t₁ ≠ 0 := right_ne_zero_of_mul_eq_one hσ_mul
  have hΨ_d : DifferentiableAt ℝ Ψ (f t₁) := (hΨ.of_le hr).differentiableAt one_ne_zero
  have hΨs_d : DifferentiableAt ℝ Ψ.symm (g t₂) := (hΨs.of_le hr).differentiableAt one_ne_zero
  have hΨ_left : (Ψ.symm ∘ Ψ) =ᶠ[𝓝 (f t₁)] id := by
    filter_upwards [Ψ.open_source.mem_nhds hft₁] with q hq
    exact Ψ.left_inv hq
  have hgt₂ : g t₂ ∈ Ψ.target := hΨft ▸ Ψ.map_source hft₁
  have hΨ_right : (Ψ ∘ Ψ.symm) =ᶠ[𝓝 (g t₂)] id := by
    filter_upwards [Ψ.open_target.mem_nhds hgt₂] with q hq
    exact Ψ.right_inv hq
  have hΨst : Ψ.symm (g t₂) = f t₁ := hΨft ▸ Ψ.left_inv hft₁
  have hcomp₁ : (fderiv ℝ Ψ.symm (g t₂)).comp (fderiv ℝ Ψ (f t₁)) =
      ContinuousLinearMap.id ℝ ℝ² := by
    have hf₁ := hΨ_left.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id (𝕜 := ℝ) (E := ℝ²)] at hf₁
    rw [← hf₁, fderiv_comp (f t₁) (hΨft ▸ hΨs_d) hΨ_d, hΨft]
  have hcomp₂ : (fderiv ℝ Ψ (f t₁)).comp (fderiv ℝ Ψ.symm (g t₂)) =
      ContinuousLinearMap.id ℝ ℝ² := by
    have hf₂ := hΨ_right.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id (𝕜 := ℝ) (E := ℝ²)] at hf₂
    rw [← hf₂, fderiv_comp (g t₂) (hΨst ▸ hΨ_d) hΨs_d, hΨst]
  let L : ℝ² ≃L[ℝ] ℝ² := ContinuousLinearEquiv.ofContinuousLinearMap
    (fderiv ℝ Ψ (f t₁)) (fderiv ℝ Ψ.symm (g t₂)) hcomp₂ hcomp₁
  refine ⟨σ, Ψ, L, ht₁, hσt, hσ, hσs, hσ', hft₁, hΨft, hΨ, hΨs, ?_, heq⟩
  exact hΨ_d.hasFDerivAt

/-- Local $C^r$ $\mathcal{A}$-equivalence pulls back $C^r$ regularity from the target curve $g$ to
a continuous source curve $f$. -/
theorem IsCurveCrEquivAt.contDiffAt_left {r : WithTop ℕ∞} {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hf : ContinuousAt f t₁) (hg : ContDiffAt ℝ r g t₂)
    (h : IsCurveCrEquivAt r f g t₁ t₂) : ContDiffAt ℝ r f t₁ := by
  rw [isCurveCrEquivAt_iff] at h
  obtain ⟨σ, Ψ, _, hσt, hσ, _, hft₁, _, _, hΨs, heq⟩ := h
  refine ((hσt ▸ hΨs).comp t₁ ((hσt ▸ hg).comp t₁ hσ)).congr_of_eventuallyEq ?_
  filter_upwards [heq, hf.eventually (Ψ.open_source.mem_nhds hft₁)] with t ht hmem
  change f t = Ψ.symm (g (σ t)); rw [← ht, Ψ.left_inv hmem]

/-- Smooth ($r = \infty$) specialization of `PaperLib.WaveFront.IsCurveCrEquivAt.contDiffAt_left`.
-/
theorem IsCurveAEquivAt.contDiffAt_left {f g : ℝ → ℝ²} {t₁ t₂ : ℝ}
    (hf : ContinuousAt f t₁) (hg : ContDiffAt ℝ ∞ g t₂)
    (h : IsCurveAEquivAt f g t₁ t₂) : ContDiffAt ℝ ∞ f t₁ := by
  rw [isCurveAEquivAt_def] at h; exact IsCurveCrEquivAt.contDiffAt_left hf hg h

end CurveAEquiv

/-! ### 3. Standard cusp normal form models and smooth root reparametrization -/

section CuspModels

/-- Monomial planar $(p, q)$-cusp model $t \mapsto (t^p, t^q)$. -/
def cuspModel (p q : ℕ) (t : ℝ) : ℝ² :=
  toLp 2 ![t ^ p, t ^ q]

/-- Definitional unfolding of `PaperLib.WaveFront.cuspModel`. -/
theorem cuspModel_def (p q : ℕ) : cuspModel p q = fun t : ℝ ↦ toLp 2 ![t ^ p, t ^ q] := by
  rfl

@[simp, grind =]
theorem cuspModel_apply_zero (p q : ℕ) (t : ℝ) : cuspModel p q t 0 = t ^ p := by
  simp [cuspModel]

@[simp, grind =]
theorem cuspModel_apply_one (p q : ℕ) (t : ℝ) : cuspModel p q t 1 = t ^ q := by
  simp [cuspModel]

/-- Positive normal form $t \mapsto (t^4, t^5 + t^7)$ of a $(4, 5)$-cusp with nonvanishing $7$-jet
invariant. -/
def cuspFiveFourPlusModel (t : ℝ) : ℝ² :=
  toLp 2 ![t ^ 4, t ^ 5 + t ^ 7]

/-- Definitional unfolding of `PaperLib.WaveFront.cuspFiveFourPlusModel`. -/
theorem cuspFiveFourPlusModel_def :
    cuspFiveFourPlusModel = fun t : ℝ ↦ toLp 2 ![t ^ 4, t ^ 5 + t ^ 7] := by
  rfl

@[simp, grind =]
theorem cuspFiveFourPlusModel_apply_zero (t : ℝ) : cuspFiveFourPlusModel t 0 = t ^ 4 := by
  simp [cuspFiveFourPlusModel]

@[simp, grind =]
theorem cuspFiveFourPlusModel_apply_one (t : ℝ) : cuspFiveFourPlusModel t 1 = t ^ 5 + t ^ 7 := by
  simp [cuspFiveFourPlusModel]

/-- Negative normal form $t \mapsto (t^4, t^5 - t^7)$ of a $(4, 5)$-cusp with nonvanishing $7$-jet
invariant. -/
def cuspFiveFourMinusModel (t : ℝ) : ℝ² :=
  toLp 2 ![t ^ 4, t ^ 5 - t ^ 7]

/-- Definitional unfolding of `PaperLib.WaveFront.cuspFiveFourMinusModel`. -/
theorem cuspFiveFourMinusModel_def :
    cuspFiveFourMinusModel = fun t : ℝ ↦ toLp 2 ![t ^ 4, t ^ 5 - t ^ 7] := by
  rfl

@[simp, grind =]
theorem cuspFiveFourMinusModel_apply_zero (t : ℝ) : cuspFiveFourMinusModel t 0 = t ^ 4 := by
  simp [cuspFiveFourMinusModel]

@[simp, grind =]
theorem cuspFiveFourMinusModel_apply_one (t : ℝ) :
    cuspFiveFourMinusModel t 1 = t ^ 5 - t ^ 7 := by
  simp [cuspFiveFourMinusModel]

private lemma contDiff_toLp_pair {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ toLp 2 ![a t, b t]) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private lemma contDiffAt_toLp_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {p : E} (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun q : E ↦ toLp 2 ![a q, b q]) p := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.contDiffAt.comp p ?_
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

/-- Global smoothness of `PaperLib.WaveFront.cuspModel`. -/
theorem contDiff_cuspModel (p q : ℕ) : ContDiff ℝ ∞ (cuspModel p q) :=
  contDiff_toLp_pair (by fun_prop) (by fun_prop)

/-- Global smoothness of `PaperLib.WaveFront.cuspFiveFourPlusModel`. -/
theorem contDiff_cuspFiveFourPlusModel : ContDiff ℝ ∞ cuspFiveFourPlusModel :=
  contDiff_toLp_pair (by fun_prop) (by fun_prop)

/-- Global smoothness of `PaperLib.WaveFront.cuspFiveFourMinusModel`. -/
theorem contDiff_cuspFiveFourMinusModel : ContDiff ℝ ∞ cuspFiveFourMinusModel :=
  contDiff_toLp_pair (by fun_prop) (by fun_prop)

/-- **Smooth $m$-th root reparametrization**: if $m \ge 1$ and $u : \mathbb{R} \to \mathbb{R}$ is
smooth at $0$ with $u(0) > 0$, then $\sigma(t) = t\, u(t)^{1/m}$ is smooth at $0$ with
$\sigma(0) = 0$, $\sigma'(0) > 0$, and $\sigma(t)^m = t^m u(t)$ near $0$. -/
theorem exists_contDiffAt_pow_reparam {m : ℕ} (hm : 1 ≤ m) {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ ∞ u 0) (hu0 : 0 < u 0) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContDiffAt ℝ ∞ σ 0 ∧ 0 < deriv σ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (σ t) ^ m = t ^ m * u t := by
  let v : ℝ → ℝ := fun t ↦ (u t) ^ ((m : ℝ)⁻¹)
  have hv : ContDiffAt ℝ ∞ v 0 := hu.rpow_const_of_ne hu0.ne'
  let σ : ℝ → ℝ := fun t ↦ t * v t
  have hσ_cd : ContDiffAt ℝ ∞ σ 0 := contDiffAt_id.mul hv
  have hv_diff : DifferentiableAt ℝ v 0 := (hv.of_le (by simp)).differentiableAt one_ne_zero
  have hσ_deriv : HasDerivAt σ (v 0) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    simpa [σ] using hid.fun_mul hv_diff.hasDerivAt
  have hσ'_pos : 0 < deriv σ 0 := by
    rw [hσ_deriv.deriv]
    exact Real.rpow_pos_of_pos hu0 _
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  refine ⟨σ, by simp [σ], hσ_cd, hσ'_pos, ?_⟩
  filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hu0)] with t ht
  dsimp only [σ, v]
  rw [mul_pow, ← Real.rpow_natCast (u t ^ (m : ℝ)⁻¹) m, ← Real.rpow_mul ht.le,
    inv_mul_cancel₀ hm_ne, Real.rpow_one]

end CuspModels

/-! ### 4. Elimination of flat perturbations along polynomially non-stationary coordinates -/

section FlatElimination

private lemma contDiffAt_infty_deriv {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ ∞ f x₀) :
    ContDiffAt ℝ ∞ (deriv f) x₀ := by
  refine contDiffAt_infty.mpr fun k ↦ ?_
  obtain ⟨U, hU_nhds, hU_cd⟩ :=
    hf.contDiffOn (m := (((k + 1 : ℕ) : ℕ∞) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hB : ContDiffOn ℝ ((k : ℕ∞) + 1) f (Metric.ball x₀ δ) :=
    (hU_cd.mono hball).of_le (by norm_cast)
  have hd : ContDiffOn ℝ k (deriv f) (Metric.ball x₀ δ) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mp hB).2.2
  exact hd.contDiffAt (Metric.ball_mem_nhds x₀ hδ)

private lemma hasDerivAt_zero_of_tendsto_deriv {a b : ℝ} (ha : a < 0) (hb : 0 < b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ioo a b))
    (hdiff : DifferentiableOn ℝ g (Ioo a b \ {0}))
    (htend : Tendsto (deriv g) (𝓝[≠] (0 : ℝ)) (𝓝 0)) :
    HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₁, hδ₁, hderiv_lt⟩ := htend ε hε
  have hmin_pos : 0 < min δ₁ (min (-a) b) := lt_min hδ₁ (lt_min (neg_pos.mpr ha) hb)
  refine ⟨min δ₁ (min (-a) b), hmin_pos, fun t ht_ne ht_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_dist ⊢
  have ht_lt₁ : |t| < δ₁ := ht_dist.trans_le (min_le_left _ _)
  have ht_ab : |t| < min (-a) b := ht_dist.trans_le (min_le_right _ _)
  have hta : -|t| > a := by linarith [(lt_min_iff.mp ht_ab).1]
  have htb : |t| < b := (lt_min_iff.mp ht_ab).2
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp ht_ne) with ht_neg | ht_pos
  · have hIcc : Icc t 0 ⊆ Ioo a b := fun z hz ↦
      ⟨by linarith [abs_of_neg ht_neg, hz.1], by linarith [hz.2]⟩
    have hIoo : Ioo t 0 ⊆ Ioo a b \ {0} := fun z hz ↦
      ⟨hIcc (Ioo_subset_Icc_self hz), ne_of_lt hz.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_deriv_eq_slope g ht_neg (hcont.mono hIcc) (hdiff.mono hIoo)
    have hc_ne : c ∈ ({0} : Set ℝ)ᶜ := mem_compl_singleton_iff.mpr (ne_of_lt hc_mem.2)
    have hc_dist : Dist.dist c 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc_mem.2]
      have hct : -c < -t := neg_lt_neg hc_mem.1
      rw [abs_of_neg ht_neg] at ht_lt₁
      exact hct.trans ht_lt₁
    have hslope : t⁻¹ • (g (0 + t) - g 0) = deriv g c := by
      rw [hc_eq, smul_eq_mul, zero_add]
      field_simp [ht_neg.ne]
      ring
    rw [hslope]
    simpa [Real.dist_eq, sub_zero] using hderiv_lt hc_ne hc_dist
  · have hIcc : Icc 0 t ⊆ Ioo a b := fun z hz ↦
      ⟨by linarith [hz.1], by linarith [abs_of_pos ht_pos, hz.2]⟩
    have hIoo : Ioo 0 t ⊆ Ioo a b \ {0} := fun z hz ↦
      ⟨hIcc (Ioo_subset_Icc_self hz), ne_of_gt hz.1⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_deriv_eq_slope g ht_pos (hcont.mono hIcc) (hdiff.mono hIoo)
    have hc_ne : c ∈ ({0} : Set ℝ)ᶜ := mem_compl_singleton_iff.mpr (ne_of_gt hc_mem.1)
    have hc_dist : Dist.dist c 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      exact hc_mem.2.trans (by rwa [abs_of_pos ht_pos] at ht_lt₁)
    have hslope : t⁻¹ • (g (0 + t) - g 0) = deriv g c := by
      rw [hc_eq, smul_eq_mul, zero_add, sub_zero, div_eq_inv_mul]
    rw [hslope]
    simpa [Real.dist_eq, sub_zero] using hderiv_lt hc_ne hc_dist

private lemma contDiffOn_of_punctured_tendsto_zero :
    ∀ (K : ℕ) {a b : ℝ} (_ha : a < 0) (_hb : 0 < b) {ψ : ℝ → ℝ},
      ContinuousOn ψ (Ioo a b) → ψ 0 = 0 →
      ContDiffOn ℝ K ψ (Ioo a b \ {0}) →
      (∀ k ≤ K, Tendsto (iteratedDeriv k ψ) (𝓝[≠] (0 : ℝ)) (𝓝 0)) →
      ContDiffOn ℝ K ψ (Ioo a b) ∧ ∀ k ≤ K, iteratedDeriv k ψ 0 = 0
  | 0, a, b, _, _, ψ, hcont, h0, _, _ =>
    ⟨contDiffOn_zero.mpr hcont, fun k hk ↦ by
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa [iteratedDeriv_zero] using h0⟩
  | K + 1, a, b, ha, hb, ψ, hcont, h0, hcd, htend => by
    have hopen_punc : IsOpen (Ioo a b \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
    have hcd' : ContDiffOn ℝ ((K : ℕ∞) + 1) ψ (Ioo a b \ {0}) := by
      simpa [Nat.cast_add, Nat.cast_one] using hcd
    have hpunc := (contDiffOn_succ_iff_deriv_of_isOpen hopen_punc).mp hcd'
    have hd0 : HasDerivAt ψ 0 0 :=
      hasDerivAt_zero_of_tendsto_deriv ha hb hcont hpunc.1
        (by simpa [iteratedDeriv_one] using htend 1 (Nat.succ_le_succ (Nat.zero_le K)))
    have hdiff_all : DifferentiableOn ℝ ψ (Ioo a b) := fun y hy ↦ by
      by_cases hy0 : y = 0
      · subst hy0
        exact hd0.differentiableAt.differentiableWithinAt
      · exact ((hpunc.1 y ⟨hy, hy0⟩).differentiableAt
          (hopen_punc.mem_nhds ⟨hy, hy0⟩)).differentiableWithinAt
    have hd_zero : deriv ψ 0 = 0 := hd0.deriv
    have hd_cont : ContinuousOn (deriv ψ) (Ioo a b) := fun y hy ↦ by
      by_cases hy0 : y = 0
      · subst hy0
        refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_iff_punctured_nhds, hd_zero]
        simpa [iteratedDeriv_one] using htend 1 (Nat.succ_le_succ (Nat.zero_le K))
      · exact (hpunc.2.2.continuousOn y ⟨hy, hy0⟩).continuousAt
          (hopen_punc.mem_nhds ⟨hy, hy0⟩) |>.continuousWithinAt
    have htend_d : ∀ j ≤ K, Tendsto (iteratedDeriv j (deriv ψ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      fun j hj ↦ by
        rw [← iteratedDeriv_succ']
        exact htend (j + 1) (Nat.succ_le_succ hj)
    obtain ⟨hd_cd, hd_van⟩ :=
      contDiffOn_of_punctured_tendsto_zero K ha hb hd_cont hd_zero hpunc.2.2 htend_d
    have hres : ContDiffOn ℝ ((K : ℕ∞) + 1) ψ (Ioo a b) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
        ⟨hdiff_all, fun h ↦ by simp at h, hd_cd⟩
    refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using hres, fun k hk ↦ ?_⟩
    cases k with
    | zero => simpa [iteratedDeriv_zero] using h0
    | succ j =>
      rw [iteratedDeriv_succ']
      exact hd_van j (Nat.le_of_succ_le_succ hk)

private def flatNum (Y r : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => r
  | k + 1 => fun s ↦
      deriv (flatNum Y r k) s * deriv Y s - (2 * k : ℝ) * flatNum Y r k s * deriv (deriv Y) s

private lemma flatNum_contDiffAt_and_isFlatDerivAt {Y r : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0) (hr : ContDiffAt ℝ ∞ r 0) (hr_flat : ContDiff.IsFlatDerivAt r 0) :
    ∀ k : ℕ, ContDiffAt ℝ ∞ (flatNum Y r k) 0 ∧ ContDiff.IsFlatDerivAt (flatNum Y r k) 0
  | 0 => ⟨hr, hr_flat⟩
  | k + 1 => by
    obtain ⟨hk_cd, hk_flat⟩ := flatNum_contDiffAt_and_isFlatDerivAt hY hr hr_flat k
    have hdP_cd : ContDiffAt ℝ ∞ (deriv (flatNum Y r k)) 0 := contDiffAt_infty_deriv hk_cd
    have hdP_flat : ContDiff.IsFlatDerivAt (deriv (flatNum Y r k)) 0 := by
      simpa [iteratedDeriv_one] using hk_flat.iteratedDeriv 1
    have hdY_cd : ContDiffAt ℝ ∞ (deriv Y) 0 := contDiffAt_infty_deriv hY
    have hddY_cd : ContDiffAt ℝ ∞ (deriv (deriv Y)) 0 := contDiffAt_infty_deriv hdY_cd
    have ht1_cd : ContDiffAt ℝ ∞ (fun s ↦ deriv (flatNum Y r k) s * deriv Y s) 0 :=
      hdP_cd.mul hdY_cd
    have ht2_cd : ContDiffAt ℝ ∞ (fun s ↦ (2 * k : ℝ) * flatNum Y r k s * deriv (deriv Y) s) 0 :=
      (contDiffAt_const.mul hk_cd).mul hddY_cd
    have ht1_flat : ContDiff.IsFlatDerivAt (fun s ↦ deriv (flatNum Y r k) s * deriv Y s) 0 :=
      hdP_flat.mul_right hdP_cd hdY_cd
    have ht2_flat :
        ContDiff.IsFlatDerivAt (fun s ↦ (2 * k : ℝ) * flatNum Y r k s * deriv (deriv Y) s) 0 :=
      (hk_flat.mul_left contDiffAt_const hk_cd).mul_right (contDiffAt_const.mul hk_cd) hddY_cd
    exact ⟨ht1_cd.sub ht2_cd, ht1_flat.sub ht1_cd ht2_cd ht2_flat⟩

private lemma flatNum_succ (Y r : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    flatNum Y r (k + 1) s =
      deriv (flatNum Y r k) s * deriv Y s - (2 * k : ℝ) * flatNum Y r k s * deriv (deriv Y) s :=
  rfl

private lemma flatNum_contDiffOn {Y r : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {K : ℕ}
    (hY : ContDiffOn ℝ (((K + 2 : ℕ) : ℕ∞) : ℕ∞ω) Y U)
    (hr : ContDiffOn ℝ (((K + 1 : ℕ) : ℕ∞) : ℕ∞ω) r U) :
    ∀ k ≤ K, ContDiffOn ℝ (((K + 1 - k : ℕ) : ℕ∞) : ℕ∞ω) (flatNum Y r k) U
  | 0, _ => hr
  | k + 1, hk => by
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    have hprev := flatNum_contDiffOn hU hY hr k hk'
    have hprev' : ContDiffOn ℝ (((K - k : ℕ) : ℕ∞) + 1) (flatNum Y r k) U :=
      hprev.of_le (by norm_cast; omega)
    have hdP : ContDiffOn ℝ (((K - k : ℕ) : ℕ∞) : ℕ∞ω) (deriv (flatNum Y r k)) U :=
      ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hprev').2.2
    have hY' : ContDiffOn ℝ (((K + 1 : ℕ) : ℕ∞) + 1) Y U := hY.of_le (by norm_cast)
    have hdY : ContDiffOn ℝ (((K + 1 : ℕ) : ℕ∞) : ℕ∞ω) (deriv Y) U :=
      ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hY').2.2
    have hdY' : ContDiffOn ℝ (((K : ℕ) : ℕ∞) + 1) (deriv Y) U := hdY.of_le (by norm_cast)
    have hddY : ContDiffOn ℝ (((K : ℕ) : ℕ∞) : ℕ∞ω) (deriv (deriv Y)) U :=
      ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hdY').2.2
    rw [show K + 1 - (k + 1) = K - k by omega]
    refine (hdP.mul (hdY.of_le (by norm_cast; omega))).sub ?_
    exact ((contDiffOn_const.mul (hprev.of_le (by norm_cast; omega))).mul
      (hddY.of_le (by norm_cast; omega)))

private lemma strictMonoOn_Icc_of_deriv_lower_bound {Y : ℝ → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hcont : ContinuousOn Y (Icc (-δ₁) δ₁))
    (hpos : ∀ s ∈ Icc (-δ₁) δ₁, s ≠ 0 → 0 < deriv Y s) :
    StrictMonoOn Y (Icc (-δ₁) δ₁) := by
  have hneg : StrictMonoOn Y (Icc (-δ₁) 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_right hδ₁.le))
      fun s hs ↦ by
        rw [interior_Icc] at hs
        exact hpos s ⟨hs.1.le, hs.2.le.trans hδ₁.le⟩ (ne_of_lt hs.2)
  have hpos' : StrictMonoOn Y (Icc 0 δ₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hδ₁.le))) fun s hs ↦ by
        rw [interior_Icc] at hs
        exact hpos s ⟨(neg_nonpos.mpr hδ₁.le).trans hs.1.le, hs.2.le⟩ (ne_of_gt hs.1)
  intro a ha b hb hab
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hneg ⟨ha.1, hab.le.trans hb0⟩ ⟨hb.1, hb0⟩ hab
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact hpos' ⟨ha0, ha.2⟩ ⟨hb0.le, hb.2⟩ hab
    · exact (hneg ⟨ha.1, ha0.le⟩ ⟨neg_nonpos.mpr hδ₁.le, le_rfl⟩ ha0).trans
        (hpos' ⟨le_rfl, hδ₁.le⟩ ⟨hb0.le, hb.2⟩ hb0)

private lemma bijOn_Icc_of_strictMonoOn {Y : ℝ → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hcont : ContinuousOn Y (Icc (-δ₁) δ₁)) (hmono : StrictMonoOn Y (Icc (-δ₁) δ₁)) :
    Set.BijOn Y (Icc (-δ₁) δ₁) (Icc (Y (-δ₁)) (Y δ₁)) :=
  ⟨fun _ hs ↦ ⟨hmono.monotoneOn (left_mem_Icc.mpr (by linarith)) hs hs.1,
      hmono.monotoneOn hs (right_mem_Icc.mpr (by linarith)) hs.2⟩,
    hmono.injOn, intermediate_value_Icc (by linarith) hcont⟩

private lemma image_Ioo_subset_of_strictMonoOn {Y : ℝ → ℝ} {δ₁ η : ℝ} (hδ₁ : 0 < δ₁)
    (hmono : StrictMonoOn Y (Icc (-δ₁) δ₁)) (hη : 0 < η) (hηδ : η ≤ δ₁) :
    Ioo (Y (-η)) (Y η) ⊆ Ioo (Y (-δ₁)) (Y δ₁) := fun _ hy ↦
  ⟨(hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)).trans_lt hy.1,
    hy.2.trans_le (hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hηδ)⟩

private lemma invFunOn_Icc_mem_Ioo {Y : ℝ → ℝ} {δ₁ η y : ℝ} (hδ₁ : 0 < δ₁)
    (hmono : StrictMonoOn Y (Icc (-δ₁) δ₁))
    (hBij : Set.BijOn Y (Icc (-δ₁) δ₁) (Icc (Y (-δ₁)) (Y δ₁)))
    (hη : 0 < η) (hηδ : η ≤ δ₁) (hy : y ∈ Ioo (Y (-η)) (Y η)) :
    Function.invFunOn Y (Icc (-δ₁) δ₁) y ∈ Ioo (-η) η := by
  have hsub := Ioo_subset_Icc_self (image_Ioo_subset_of_strictMonoOn hδ₁ hmono hη hηδ hy)
  have hmem := hBij.surjOn.mapsTo_invFunOn hsub
  have hYτ : Y (Function.invFunOn Y (Icc (-δ₁) δ₁) y) = y := hBij.invOn_invFunOn.2 hsub
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have := hmono.monotoneOn hmem ⟨by linarith, by linarith⟩ hle
    linarith [hy.1]
  · by_contra hge; push Not at hge
    have := hmono.monotoneOn ⟨by linarith, by linarith⟩ hmem hge
    linarith [hy.2]

private lemma invFunOn_Icc_contDiffAt {Y : ℝ → ℝ} {δ₁ η y : ℝ} {m : ℕ∞ω} (hδ₁ : 0 < δ₁)
    (hmono : StrictMonoOn Y (Icc (-δ₁) δ₁))
    (hBij : Set.BijOn Y (Icc (-δ₁) δ₁) (Icc (Y (-δ₁)) (Y δ₁)))
    (hY0 : Y 0 = 0) (hpos : ∀ s ∈ Icc (-δ₁) δ₁, s ≠ 0 → 0 < deriv Y s)
    (hη : 0 < η) (hηδ : η ≤ δ₁) (hm : 1 ≤ m) (hy : y ∈ Ioo (Y (-η)) (Y η)) (hy0 : y ≠ 0)
    (hY_at : ContDiffAt ℝ m Y (Function.invFunOn Y (Icc (-δ₁) δ₁) y)) :
    ContDiffAt ℝ m (Function.invFunOn Y (Icc (-δ₁) δ₁)) y ∧
      deriv (Function.invFunOn Y (Icc (-δ₁) δ₁)) y =
        (deriv Y (Function.invFunOn Y (Icc (-δ₁) δ₁) y))⁻¹ := by
  let τ := Function.invFunOn Y (Icc (-δ₁) δ₁)
  have hJ := image_Ioo_subset_of_strictMonoOn hδ₁ hmono hη hηδ hy
  have hs_mem : τ y ∈ Ioo (-η) η := invFunOn_Icc_mem_Ioo hδ₁ hmono hBij hη hηδ hy
  have hs_Icc : τ y ∈ Icc (-δ₁) δ₁ := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
  have hYτ : Y (τ y) = y := hBij.invOn_invFunOn.2 (Ioo_subset_Icc_self hJ)
  have hs0 : τ y ≠ 0 := fun h0 ↦ hy0 (by rw [← hYτ, h0, hY0])
  have hdY_pos : 0 < deriv Y (τ y) := hpos (τ y) hs_Icc hs0
  let L₁ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hdY_pos.ne')
  have hY_diff : DifferentiableAt ℝ Y (τ y) := (hY_at.of_le hm).differentiableAt one_ne_zero
  have hY_fderiv : HasFDerivAt Y (L₁ : ℝ →L[ℝ] ℝ) (τ y) := by
    refine hY_diff.hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext; simp [L₁, ContinuousLinearEquiv.unitsEquivAut_apply]
  have hm0 : m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hm)
  let e := hY_at.toOpenPartialHomeomorph Y hY_fderiv hm0
  have he_symm_cd : ContDiffAt ℝ m e.symm y := by
    have h := hY_at.to_localInverse hY_fderiv hm0
    rwa [hYτ] at h
  have he_symm_y : e.symm y = τ y := by
    have h := e.left_inv (hY_at.mem_toOpenPartialHomeomorph_source hY_fderiv hm0)
    change e.symm (Y (τ y)) = τ y at h
    rwa [hYτ] at h
  have hy_tgt : y ∈ e.target :=
    hYτ ▸ hY_at.image_mem_toOpenPartialHomeomorph_target hY_fderiv hm0
  have he_in : ∀ᶠ z in 𝓝 y, e.symm z ∈ Icc (-δ₁) δ₁ := by
    have hnhds : Ioo (-δ₁) δ₁ ∈ 𝓝 (e.symm y) := by
      rw [he_symm_y]; exact Ioo_mem_nhds (by linarith [hs_mem.1]) (by linarith [hs_mem.2])
    filter_upwards [he_symm_cd.continuousAt.eventually hnhds] with _ hz
    exact Ioo_subset_Icc_self hz
  have hτ_eq_e : τ =ᶠ[𝓝 y] e.symm := by
    filter_upwards [Ioo_mem_nhds hJ.1 hJ.2, e.open_target.mem_nhds hy_tgt, he_in] with
      z hz_J hz_tgt hz_Icc
    exact hmono.injOn (hBij.surjOn.mapsTo_invFunOn (Ioo_subset_Icc_self hz_J)) hz_Icc
      ((hBij.invOn_invFunOn.2 (Ioo_subset_Icc_self hz_J)).trans (e.right_inv hz_tgt).symm)
  have hτ_cd : ContDiffAt ℝ m τ y := he_symm_cd.congr_of_eventuallyEq hτ_eq_e
  have hτ_diff : DifferentiableAt ℝ τ y := (hτ_cd.of_le hm).differentiableAt one_ne_zero
  have hcomp_id : (Y ∘ τ) =ᶠ[𝓝 y] id := by
    filter_upwards [Ioo_mem_nhds hJ.1 hJ.2] with z hz
    exact hBij.invOn_invFunOn.2 (Ioo_subset_Icc_self hz)
  have hmul : deriv Y (τ y) * deriv τ y = 1 := by
    have hd := hcomp_id.deriv_eq
    rw [deriv_id] at hd
    rw [← hd, deriv_comp y hY_diff hτ_diff]
  exact ⟨hτ_cd, eq_inv_of_mul_eq_one_right hmul⟩

/-- **Flat-perturbation elimination for germs**: if $Y : \mathbb{R} \to \mathbb{R}$ is smooth at
$0$ with $Y(0) = 0$ and $Y'(s) \ge c |s|^d$ on $(-\delta, \delta) \setminus \{0\}$ ($\delta, c >
0$), and $r : \mathbb{R} \to \mathbb{R}$ is smooth and flat at $0$, then there exists $\psi :
\mathbb{R} \to \mathbb{R}$ that is smooth and flat at $0$ and satisfies $\psi(Y(s)) = r(s)$
for all $s$ near $0$. -/
theorem exists_contDiffAt_isFlatDerivAt_comp_eq {Y r : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0) (hY0 : Y 0 = 0)
    (hr : ContDiffAt ℝ ∞ r 0) (hr_flat : ContDiff.IsFlatDerivAt r 0)
    (hderiv : ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d : ℕ,
      ∀ s : ℝ, |s| < δ → s ≠ 0 → c * |s| ^ d ≤ deriv Y s) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ ∞ ψ 0 ∧ ContDiff.IsFlatDerivAt ψ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ψ (Y s) = r s := by
  obtain ⟨δ, hδ, c, hc, d, hY_lb⟩ := hderiv
  obtain ⟨UY, hUY_nhds, hUY_cd⟩ :=
    hY.contDiffOn (m := ((1 : ℕ∞) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp hUY_nhds
  let δ₁ : ℝ := min δ δ₀ / 2
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁_lt_δ : δ₁ < δ := by dsimp only [δ₁]; linarith [min_le_left δ δ₀]
  have hIcc_sub : Icc (-δ₁) δ₁ ⊆ UY := fun s hs ↦ hball₀ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hδ₁_lt_δ₀ : δ₁ < δ₀ := by dsimp only [δ₁]; linarith [min_le_right δ δ₀]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hY_cont : ContinuousOn Y (Icc (-δ₁) δ₁) := (hUY_cd.mono hIcc_sub).continuousOn
  have hY_pos : ∀ s ∈ Icc (-δ₁) δ₁, s ≠ 0 → 0 < deriv Y s := fun s hs hs0 ↦ by
    have habs : |s| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact lt_of_lt_of_le (mul_pos hc (pow_pos (abs_pos.mpr hs0) d)) (hY_lb s habs hs0)
  have hmono : StrictMonoOn Y (Icc (-δ₁) δ₁) :=
    strictMonoOn_Icc_of_deriv_lower_bound hδ₁ hY_cont hY_pos
  have hBij := bijOn_Icc_of_strictMonoOn hδ₁ hY_cont hmono
  let τ : ℝ → ℝ := Function.invFunOn Y (Icc (-δ₁) δ₁)
  have hInv := hBij.invOn_invFunOn
  have hτ_left : ∀ s ∈ Icc (-δ₁) δ₁, τ (Y s) = s := hInv.1
  have hτ_right : ∀ y ∈ Icc (Y (-δ₁)) (Y δ₁), Y (τ y) = y := hInv.2
  have hτ_maps : ∀ y ∈ Icc (Y (-δ₁)) (Y δ₁), τ y ∈ Icc (-δ₁) δ₁ := hBij.surjOn.mapsTo_invFunOn
  have hτ_Ioo : ∀ {η : ℝ}, 0 < η → η ≤ δ₁ → ∀ y ∈ Ioo (Y (-η)) (Y η), τ y ∈ Ioo (-η) η :=
    fun hη hηδ _ hy ↦ invFunOn_Icc_mem_Ioo hδ₁ hmono hBij hη hηδ hy
  have hτ_contAt : ∀ y ∈ Ioo (Y (-δ₁)) (Y δ₁), ContinuousAt τ y := fun y₀ hy₀ ↦ by
    have hs₀ : τ y₀ ∈ Ioo (-δ₁) δ₁ := hτ_Ioo hδ₁ le_rfl y₀ hy₀
    have hYs₀ : Y (τ y₀) = y₀ := hτ_right y₀ (Ioo_subset_Icc_self hy₀)
    rw [ContinuousAt, (nhds_basis_Ioo (τ y₀)).tendsto_right_iff]
    intro p hp
    let a' : ℝ := max p.1 (-δ₁)
    let b' : ℝ := min p.2 δ₁
    have ha'_lt : a' < τ y₀ := max_lt hp.1 hs₀.1
    have hb'_gt : τ y₀ < b' := lt_min hp.2 hs₀.2
    have ha'_mem : a' ∈ Icc (-δ₁) δ₁ := ⟨le_max_right _ _, ha'_lt.le.trans hs₀.2.le⟩
    have hb'_mem : b' ∈ Icc (-δ₁) δ₁ := ⟨hs₀.1.le.trans hb'_gt.le, min_le_right _ _⟩
    have hYa' : Y a' < y₀ := hYs₀ ▸ hmono ha'_mem (Ioo_subset_Icc_self hs₀) ha'_lt
    have hYb' : y₀ < Y b' := hYs₀ ▸ hmono (Ioo_subset_Icc_self hs₀) hb'_mem hb'_gt
    filter_upwards [Ioo_mem_nhds hYa' hYb'] with y hy
    have hy_Icc : y ∈ Icc (Y (-δ₁)) (Y δ₁) :=
      ⟨(hmono.monotoneOn (left_mem_Icc.mpr (by linarith)) ha'_mem
          (le_max_right _ _)).trans hy.1.le,
        hy.2.le.trans (hmono.monotoneOn hb'_mem (right_mem_Icc.mpr (by linarith))
          (min_le_right _ _))⟩
    have hτy_mem := hτ_maps y hy_Icc
    have hYτy : Y (τ y) = y := hτ_right y hy_Icc
    have h1 : a' < τ y := by
      by_contra hle; push Not at hle
      have := hmono.monotoneOn hτy_mem ha'_mem hle; linarith [hy.1]
    have h2 : τ y < b' := by
      by_contra hge; push Not at hge
      have := hmono.monotoneOn hb'_mem hτy_mem hge; linarith [hy.2]
    exact ⟨(le_max_left p.1 (-δ₁)).trans_lt h1, h2.trans_le (min_le_left p.2 δ₁)⟩
  let ψ : ℝ → ℝ := fun y ↦ r (τ y)
  have hτ0 : τ 0 = 0 := by simpa [hY0] using hτ_left 0 ⟨by linarith, by linarith⟩
  have hr0 : r 0 = 0 := by
    simpa [iteratedDeriv_zero] using (ContDiff.isFlatDerivAt_iff r 0).mp hr_flat 0
  have hψ0 : ψ 0 = 0 := by simp [ψ, hτ0, hr0]
  have hcomp_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ψ (Y s) = r s := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁] with s hs
    simp [ψ, hτ_left s (Ioo_subset_Icc_self hs)]
  have hOnK : ∀ K : ℕ, ∃ η > (0 : ℝ), η ≤ δ₁ ∧
      ContDiffOn ℝ K ψ (Ioo (Y (-η)) (Y η)) ∧ ∀ k ≤ K, iteratedDeriv k ψ 0 = 0 := fun K ↦ by
    obtain ⟨VY, hVY_nhds, hVY_cd⟩ :=
      hY.contDiffOn (m := (((K + 2 : ℕ) : ℕ∞) : ℕ∞ω)) (by simp)
        (fun h ↦ absurd (WithTop.coe_inj.mp h) (ENat.natCast_ne_top _))
    obtain ⟨Vr, hVr_nhds, hVr_cd⟩ :=
      hr.contDiffOn (m := (((K + 1 : ℕ) : ℕ∞) : ℕ∞ω)) (by simp)
        (fun h ↦ absurd (WithTop.coe_inj.mp h) (ENat.natCast_ne_top _))
    obtain ⟨εY, hεY, hbY⟩ := Metric.mem_nhds_iff.mp hVY_nhds
    obtain ⟨εr, hεr, hbr⟩ := Metric.mem_nhds_iff.mp hVr_nhds
    let η : ℝ := min δ₁ (min (εY / 2) (εr / 2))
    have hη : 0 < η := by positivity
    have hη_le : η ≤ δ₁ := min_le_left _ _
    have hη_εY : η ≤ εY / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_εr : η ≤ εr / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hIoo_VY : Ioo (-η) η ⊆ VY := fun s hs ↦ hbY <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hIoo_Vr : Ioo (-η) η ⊆ Vr := fun s hs ↦ hbr <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hY_K : ContDiffOn ℝ (((K + 2 : ℕ) : ℕ∞) : ℕ∞ω) Y (Ioo (-η) η) := hVY_cd.mono hIoo_VY
    have hr_K : ContDiffOn ℝ (((K + 1 : ℕ) : ℕ∞) : ℕ∞ω) r (Ioo (-η) η) := hVr_cd.mono hIoo_Vr
    have hYn : Y (-η) < 0 := hY0 ▸ hmono ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (neg_lt_zero.mpr hη)
    have hYp : 0 < Y η := hY0 ▸ hmono ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hη
    have hJ_sub : Ioo (Y (-η)) (Y η) ⊆ Ioo (Y (-δ₁)) (Y δ₁) :=
      image_Ioo_subset_of_strictMonoOn hδ₁ hmono hη hη_le
    have hτ_smooth : ∀ y ∈ Ioo (Y (-η)) (Y η), y ≠ 0 →
        ContDiffAt ℝ (((K + 2 : ℕ) : ℕ∞) : ℕ∞ω) τ y ∧ deriv τ y = (deriv Y (τ y))⁻¹ :=
      fun y hy hy0 ↦ invFunOn_Icc_contDiffAt hδ₁ hmono hBij hY0 hY_pos hη hη_le
        (by norm_cast; omega) hy hy0
        (hY_K.contDiffAt (Ioo_mem_nhds (hτ_Ioo hη hη_le y hy).1 (hτ_Ioo hη hη_le y hy).2))
    have hψ_punc : ContDiffOn ℝ K ψ (Ioo (Y (-η)) (Y η) \ {0}) := fun y hy ↦ by
      have hτ_cd : ContDiffAt ℝ K τ y :=
        (hτ_smooth y hy.1 hy.2).1.of_le (by norm_cast; omega)
      have hr_at : ContDiffAt ℝ K r (τ y) :=
        (hr_K.contDiffAt (Ioo_mem_nhds (hτ_Ioo hη hη_le y hy.1).1
          (hτ_Ioo hη hη_le y hy.1).2)).of_le (by norm_cast; omega)
      exact (hr_at.comp y hτ_cd).contDiffWithinAt
    have hψ_cont : ContinuousOn ψ (Ioo (Y (-η)) (Y η)) := fun y hy ↦
      ((hr_K.continuousOn (τ y) (hτ_Ioo hη hη_le y hy)).continuousAt
        (Ioo_mem_nhds (hτ_Ioo hη hη_le y hy).1 (hτ_Ioo hη hη_le y hy).2)).comp
          (hτ_contAt y (hJ_sub hy)) |>.continuousWithinAt
    have hψ_iter : ∀ k ≤ K, ∀ y ∈ Ioo (Y (-η)) (Y η), y ≠ 0 →
        iteratedDeriv k ψ y = flatNum Y r k (τ y) / (deriv Y (τ y)) ^ (2 * k) := by
      intro k hk
      induction k with
      | zero => intro y _ _; simp [flatNum, ψ]
      | succ k ih =>
        intro y hy hy0
        have hk' : k ≤ K := Nat.le_of_succ_le hk
        have hopen_p : IsOpen (Ioo (Y (-η)) (Y η) \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
        have hev : iteratedDeriv k ψ =ᶠ[𝓝 y]
            fun z ↦ flatNum Y r k (τ z) / (deriv Y (τ z)) ^ (2 * k) := by
          filter_upwards [hopen_p.mem_nhds ⟨hy, hy0⟩] with z hz
          exact ih hk' z hz.1 hz.2
        rw [iteratedDeriv_succ, hev.deriv_eq]
        have hs_mem : τ y ∈ Ioo (-η) η := hτ_Ioo hη hη_le y hy
        have hs_Icc : τ y ∈ Icc (-δ₁) δ₁ := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
        have hYτ : Y (τ y) = y := hτ_right y (Ioo_subset_Icc_self (hJ_sub hy))
        have hs0 : τ y ≠ 0 := fun h0 ↦ hy0 (by rw [← hYτ, h0, hY0])
        have hdY_ne : deriv Y (τ y) ≠ 0 := (hY_pos (τ y) hs_Icc hs0).ne'
        obtain ⟨hτ_cd, hτ_d⟩ := hτ_smooth y hy hy0
        have hτ_da : HasDerivAt τ (deriv Y (τ y))⁻¹ y :=
          hτ_d ▸ ((hτ_cd.of_le (by norm_cast; omega)).differentiableAt one_ne_zero).hasDerivAt
        have hPk_on := flatNum_contDiffOn isOpen_Ioo hY_K hr_K k hk'
        have hK_le : 1 ≤ K + 1 - k := by omega
        have hPk_da : HasDerivAt (flatNum Y r k) (deriv (flatNum Y r k) (τ y)) (τ y) :=
          (((hPk_on.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).of_le
            (by norm_cast)).differentiableAt one_ne_zero).hasDerivAt
        have hY_K' : ContDiffOn ℝ (((K + 1 : ℕ) : ℕ∞) + 1) Y (Ioo (-η) η) :=
          hY_K.of_le (by norm_cast)
        have hdY_on : ContDiffOn ℝ (((K + 1 : ℕ) : ℕ∞) : ℕ∞ω) (deriv Y) (Ioo (-η) η) :=
          ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hY_K').2.2
        have h1_le_K1 : 1 ≤ K + 1 := by omega
        have hdY_da : HasDerivAt (deriv Y) (deriv (deriv Y) (τ y)) (τ y) :=
          (((hdY_on.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).of_le
            (by norm_cast)).differentiableAt one_ne_zero).hasDerivAt
        cases k with
        | zero =>
          simp only [pow_zero, div_one, flatNum, Nat.cast_zero, mul_zero,
            zero_mul, sub_zero, Nat.zero_add, mul_one]
          have hcomp_da : HasDerivAt (fun z ↦ r (τ z)) (deriv r (τ y) * (deriv Y (τ y))⁻¹) y :=
            hPk_da.comp y hτ_da
          rw [hcomp_da.deriv]
          field_simp [hdY_ne]
        | succ m =>
          have hnum_da := hPk_da.comp y hτ_da
          have hden_da := (hdY_da.comp y hτ_da).pow (2 * (m + 1))
          have hdiv_da := hnum_da.div hden_da (pow_ne_zero _ hdY_ne)
          have hdiv_eq : (fun z ↦ flatNum Y r (m + 1) (τ z) / deriv Y (τ z) ^ (2 * (m + 1))) =
              (flatNum Y r (m + 1) ∘ τ) / ((deriv Y ∘ τ) ^ (2 * (m + 1))) := rfl
          rw [hdiv_eq, hdiv_da.deriv, flatNum_succ]
          simp only [Function.comp_apply, Pi.pow_apply]
          have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          have hp1 : deriv Y (τ y) ^ (2 * (m + 1)) =
              deriv Y (τ y) ^ (2 * m + 1) * deriv Y (τ y) := by rw [← pow_succ]; congr 1
          have hp2 : deriv Y (τ y) ^ (2 * (m + 1 + 1)) =
              deriv Y (τ y) ^ (2 * m + 1) * deriv Y (τ y) ^ 3 := by rw [← pow_add]; congr 1
          rw [hexp, hp1, hp2]
          push_cast
          field_simp [hdY_ne]
    have htend : ∀ k ≤ K, Tendsto (iteratedDeriv k ψ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := fun k hk ↦ by
      obtain ⟨hPk_cd, hPk_flat⟩ := flatNum_contDiffAt_and_isFlatDerivAt hY hr hr_flat k
      obtain ⟨C, hC_pos, hPk_bd⟩ := hPk_flat.exists_bound_pow hPk_cd (2 * k * d + 1)
      obtain ⟨εb, hεb, hball_bd⟩ := Metric.mem_nhds_iff.mp hPk_bd
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let B : ℝ := C / c ^ (2 * k)
      have hB_pos : 0 < B := by positivity
      let ρ : ℝ := min η (min εb (ε / (2 * B)))
      have hρ : 0 < ρ := by positivity
      have hρ_le_η : ρ ≤ η := min_le_left _ _
      have hYρn : Y (-ρ) < 0 := hY0 ▸ hmono ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (neg_lt_zero.mpr hρ)
      have hYρp : 0 < Y ρ := hY0 ▸ hmono ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hρ
      have hYρ_min : 0 < min (-Y (-ρ)) (Y ρ) := lt_min (neg_pos.mpr hYρn) hYρp
      refine ⟨min (-Y (-ρ)) (Y ρ), hYρ_min, fun y hy_ne hy_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hy_dist ⊢
      have hy_Jρ : y ∈ Ioo (Y (-ρ)) (Y ρ) := by
        have h1 := (lt_min_iff.mp hy_dist).1
        have h2 := (lt_min_iff.mp hy_dist).2
        rw [abs_lt] at h1 h2
        exact ⟨by linarith [h1.1], h2.2⟩
      have hy_Jη : y ∈ Ioo (Y (-η)) (Y η) := by
        have h1 : Y (-η) ≤ Y (-ρ) :=
          hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have h2 : Y ρ ≤ Y η :=
          hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hρ_le_η
        exact ⟨h1.trans_lt hy_Jρ.1, hy_Jρ.2.trans_le h2⟩
      have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy_ne
      rw [hψ_iter k hk y hy_Jη hy0]
      have hs_ρ : τ y ∈ Ioo (-ρ) ρ := hτ_Ioo hρ (hρ_le_η.trans hη_le) y hy_Jρ
      have hs_abs : |τ y| < ρ := abs_lt.mpr hs_ρ
      have hYτ : Y (τ y) = y := hτ_right y (Ioo_subset_Icc_self (hJ_sub hy_Jη))
      have hs0 : τ y ≠ 0 := fun h0 ↦ hy0 (by rw [← hYτ, h0, hY0])
      have hs_δ : |τ y| < δ := hs_abs.trans_le ((hρ_le_η.trans hη_le).trans hδ₁_lt_δ.le)
      have hdY_lb : c * |τ y| ^ d ≤ deriv Y (τ y) := hY_lb (τ y) hs_δ hs0
      have hdY_pow : (c ^ (2 * k)) * |τ y| ^ (2 * k * d) ≤ (deriv Y (τ y)) ^ (2 * k) := by
        calc (c ^ (2 * k)) * |τ y| ^ (2 * k * d)
            = (c * |τ y| ^ d) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm d]
          _ ≤ (deriv Y (τ y)) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) hdY_lb (2 * k)
      have hs_εb : τ y ∈ Metric.ball (0 : ℝ) εb := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact hs_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hPk_le : |flatNum Y r k (τ y)| ≤ C * |τ y| ^ (2 * k * d + 1) := by
        simpa [Real.norm_eq_abs] using hball_bd hs_εb
      have hpos_den : 0 < (c ^ (2 * k)) * |τ y| ^ (2 * k * d) :=
        mul_pos (pow_pos hc _) (pow_pos (abs_pos.mpr hs0) _)
      have hquot_le : |flatNum Y r k (τ y) / (deriv Y (τ y)) ^ (2 * k)| ≤ B * |τ y| := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le hpos_den hdY_pow)]
        calc |flatNum Y r k (τ y)| / (deriv Y (τ y)) ^ (2 * k)
            ≤ (C * |τ y| ^ (2 * k * d + 1)) / ((c ^ (2 * k)) * |τ y| ^ (2 * k * d)) :=
              div_le_div₀ (by positivity) hPk_le hpos_den hdY_pow
          _ = B * |τ y| := by
              dsimp only [B]
              rw [pow_succ]
              have hne_s : |τ y| ^ (2 * k * d) ≠ 0 := pow_ne_zero _ (abs_pos.mpr hs0).ne'
              have hne_c : c ^ (2 * k) ≠ 0 := pow_ne_zero _ hc.ne'
              field_simp [hne_s, hne_c]
      have hs_small : |τ y| < ε / (2 * B) :=
        hs_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc |flatNum Y r k (τ y) / (deriv Y (τ y)) ^ (2 * k)|
          ≤ B * |τ y| := hquot_le
        _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hs_small hB_pos
        _ = ε / 2 := by field_simp [hB_pos.ne']
        _ < ε := half_lt_self hε
    obtain ⟨hcd_J, hvan_J⟩ :=
      contDiffOn_of_punctured_tendsto_zero K hYn hYp hψ_cont hψ0 hψ_punc htend
    exact ⟨η, hη, hη_le, hcd_J, hvan_J⟩
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 := by
    refine contDiffAt_infty.mpr fun K ↦ ?_
    obtain ⟨η, hη, _, hcd_J, -⟩ := hOnK K
    have hYn : Y (-η) < 0 := hY0 ▸ hmono ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (neg_lt_zero.mpr hη)
    have hYp : 0 < Y η := hY0 ▸ hmono ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hη
    exact hcd_J.contDiffAt (Ioo_mem_nhds hYn hYp)
  have hψ_flat : ContDiff.IsFlatDerivAt ψ 0 := (ContDiff.isFlatDerivAt_iff ψ 0).mpr fun k ↦ by
    obtain ⟨_, _, _, _, hvan⟩ := hOnK k
    exact hvan k le_rfl
  exact ⟨ψ, hψ_cd, hψ_flat, hcomp_ev⟩

/-- **Global flat-perturbation elimination**: if $Y, r : \mathbb{R} \to \mathbb{R}$ are globally
smooth with $Y(0) = 0$, $r$ flat at $0$, and $Y'(s) \ge c |s|^d$ on $(-\delta, \delta) \setminus
\{0\}$, then there exists a *globally* smooth $\psi : \mathbb{R} \to \mathbb{R}$ (`ContDiff ℝ ∞
ψ`) that is flat at $0$ and satisfies $\psi(Y(s)) = r(s)$ near $0$. -/
theorem exists_contDiff_isFlatDerivAt_comp_eq {Y r : ℝ → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hY0 : Y 0 = 0)
    (hr : ContDiff ℝ ∞ r) (hr_flat : ContDiff.IsFlatDerivAt r 0)
    (hderiv : ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d : ℕ,
      ∀ s : ℝ, |s| < δ → s ≠ 0 → c * |s| ^ d ≤ deriv Y s) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ContDiff.IsFlatDerivAt ψ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ψ (Y s) = r s := by
  have hderiv_copy := hderiv
  obtain ⟨δ, hδ, c, hc, d, hY_lb⟩ := hderiv_copy
  let δ₁ : ℝ := δ / 2
  have hδ₁ : 0 < δ₁ := by positivity
  have hY_pos : ∀ s ∈ Icc (-δ₁) δ₁, s ≠ 0 → 0 < deriv Y s := fun s hs hs0 ↦ by
    have h1 : -δ < s := by dsimp only [δ₁] at hs; linarith [hs.1]
    have h2 : s < δ := by dsimp only [δ₁] at hs; linarith [hs.2]
    exact lt_of_lt_of_le (mul_pos hc (pow_pos (abs_pos.mpr hs0) d))
      (hY_lb s (abs_lt.mpr ⟨h1, h2⟩) hs0)
  have hmono : StrictMonoOn Y (Icc (-δ₁) δ₁) :=
    strictMonoOn_Icc_of_deriv_lower_bound hδ₁ hY.continuous.continuousOn hY_pos
  have hBij := bijOn_Icc_of_strictMonoOn hδ₁ hY.continuous.continuousOn hmono
  let τ : ℝ → ℝ := Function.invFunOn Y (Icc (-δ₁) δ₁)
  obtain ⟨ψ₀, hψ₀_cd, hψ₀_flat, hψ₀_eq⟩ :=
    exists_contDiffAt_isFlatDerivAt_comp_eq hY.contDiffAt hY0 hr.contDiffAt hr_flat hderiv
  have hψ₀_on_punc : ∀ y ∈ Ioo (Y (-δ₁)) (Y δ₁), y ≠ 0 →
      ContDiffAt ℝ ∞ (fun z ↦ r (τ z)) y := fun y hy hy0 ↦
    hr.contDiffAt.comp y (invFunOn_Icc_contDiffAt hδ₁ hmono hBij hY0 hY_pos hδ₁ le_rfl
      (by simp) hy hy0 hY.contDiffAt).1
  obtain ⟨ε₀, hε₀, hball_eq⟩ := Metric.mem_nhds_iff.mp hψ₀_eq
  let η : ℝ := min δ₁ (ε₀ / 2)
  have hη : 0 < η := by positivity
  have hη_le_δ₁ : η ≤ δ₁ := min_le_left _ _
  have hYηn : Y (-η) < 0 := hY0 ▸ hmono ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (neg_lt_zero.mpr hη)
  have hYηp : 0 < Y η := hY0 ▸ hmono ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ hη
  let rOut : ℝ := min (-Y (-η)) (Y η) / 2
  have hmin_pos : 0 < min (-Y (-η)) (Y η) := lt_min (neg_pos.mpr hYηn) hYηp
  have hrOut : 0 < rOut := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨rOut / 2, rOut, by positivity, half_lt_self hrOut⟩
  let ψ_raw : ℝ → ℝ := fun y ↦ r (τ y)
  have hraw_eq_ψ₀ : ψ_raw =ᶠ[𝓝 (0 : ℝ)] ψ₀ := by
    filter_upwards [Ioo_mem_nhds hYηn hYηp] with y hy
    have hsubY := image_Ioo_subset_of_strictMonoOn hδ₁ hmono hη hη_le_δ₁ hy
    have hs_η : τ y ∈ Ioo (-η) η := invFunOn_Icc_mem_Ioo hδ₁ hmono hBij hη hη_le_δ₁ hy
    have hs_ball : τ y ∈ Metric.ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs_η.1, min_le_right δ₁ (ε₀ / 2)],
        by linarith [hs_η.2, min_le_right δ₁ (ε₀ / 2)]⟩
    have h1 : ψ₀ (Y (τ y)) = r (τ y) := hball_eq hs_ball
    rw [hBij.invOn_invFunOn.2 (Ioo_subset_Icc_self hsubY)] at h1
    exact h1.symm
  let ψ : ℝ → ℝ := fun y ↦ χ y * ψ_raw y
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      exact (χ.contDiff (n := ⊤)).contDiffAt.mul (hψ₀_cd.congr_of_eventuallyEq hraw_eq_ψ₀)
    · by_cases hyd : |y| ≤ rOut
      · have hy_J : y ∈ Ioo (Y (-δ₁)) (Y δ₁) := by
          have hr1 : rOut < -Y (-η) := by
            have : rOut ≤ (-Y (-η)) / 2 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            linarith [half_lt_self (neg_pos.mpr hYηn)]
          have hr2 : rOut < Y η := by
            have : rOut ≤ Y η / 2 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            linarith [half_lt_self hYηp]
          have h3 := hmono.monotoneOn (⟨by linarith, by linarith⟩ : -δ₁ ∈ Icc (-δ₁) δ₁)
            ⟨by linarith, by linarith⟩ (by linarith : -δ₁ ≤ -η)
          have h4 := hmono.monotoneOn (⟨by linarith, by linarith⟩ : η ∈ Icc (-δ₁) δ₁)
            ⟨by linarith, by linarith⟩ hη_le_δ₁
          rw [abs_le] at hyd
          exact ⟨by linarith [hyd.1], by linarith [hyd.2]⟩
        exact (χ.contDiff (n := ⊤)).contDiffAt.mul (hψ₀_on_punc y hy_J hy0)
      · push Not at hyd
        have hzero : ψ =ᶠ[𝓝 y] (fun _ ↦ 0) := by
          have hc_abs : ContinuousAt (fun z : ℝ ↦ |z|) y := continuous_abs.continuousAt
          filter_upwards [hc_abs.eventually (lt_mem_nhds hyd)] with z hz
          have hχ0 : χ z = 0 :=
            χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
          simp [ψ, hχ0]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hψ_eq_ψ₀ : ψ =ᶠ[𝓝 (0 : ℝ)] ψ₀ := by
    have hχ1 : (χ : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) χ.rIn_pos] with y hy
      exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    filter_upwards [hχ1, hraw_eq_ψ₀] with y hy1 hy2
    simp [ψ, hy1, hy2]
  have hψ_flat : ContDiff.IsFlatDerivAt ψ 0 := hψ₀_flat.congr_eventuallyEq hψ_eq_ψ₀.symm
  have hcomp : ∀ᶠ s in 𝓝 (0 : ℝ), ψ (Y s) = r s := by
    have hpull := (hY.continuous.continuousAt).tendsto.eventually (hY0.symm ▸ hψ_eq_ψ₀)
    filter_upwards [hpull, hψ₀_eq] with s hs1 hs2
    exact hs1.trans hs2
  exact ⟨ψ, hψ_cd, hψ_flat, hcomp⟩

/-- **Curve flat-perturbation elimination along the second coordinate**: if $Y : \mathbb{R} \to
\mathbb{R}$ is smooth at $0$ with $Y(0) = 0$ and $Y'(s) \ge c |s|^d$ on $(-\delta, \delta)
\setminus \{0\}$, and $r_1, r_2 : \mathbb{R} \to \mathbb{R}$ are smooth and flat at $0$, then the
perturbed curve $t \mapsto (X(t) + r_1(t), Y(t) + r_2(t))$ is smoothly $\mathcal{A}$-equivalent at
$(0, 0)$ to $t \mapsto (X(t), Y(t))$. -/
theorem isCurveAEquivAt_of_flat_perturbation_snd {X Y r₁ r₂ : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0) (hY0 : Y 0 = 0)
    (hr₁ : ContDiffAt ℝ ∞ r₁ 0) (hr₁_flat : ContDiff.IsFlatDerivAt r₁ 0)
    (hr₂ : ContDiffAt ℝ ∞ r₂ 0) (hr₂_flat : ContDiff.IsFlatDerivAt r₂ 0)
    (hderiv : ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d : ℕ,
      ∀ s : ℝ, |s| < δ → s ≠ 0 → c * |s| ^ d ≤ deriv Y s) :
    IsCurveAEquivAt
      (fun t ↦ toLp 2 ![X t + r₁ t, Y t + r₂ t])
      (fun t ↦ toLp 2 ![X t, Y t]) 0 0 := by
  obtain ⟨δ, hδ, c, hc, d, hY_lb⟩ := hderiv
  let Y₁ : ℝ → ℝ := fun t ↦ Y t + r₂ t
  have hr₁0 : r₁ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (ContDiff.isFlatDerivAt_iff r₁ 0).mp hr₁_flat 0
  have hr₂0 : r₂ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (ContDiff.isFlatDerivAt_iff r₂ 0).mp hr₂_flat 0
  have hY₁_cd : ContDiffAt ℝ ∞ Y₁ 0 := hY.add hr₂
  have hY₁0 : Y₁ 0 = 0 := by simp [Y₁, hY0, hr₂0]
  have hdr₂_cd : ContDiffAt ℝ ∞ (deriv r₂) 0 := contDiffAt_infty_deriv hr₂
  have hdr₂_flat : ContDiff.IsFlatDerivAt (deriv r₂) 0 := by
    simpa [iteratedDeriv_one] using hr₂_flat.iteratedDeriv 1
  obtain ⟨C, hC_pos, hdr₂_bd⟩ := hdr₂_flat.exists_bound_pow hdr₂_cd (d + 1)
  obtain ⟨UY, hUY, hUY_cd⟩ := hY.contDiffOn (m := ((1 : ℕ∞) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨Ur, hUr, hUr_cd⟩ := hr₂.contDiffOn (m := ((1 : ℕ∞) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨εY, hεY, hbY⟩ := Metric.mem_nhds_iff.mp hUY
  obtain ⟨εr, hεr, hbr⟩ := Metric.mem_nhds_iff.mp hUr
  obtain ⟨εC, hεC, hbC⟩ := Metric.mem_nhds_iff.mp hdr₂_bd
  let δ' : ℝ := min δ (min εY (min εr (min εC (c / (2 * C)))))
  have hδ' : 0 < δ' := by positivity
  have hderiv₁ : ∃ δ' > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d' : ℕ,
      ∀ s : ℝ, |s| < δ' → s ≠ 0 → c' * |s| ^ d' ≤ deriv Y₁ s := by
    refine ⟨δ', hδ', c / 2, by positivity, d, fun s hs hs0 ↦ ?_⟩
    have hs_ballY : s ∈ Metric.ball (0 : ℝ) εY := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs_ballr : s ∈ Metric.ball (0 : ℝ) εr := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hY_d : DifferentiableAt ℝ Y s :=
      ((hUY_cd.mono hbY).contDiffAt
        (Metric.isOpen_ball.mem_nhds hs_ballY)).differentiableAt one_ne_zero
    have hr_d : DifferentiableAt ℝ r₂ s :=
      ((hUr_cd.mono hbr).contDiffAt
        (Metric.isOpen_ball.mem_nhds hs_ballr)).differentiableAt one_ne_zero
    have hd_add : deriv Y₁ s = deriv Y s + deriv r₂ s := deriv_add hY_d hr_d
    have hs_δ : |s| < δ := hs.trans_le (min_le_left _ _)
    have hY_s : c * |s| ^ d ≤ deriv Y s := hY_lb s hs_δ hs0
    have hs_ballC : s ∈ Metric.ball (0 : ℝ) εC := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hdr_s : |deriv r₂ s| ≤ C * |s| ^ (d + 1) := by
      simpa [Real.norm_eq_abs] using hbC hs_ballC
    have hs_small : |s| ≤ c / (2 * C) :=
      (hs.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).le
    have hdr_half : |deriv r₂ s| ≤ (c / 2) * |s| ^ d := by
      calc |deriv r₂ s|
          ≤ C * |s| ^ (d + 1) := hdr_s
        _ = (C * |s|) * |s| ^ d := by rw [pow_succ]; ring
        _ ≤ (C * (c / (2 * C))) * |s| ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs_small hC_pos.le) (pow_nonneg (abs_nonneg s) d)
        _ = (c / 2) * |s| ^ d := by field_simp [hC_pos.ne']
    have hdr_ge : -((c / 2) * |s| ^ d) ≤ deriv r₂ s :=
      (neg_le_neg hdr_half).trans (neg_abs_le _)
    linarith [hd_add, hY_s, hdr_ge]
  obtain ⟨ψ₁, hψ₁_cd, hψ₁_flat, hψ₁_eq⟩ :=
    exists_contDiffAt_isFlatDerivAt_comp_eq hY₁_cd hY₁0 hr₁ hr₁_flat hderiv₁
  obtain ⟨ψ₂, hψ₂_cd, hψ₂_flat, hψ₂_eq⟩ :=
    exists_contDiffAt_isFlatDerivAt_comp_eq hY₁_cd hY₁0 hr₂ hr₂_flat hderiv₁
  have hψ₁0 : ψ₁ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (ContDiff.isFlatDerivAt_iff ψ₁ 0).mp hψ₁_flat 0
  have hψ₂0 : ψ₂ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (ContDiff.isFlatDerivAt_iff ψ₂ 0).mp hψ₂_flat 0
  have hdψ₁0 : deriv ψ₁ 0 = 0 := by
    simpa [iteratedDeriv_one] using (ContDiff.isFlatDerivAt_iff ψ₁ 0).mp hψ₁_flat 1
  have hdψ₂0 : deriv ψ₂ 0 = 0 := by
    simpa [iteratedDeriv_one] using (ContDiff.isFlatDerivAt_iff ψ₂ 0).mp hψ₂_flat 1
  let e₀ : ℝ² := toLp 2 ![1, 0]
  let e₁ : ℝ² := toLp 2 ![0, 1]
  let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let Ψ : ℝ² → ℝ² := fun q ↦ q - (ψ₁ (π₁ q) • e₀ + ψ₂ (π₁ q) • e₁)
  let f : ℝ → ℝ² := fun t ↦ toLp 2 ![X t + r₁ t, Y t + r₂ t]
  let g : ℝ → ℝ² := fun t ↦ toLp 2 ![X t, Y t]
  have hf0 : f 0 = g 0 := by ext i; fin_cases i <;> simp [f, g, hr₁0, hr₂0]
  have hπ₁_f0 : π₁ (f 0) = 0 := by simp [π₁, f, hY0, hr₂0]
  have hΨ_f0 : Ψ (f 0) = g 0 := by
    rw [hf0]
    have hπ₁_g0 : π₁ (g 0) = 0 := by simp [π₁, g, hY0]
    simp [Ψ, hπ₁_g0, hψ₁0, hψ₂0]
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (f 0) := by
    have hc1 : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ ψ₁ (π₁ q) • e₀) (f 0) :=
      ((hπ₁_f0.symm ▸ hψ₁_cd).comp (f 0) π₁.contDiff.contDiffAt).smul contDiffAt_const
    have hc2 : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ ψ₂ (π₁ q) • e₁) (f 0) :=
      ((hπ₁_f0.symm ▸ hψ₂_cd).comp (f 0) π₁.contDiff.contDiffAt).smul contDiffAt_const
    exact contDiffAt_id.sub (hc1.add hc2)
  have hΨ_fderiv : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² →L[ℝ] ℝ²) (f 0) := by
    have hd1 : HasDerivAt ψ₁ 0 (π₁ (f 0)) := by
      rw [hπ₁_f0]
      nth_rw 1 [← hdψ₁0]
      exact ((hψ₁_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hd2 : HasDerivAt ψ₂ 0 (π₁ (f 0)) := by
      rw [hπ₁_f0]
      nth_rw 1 [← hdψ₂0]
      exact ((hψ₂_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hf1 : HasFDerivAt (fun q : ℝ² ↦ ψ₁ (π₁ q) • e₀) (0 : ℝ² →L[ℝ] ℝ²) (f 0) := by
      simpa using (hd1.comp_hasFDerivAt (f 0) π₁.hasFDerivAt).smul_const e₀
    have hf2 : HasFDerivAt (fun q : ℝ² ↦ ψ₂ (π₁ q) • e₁) (0 : ℝ² →L[ℝ] ℝ²) (f 0) := by
      simpa using (hd2.comp_hasFDerivAt (f 0) π₁.hasFDerivAt).smul_const e₁
    have hsub := (hasFDerivAt_id (f 0)).fun_sub (hf1.fun_add hf2)
    simpa [Ψ] using hsub
  refine IsCurveAEquivAt.of_maps (σ := id) rfl contDiffAt_id
    (by simp) hΨ_f0 hΨ_cd (ContinuousLinearEquiv.refl ℝ ℝ²) hΨ_fderiv ?_
  filter_upwards [hψ₁_eq, hψ₂_eq] with t ht₁ ht₂
  have hπ₁_ft : π₁ (f t) = Y₁ t := by simp [π₁, f, Y₁]
  ext i; fin_cases i
  · simp [Ψ, hπ₁_ft, ht₁, f, e₀, e₁]
  · simp [Ψ, hπ₁_ft, ht₂, f, e₀, e₁]

private def swapCoordsEquiv : ℝ² ≃L[ℝ] ℝ² :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ toLp 2 ![q 1, q 0]
      invFun := fun q ↦ toLp 2 ![q 1, q 0]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c q ↦ by ext i; fin_cases i <;> simp
      left_inv := fun q ↦ by ext i; fin_cases i <;> simp
      right_inv := fun q ↦ by ext i; fin_cases i <;> simp }

/-- **Curve flat-perturbation elimination along the first coordinate**: symmetric counterpart to
`PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_snd` when the first coordinate $X$
satisfies
$X(0) = 0$ and $X'(s) \ge c |s|^d$ on $(-\delta, \delta) \setminus \{0\}$. -/
theorem isCurveAEquivAt_of_flat_perturbation_fst {X Y r₁ r₂ : ℝ → ℝ}
    (hX : ContDiffAt ℝ ∞ X 0) (hX0 : X 0 = 0)
    (hr₁ : ContDiffAt ℝ ∞ r₁ 0) (hr₁_flat : ContDiff.IsFlatDerivAt r₁ 0)
    (hr₂ : ContDiffAt ℝ ∞ r₂ 0) (hr₂_flat : ContDiff.IsFlatDerivAt r₂ 0)
    (hderiv : ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d : ℕ,
      ∀ s : ℝ, |s| < δ → s ≠ 0 → c * |s| ^ d ≤ deriv X s) :
    IsCurveAEquivAt
      (fun t ↦ toLp 2 ![X t + r₁ t, Y t + r₂ t])
      (fun t ↦ toLp 2 ![X t, Y t]) 0 0 := by
  have hsnd := isCurveAEquivAt_of_flat_perturbation_snd (X := Y) hX hX0 hr₂ hr₂_flat
    hr₁ hr₁_flat hderiv
  obtain ⟨σ, Ψ, ht₁, hσt, hσ, hσs, hft₁, hΨft, hΨ, hΨs, heq⟩ := hsnd
  let S : OpenPartialHomeomorph ℝ² ℝ² := swapCoordsEquiv.toHomeomorph.toOpenPartialHomeomorph
  have hS_cd : ∀ p : ℝ², ContDiffAt ℝ ∞ S p := fun _ ↦ swapCoordsEquiv.contDiff.contDiffAt
  have hSs_cd : ∀ p : ℝ², ContDiffAt ℝ ∞ S.symm p := fun _ ↦
    swapCoordsEquiv.symm.contDiff.contDiffAt
  let f : ℝ → ℝ² := fun t ↦ toLp 2 ![X t + r₁ t, Y t + r₂ t]
  let g : ℝ → ℝ² := fun t ↦ toLp 2 ![X t, Y t]
  let f_sw : ℝ → ℝ² := fun t ↦ toLp 2 ![Y t + r₂ t, X t + r₁ t]
  let g_sw : ℝ → ℝ² := fun t ↦ toLp 2 ![Y t, X t]
  have hSf : ∀ t, S (f t) = f_sw t := fun t ↦ by
    ext i; fin_cases i <;> simp [S, swapCoordsEquiv, f, f_sw]
  have hSg : ∀ t, S (g_sw t) = g t := fun t ↦ by
    ext i; fin_cases i <;> simp [S, swapCoordsEquiv, g, g_sw]
  have hSg_inv : ∀ t, S.symm (g t) = g_sw t := fun t ↦ by
    ext i; fin_cases i <;> simp [S, swapCoordsEquiv, g, g_sw]
  let Θ : OpenPartialHomeomorph ℝ² ℝ² := (S.trans Ψ).trans S
  have hft₁' : S (f 0) ∈ Ψ.source := by simpa [hSf 0] using hft₁
  have hΨ_src : (S.trans Ψ) (f 0) ∈ S.source := trivial
  have hf0_src : f 0 ∈ Θ.source := ⟨⟨trivial, hft₁'⟩, hΨ_src⟩
  have hΘ_f0 : Θ (f 0) = g 0 := by
    simp only [Θ, OpenPartialHomeomorph.trans_apply, hSf 0]
    rw [hΨft, hSg 0]
  have hΨ' : ContDiffAt ℝ ∞ Ψ (S (f 0)) := by simpa [hSf 0] using hΨ
  have hΘ_cd : ContDiffAt ℝ ∞ Θ (f 0) := by
    have h1 : ContDiffAt ℝ ∞ (S.trans Ψ) (f 0) := hΨ'.comp (f 0) (hS_cd (f 0))
    exact (hS_cd ((S.trans Ψ) (f 0))).comp (f 0) h1
  have hΨs' : ContDiffAt ℝ ∞ Ψ.symm (S.symm (g 0)) := by simpa [hSg_inv 0] using hΨs
  have hΘs_cd : ContDiffAt ℝ ∞ Θ.symm (g 0) := by
    change ContDiffAt ℝ ∞ (S.symm ∘ (Ψ.symm ∘ S.symm)) (g 0)
    have h1 : ContDiffAt ℝ ∞ (Ψ.symm ∘ S.symm) (g 0) := hΨs'.comp (g 0) (hSs_cd (g 0))
    exact (hSs_cd (Ψ.symm (S.symm (g 0)))).comp (g 0) h1
  refine ⟨σ, Θ, ht₁, hσt, hσ, hσs, hf0_src, hΘ_f0, hΘ_cd, hΘs_cd, ?_⟩
  filter_upwards [heq] with t ht
  simp only [Θ, OpenPartialHomeomorph.trans_apply]
  rw [hSf t, ht, hSg (σ t)]

end FlatElimination

/-! ### 5. Concrete positive and negative examples -/

section Examples

/-- **Negative example**: the ordinary $(2, 3)$-cusp $t \mapsto (t^2, t^3)$ is not even $C^1$
$\mathcal{A}$-equivalent at $(0, 0)$ to the standard planar immersion $t \mapsto (t, 0)$. -/
theorem not_isCurveCrEquivAt_one_cusp32_immersion :
    ¬ IsCurveCrEquivAt 1 (cuspModel 2 3) (fun t ↦ toLp 2 ![t, 0]) 0 0 := by
  intro h
  obtain ⟨σ, Ψ, L, _, _, hσ, _, hσ', _, _, _, _, hΨ', heq⟩ :=
    h.exists_diffeo_data le_rfl
  let e₀ : ℝ² := toLp 2 ![1, 0]
  let e₁ : ℝ² := toLp 2 ![0, 1]
  have hcusp_eq : cuspModel 2 3 = fun t : ℝ ↦ (t ^ 2) • e₀ + (t ^ 3) • e₁ := by
    ext t i; fin_cases i <;> simp [cuspModel, e₀, e₁]
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by simpa using (hasDerivAt_pow 3 (0 : ℝ))
  have hcusp_deriv : HasDerivAt (cuspModel 2 3) 0 0 := by
    rw [hcusp_eq]
    have hsum := (hd2.smul_const e₀).fun_add (hd3.smul_const e₁)
    simpa using hsum
  have hlhs : HasDerivAt (Ψ ∘ cuspModel 2 3) 0 0 := by
    simpa using hΨ'.comp_hasDerivAt 0 hcusp_deriv
  have himm_eq : (fun t : ℝ ↦ toLp 2 ![σ t, 0]) = fun t : ℝ ↦ σ t • e₀ := by
    ext t i; fin_cases i <;> simp [e₀]
  have hσ_da : HasDerivAt σ (deriv σ 0) 0 := (hσ.differentiableAt one_ne_zero).hasDerivAt
  have hrhs : HasDerivAt (fun t : ℝ ↦ toLp 2 ![σ t, 0]) (deriv σ 0 • e₀) 0 := by
    rw [himm_eq]
    exact hσ_da.smul_const e₀
  have heq' : (fun t : ℝ ↦ toLp 2 ![σ t, 0]) =ᶠ[𝓝 0] (Ψ ∘ cuspModel 2 3) :=
    Filter.EventuallyEq.symm heq
  have hlhs' : HasDerivAt (fun t : ℝ ↦ toLp 2 ![σ t, 0]) 0 0 := hlhs.congr_of_eventuallyEq heq'
  have hzero_vec : deriv σ 0 • e₀ = 0 := hrhs.unique hlhs'
  exact hσ' (by simpa [e₀] using congr_arg (fun v : ℝ² ↦ v 0) hzero_vec)

/-- **Positive example**: adding the nontrivial flat smooth transition `expNegInvGlue` to both
coordinates of the $(2, 3)$-cusp produces a curve germ that is smoothly $\mathcal{A}$-equivalent
at $(0, 0)$ to `cuspModel 2 3`. -/
theorem isCurveAEquivAt_cusp32_add_expNegInvGlue :
    IsCurveAEquivAt
      (fun t ↦ cuspModel 2 3 t + toLp 2 ![expNegInvGlue t, expNegInvGlue t])
      (cuspModel 2 3) 0 0 := by
  have heq : (fun t ↦ cuspModel 2 3 t + toLp 2 ![expNegInvGlue t, expNegInvGlue t]) =
      fun t ↦ toLp 2 ![t ^ 2 + expNegInvGlue t, t ^ 3 + expNegInvGlue t] := by
    ext t i
    fin_cases i <;> simp [cuspModel]
  rw [heq, cuspModel_def]
  refine isCurveAEquivAt_of_flat_perturbation_snd (by fun_prop) (by norm_num)
    (expNegInvGlue.contDiff (n := ⊤)).contDiffAt ContDiff.isFlatDerivAt_expNegInvGlue
    (expNegInvGlue.contDiff (n := ⊤)).contDiffAt ContDiff.isFlatDerivAt_expNegInvGlue ?_
  refine ⟨1, zero_lt_one, 3, by norm_num, 2, fun s _ _ ↦ ?_⟩
  have hd : deriv (fun t : ℝ ↦ t ^ 3) s = 3 * s ^ 2 := by simp
  rw [hd, sq_abs]

end Examples

end PaperLib.WaveFront
