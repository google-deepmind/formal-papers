/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-Dimensional Null Lagrangians, Tangent-Bundle Covariance, and `arsinh` Oscillators

Pointwise 1D Euler–Lagrange calculus for `L : ℝ × ℝ × ℝ → ℝ` (velocity, position, time),
tangent-bundle trivializations on `TangentBundle 𝓘(ℝ, ℝ) Q`, stationary-action bridges to
`TauCeti.IsActionStationary`, total time derivatives and null-Lagrangian invariance,
chain/product-composition rules, rectangular Poincaré characterization of affine-velocity null
Lagrangians, and the `Real.arsinh` oscillator engine with a global fifth-order Taylor remainder.

## Main declarations

* `TauCeti.lagrangianVelDeriv`, `TauCeti.lagrangianPosDeriv`, `TauCeti.lagrangianMomentum`,
  `TauCeti.eulerLagrange1D`, `TauCeti.localTrivCoordLagrangian`,
  `TauCeti.localTrivCoordLagrangian_overlap`, `TauCeti.isActionStationary_iff_eulerLagrange1D`.
* `TauCeti.totalTimeDeriv`, `TauCeti.hasDerivAt_comp_totalTimeDeriv`,
  `TauCeti.hasDerivAt_totalTimeDeriv_eq`, `TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero`,
  `TauCeti.isActionStationary_totalTimeDeriv`.
* `TauCeti.eulerLagrange1D_comp`, `TauCeti.eulerLagrange1D_mul`, `TauCeti.eulerLagrange1D_mul_comp`,
  `TauCeti.eulerLagrange1D_affineVel_eq_sub`,
  `TauCeti.forall_eulerLagrange1D_affineVel_eq_zero_iff`,
  `TauCeti.exists_contDiffOn_potential_of_eulerLagrange1D_affineVel_eq_zero`.
* `TauCeti.eulerLagrange1D_timeWeight_mul`, `TauCeti.eulerLagrange1D_arsinh_sub_sqrt`,
  `TauCeti.eulerLagrange1D_exp_mul_arsinh_sub_sqrt`, `TauCeti.hasDerivAt_arsinh_mul_sqrt`,
  `TauCeti.abs_arsinh_mul_sqrt_sub_poly5_le`, `TauCeti.arsinh_mul_sqrt_taylor5_isBigO`.
* `TauCeti.totalTimeDeriv_quad_exp_witness`, `TauCeti.affineVel_nonclosed_witness`,
  `TauCeti.localTrivCoordLagrangian_id_witness`.

## References

* Rupam Das, Z. E. Musielak, *New Role of Null Lagrangians in Derivation of Equations of Motion
  for Dynamical Systems*, arXiv:2210.09105 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

namespace TauCeti

/-! ### 1. Pointwise 1D Euler–Lagrange Operator, Tangent Bundles, and Stationary Action -/

section EulerLagrange1D

/-- Velocity partial derivative `∂_v L(v, x, t)` of `L : ℝ × ℝ × ℝ → ℝ` at `(v, x, t)`.
Takes the totalized fallback value `0` when non-differentiable in `v`. -/
noncomputable def lagrangianVelDeriv (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) : ℝ :=
  deriv (fun w ↦ L (w, x, t)) v

/-- Position partial derivative `∂_q L(v, x, t)` of `L : ℝ × ℝ × ℝ → ℝ` at `(v, x, t)`.
Takes the totalized fallback value `0` when non-differentiable in `x`. -/
noncomputable def lagrangianPosDeriv (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) : ℝ :=
  deriv (fun q ↦ L (v, q, t)) x

/-- Canonical momentum `p_L[x](t) = ∂_v L(x'(t), x(t), t)` of `L` along `x : ℝ → ℝ` at `t`. -/
noncomputable def lagrangianMomentum (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagrangianVelDeriv L (deriv x t) (x t) t

/-- Pointwise 1D Euler–Lagrange expression `d/dt (∂_v L(x', x, t)) - ∂_q L(x', x, t)`. -/
noncomputable def eulerLagrange1D (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (lagrangianMomentum L x) t - lagrangianPosDeriv L (deriv x t) (x t) t

/-- Definitional unfolding of `lagrangianVelDeriv`. -/
theorem lagrangianVelDeriv_def (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv L v x t = deriv (fun w ↦ L (w, x, t)) v := rfl

/-- Definitional unfolding of `lagrangianPosDeriv`. -/
theorem lagrangianPosDeriv_def (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianPosDeriv L v x t = deriv (fun q ↦ L (v, q, t)) x := rfl

/-- Definitional unfolding of `lagrangianMomentum`. -/
theorem lagrangianMomentum_def (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum L x t = lagrangianVelDeriv L (deriv x t) (x t) t := rfl

/-- Definitional unfolding of `eulerLagrange1D`. -/
theorem eulerLagrange1D_def (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D L x t =
      deriv (lagrangianMomentum L x) t - lagrangianPosDeriv L (deriv x t) (x t) t := rfl

@[simp] theorem lagrangianVelDeriv_const (c v x t : ℝ) :
    lagrangianVelDeriv (fun _ ↦ c) v x t = 0 := by simp [lagrangianVelDeriv_def]

@[simp, grind =] theorem lagrangianVelDeriv_zero (v x t : ℝ) :
    lagrangianVelDeriv 0 v x t = 0 := by simp [lagrangianVelDeriv_def]

@[simp] theorem lagrangianPosDeriv_const (c v x t : ℝ) :
    lagrangianPosDeriv (fun _ ↦ c) v x t = 0 := by simp [lagrangianPosDeriv_def]

@[simp, grind =] theorem lagrangianPosDeriv_zero (v x t : ℝ) :
    lagrangianPosDeriv 0 v x t = 0 := by simp [lagrangianPosDeriv_def]

@[simp] theorem lagrangianMomentum_const (c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (fun _ ↦ c) x t = 0 := by simp [lagrangianMomentum_def]

@[simp, grind =] theorem lagrangianMomentum_zero (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum 0 x t = 0 := by simp [lagrangianMomentum_def]

@[simp] theorem eulerLagrange1D_const (c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (fun _ ↦ c) x t = 0 := by
  simp [eulerLagrange1D_def, funext (lagrangianMomentum_const c x)]

@[simp, grind =] theorem eulerLagrange1D_zero (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D 0 x t = 0 := by simp [eulerLagrange1D_def, funext (lagrangianMomentum_zero x)]

@[simp] theorem lagrangianVelDeriv_posOnly (U : ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv (fun (_, q, t) ↦ U (q, t)) v x t = 0 := by simp [lagrangianVelDeriv_def]

@[simp] theorem lagrangianPosDeriv_posOnly (U : ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianPosDeriv (fun (_, q, t) ↦ U (q, t)) v x t = partialFst U (x, t) := rfl

@[simp] theorem lagrangianMomentum_posOnly (U : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (fun (_, q, t) ↦ U (q, t)) x t = 0 := by simp [lagrangianMomentum_def]

@[simp] theorem eulerLagrange1D_posOnly_eq_neg_partialFst (U : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (fun (_, q, t) ↦ U (q, t)) x t = -partialFst U (x t, t) := by
  simp [eulerLagrange1D_def, funext (lagrangianMomentum_posOnly U x)]

@[simp] theorem lagrangianVelDeriv_neg (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv (fun p ↦ -L p) v x t = -lagrangianVelDeriv L v x t :=
  deriv.neg (f := fun w ↦ L (w, x, t)) (x := v)

@[simp] theorem lagrangianPosDeriv_neg (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianPosDeriv (fun p ↦ -L p) v x t = -lagrangianPosDeriv L v x t :=
  deriv.neg (f := fun q ↦ L (v, q, t)) (x := x)

@[simp] theorem lagrangianMomentum_neg (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (fun p ↦ -L p) x t = -lagrangianMomentum L x t :=
  lagrangianVelDeriv_neg L (deriv x t) (x t) t

@[simp] theorem eulerLagrange1D_neg (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (fun p ↦ -L p) x t = -eulerLagrange1D L x t := by
  have hm : lagrangianMomentum (fun p ↦ -L p) x = -lagrangianMomentum L x :=
    funext (lagrangianMomentum_neg L x)
  rw [eulerLagrange1D_def, hm, deriv.neg, lagrangianPosDeriv_neg, eulerLagrange1D_def]; ring

@[simp] theorem lagrangianVelDeriv_const_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv (fun p ↦ c * L p) v x t = c * lagrangianVelDeriv L v x t :=
  deriv_const_mul_field c

@[simp] theorem lagrangianPosDeriv_const_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianPosDeriv (fun p ↦ c * L p) v x t = c * lagrangianPosDeriv L v x t :=
  deriv_const_mul_field c

@[simp] theorem lagrangianMomentum_const_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (fun p ↦ c * L p) x t = c * lagrangianMomentum L x t :=
  lagrangianVelDeriv_const_smul c L (deriv x t) (x t) t

@[simp] theorem eulerLagrange1D_const_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (fun p ↦ c * L p) x t = c * eulerLagrange1D L x t := by
  rw [eulerLagrange1D_def, funext (lagrangianMomentum_const_smul c L x), deriv_const_mul_field,
    lagrangianPosDeriv_const_smul, eulerLagrange1D_def]; ring

private lemma contDiffAt_triple_jet {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    ContDiffAt ℝ 1 (fun s ↦ (deriv x s, x s, s)) t :=
  (hx.derivWithin (m := 1) le_rfl).prodMk ((hx.of_le one_le_two).prodMk contDiffAt_id)

private lemma contDiffAt_lagrangianMomentum {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t)) (hx : ContDiffAt ℝ 2 x t) :
    ContDiffAt ℝ 1 (lagrangianMomentum L x) t := by
  have hL1 : ContDiffAt ℝ 2 (Function.uncurry (fun s w ↦ L (w, x s, s))) (t, deriv x t) :=
    hL.comp (t, deriv x t)
      (contDiffAt_snd.prodMk ((hx.comp (t, deriv x t) contDiffAt_fst).prodMk contDiffAt_fst))
  have hm : lagrangianMomentum L x =
      fun s ↦ fderiv ℝ (fun w ↦ L (w, x s, s)) (deriv x s) (1 : ℝ) :=
    funext fun s ↦ by simp [lagrangianMomentum_def, lagrangianVelDeriv_def]
  exact hm ▸
    (ContDiffAt.fderiv hL1 (hx.derivWithin (m := 1) le_rfl) le_rfl).clm_apply contDiffAt_const

private lemma differentiableAt_vel_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 1 L (v, q, s)) : DifferentiableAt ℝ (fun w ↦ L (w, q, s)) v :=
  (hL.differentiableAt one_ne_zero).comp v (differentiableAt_id.prodMk (differentiableAt_const _))

private lemma differentiableAt_pos_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 1 L (v, q, s)) : DifferentiableAt ℝ (fun y ↦ L (v, y, s)) q :=
  (hL.differentiableAt one_ne_zero).comp q
    ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))

/-- Pointwise additivity of `eulerLagrange1D` for Lagrangians `C²` at `(x' t, x t, t)` along a
`C²` trajectory `x` at `t`. -/
theorem eulerLagrange1D_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL₁ : ContDiffAt ℝ 2 L₁ (deriv x t, x t, t)) (hL₂ : ContDiffAt ℝ 2 L₂ (deriv x t, x t, t))
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun p ↦ L₁ p + L₂ p) x t =
      eulerLagrange1D L₁ x t + eulerLagrange1D L₂ x t := by
  have hjet := (contDiffAt_triple_jet hx).continuousAt
  have hm : lagrangianMomentum (fun p ↦ L₁ p + L₂ p) x =ᶠ[𝓝 t]
      fun s ↦ lagrangianMomentum L₁ x s + lagrangianMomentum L₂ x s := by
    filter_upwards [hjet.preimage_mem_nhds ((hL₁.of_le one_le_two).eventually (by simp)),
      hjet.preimage_mem_nhds ((hL₂.of_le one_le_two).eventually (by simp))] with s hs1 hs2
    exact deriv_fun_add (differentiableAt_vel_slice hs1) (differentiableAt_vel_slice hs2)
  have hp := deriv_fun_add (differentiableAt_pos_slice (hL₁.of_le one_le_two))
    (differentiableAt_pos_slice (hL₂.of_le one_le_two))
  rw [eulerLagrange1D_def, hm.deriv_eq,
    deriv_fun_add ((contDiffAt_lagrangianMomentum hL₁ hx).differentiableAt one_ne_zero)
      ((contDiffAt_lagrangianMomentum hL₂ hx).differentiableAt one_ne_zero),
    lagrangianPosDeriv_def, hp, eulerLagrange1D_def, eulerLagrange1D_def,
    lagrangianPosDeriv_def, lagrangianPosDeriv_def]; ring

/-- Pointwise subtractivity of `eulerLagrange1D` for Lagrangians `C²` at `(x' t, x t, t)` along a
`C²` trajectory `x` at `t`. -/
theorem eulerLagrange1D_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL₁ : ContDiffAt ℝ 2 L₁ (deriv x t, x t, t)) (hL₂ : ContDiffAt ℝ 2 L₂ (deriv x t, x t, t))
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun p ↦ L₁ p - L₂ p) x t =
      eulerLagrange1D L₁ x t - eulerLagrange1D L₂ x t := by
  have heq : (fun p ↦ L₁ p - L₂ p) = fun p ↦ L₁ p + (-L₂ p) := by ext p; ring
  rw [heq, eulerLagrange1D_add hL₁ hL₂.neg hx, eulerLagrange1D_neg, sub_eq_add_neg]

/-- Congruence of `eulerLagrange1D` under eventual equality of Lagrangians near `(x₁' t, x₁ t, t)`
and of trajectories near `t`, assuming continuity of `x₁` and `deriv x₁` at `t`. -/
theorem eulerLagrange1D_congr_of_eventuallyEq {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hL : L₁ =ᶠ[𝓝 (deriv x₁ t, x₁ t, t)] L₂) (hx : x₁ =ᶠ[𝓝 t] x₂)
    (hcx : ContinuousAt x₁ t) (hcdx : ContinuousAt (deriv x₁) t) :
    eulerLagrange1D L₁ x₁ t = eulerLagrange1D L₂ x₂ t := by
  obtain ⟨U, hU_eq, hU_open, hU_mem⟩ := eventually_nhds_iff.mp hL
  have hjet := hcdx.prodMk (hcx.prodMk continuousAt_id)
  have hdx : deriv x₁ =ᶠ[𝓝 t] deriv x₂ := hx.deriv
  have hm : lagrangianMomentum L₁ x₁ =ᶠ[𝓝 t] lagrangianMomentum L₂ x₂ := by
    filter_upwards [hjet.preimage_mem_nhds (hU_open.mem_nhds hU_mem), hx, hdx] with s hs hxs hdxs
    have hL_slice : (fun w ↦ L₁ (w, x₁ s, s)) =ᶠ[𝓝 (deriv x₁ s)] fun w ↦ L₂ (w, x₂ s, s) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds hs)] with w hw
      rw [hU_eq (w, x₁ s, s) hw, hxs]
    rw [lagrangianMomentum_def, lagrangianMomentum_def, lagrangianVelDeriv_def,
      lagrangianVelDeriv_def, ← hdxs, hL_slice.deriv_eq]
  have hp : lagrangianPosDeriv L₁ (deriv x₁ t) (x₁ t) t =
      lagrangianPosDeriv L₂ (deriv x₂ t) (x₂ t) t := by
    have hL_pos : (fun q ↦ L₁ (deriv x₁ t, q, t)) =ᶠ[𝓝 (x₁ t)] fun q ↦ L₂ (deriv x₂ t, q, t) := by
      filter_upwards [((continuous_const.prodMk
        (continuous_id.prodMk continuous_const)).continuousAt).preimage_mem_nhds
          (hU_open.mem_nhds hU_mem)] with q hq
      rw [hU_eq (deriv x₁ t, q, t) hq, hdx.eq_of_nhds]
    rw [lagrangianPosDeriv_def, lagrangianPosDeriv_def, ← hx.eq_of_nhds, hL_pos.deriv_eq]
  rw [eulerLagrange1D_def, eulerLagrange1D_def, hm.deriv_eq, hp]

/-- Congruence of `eulerLagrange1D` on an open set `U ⊆ ℝ × ℝ × ℝ` along a `C¹` trajectory at
`t` with `(x' t, x t, t) ∈ U`. -/
theorem eulerLagrange1D_congrOn_open {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} (hL : EqOn L₁ L₂ U) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 1 x t) (ht : (deriv x t, x t, t) ∈ U) :
    eulerLagrange1D L₁ x t = eulerLagrange1D L₂ x t :=
  eulerLagrange1D_congr_of_eventuallyEq (Eventually.mono (hU.mem_nhds ht) hL) EventuallyEq.rfl
    hx.continuousAt (hx.derivWithin (m := 0) le_rfl).continuousAt

end EulerLagrange1D

section TangentBundleTriv

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace ℝ Q] [IsManifold 𝓘(ℝ, ℝ) ∞ Q]

/-- Locally trivialized coordinate Lagrangian on `TangentBundle 𝓘(ℝ, ℝ) Q` with respect to the
canonical chart and tangent-bundle trivialization centered at `q₀ : Q`. -/
noncomputable def localTrivCoordLagrangian (q₀ : Q) (Lcoord : ℝ × ℝ × ℝ → ℝ)
    (p : TangentBundle 𝓘(ℝ, ℝ) Q) (t : ℝ) : ℝ :=
  Lcoord ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q₀ p).2, extChartAt 𝓘(ℝ, ℝ) q₀ p.proj, t)

/-- Definitional unfolding of `localTrivCoordLagrangian`. -/
theorem localTrivCoordLagrangian_def (q₀ : Q) (Lcoord : ℝ × ℝ × ℝ → ℝ)
    (p : TangentBundle 𝓘(ℝ, ℝ) Q) (t : ℝ) :
    localTrivCoordLagrangian q₀ Lcoord p t =
      Lcoord ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q₀ p).2,
        extChartAt 𝓘(ℝ, ℝ) q₀ p.proj, t) := rfl

@[simp] theorem localTrivCoordLagrangian_const (q₀ : Q) (c : ℝ)
    (p : TangentBundle 𝓘(ℝ, ℝ) Q) (t : ℝ) :
    localTrivCoordLagrangian q₀ (fun _ ↦ c) p t = c := rfl

@[simp, grind =] theorem localTrivCoordLagrangian_zero (q₀ : Q)
    (p : TangentBundle 𝓘(ℝ, ℝ) Q) (t : ℝ) : localTrivCoordLagrangian q₀ 0 p t = 0 := rfl

@[simp] theorem localTrivCoordLagrangian_self (q₀ : Q) (Lcoord : ℝ × ℝ × ℝ → ℝ) (v t : ℝ) :
    localTrivCoordLagrangian q₀ Lcoord ⟨q₀, v⟩ t = Lcoord (v, extChartAt 𝓘(ℝ, ℝ) q₀ q₀, t) := by
  rw [localTrivCoordLagrangian_def,
    show (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q₀ ⟨q₀, v⟩).2 = v from
      tangentCoordChange_self (I := 𝓘(ℝ, ℝ)) (mem_extChartAt_source q₀)]

@[simp] theorem localTrivCoordLagrangian_model_space (q₀ : ℝ) (Lcoord : ℝ × ℝ × ℝ → ℝ)
    (p : TangentBundle 𝓘(ℝ, ℝ) ℝ) (t : ℝ) :
    localTrivCoordLagrangian q₀ Lcoord p t = Lcoord (p.snd, p.proj, t) := by
  rw [localTrivCoordLagrangian_def]; simp [trivializationAt_model_space_apply]

/-- Overlap transformation law for `localTrivCoordLagrangian` on the intersection of two extended
chart sources centered at `q₀` and `q₁`. -/
theorem localTrivCoordLagrangian_overlap (q₀ q₁ : Q) (L₁ : ℝ × ℝ × ℝ → ℝ)
    {p : TangentBundle 𝓘(ℝ, ℝ) Q} {t : ℝ}
    (hp : p.proj ∈ (extChartAt 𝓘(ℝ, ℝ) q₀).source ∩ (extChartAt 𝓘(ℝ, ℝ) q₁).source) :
    localTrivCoordLagrangian q₁ L₁ p t =
      L₁ (tangentCoordChange 𝓘(ℝ, ℝ) q₀ q₁ p.proj
          ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q₀ p).2),
        (extChartAt 𝓘(ℝ, ℝ) q₁ ∘ (extChartAt 𝓘(ℝ, ℝ) q₀).symm)
          (extChartAt 𝓘(ℝ, ℝ) q₀ p.proj), t) := by
  rw [localTrivCoordLagrangian_def, Function.comp_apply, (extChartAt 𝓘(ℝ, ℝ) q₀).left_inv hp.1,
    show tangentCoordChange 𝓘(ℝ, ℝ) q₀ q₁ p.proj ((trivializationAt ℝ (TangentSpace 𝓘(ℝ,
      ℝ)) q₀ p).2)
      = (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q₁ p).2 from
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source p.proj, hp.1⟩, hp.2⟩]

end TangentBundleTriv

section StationaryBridge

/-- Equivalence between `TauCeti.IsActionStationary` and pointwise vanishing of `eulerLagrange1D`
on the open interval `uIoo a b` for `2 ≤ n ≤ ∞`. -/
theorem isActionStationary_iff_eulerLagrange1D {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {a b : ℝ}
    (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ L (z.2.2, z.2.1, z.1)) (t, q t, deriv q t)) :
    IsActionStationary n (fun t (qv : ℝ × ℝ) ↦ L (qv.2, qv.1, t)) q a b ↔
      ∀ t ∈ uIoo a b, eulerLagrange1D L q t = 0 := by
  let Ltc : ℝ → ℝ × ℝ → ℝ := fun t (qv : ℝ × ℝ) ↦ L (qv.2, qv.1, t)
  have hLtc : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (Function.uncurry Ltc) (t, (q t, deriv q t)) := hL
  rw [isActionStationary_iff_eulerLagrange (L := Ltc) hn hn' hq hLtc]
  have hm : lagrangianMomentum L q =
      fun s ↦ fderiv ℝ (fun u ↦ Ltc s (q s, u)) (deriv q s) (1 : ℝ) :=
    funext fun s ↦ by simp [Ltc, lagrangianMomentum_def, lagrangianVelDeriv_def]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have h1 : deriv (lagrangianMomentum L q) t = lagrangianPosDeriv L (deriv q t) (q t) t := by
      simpa [Ltc, Function.comp_def, hm, lagrangianPosDeriv_def] using
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt t (h t ht)).deriv
    rw [eulerLagrange1D_def, h1, sub_self]
  · have hp := contDiffAt_momentum ((hq t (uIoo_subset_uIcc_self ht)).of_le hn)
      (hLtc t (uIoo_subset_uIcc_self ht))
    refine (hp.differentiableAt one_ne_zero).hasDerivAt.congr_deriv
      (ContinuousLinearMap.ext_ring ?_)
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hp.differentiableAt one_ne_zero).hasDerivAt).deriv
    have hEL := sub_eq_zero.mp (h t ht)
    rw [hm, lagrangianPosDeriv_def] at hEL
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h1
    rw [← h1, hEL]; simp [Ltc]

end StationaryBridge

/-! ### 2. Total Time Derivatives and Null Lagrangians -/

section TotalTimeDeriv

/-- Total time derivative `D_t Φ(v, x, t) = ∂_1 Φ(x, t) * v + ∂_2 Φ(x, t)` of `Φ : ℝ × ℝ → ℝ`. -/
noncomputable def totalTimeDeriv (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) : ℝ :=
  partialFst Φ (x, t) * v + partialSnd Φ (x, t)

/-- Definitional unfolding of `totalTimeDeriv`. -/
theorem totalTimeDeriv_def (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    totalTimeDeriv Φ v x t = partialFst Φ (x, t) * v + partialSnd Φ (x, t) := rfl

@[simp] theorem totalTimeDeriv_const (c v x t : ℝ) : totalTimeDeriv (fun _ ↦ c) v x t = 0 := by
  simp [totalTimeDeriv_def]

@[simp, grind =] theorem totalTimeDeriv_zero (v x t : ℝ) : totalTimeDeriv 0 v x t = 0 := by
  simp [totalTimeDeriv_def, partialFst_def, partialSnd_def]

@[simp] theorem totalTimeDeriv_neg (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    totalTimeDeriv (fun p ↦ -Φ p) v x t = -totalTimeDeriv Φ v x t := by
  simp [totalTimeDeriv_def]; ring

@[simp] theorem totalTimeDeriv_const_smul (c : ℝ) (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    totalTimeDeriv (fun p ↦ c * Φ p) v x t = c * totalTimeDeriv Φ v x t := by
  rw [totalTimeDeriv_def, totalTimeDeriv_def,
    show partialFst (fun p ↦ c * Φ p) (x, t) = c * partialFst Φ (x, t) by
      simpa [smul_eq_mul] using partialFst_const_smul c Φ (x, t),
    show partialSnd (fun p ↦ c * Φ p) (x, t) = c * partialSnd Φ (x, t) by
      simpa [smul_eq_mul] using partialSnd_const_smul c Φ (x, t)]; ring

/-- Congruence of `totalTimeDeriv` on an open planar domain `Ω`. -/
theorem totalTimeDeriv_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ₁ Φ₂ : ℝ × ℝ → ℝ}
    (h : EqOn Φ₁ Φ₂ Ω) {v x t : ℝ} (hp : (x, t) ∈ Ω) :
    totalTimeDeriv Φ₁ v x t = totalTimeDeriv Φ₂ v x t := by
  rw [totalTimeDeriv_def, totalTimeDeriv_def, partialFst_congrOn hΩ hp h,
    partialSnd_congrOn hΩ hp h]

@[simp] theorem lagrangianVelDeriv_totalTimeDeriv (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv (fun (w, q, s) ↦ totalTimeDeriv Φ w q s) v x t = partialFst Φ (x, t) := by
  rw [lagrangianVelDeriv_def]; simp [totalTimeDeriv_def]

@[simp] theorem lagrangianMomentum_totalTimeDeriv (Φ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (fun (w, q, s) ↦ totalTimeDeriv Φ w q s) x t = partialFst Φ (x t, t) :=
  lagrangianVelDeriv_totalTimeDeriv Φ (deriv x t) (x t) t

/-- Chain rule along `s ↦ Φ (x s, s)` on an open planar set `Ω` for `Φ` `C¹` on `Ω`. -/
theorem hasDerivAt_comp_totalTimeDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) {x : ℝ → ℝ} {x' t : ℝ} (hx : HasDerivAt x x' t)
    (hp : (x t, t) ∈ Ω) :
    HasDerivAt (fun s ↦ Φ (x s, s)) (totalTimeDeriv Φ x' (x t) t) t := by
  simpa [totalTimeDeriv_def, smul_eq_mul, mul_comm] using
    hasDerivAt_comp_curve hΩ hΦ hp hx (hasDerivAt_id t)

/-- Second-order total time derivative along a `C²` curve `x` in an open planar set `Ω` where `Φ`
is `C²`. -/
theorem hasDerivAt_totalTimeDeriv_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ Ω) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t)
    (hp : (x t, t) ∈ Ω) :
    HasDerivAt (fun s ↦ totalTimeDeriv Φ (deriv x s) (x s) s)
      (partialFst Φ (x t, t) * deriv (deriv x) t +
        (partialFst (partialFst Φ) (x t, t) * deriv x t +
          2 * partialSnd (partialFst Φ) (x t, t)) * deriv x t +
        partialSnd (partialSnd Φ) (x t, t)) t := by
  have hx1 := (hx.differentiableAt two_ne_zero).hasDerivAt
  have hx2 := ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hfst : HasDerivAt (fun s ↦ partialFst Φ (x s, s))
      (deriv x t * partialFst (partialFst Φ) (x t, t) + partialSnd (partialFst Φ) (x t, t)) t := by
    simpa [smul_eq_mul] using hasDerivAt_comp_curve hΩ (hΦ.partialFst hΩ) hp hx1 (hasDerivAt_id t)
  have hsnd : HasDerivAt (fun s ↦ partialSnd Φ (x s, s))
      (deriv x t * partialFst (partialSnd Φ) (x t, t) + partialSnd (partialSnd Φ) (x t, t)) t := by
    simpa [smul_eq_mul] using hasDerivAt_comp_curve hΩ (hΦ.partialSnd hΩ) hp hx1 (hasDerivAt_id t)
  refine ((hfst.fun_mul hx2).fun_add hsnd).congr_deriv ?_
  rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ hp]; ring

/-- A `C²` total time derivative identically annihilates the 1D Euler–Lagrange operator. -/
theorem eulerLagrange1D_totalTimeDeriv_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ Ω) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t)
    (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (fun (v, q, s) ↦ totalTimeDeriv Φ v q s) x t = 0 := by
  have hm : HasDerivAt (lagrangianMomentum (fun (v, q, s) ↦ totalTimeDeriv Φ v q s) x)
      (deriv x t * partialFst (partialFst Φ) (x t, t) + partialSnd (partialFst Φ) (x t, t)) t := by
    rw [funext (lagrangianMomentum_totalTimeDeriv Φ x)]; simpa [smul_eq_mul] using
      hasDerivAt_comp_curve hΩ (hΦ.partialFst hΩ) hp
        (hx.differentiableAt two_ne_zero).hasDerivAt (hasDerivAt_id t)
  have hpos : HasDerivAt (fun q ↦ totalTimeDeriv Φ (deriv x t) q t)
      (partialFst (partialFst Φ) (x t, t) * deriv x t + partialFst (partialSnd Φ) (x t, t))
      (x t) := by
    simpa [totalTimeDeriv_def, partialFst_def] using
      (((hΦ.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt.mul_const
        (deriv x t)).fun_add ((hΦ.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  rw [eulerLagrange1D_def, lagrangianPosDeriv_def, hm.deriv, hpos.deriv,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ hp]; ring

/-- Every `C³` total time derivative makes any `C^n` curve inside `Ω` action-stationary. -/
theorem isActionStationary_totalTimeDeriv {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω)
    {q : ℝ → ℝ} {a b : ℝ} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t ∧ (q t, t) ∈ Ω) :
    IsActionStationary n (fun t (qv : ℝ × ℝ) ↦ totalTimeDeriv Φ qv.2 qv.1 t) q a b := by
  refine (isActionStationary_iff_eulerLagrange1D hn hn'
    (L := fun (v, q, s) ↦ totalTimeDeriv Φ v q s) (fun t ht ↦ (hq t ht).1) ?_).2 ?_
  · intro t ht
    have hFstAt := ((hΦ.partialFst (n := 2) hΩ).contDiffAt (hΩ.mem_nhds (hq t ht).2)).comp
      (t, q t, deriv q t) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
    have hSndAt := ((hΦ.partialSnd (n := 2) hΩ).contDiffAt (hΩ.mem_nhds (hq t ht).2)).comp
      (t, q t, deriv q t) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
    simpa [totalTimeDeriv_def] using (hFstAt.mul contDiffAt_snd.snd).add hSndAt
  · exact fun t ht ↦ eulerLagrange1D_totalTimeDeriv_eq_zero hΩ (hΦ.of_le (by norm_num))
      ((hq t (uIoo_subset_uIcc_self ht)).1.of_le hn) (hq t (uIoo_subset_uIcc_self ht)).2

end TotalTimeDeriv

/-! ### 3. Chain Rule, Product-Composition, and Affine-Velocity Null Equivalence -/

section CompAndAffine

private lemma hasDerivAt_vel_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 1 L (v, q, s)) :
    HasDerivAt (fun w ↦ L (w, q, s)) (lagrangianVelDeriv L v q s) v :=
  (differentiableAt_vel_slice hL).hasDerivAt

private lemma hasDerivAt_pos_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 1 L (v, q, s)) :
    HasDerivAt (fun y ↦ L (v, y, s)) (lagrangianPosDeriv L v q s) q :=
  (differentiableAt_pos_slice hL).hasDerivAt

private lemma hasDerivAt_comp_triple_jet {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 1 L (deriv x t, x t, t)) (hx : ContDiffAt ℝ 2 x t) :
    HasDerivAt (fun s ↦ L (deriv x s, x s, s)) (deriv (fun s ↦ L (deriv x s, x s, s)) t) t :=
  ((hL.comp t (contDiffAt_triple_jet hx)).differentiableAt one_ne_zero).hasDerivAt

/-- Chain rule for `eulerLagrange1D` under post-composition `F ∘ L`. -/
theorem eulerLagrange1D_comp {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t)) (hF : ContDiffAt ℝ 2 F (L (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun p ↦ F (L p)) x t =
      deriv F (L (deriv x t, x t, t)) * eulerLagrange1D L x t +
        lagrangianVelDeriv L (deriv x t) (x t) t *
          deriv (deriv F) (L (deriv x t, x t, t)) * deriv (fun s ↦ L (deriv x s, x s, s)) t := by
  have hjet := (contDiffAt_triple_jet hx).continuousAt
  have hLg := hasDerivAt_comp_triple_jet (hL.of_le one_le_two) hx
  have hm : lagrangianMomentum (fun p ↦ F (L p)) x =ᶠ[𝓝 t]
      fun s ↦ deriv F (L (deriv x s, x s, s)) * lagrangianMomentum L x s := by
    filter_upwards [hjet.preimage_mem_nhds ((hL.of_le one_le_two).eventually (by simp)),
      hLg.continuousAt.preimage_mem_nhds ((hF.of_le one_le_two).eventually (by simp))] with
        s hsL hsF
    have hsF' : ContDiffAt ℝ 1 F (L (deriv x s, x s, s)) := hsF
    exact ((hsF'.differentiableAt one_ne_zero).hasDerivAt.comp (deriv x s)
      (hasDerivAt_vel_slice hsL)).deriv
  have hg : HasDerivAt (fun s ↦ deriv F (L (deriv x s, x s, s)))
      (deriv (deriv F) (L (deriv x t, x t, t)) * deriv (fun s ↦ L (deriv x s, x s, s)) t) t := by
    simpa [Function.comp_def] using
      (((hF.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).comp t hLg
  have hpos := (((hF.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt.comp (x t)
    (hasDerivAt_pos_slice (hL.of_le one_le_two))).deriv
  rw [eulerLagrange1D_def, hm.deriv_eq, (hg.fun_mul
    ((contDiffAt_lagrangianMomentum hL hx).differentiableAt one_ne_zero).hasDerivAt).deriv,
    show lagrangianPosDeriv (fun p ↦ F (L p)) (deriv x t) (x t) t = _ from hpos,
    eulerLagrange1D_def]; change _ - _ = _; rw [lagrangianMomentum_def]; ring

/-- Product rule for `eulerLagrange1D` of `fun p ↦ A p * K p`. -/
theorem eulerLagrange1D_mul {A K : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A (deriv x t, x t, t)) (hK : ContDiffAt ℝ 2 K (deriv x t, x t, t))
    (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun p ↦ A p * K p) x t =
      eulerLagrange1D A x t * K (deriv x t, x t, t) +
        lagrangianVelDeriv A (deriv x t) (x t) t * deriv (fun s ↦ K (deriv x s, x s, s)) t +
        deriv (fun s ↦ A (deriv x s, x s, s)) t * lagrangianVelDeriv K (deriv x t) (x t) t +
        A (deriv x t, x t, t) * eulerLagrange1D K x t := by
  have hjet := (contDiffAt_triple_jet hx).continuousAt
  have hm : lagrangianMomentum (fun p ↦ A p * K p) x =ᶠ[𝓝 t]
      fun s ↦ lagrangianMomentum A x s * K (deriv x s, x s, s) +
        A (deriv x s, x s, s) * lagrangianMomentum K x s := by
    filter_upwards [hjet.preimage_mem_nhds ((hA.of_le one_le_two).eventually (by simp)),
      hjet.preimage_mem_nhds ((hK.of_le one_le_two).eventually (by simp))] with s hsA hsK
    exact ((hasDerivAt_vel_slice hsA).fun_mul (hasDerivAt_vel_slice hsK)).deriv
  have hpos := ((hasDerivAt_pos_slice (hA.of_le one_le_two)).fun_mul
    (hasDerivAt_pos_slice (hK.of_le one_le_two))).deriv
  rw [eulerLagrange1D_def, hm.deriv_eq,
    ((((contDiffAt_lagrangianMomentum hA hx).differentiableAt one_ne_zero).hasDerivAt.fun_mul
      (hasDerivAt_comp_triple_jet (hK.of_le one_le_two) hx)).fun_add
      ((hasDerivAt_comp_triple_jet (hA.of_le one_le_two) hx).fun_mul
        ((contDiffAt_lagrangianMomentum hK hx).differentiableAt one_ne_zero).hasDerivAt)).deriv,
    show lagrangianPosDeriv (fun p ↦ A p * K p) (deriv x t) (x t) t = _ from hpos,
    eulerLagrange1D_def, eulerLagrange1D_def, lagrangianMomentum_def, lagrangianMomentum_def]; ring

/-- Product-composition rule for `eulerLagrange1D` of `fun p ↦ A p * H (L p)`. -/
theorem eulerLagrange1D_mul_comp {A L : ℝ × ℝ × ℝ → ℝ} {H : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A (deriv x t, x t, t)) (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t))
    (hH : ContDiffAt ℝ 2 H (L (deriv x t, x t, t))) (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1D (fun p ↦ A p * H (L p)) x t =
      eulerLagrange1D A x t * H (L (deriv x t, x t, t)) +
        lagrangianVelDeriv A (deriv x t) (x t) t * deriv H (L (deriv x t, x t, t)) *
          deriv (fun s ↦ L (deriv x s, x s, s)) t +
        lagrangianVelDeriv L (deriv x t) (x t) t *
          deriv (fun s ↦ A (deriv x s, x s, s) * deriv H (L (deriv x s, x s, s))) t +
        A (deriv x t, x t, t) * deriv H (L (deriv x t, x t, t)) * eulerLagrange1D L x t := by
  have hHL : ContDiffAt ℝ 2 (fun p ↦ H (L p)) (deriv x t, x t, t) :=
    hH.comp (deriv x t, x t, t) hL
  have hHt := ((hH.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hLg := hasDerivAt_comp_triple_jet (hL.of_le one_le_two) hx
  have hdHL : deriv (fun s ↦ H (L (deriv x s, x s, s))) t =
      deriv H (L (deriv x t, x t, t)) * deriv (fun s ↦ L (deriv x s, x s, s)) t := by
    simpa [Function.comp_def] using (hHt.comp t hLg).deriv
  have hdH_comp : HasDerivAt (fun s ↦ deriv H (L (deriv x s, x s, s)))
      (deriv (deriv H) (L (deriv x t, x t, t)) * deriv (fun s ↦ L (deriv x s, x s, s)) t) t := by
    simpa [Function.comp_def] using
      (((hH.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).comp t hLg
  rw [eulerLagrange1D_mul hA hHL hx, eulerLagrange1D_comp hL hH hx,
    show lagrangianVelDeriv (fun p ↦ H (L p)) (deriv x t) (x t) t = _ from
      (hHt.comp (deriv x t) (hasDerivAt_vel_slice (hL.of_le one_le_two))).deriv, hdHL,
    ((hasDerivAt_comp_triple_jet (hA.of_le one_le_two) hx).fun_mul hdH_comp).deriv]; ring

/-- Pointwise Euler–Lagrange formula for an affine-velocity Lagrangian
`(v, q, s) ↦ B (q, s) * v + C (q, s)` with `C¹` coefficients `B, C` on an open set `Ω`. -/
theorem eulerLagrange1D_affineVel_eq_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {B C : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B Ω) (hC : ContDiffOn ℝ 1 C Ω)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (fun (v, q, s) ↦ B (q, s) * v + C (q, s)) x t =
      partialSnd B (x t, t) - partialFst C (x t, t) := by
  have hm_fun : lagrangianMomentum (fun (v, q, s) ↦ B (q, s) * v + C (q, s)) x =
      fun s ↦ B (x s, s) := funext fun s ↦ by simp [lagrangianMomentum_def, lagrangianVelDeriv_def]
  have hm : HasDerivAt (lagrangianMomentum (fun (v, q, s) ↦ B (q, s) * v + C (q, s)) x)
      (deriv x t * partialFst B (x t, t) + partialSnd B (x t, t)) t := by
    rw [hm_fun]; simpa [smul_eq_mul] using
      hasDerivAt_comp_curve hΩ hB hp (hx.differentiableAt two_ne_zero).hasDerivAt (hasDerivAt_id t)
  have hpos : HasDerivAt (fun q ↦ B (q, t) * deriv x t + C (q, t))
      (partialFst B (x t, t) * deriv x t + partialFst C (x t, t)) (x t) := by
    simpa [partialFst_def] using
      ((hB.differentiableAt_fst hΩ le_rfl hp).hasDerivAt.mul_const (deriv x t)).fun_add
        (hC.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  rw [eulerLagrange1D_def, lagrangianPosDeriv_def, hm.deriv, hpos.deriv]; ring

/-- An affine-velocity Lagrangian `B (q, s) * v + C (q, s)` with `C¹` coefficients annihilates
the Euler–Lagrange operator on all `C²` curves in `Ω` if and only if `∂_2 B = ∂_1 C` on `Ω`. -/
theorem forall_eulerLagrange1D_affineVel_eq_zero_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {B C : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B Ω) (hC : ContDiffOn ℝ 1 C Ω) :
    (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ Ω →
      eulerLagrange1D (fun (v, q, s) ↦ B (q, s) * v + C (q, s)) x t = 0) ↔
      ∀ p ∈ Ω, partialSnd B p = partialFst C p := by
  refine ⟨fun h ⟨q₀, t₀⟩ hp ↦ sub_eq_zero.mp ?_, fun hclosed x t hx hp ↦ ?_⟩
  · simpa [eulerLagrange1D_affineVel_eq_sub hΩ hB hC contDiffAt_const hp] using
      h (fun _ ↦ q₀) t₀ contDiffAt_const hp
  · rw [eulerLagrange1D_affineVel_eq_sub hΩ hB hC hx hp, sub_eq_zero]; exact hclosed (x t, t) hp

/-- Rectangular Poincaré exactness for affine-velocity null Lagrangians: if `B, C` are `C^n`
(`1 ≤ n`, `n : ℕ∞`) on an open convex rectangle `I ×ˢ J` and `B (q, s) * v + C (q, s)`
annihilates `eulerLagrange1D` on all `C²` curves, then `B (q, s) * v + C (q, s)` equals
`totalTimeDeriv Φ v q s` for a `C^(n + 1)` potential `Φ` on `I ×ˢ J`. -/
theorem exists_contDiffOn_potential_of_eulerLagrange1D_affineVel_eq_zero
    {n : ℕ∞} (hn : 1 ≤ n) {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {B C : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ n B (I ×ˢ J)) (hC : ContDiffOn ℝ n C (I ×ˢ J))
    (hzero : ∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ I ×ˢ J →
      eulerLagrange1D (fun (v, q, s) ↦ B (q, s) * v + C (q, s)) x t = 0) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 1 : ℕ∞) Φ (I ×ˢ J) ∧
      ∀ v q s : ℝ, (q, s) ∈ I ×ˢ J → B (q, s) * v + C (q, s) = totalTimeDeriv Φ v q s := by
  by_cases hne : (I ×ˢ J).Nonempty
  · obtain ⟨⟨z₀, y₀⟩, hz₀, hy₀⟩ := hne
    obtain ⟨Φ, hΦ_cd, _, hΦ_fst, hΦ_snd⟩ := exists_potential_of_closed_rect hn hI hIc hJ hJc hz₀ hy₀
      (c₀ := 0) hB hC ((forall_eulerLagrange1D_affineVel_eq_zero_iff (hI.prod hJ)
        (hB.of_le (by exact_mod_cast hn)) (hC.of_le (by exact_mod_cast hn))).mp hzero)
    exact ⟨Φ, hΦ_cd, fun v q s hqs ↦ by
      rw [totalTimeDeriv_def, hΦ_fst (q, s) hqs, hΦ_snd (q, s) hqs]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ ↦ 0, contDiffOn_const, fun _ _ _ hqs ↦ (hne ▸ hqs).elim⟩

end CompAndAffine

/-! ### 4. `arsinh` Oscillator E-L Engine and Fifth-Order Taylor Remainder -/

section ArsinhOscillator

/-- Weighted Euler–Lagrange reduction for a pure time-dependent factor `s ↦ w s` multiplying `L`. -/
theorem eulerLagrange1D_timeWeight_mul {w : ℝ → ℝ} {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hw : DifferentiableAt ℝ w t) (hm : DifferentiableAt ℝ (lagrangianMomentum L x) t) :
    eulerLagrange1D (fun (v, q, s) ↦ w s * L (v, q, s)) x t =
      deriv w t * lagrangianMomentum L x t + w t * eulerLagrange1D L x t := by
  have hm_fun : lagrangianMomentum (fun (v, q, s) ↦ w s * L (v, q, s)) x =
      fun s ↦ w s * lagrangianMomentum L x s := funext fun s ↦ by
    simp only [lagrangianMomentum_def, lagrangianVelDeriv_def, deriv_const_mul_field]
  have hpos : lagrangianPosDeriv (fun (v, q, s) ↦ w s * L (v, q, s)) (deriv x t) (x t) t =
      w t * lagrangianPosDeriv L (deriv x t) (x t) t := by
    simp only [lagrangianPosDeriv_def, deriv_const_mul_field]
  rw [eulerLagrange1D_def, hm_fun, (hw.hasDerivAt.fun_mul hm.hasDerivAt).deriv, hpos,
    eulerLagrange1D_def]; ring

private lemma sqrt_one_add_div_sq {a v : ℝ} (ha : 0 < a) :
    Real.sqrt (1 + (v / a) ^ 2) = Real.sqrt (a ^ 2 + v ^ 2) / a := by
  have ha' : a ≠ 0 := ha.ne'
  rw [show 1 + (v / a) ^ 2 = (a ^ 2 + v ^ 2) / a ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]

private lemma hasDerivAt_arsinh_sub_sqrt_vel {p : ℝ → ℝ} {v q : ℝ} (hpq : 0 < p q) :
    HasDerivAt (fun w ↦ w * Real.arsinh (w / p q) - p q * Real.sqrt (1 + (w / p q) ^ 2))
      (Real.arsinh (v / p q)) v := by
  have hpne : p q ≠ 0 := hpq.ne'
  set S : ℝ := Real.sqrt (1 + (v / p q) ^ 2); have hSne : S ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun w ↦ w / p q) (1 / p q) v := by
    simpa using (hasDerivAt_id v).div_const (p q)
  refine (((hasDerivAt_id v).fun_mul hdiv.arsinh).fun_sub
    ((((by simpa [pow_one] using (hdiv.pow 2).const_add 1 :
      HasDerivAt (fun w ↦ 1 + (w / p q) ^ 2) _ v)).sqrt (by positivity)).const_mul
      (p q))).congr_deriv ?_
  rw [id_eq, smul_eq_mul, show Real.sqrt (1 + (v / p q) ^ 2) = S from rfl]; field_simp; ring

private lemma hasDerivAt_arsinh_sub_sqrt_pos {I : Set ℝ} (hI : IsOpen I) {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p I) (hp_pos : ∀ q ∈ I, 0 < p q) {v q : ℝ} (hq : q ∈ I) :
    HasDerivAt (fun y ↦ v * Real.arsinh (v / p y) - p y * Real.sqrt (1 + (v / p y) ^ 2))
      (-deriv p q * Real.sqrt (1 + (v / p q) ^ 2)) q := by
  have hpne : p q ≠ 0 := (hp_pos q hq).ne'
  set S : ℝ := Real.sqrt (1 + (v / p q) ^ 2); have hSne : S ≠ 0 := by positivity
  have hpd := ((hp.contDiffAt (hI.mem_nhds hq)).differentiableAt one_ne_zero).hasDerivAt
  have hdiv : HasDerivAt (fun y ↦ v / p y) ((-v * deriv p q) / p q ^ 2) q := by
    simpa [zero_mul, zero_sub, neg_mul] using (hasDerivAt_const q v).fun_div hpd hpne
  refine (hdiv.arsinh.const_mul v |>.fun_sub (hpd.fun_mul
    ((by simpa [pow_one] using (hdiv.pow 2).const_add 1 :
      HasDerivAt (fun y ↦ 1 + (v / p y) ^ 2) _ q).sqrt (by positivity)))).congr_deriv ?_
  rw [smul_eq_mul, show Real.sqrt (1 + (v / p q) ^ 2) = S from rfl]
  field_simp; rw [Real.sq_sqrt (by positivity)]; field_simp; ring

private lemma hasDerivAt_momentum_arsinh_sub_sqrt {I : Set ℝ} (hI : IsOpen I) {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p I) (hp_pos : ∀ q ∈ I, 0 < p q) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    HasDerivAt
      (lagrangianMomentum
        (fun (v, q, _) ↦ v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2)) x)
      ((deriv (deriv x) t * p (x t) - deriv x t ^ 2 * deriv p (x t)) /
        (p (x t) * Real.sqrt (p (x t) ^ 2 + deriv x t ^ 2))) t := by
  have hx1 := (hx.differentiableAt two_ne_zero).hasDerivAt
  have hppos : 0 < p (x t) := hp_pos (x t) hxt; have hpne : p (x t) ≠ 0 := hppos.ne'
  have hRne : Real.sqrt (p (x t) ^ 2 + deriv x t ^ 2) ≠ 0 := by positivity
  have hm_ev : lagrangianMomentum
      (fun (v, q, _) ↦ v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2)) x
      =ᶠ[𝓝 t] fun s ↦ Real.arsinh (deriv x s / p (x s)) := by
    filter_upwards [hx1.continuousAt.preimage_mem_nhds (hI.mem_nhds hxt)] with s hs
    exact (hasDerivAt_arsinh_sub_sqrt_vel (hp_pos (x s) hs)).deriv
  refine ((((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt.fun_div
    (((hp.contDiffAt (hI.mem_nhds hxt)).differentiableAt one_ne_zero).hasDerivAt.comp t hx1)
    hpne).arsinh.congr_of_eventuallyEq hm_ev).congr_deriv ?_
  dsimp [Function.comp_def]; rw [sqrt_one_add_div_sq hppos]; field_simp

/-- Closed-form Euler–Lagrange reduction for the `Real.arsinh` oscillator Lagrangian
`v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2)`. -/
theorem eulerLagrange1D_arsinh_sub_sqrt {I : Set ℝ} (hI : IsOpen I) {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p I) (hp_pos : ∀ q ∈ I, 0 < p q) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    eulerLagrange1D
      (fun (v, q, _) ↦ v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2)) x t =
      (deriv (deriv x) t + p (x t) * deriv p (x t)) /
        Real.sqrt (p (x t) ^ 2 + deriv x t ^ 2) := by
  have hppos : 0 < p (x t) := hp_pos (x t) hxt; have hpne : p (x t) ≠ 0 := hppos.ne'
  have hRne : Real.sqrt (p (x t) ^ 2 + deriv x t ^ 2) ≠ 0 := by positivity
  rw [eulerLagrange1D_def, lagrangianPosDeriv_def,
    (hasDerivAt_momentum_arsinh_sub_sqrt hI hp hp_pos hx hxt).deriv,
    (hasDerivAt_arsinh_sub_sqrt_pos hI hp hp_pos (v := deriv x t) hxt).deriv,
    sqrt_one_add_div_sq hppos]
  field_simp; linear_combination
    deriv p (x t) * Real.sq_sqrt (by positivity : 0 ≤ p (x t) ^ 2 + deriv x t ^ 2)

/-- Exponentially weighted Euler–Lagrange reduction for
`Real.exp (b * s) * (v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2))`. -/
theorem eulerLagrange1D_exp_mul_arsinh_sub_sqrt (b : ℝ) {I : Set ℝ} (hI : IsOpen I) {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p I) (hp_pos : ∀ q ∈ I, 0 < p q) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    eulerLagrange1D
      (fun (v, q, s) ↦ Real.exp (b * s) *
        (v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2))) x t =
      Real.exp (b * t) * (b * Real.arsinh (deriv x t / p (x t)) +
        (deriv (deriv x) t + p (x t) * deriv p (x t)) /
          Real.sqrt (p (x t) ^ 2 + deriv x t ^ 2)) := by
  have hw : HasDerivAt (fun s ↦ Real.exp (b * s)) (b * Real.exp (b * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp
  rw [eulerLagrange1D_timeWeight_mul hw.differentiableAt
    (hasDerivAt_momentum_arsinh_sub_sqrt hI hp hp_pos hx hxt).differentiableAt, hw.deriv,
    show lagrangianMomentum (fun (v, q, _) ↦
      v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2)) x t =
      Real.arsinh (deriv x t / p (x t)) by
        rw [lagrangianMomentum_def, lagrangianVelDeriv_def]
        exact (hasDerivAt_arsinh_sub_sqrt_vel (hp_pos (x t) hxt)).deriv,
    eulerLagrange1D_arsinh_sub_sqrt hI hp hp_pos hx hxt]; ring

/-- Derivative of `u ↦ Real.arsinh u * Real.sqrt (1 + u ^ 2)` on `ℝ`. -/
theorem hasDerivAt_arsinh_mul_sqrt (u : ℝ) :
    HasDerivAt (fun u ↦ Real.arsinh u * Real.sqrt (1 + u ^ 2))
      (1 + u * Real.arsinh u / Real.sqrt (1 + u ^ 2)) u := by
  have hSne : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y ↦ 1 + y ^ 2) (2 * u) u := by
    simpa [pow_one] using (hasDerivAt_pow 2 u).const_add 1
  refine ((Real.hasDerivAt_arsinh u).fun_mul (hsq.sqrt (by positivity))).congr_deriv ?_; field_simp

/-- Global fifth-order Taylor remainder bound for `Real.arsinh u * Real.sqrt (1 + u ^ 2)`. -/
theorem abs_arsinh_mul_sqrt_sub_poly5_le (u : ℝ) :
    |Real.arsinh u * Real.sqrt (1 + u ^ 2) - (u + u ^ 3 / 3 - (2 / 15 : ℝ) * u ^ 5)| ≤
      (8 / 15 : ℝ) * |u| ^ 7 * Real.sqrt (1 + u ^ 2) := by
  let P5 : ℝ → ℝ := fun y ↦ y + y ^ 3 / 3 - (2 / 15 : ℝ) * y ^ 5
  let q : ℝ → ℝ := fun y ↦ Real.arsinh y - P5 y / Real.sqrt (1 + y ^ 2)
  let q' : ℝ → ℝ := fun y ↦ (8 / 15 : ℝ) * y ^ 6 / ((1 + y ^ 2) * Real.sqrt (1 + y ^ 2))
  have hqd : ∀ y : ℝ, HasDerivAt q (q' y) y := fun y ↦ by
    have hSne : Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
    have hP5 : HasDerivAt P5 (1 + 3 * y ^ 2 / 3 - (2 / 15 : ℝ) * (5 * y ^ 4)) y :=
      ((hasDerivAt_id y).fun_add ((hasDerivAt_pow 3 y).div_const 3)).fun_sub
        ((hasDerivAt_pow 5 y).const_mul (2 / 15 : ℝ))
    have hsq : HasDerivAt (fun z ↦ 1 + z ^ 2) (2 * y) y := by
      simpa [pow_one] using (hasDerivAt_pow 2 y).const_add 1
    refine ((Real.hasDerivAt_arsinh y).fun_sub
      (hP5.fun_div (hsq.sqrt (by positivity)) hSne)).congr_deriv ?_
    dsimp only [P5, q']; field_simp; rw [Real.sq_sqrt (by positivity)]; ring
  have hqb : ∀ y : ℝ, |y| ≤ |u| → ‖q' y‖ ≤ (8 / 15 : ℝ) * |u| ^ 6 := fun y hy ↦ by
    have hSy : (1 : ℝ) ≤ Real.sqrt (1 + y ^ 2) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y) : (1 : ℝ) ≤ 1 + y ^ 2)
    have hden : (1 : ℝ) ≤ (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) := by nlinarith [sq_nonneg y]
    have hy6 : y ^ 6 ≤ |u| ^ 6 := by
      have hsq : y ^ 2 ≤ |u| ^ 2 := by nlinarith [sq_abs y, sq_abs u, abs_nonneg y, abs_nonneg u]
      simpa [show y ^ 6 = (y ^ 2) ^ 3 by ring, show |u| ^ 6 = (|u| ^ 2) ^ 3 by ring] using
        pow_le_pow_left₀ (sq_nonneg y) hsq 3
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hden).trans (by linarith)
  have hmvt : ∀ {a b : ℝ}, a ≤ b → (∀ y ∈ Ico a b, |y| ≤ |u|) →
      |q b - q a| ≤ (8 / 15 : ℝ) * |u| ^ 6 * (b - a) := fun hab hbd ↦
    norm_image_sub_le_of_norm_deriv_le_segment' (f := q) (f' := q')
      (fun y _ ↦ (hqd y).hasDerivWithinAt) (fun y hy ↦ hqb y (hbd y hy)) _ (right_mem_Icc.mpr hab)
  have hqu : |q u| ≤ (8 / 15 : ℝ) * |u| ^ 7 := by
    have hq0 : q 0 = 0 := by simp [q, P5]
    rcases le_total 0 u with hu | hu
    · have h := hmvt hu fun y hy ↦ by rw [abs_of_nonneg hu, abs_of_nonneg hy.1]; exact hy.2.le
      rw [hq0, sub_zero, sub_zero] at h; rw [abs_of_nonneg hu] at h ⊢
      simpa [pow_succ, mul_assoc] using h
    · have h := hmvt hu fun y hy ↦ by rw [abs_of_nonpos hu, abs_of_nonpos hy.2.le]; linarith [hy.1]
      rw [hq0, zero_sub, abs_neg, zero_sub, ← abs_of_nonpos hu] at h
      simpa [pow_succ, mul_assoc] using h
  have hSu : 0 < Real.sqrt (1 + u ^ 2) := by positivity
  have hSne : Real.sqrt (1 + u ^ 2) ≠ 0 := hSu.ne'
  rw [show u + u ^ 3 / 3 - (2 / 15 : ℝ) * u ^ 5 = P5 u from rfl,
    show Real.arsinh u * Real.sqrt (1 + u ^ 2) - P5 u = q u * Real.sqrt (1 + u ^ 2) by
      dsimp only [q, P5]; field_simp,
    abs_mul, abs_of_pos hSu]
  exact mul_le_mul_of_nonneg_right hqu hSu.le

/-- Asymptotic `O(u ^ 7)` decay at `0` for the fifth-order Taylor remainder of
`Real.arsinh u * Real.sqrt (1 + u ^ 2)`. -/
theorem arsinh_mul_sqrt_taylor5_isBigO :
    (fun u : ℝ ↦
      Real.arsinh u * Real.sqrt (1 + u ^ 2) - (u + u ^ 3 / 3 - (2 / 15 : ℝ) * u ^ 5))
      =O[𝓝 0] (fun u ↦ u ^ 7) := by
  refine Asymptotics.IsBigO.of_bound (16 / 15 : ℝ) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
  have hu1 : |u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hS : Real.sqrt (1 + u ^ 2) ≤ 2 := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using
      Real.sqrt_le_sqrt (by nlinarith [sq_abs u, abs_nonneg u] : 1 + u ^ 2 ≤ 4)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc _ ≤ (8 / 15 : ℝ) * |u| ^ 7 * Real.sqrt (1 + u ^ 2) := abs_arsinh_mul_sqrt_sub_poly5_le u
    _ ≤ (8 / 15 : ℝ) * |u| ^ 7 * 2 := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (16 / 15 : ℝ) * |u| ^ 7 := by ring

end ArsinhOscillator

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `totalTimeDeriv`, `eulerLagrange1D_totalTimeDeriv_eq_zero`, and
`isActionStationary_totalTimeDeriv` using `Φ (q, s) = q ^ 2 * Real.exp s` along
`x s = s ^ 2 + 1`. -/
theorem totalTimeDeriv_quad_exp_witness (v q s t : ℝ) :
    totalTimeDeriv (fun p ↦ p.1 ^ 2 * Real.exp p.2) v q s =
        2 * q * Real.exp s * v + q ^ 2 * Real.exp s ∧
      eulerLagrange1D
        (fun (w, y, r) ↦ totalTimeDeriv (fun p ↦ p.1 ^ 2 * Real.exp p.2) w y r)
        (fun r ↦ r ^ 2 + 1) t = 0 ∧
      IsActionStationary ∞
        (fun r (qv : ℝ × ℝ) ↦ totalTimeDeriv (fun p ↦ p.1 ^ 2 * Real.exp p.2) qv.2 qv.1 r)
        (fun r ↦ r ^ 2 + 1) 0 1 := by
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Real.exp p.2) :=
    (contDiff_fst.pow 2).mul contDiff_snd.exp
  have hx : ContDiff ℝ ∞ (fun r : ℝ ↦ r ^ 2 + 1) := (contDiff_id.pow 2).add contDiff_const
  refine ⟨?_, eulerLagrange1D_totalTimeDeriv_eq_zero isOpen_univ (hΦ.contDiffOn.of_le (by simp))
      (hx.contDiffAt.of_le (by simp)) (Set.mem_univ _),
    isActionStationary_totalTimeDeriv (n := ∞) (by norm_num) le_rfl isOpen_univ
      (hΦ.contDiffOn.of_le (by simp))
      (fun r _ ↦ ⟨(hx.contDiffAt : ContDiffAt ℝ ∞ _ r), Set.mem_univ _⟩)⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.exp s) (2 * q * Real.exp s) q := by
    simpa [pow_one, mul_assoc] using (hasDerivAt_pow 2 q).mul_const (Real.exp s)
  rw [totalTimeDeriv_def, partialFst_def, partialSnd_def, h1.deriv,
    ((Real.hasDerivAt_exp s).const_mul (q ^ 2)).deriv]

/-- Sharpness witness for affine-velocity null equivalence: `L (v, q, s) = s * v` is non-closed
(`∂_2 B = 1 ≠ 0 = ∂_1 C`), has nonzero Euler–Lagrange expression `1`, and admits no `C²` potential
on any nonempty open planar set `Ω`. -/
theorem affineVel_nonclosed_witness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t →
        eulerLagrange1D (fun _ ↦ (0 : ℝ)) x t = 0) ∧
      (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t →
        eulerLagrange1D (fun (v, _, s) ↦ s * v) x t = 1) ∧
      ¬ ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ Ω ∧
        ∀ v q s : ℝ, (q, s) ∈ Ω → s * v = totalTimeDeriv Φ v q s := by
  have hEL : ∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t →
      eulerLagrange1D (fun (v, _, s) ↦ s * v) x t = 1 := fun x t hx ↦ by
    simpa [partialSnd_snd, partialFst_const] using eulerLagrange1D_affineVel_eq_sub isOpen_univ
      (B := fun p ↦ p.2) (C := fun _ ↦ 0)
      contDiff_snd.contDiffOn contDiff_const.contDiffOn hx (Set.mem_univ (x t, t))
  refine ⟨fun x t _ ↦ by simp, hEL, ?_⟩
  rintro ⟨Φ, hΦ, hEq⟩; obtain ⟨⟨q₀, t₀⟩, hp⟩ := hne
  have hc := eulerLagrange1D_congrOn_open
    (L₁ := fun (v, _, s) ↦ s * v) (L₂ := fun (v, q, s) ↦ totalTimeDeriv Φ v q s)
    (hΩ.preimage continuous_snd) (fun ⟨v, q, s⟩ hqs ↦ hEq v q s hqs) contDiffAt_const hp
  rw [hEL (fun _ ↦ q₀) t₀ contDiffAt_const,
    eulerLagrange1D_totalTimeDeriv_eq_zero hΩ hΦ contDiffAt_const hp] at hc
  exact one_ne_zero hc

/-- Non-vacuity witness for `localTrivCoordLagrangian` on the model manifold `ℝ` together with the
harmonic-oscillator trajectory `Real.cos`. -/
theorem localTrivCoordLagrangian_id_witness (q₀ q v t : ℝ) (Lcoord : ℝ × ℝ × ℝ → ℝ) :
    localTrivCoordLagrangian q₀ Lcoord (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) t =
        Lcoord (v, q, t) ∧
      eulerLagrange1D (fun (w, y, _) ↦ w ^ 2 / 2 - y ^ 2 / 2) Real.cos t = 0 := by
  refine ⟨localTrivCoordLagrangian_model_space q₀ Lcoord ⟨q, v⟩ t, ?_⟩
  rw [eulerLagrange1D_def,
    show lagrangianMomentum (fun (w, y, _) ↦ w ^ 2 / 2 - y ^ 2 / 2) Real.cos = -Real.sin by
      ext s; rw [lagrangianMomentum_def, lagrangianVelDeriv_def, Real.deriv_cos]; simp; ring,
    deriv.neg, Real.deriv_sin,
    show lagrangianPosDeriv (fun (w, y, _) ↦ w ^ 2 / 2 - y ^ 2 / 2)
        (deriv Real.cos t) (Real.cos t) t = -Real.cos t by rw [lagrangianPosDeriv_def]; simp]
  simp

end Witnesses

end TauCeti
