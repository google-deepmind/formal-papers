/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.DynamicProgramming.ContinuousHJB

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous-Time Augmentation and Evolutionary Eikonal PDEs

This module develops non-autonomous time augmentation on the `ℓ²`-product Hilbert space
`WithLp 2 (E × ℝ)`, together with the evolutionary Hamilton--Jacobi--Bellman (HJB) and Eikonal
partial differential equations.

## Main definitions

* `Dynamics.augmentedCtsField`: time-augmented autonomous vector field `(x, t) ↦ (F t x u, 1)` on
  `WithLp 2 (E × ℝ)`.
* `Dynamics.augmentedCtsCost`: time-augmented running cost `(x, t) ↦ C t x u` on `WithLp 2 (E × ℝ)`.
* `Dynamics.augmentedCtsCtrlSet`: time-augmented control set `(x, t) ↦ ctrlSet t x` on
  `WithLp 2 (E × ℝ)`.
* `Dynamics.nonautonomousCtsCost`: discounted cost functional for non-autonomous trajectories.
* `Dynamics.nonautonomousCtsValueFun`: non-autonomous infinite-horizon discounted value function.

## Main results

* `Dynamics.augmentedCtsTraj_iff`, `Dynamics.augmentedCtsValueFun_eq`: trajectory and value-function
  equivalence between non-autonomous control on `E` and autonomous control on `WithLp 2 (E × ℝ)`.
* `Dynamics.hasGradientAt_prodL2_fst_snd`,
  `Dynamics.hasGradientAt_prodL2_of_hasGradientAt_of_hasDerivAt`: extraction and reassembly of
  spatial gradients and time derivatives on `WithLp 2 (E × ℝ)`.
* `Dynamics.evolutionaryHJB_of_hasGradientAt`, `Dynamics.evolutionaryHJB_of_nonautonomousValue`:
  algebraic reduction from the augmented autonomous HJB equation and the evolutionary HJB PDE
  `-∂_t V + sSup_u (-⟪gx, F t₀ x₀ u⟫ - C t₀ x₀ u) + λ V = 0` for `nonautonomousCtsValueFun`.
* `Dynamics.eikonal_hamiltonian_eq_norm_sub_one`, `Dynamics.evolutionaryEikonal_of_hasGradientAt`,
  `Dynamics.staticEikonal_of_timeIndep`: Eikonal Hamiltonian evaluation `‖gx‖ - 1`, algebraic
  reduction to `-vt + ‖gx‖ = 1`, and specialization to `‖gx‖ = 1` when `vt = 0`.

## References

* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton--Jacobi--Bellman Equations*, Birkhäuser, Boston, 1997,
  doi:10.1007/978-0-8176-4755-1.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  doi:10.1007/978-3-642-02431-3.
* Viktoriya Nikitina, Sergejs Rogovs, Matthias Gerdts, *Piecewise linear value function
  approximations in nonlinear dynamic scheduling problems with VTOLs*, arXiv:2303.03351 (2023)
  (source licensed under CC BY 4.0).

## Tags

dynamic programming, optimal control, time augmentation, HJB equation, eikonal equation
-/

public section

namespace Dynamics

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

/-! ### Non-autonomous time-augmentation on `WithLp 2 (E × ℝ)` -/

section TimeAugmentation

/-- Time-augmented autonomous vector field `(x, t) ↦ (F t x u, 1)` on `WithLp 2 (E × ℝ)`. -/
@[expose] def augmentedCtsField {E U : Type*} (F : ℝ → E → U → E) :
    WithLp 2 (E × ℝ) → U → WithLp 2 (E × ℝ) :=
  fun p u ↦ WithLp.toLp 2 (F (WithLp.ofLp p).2 (WithLp.ofLp p).1 u, (1 : ℝ))

/-- Definitional identity for `Dynamics.augmentedCtsField`. -/
theorem augmentedCtsField_def {E U : Type*} (F : ℝ → E → U → E) :
    augmentedCtsField F =
      fun p u ↦ WithLp.toLp 2 (F (WithLp.ofLp p).2 (WithLp.ofLp p).1 u, (1 : ℝ)) := rfl

/-- Pointwise evaluation of `Dynamics.augmentedCtsField`. -/
@[simp, grind =]
lemma augmentedCtsField_apply {E U : Type*} (F : ℝ → E → U → E) (p : WithLp 2 (E × ℝ)) (u : U) :
    augmentedCtsField F p u =
      WithLp.toLp 2 (F (WithLp.ofLp p).2 (WithLp.ofLp p).1 u, (1 : ℝ)) := rfl

/-- Time-augmented running cost `(x, t) ↦ C t x u` on `WithLp 2 (E × ℝ)`. -/
@[expose] def augmentedCtsCost {E U : Type*} (C : ℝ → E → U → ℝ) : WithLp 2 (E × ℝ) → U → ℝ :=
  fun p u ↦ C (WithLp.ofLp p).2 (WithLp.ofLp p).1 u

/-- Definitional identity for `Dynamics.augmentedCtsCost`. -/
theorem augmentedCtsCost_def {E U : Type*} (C : ℝ → E → U → ℝ) :
    augmentedCtsCost C = fun p u ↦ C (WithLp.ofLp p).2 (WithLp.ofLp p).1 u := rfl

/-- Pointwise evaluation of `Dynamics.augmentedCtsCost`. -/
@[simp, grind =]
lemma augmentedCtsCost_apply {E U : Type*} (C : ℝ → E → U → ℝ) (p : WithLp 2 (E × ℝ)) (u : U) :
    augmentedCtsCost C p u = C (WithLp.ofLp p).2 (WithLp.ofLp p).1 u := rfl

/-- Time-augmented control constraint set `(x, t) ↦ ctrlSet t x` on `WithLp 2 (E × ℝ)`. -/
@[expose] def augmentedCtsCtrlSet {E U : Type*} (ctrlSet : ℝ → E → Set U) :
    WithLp 2 (E × ℝ) → Set U :=
  fun p ↦ ctrlSet (WithLp.ofLp p).2 (WithLp.ofLp p).1

/-- Definitional identity for `Dynamics.augmentedCtsCtrlSet`. -/
theorem augmentedCtsCtrlSet_def {E U : Type*} (ctrlSet : ℝ → E → Set U) :
    augmentedCtsCtrlSet ctrlSet = fun p ↦ ctrlSet (WithLp.ofLp p).2 (WithLp.ofLp p).1 := rfl

/-- Pointwise evaluation of `Dynamics.augmentedCtsCtrlSet`. -/
@[simp, grind =]
lemma augmentedCtsCtrlSet_apply {E U : Type*} (ctrlSet : ℝ → E → Set U)
    (p : WithLp 2 (E × ℝ)) :
    augmentedCtsCtrlSet ctrlSet p = ctrlSet (WithLp.ofLp p).2 (WithLp.ofLp p).1 := rfl

section NonautonomousDefs

variable {E U : Type*}

/-- Non-autonomous discounted cost starting at `(t₀, x₀)`. -/
@[expose] noncomputable def nonautonomousCtsCost (C : ℝ → E → U → ℝ) (lam t₀ : ℝ) (x : ℝ → E)
    (u : ℝ → U) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C (t₀ + t) (x t) (u t)

/-- Definitional identity for `Dynamics.nonautonomousCtsCost`. -/
theorem nonautonomousCtsCost_def (C : ℝ → E → U → ℝ) (lam t₀ : ℝ) (x : ℝ → E) (u : ℝ → U) :
    nonautonomousCtsCost C lam t₀ x u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C (t₀ + t) (x t) (u t) := rfl

/-- Pointwise evaluation of `Dynamics.nonautonomousCtsCost`. -/
@[simp, grind =]
lemma nonautonomousCtsCost_apply (C : ℝ → E → U → ℝ) (lam t₀ : ℝ) (x : ℝ → E) (u : ℝ → U) :
    nonautonomousCtsCost C lam t₀ x u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * C (t₀ + t) (x t) (u t) := rfl

/-- Non-autonomous discounted value function starting at `(t₀, x₀)`. -/
@[expose] noncomputable def nonautonomousCtsValueFun [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → U → E) (C : ℝ → E → U → ℝ) (ctrlSet : ℝ → E → Set U) (lam t₀ : ℝ)
    (x₀ : E) : ℝ :=
  sInf { v | ∃ x u,
    (x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (t₀ + t) (x t)) ∧
      (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ F (t₀ + s) (x s) (u s)) volume 0 t ∧
        x t = x₀ + ∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s)) ∧
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (t₀ + t) (x t) (u t)) (Ioi 0) volume) ∧
    v = nonautonomousCtsCost C lam t₀ x u }

/-- Definitional identity for `Dynamics.nonautonomousCtsValueFun`. -/
theorem nonautonomousCtsValueFun_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → U → E) (C : ℝ → E → U → ℝ) (ctrlSet : ℝ → E → Set U) (lam t₀ : ℝ)
    (x₀ : E) :
    nonautonomousCtsValueFun F C ctrlSet lam t₀ x₀ =
      sInf { v | ∃ x u,
        (x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (t₀ + t) (x t)) ∧
          (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ F (t₀ + s) (x s) (u s)) volume 0 t ∧
            x t = x₀ + ∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s)) ∧
          IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (t₀ + t) (x t) (u t)) (Ioi 0) volume) ∧
        v = nonautonomousCtsCost C lam t₀ x u } := rfl

/-- Pointwise evaluation of `Dynamics.nonautonomousCtsValueFun`. -/
lemma nonautonomousCtsValueFun_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → U → E) (C : ℝ → E → U → ℝ) (ctrlSet : ℝ → E → Set U) (lam t₀ : ℝ)
    (x₀ : E) :
    nonautonomousCtsValueFun F C ctrlSet lam t₀ x₀ =
      sInf { v | ∃ x u,
        (x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
          (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (t₀ + t) (x t)) ∧
          (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun s ↦ F (t₀ + s) (x s) (u s)) volume 0 t ∧
            x t = x₀ + ∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s)) ∧
          IntegrableOn (fun t ↦ Real.exp (-lam * t) * C (t₀ + t) (x t) (u t)) (Ioi 0) volume) ∧
        v = nonautonomousCtsCost C lam t₀ x u } := rfl

end NonautonomousDefs

section TimeAugTraj

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Equivalence characterizing admissibility on `WithLp 2 (E × ℝ)` under `augmentedCtsField F`. -/
theorem augmentedCtsTraj_iff (F : ℝ → E → U → E) (ctrlSet : ℝ → E → Set U) (x₀ : E) (t₀ : ℝ)
    (x : ℝ → E) (u : ℝ → U) :
    IsAdmissibleCtsCtrl (augmentedCtsField F) (augmentedCtsCtrlSet ctrlSet)
        (WithLp.toLp 2 (x₀, t₀)) (fun t ↦ WithLp.toLp 2 (x t, t₀ + t)) u ↔
      x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), u t ∈ ctrlSet (t₀ + t) (x t)) ∧
        ∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable (fun s ↦ F (t₀ + s) (x s) (u s)) volume 0 t ∧
            x t = x₀ + ∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s) := by
  rw [isAdmissibleCtsCtrl_iff]
  let e : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let L₁ : WithLp 2 (E × ℝ) →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E ℝ ∘L (e : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)
  let L₂ : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ E ℝ ∘L (e : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)
  have h0 : (WithLp.toLp 2 (x 0, t₀ + 0) = WithLp.toLp 2 (x₀, t₀)) ↔ x 0 = x₀ := by
    simp [WithLp.toLp.injEq]
  have hcont : ContinuousOn (fun t ↦ WithLp.toLp 2 (x t, t₀ + t)) (Ici 0) ↔
      ContinuousOn x (Ici 0) :=
    ⟨fun hc ↦ ((continuous_fst.comp e.continuous).comp_continuousOn hc).congr fun _ _ ↦ rfl,
      fun hx ↦ e.symm.continuous.comp_continuousOn
        (hx.prodMk (continuous_const.add continuous_id).continuousOn)⟩
  have hint_iff : (∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun s ↦ augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s))
        volume 0 t ∧
      WithLp.toLp 2 (x t, t₀ + t) = WithLp.toLp 2 (x₀, t₀) +
        ∫ s in (0 : ℝ)..t, augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s)) ↔
      (∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s ↦ F (t₀ + s) (x s) (u s)) volume 0 t ∧
          x t = x₀ + ∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s)) := by
    refine forall₂_congr fun t _ ↦ ⟨fun ⟨hi, heq⟩ ↦ ?_, fun ⟨hi, heq⟩ ↦ ?_⟩
    · have hi1 : IntervalIntegrable (fun s ↦ F (t₀ + s) (x s) (u s)) volume 0 t :=
        ⟨L₁.integrable_comp hi.1, L₁.integrable_comp hi.2⟩
      have hcomm := L₁.intervalIntegral_comp_comm hi
      have hx_eq := congrArg (fun p : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp p).1) heq
      simp only [WithLp.ofLp_add, Prod.fst_add] at hx_eq
      change (∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s)) =
        (∫ s in (0 : ℝ)..t,
          augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s)).ofLp.1 at hcomm
      exact ⟨hi1, by rw [← hcomm] at hx_eq; exact hx_eq⟩
    · have hi_prod : IntervalIntegrable (fun s ↦ (F (t₀ + s) (x s) (u s), (1 : ℝ))) volume 0 t :=
        ⟨hi.1.prodMk intervalIntegrable_const.1, hi.2.prodMk intervalIntegrable_const.2⟩
      have hi_lp : IntervalIntegrable
          (fun s ↦ augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s)) volume 0 t :=
        ⟨(e.symm : E × ℝ →L[ℝ] WithLp 2 (E × ℝ)).integrable_comp hi_prod.1,
          (e.symm : E × ℝ →L[ℝ] WithLp 2 (E × ℝ)).integrable_comp hi_prod.2⟩
      refine ⟨hi_lp, ?_⟩
      have hcomm1 := L₁.intervalIntegral_comp_comm hi_lp
      have hcomm2 := L₂.intervalIntegral_comp_comm hi_lp
      change (∫ s in (0 : ℝ)..t, F (t₀ + s) (x s) (u s)) =
        (∫ s in (0 : ℝ)..t,
          augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s)).ofLp.1 at hcomm1
      change (∫ _s in (0 : ℝ)..t, (1 : ℝ)) =
        (∫ s in (0 : ℝ)..t,
          augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s)).ofLp.2 at hcomm2
      apply WithLp.ofLp_injective
      ext <;> simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
      · rw [← hcomm1]; exact heq
      · rw [← hcomm2]; simp
  simp only [augmentedCtsCtrlSet_apply, h0, hcont, hint_iff]

/-- Autonomous augmented value function equals `nonautonomousCtsValueFun F C ctrlSet lam t₀ x₀`. -/
theorem augmentedCtsValueFun_eq (F : ℝ → E → U → E) (C : ℝ → E → U → ℝ)
    (ctrlSet : ℝ → E → Set U) (lam t₀ : ℝ) (x₀ : E) :
    ctsValueFun (augmentedCtsField F) (augmentedCtsCost C) (augmentedCtsCtrlSet ctrlSet) lam
        (WithLp.toLp 2 (x₀, t₀)) =
      nonautonomousCtsValueFun F C ctrlSet lam t₀ x₀ := by
  rw [ctsValueFun_apply, nonautonomousCtsValueFun_apply]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  let e : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let L₂ : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ E ℝ ∘L (e : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)
  constructor
  · rintro ⟨x_aug, u, ⟨hadm, hint⟩, rfl⟩
    let x : ℝ → E := fun t ↦ (WithLp.ofLp (x_aug t)).1
    have hτ : ∀ t ≥ 0, (WithLp.ofLp (x_aug t)).2 = t₀ + t := fun t ht ↦ by
      have heq := congrArg (fun p : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp p).2) (hadm.2.2.2 t ht).2
      have hcomm := L₂.intervalIntegral_comp_comm (hadm.2.2.2 t ht).1
      simp only [WithLp.ofLp_add, Prod.snd_add] at heq
      change (∫ _s in (0 : ℝ)..t, (1 : ℝ)) =
        (∫ s in (0 : ℝ)..t, augmentedCtsField F (x_aug s) (u s)).ofLp.2 at hcomm
      rw [heq, ← hcomm]; simp
    have hx_eq : ∀ t ∈ Ici 0, x_aug t = WithLp.toLp 2 (x t, t₀ + t) := fun t ht ↦ by
      apply WithLp.ofLp_injective; ext
      · rfl
      · exact hτ t ht
    have hadm' : IsAdmissibleCtsCtrl (augmentedCtsField F) (augmentedCtsCtrlSet ctrlSet)
        (WithLp.toLp 2 (x₀, t₀)) (fun t ↦ WithLp.toLp 2 (x t, t₀ + t)) u := by
      refine ⟨by simpa [hx_eq 0 (mem_Ici.mpr le_rfl)] using hadm.1,
        hadm.2.1.congr fun t ht ↦ (hx_eq t ht).symm, ?_, fun t ht ↦ ?_⟩
      · filter_upwards [hadm.2.2.1, ae_restrict_mem measurableSet_Ici] with t ht hmem
        simpa only [hx_eq t hmem] using ht
      · have hcon : ∀ s ∈ uIoc 0 t, augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s) =
            augmentedCtsField F (x_aug s) (u s) := fun s hs ↦ by
          rw [uIoc_of_le ht] at hs; rw [hx_eq s hs.1.le]
        have hae : (fun s ↦ augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s)) =ᵐ[
            volume.restrict (uIoc 0 t)] fun s ↦ augmentedCtsField F (x_aug s) (u s) :=
          (ae_restrict_mem measurableSet_uIoc).mono hcon
        refine ⟨(hadm.2.2.2 t ht).1.congr_ae hae.symm, ?_⟩
        calc WithLp.toLp 2 (x t, t₀ + t) = x_aug t := (hx_eq t ht).symm
          _ = WithLp.toLp 2 (x₀, t₀) + ∫ s in (0 : ℝ)..t, augmentedCtsField F (x_aug s) (u s) :=
            (hadm.2.2.2 t ht).2
          _ = WithLp.toLp 2 (x₀, t₀) + ∫ s in (0 : ℝ)..t,
              augmentedCtsField F (WithLp.toLp 2 (x s, t₀ + s)) (u s) := by
            rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
              hae.symm)]
    have hx_cond := (augmentedCtsTraj_iff F ctrlSet x₀ t₀ x u).mp hadm'
    refine ⟨x, u, ⟨hx_cond.1, hx_cond.2.1, hx_cond.2.2.1, hx_cond.2.2.2,
      hint.congr_fun (fun t ht ↦ by simp [augmentedCtsCost_apply, hx_eq t ht.le])
        measurableSet_Ioi⟩, ?_⟩
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp [augmentedCtsCost_apply, hx_eq t ht.le]
  · rintro ⟨x, u, ⟨hx0, hxc, hu, hxint, hint⟩, rfl⟩
    refine ⟨fun t ↦ WithLp.toLp 2 (x t, t₀ + t), u,
      ⟨(augmentedCtsTraj_iff F ctrlSet x₀ t₀ x u).mpr ⟨hx0, hxc, hu, hxint⟩,
        by simpa only [augmentedCtsCost_apply] using hint⟩, rfl⟩

end TimeAugTraj

end TimeAugmentation

/-! ### Product-space gradient decomposition and evolutionary Eikonal PDE -/

section EvolutionaryAndEikonal

variable {E U : Type*} [NormedAddCommGroup E]

/-- Forward partial derivative extraction: a joint gradient `(gx, vt)` on `WithLp 2 (E × ℝ)` at
`(x₀, t₀)` implies spatial gradient `HasGradientAt (V t₀) gx x₀` and time derivative
`HasDerivAt (fun t ↦ V t x₀) vt t₀`. -/
theorem hasGradientAt_prodL2_fst_snd [InnerProductSpace ℝ E] [CompleteSpace E]
    {V : ℝ → E → ℝ} {gx x₀ : E} {vt t₀ : ℝ}
    (hgrad : HasGradientAt
      (fun p : WithLp 2 (E × ℝ) ↦ V (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (WithLp.toLp 2 (gx, vt)) (WithLp.toLp 2 (x₀, t₀))) :
    HasGradientAt (V t₀) gx x₀ ∧ HasDerivAt (fun t ↦ V t x₀) vt t₀ := by
  let eInv : E × ℝ →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  let Lx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    eInv.comp (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ E) (0 : E →L[ℝ] ℝ))
  let Lt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    eInv.comp (ContinuousLinearMap.prod (0 : ℝ →L[ℝ] E) (ContinuousLinearMap.id ℝ ℝ))
  have h1 : HasFDerivAt (fun x : E ↦ WithLp.toLp 2 (x, t₀)) Lx x₀ := by
    have hp := (hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) t₀ x₀)
    exact eInv.hasFDerivAt.comp x₀ hp
  have h2 : HasFDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (x₀, t)) Lt t₀ := by
    have hp := (hasFDerivAt_const (𝕜 := ℝ) x₀ t₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) t₀)
    exact eInv.hasFDerivAt.comp t₀ hp
  refine ⟨?_, ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine (hgrad.hasFDerivAt.comp x₀ h1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [Lx, eInv, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  · have ht := (hgrad.hasFDerivAt.comp t₀ h2).hasDerivAt
    refine ht.congr_deriv ?_
    simp [Lt, eInv, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]

/-- Reassembling the joint product gradient `(gx, vt)` from `DifferentiableAt` on `WithLp 2 (E × ℝ)`
together with partial gradient `HasGradientAt (V t₀) gx x₀` and `HasDerivAt (fun t ↦ V t x₀) vt t₀`.
-/
theorem hasGradientAt_prodL2_of_hasGradientAt_of_hasDerivAt
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : ℝ → E → ℝ} {gx x₀ : E} {vt t₀ : ℝ}
    (hdiff : DifferentiableAt ℝ
      (fun p : WithLp 2 (E × ℝ) ↦ V (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (WithLp.toLp 2 (x₀, t₀)))
    (hgx : HasGradientAt (V t₀) gx x₀) (hvt : HasDerivAt (fun t ↦ V t x₀) vt t₀) :
    HasGradientAt (fun p : WithLp 2 (E × ℝ) ↦ V (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (WithLp.toLp 2 (gx, vt)) (WithLp.toLp 2 (x₀, t₀)) := by
  have hg := hdiff.hasGradientAt
  set G := ∇ (fun p : WithLp 2 (E × ℝ) ↦ V (WithLp.ofLp p).2 (WithLp.ofLp p).1)
    (WithLp.toLp 2 (x₀, t₀))
  have hG_eq : G = WithLp.toLp 2 ((WithLp.ofLp G).1, (WithLp.ofLp G).2) := rfl
  rw [hG_eq] at hg
  obtain ⟨hgx', hvt'⟩ := hasGradientAt_prodL2_fst_snd hg
  rw [← hgx.unique hgx', ← hvt.unique hvt'] at hg
  exact hg

/-- **Evolutionary HJB algebraic rewrite**: if `V` satisfies the augmented autonomous HJB equation
at `(x₀, t₀)` with gradient vector `WithLp.toLp 2 (gx, vt)`, then
`-vt + sSup { r | ∃ u ∈ ctrlSet t₀ x₀, r = -⟪gx, F t₀ x₀ u⟫ - C t₀ x₀ u } + lam * V t₀ x₀ = 0`. -/
theorem evolutionaryHJB_of_hasGradientAt [InnerProductSpace ℝ E] (F : ℝ → E → U → E)
    (C : ℝ → E → U → ℝ) (ctrlSet : ℝ → E → Set U) (lam t₀ : ℝ) (x₀ : E) (V : ℝ → E → ℝ)
    (gx : E) (vt : ℝ) (hne_ctrl : (ctrlSet t₀ x₀).Nonempty)
    (hbdd : BddAbove { r | ∃ u ∈ ctrlSet t₀ x₀, r = -⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u })
    (hHJB : lam * V t₀ x₀ +
      sSup { r | ∃ u ∈ augmentedCtsCtrlSet ctrlSet (WithLp.toLp 2 (x₀, t₀)),
        r = -⟪WithLp.toLp 2 (gx, vt),
          augmentedCtsField F (WithLp.toLp 2 (x₀, t₀)) u⟫_ℝ -
          augmentedCtsCost C (WithLp.toLp 2 (x₀, t₀)) u } = 0) :
    -vt + sSup { r | ∃ u ∈ ctrlSet t₀ x₀, r = -⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u } +
      lam * V t₀ x₀ = 0 := by
  let S₀ : Set ℝ := { r | ∃ u ∈ ctrlSet t₀ x₀, r = -⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u }
  let S_aug : Set ℝ := { r | ∃ u ∈ augmentedCtsCtrlSet ctrlSet (WithLp.toLp 2 (x₀, t₀)),
    r = -⟪WithLp.toLp 2 (gx, vt), augmentedCtsField F (WithLp.toLp 2 (x₀, t₀)) u⟫_ℝ -
      augmentedCtsCost C (WithLp.toLp 2 (x₀, t₀)) u }
  have hS₀_ne : S₀.Nonempty := let ⟨u₀, hu₀⟩ := hne_ctrl; ⟨_, u₀, hu₀, rfl⟩
  have hS_aug_ne : S_aug.Nonempty :=
    let ⟨u₀, hu₀⟩ := hne_ctrl; ⟨_, u₀, by simpa [augmentedCtsCtrlSet_apply] using hu₀, rfl⟩
  have heq : ∀ u ∈ ctrlSet t₀ x₀,
      -⟪WithLp.toLp 2 (gx, vt), augmentedCtsField F (WithLp.toLp 2 (x₀, t₀)) u⟫_ℝ -
        augmentedCtsCost C (WithLp.toLp 2 (x₀, t₀)) u =
      -vt + (-⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u) := fun u _ ↦ by
    simp only [augmentedCtsField_apply, augmentedCtsCost_apply, WithLp.prod_inner_apply,
      RCLike.inner_apply, conj_trivial]; ring
  have hbdd_aug : BddAbove S_aug := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨-vt + B, fun _ ⟨u, hu, hr⟩ ↦ ?_⟩
    have hu' : u ∈ ctrlSet t₀ x₀ := by simpa [augmentedCtsCtrlSet_apply] using hu
    rw [hr, heq u hu']; exact add_le_add_right (hB ⟨u, hu', rfl⟩) (-vt)
  have hsSup_eq : sSup S_aug = -vt + sSup S₀ := by
    refine le_antisymm (csSup_le hS_aug_ne fun _ ⟨u, hu, hr⟩ ↦ ?_) ?_
    · have hu' : u ∈ ctrlSet t₀ x₀ := by simpa [augmentedCtsCtrlSet_apply] using hu
      rw [hr, heq u hu']; exact add_le_add_right (le_csSup hbdd ⟨u, hu', rfl⟩) (-vt)
    · have hle : sSup S₀ ≤ sSup S_aug + vt := csSup_le hS₀_ne fun _ ⟨u, hu, hr⟩ ↦ by
        have hmem := le_csSup hbdd_aug ⟨u, by simpa [augmentedCtsCtrlSet_apply] using hu, rfl⟩
        rw [heq u hu] at hmem; linarith [hr]
      linarith
  change lam * V t₀ x₀ + sSup S_aug = 0 at hHJB
  rw [hsSup_eq] at hHJB; linarith

/-- **Evolutionary HJB PDE for `nonautonomousCtsValueFun`**: combines
`hjb_of_hasGradientAt_ctsValueFun` on `WithLp 2 (E × ℝ)` with `augmentedCtsValueFun_eq` and
`evolutionaryHJB_of_hasGradientAt`. -/
theorem evolutionaryHJB_of_nonautonomousValue [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → U → E} {C : ℝ → E → U → ℝ} {ctrlSet : ℝ → E → Set U}
    {lam t₀ : ℝ} {x₀ : E} {gx : E} {vt : ℝ}
    (hne_ctrl : (ctrlSet t₀ x₀).Nonempty)
    (hext : ∀ u₀ ∈ augmentedCtsCtrlSet ctrlSet (WithLp.toLp 2 (x₀, t₀)),
      ∃ (x : ℝ → WithLp 2 (E × ℝ)) (u : ℝ → U) (δ : ℝ), 0 < δ ∧
        IsFiniteAdmissibleCtsCtrl (augmentedCtsField F) (augmentedCtsCost C)
          (augmentedCtsCtrlSet ctrlSet) lam (WithLp.toLp 2 (x₀, t₀)) x u ∧
        (∀ t ∈ Icc 0 δ, u t = u₀) ∧
        ContinuousAt (fun y ↦ augmentedCtsField F y u₀) (WithLp.toLp 2 (x₀, t₀)) ∧
        ContinuousAt (fun y ↦ augmentedCtsCost C y u₀) (WithLp.toLp 2 (x₀, t₀)))
    (hb : BddBelow { v | ∃ x u, IsFiniteAdmissibleCtsCtrl (augmentedCtsField F)
      (augmentedCtsCost C) (augmentedCtsCtrlSet ctrlSet) lam (WithLp.toLp 2 (x₀, t₀)) x u ∧
      v = ctsCost (augmentedCtsCost C) lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - WithLp.toLp 2 (x₀, t₀)‖ < r₀ →
      ∀ w ∈ augmentedCtsCtrlSet ctrlSet y, ‖augmentedCtsField F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ augmentedCtsCtrlSet ctrlSet (WithLp.toLp 2 (x₀, t₀)),
      |augmentedCtsCost C (WithLp.toLp 2 (x₀, t₀)) w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - WithLp.toLp 2 (x₀, t₀)‖ < r →
      ∀ w ∈ augmentedCtsCtrlSet ctrlSet y,
        ∃ w₀ ∈ augmentedCtsCtrlSet ctrlSet (WithLp.toLp 2 (x₀, t₀)),
          ‖augmentedCtsField F y w - augmentedCtsField F (WithLp.toLp 2 (x₀, t₀)) w₀‖ ≤ η ∧
          |augmentedCtsCost C y w - augmentedCtsCost C (WithLp.toLp 2 (x₀, t₀)) w₀| ≤ η)
    (hbdd : BddAbove { r | ∃ u ∈ ctrlSet t₀ x₀, r = -⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u })
    (hgrad : HasGradientAt (ctsValueFun (augmentedCtsField F) (augmentedCtsCost C)
      (augmentedCtsCtrlSet ctrlSet) lam) (WithLp.toLp 2 (gx, vt)) (WithLp.toLp 2 (x₀, t₀))) :
    -vt + sSup { r | ∃ u ∈ ctrlSet t₀ x₀, r = -⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u } +
      lam * nonautonomousCtsValueFun F C ctrlSet lam t₀ x₀ = 0 := by
  have hHJB := hjb_of_hasGradientAt_ctsValueFun
    (by simpa [augmentedCtsCtrlSet_apply] using hne_ctrl) hext hb hF_bd hC_bd hFC_cont hgrad
  rw [augmentedCtsValueFun_eq] at hHJB
  exact evolutionaryHJB_of_hasGradientAt F C ctrlSet lam t₀ x₀
    (nonautonomousCtsValueFun F C ctrlSet lam) gx vt hne_ctrl hbdd hHJB

/-- **Eikonal Hamiltonian identity**: on any nontrivial Hilbert space `E`,
`sSup { r | ∃ u ∈ Metric.sphere (0 : E) 1, r = -⟪gx, u⟫ - 1 } = ‖gx‖ - 1`. -/
theorem eikonal_hamiltonian_eq_norm_sub_one [InnerProductSpace ℝ E] [Nontrivial E] (gx : E) :
    sSup { r : ℝ | ∃ u ∈ Metric.sphere (0 : E) 1, r = -⟪gx, u⟫_ℝ - 1 } = ‖gx‖ - 1 := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let u₀ : E := ‖e₀‖⁻¹ • e₀
  have hu₀ : u₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
  refine le_antisymm (csSup_le ⟨_, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, hr⟩ ↦ hr ▸ ?_) ?_
  · rw [mem_sphere_zero_iff_norm] at hu
    have hcs : -⟪gx, u⟫_ℝ ≤ ‖gx‖ := by
      simpa only [hu, mul_one] using (neg_le_abs _).trans (abs_real_inner_le_norm gx u)
    linarith
  · by_cases hgx : gx = 0
    · subst hgx
      exact le_csSup ⟨-1, fun _ ⟨u, _, hr⟩ ↦ by simp [hr]⟩ ⟨u₀, hu₀, by simp⟩
    · let u_opt : E := (-‖gx‖⁻¹) • gx
      have hu_opt : u_opt ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgx)]
      have hval : -⟪gx, u_opt⟫_ℝ - 1 = ‖gx‖ - 1 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hn : ‖gx‖ ≠ 0 := norm_ne_zero_iff.mpr hgx; field_simp [hn]
      have hbdd : BddAbove { r : ℝ | ∃ u ∈ Metric.sphere (0 : E) 1, r = -⟪gx, u⟫_ℝ - 1 } := by
        refine ⟨‖gx‖ - 1, fun _ ⟨u, hu, hr⟩ ↦ hr ▸ ?_⟩
        rw [mem_sphere_zero_iff_norm] at hu
        have := (neg_le_abs _).trans (abs_real_inner_le_norm gx u)
        rw [hu, mul_one] at this; linarith
      exact le_csSup hbdd ⟨u_opt, hu_opt, hval.symm⟩

/-- **Evolutionary Eikonal algebraic rewrite**: evaluates the unit-sphere Eikonal Hamiltonian to
rewrite the zero-discount evolutionary HJB equation as `-vt + ‖gx‖ = 1`. -/
theorem evolutionaryEikonal_of_hasGradientAt [InnerProductSpace ℝ E] [Nontrivial E]
    (gx : E) (vt : ℝ)
    (hHJB : -vt + sSup { r : ℝ | ∃ u ∈ Metric.sphere (0 : E) 1, r = -⟪gx, u⟫_ℝ - 1 } + 0 = 0) :
    -vt + ‖gx‖ = 1 := by
  rw [eikonal_hamiltonian_eq_norm_sub_one, add_zero] at hHJB; linarith

/-- Static Eikonal specialization when `vt = 0`: `-vt + ‖gx‖ = 1` reduces to `‖gx‖ = 1`. -/
theorem staticEikonal_of_timeIndep {gx : E} {vt : ℝ} (hEik : -vt + ‖gx‖ = 1) (hvt : vt = 0) :
    ‖gx‖ = 1 := by
  rw [hvt, neg_zero, zero_add] at hEik; exact hEik

end EvolutionaryAndEikonal

end Dynamics
