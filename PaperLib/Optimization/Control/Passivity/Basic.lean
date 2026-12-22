module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Passivity and Bounded-Real Storage Functions for Control Systems

This module defines control equilibria, forward control trajectories, local input-strict
passivity storage certificates, integrator augmentation preserving input-strict passivity,
and bounded-real (L₂-gain) storage certificates for nonlinear control systems on real normed
spaces.

## References

* H. K. Khalil, *Nonlinear Systems* (2002).
* A. J. van der Schaft, *L2-Gain and Passivity Techniques in Nonlinear Control* (2017).
-/

@[expose] public section

open Set

namespace PaperLib.Dynamics

section ControlEquilibrium

variable {X U Y : Type*} [Zero X]

/-- A control equilibrium `(xStar, uStar, yStar)` of the system `(f, h)` satisfies
`f xStar uStar = 0` and `h xStar uStar = yStar`. -/
def IsControlEquilibrium (f : X → U → X) (h : X → U → Y) (xStar : X) (uStar : U) (yStar : Y) :
    Prop := f xStar uStar = 0 ∧ h xStar uStar = yStar

@[simp, grind =]
theorem isControlEquilibrium_iff {f : X → U → X} {h : X → U → Y} {xStar : X} {uStar : U}
    {yStar : Y} :
    IsControlEquilibrium f h xStar uStar yStar ↔ f xStar uStar = 0 ∧ h xStar uStar = yStar :=
  Iff.rfl

end ControlEquilibrium

section ForwardTrajectory

variable {X X' U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem IsControlEquilibrium.comp_continuousLinearEquiv [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {Y : Type*} {f : X → U → X} {h : X → U → Y} {xStar : X} {uStar : U} {yStar : Y}
    (heq : IsControlEquilibrium f h xStar uStar yStar) (e : X ≃L[ℝ] X') :
    IsControlEquilibrium (fun x' u ↦ e (f (e.symm x') u)) (fun x' u ↦ h (e.symm x') u)
      (e xStar) uStar yStar := by
  simp only [isControlEquilibrium_iff, ContinuousLinearEquiv.symm_apply_apply, heq.1, heq.2,
    map_zero, and_self]

/-- A state trajectory `x` with input `u` is a forward control trajectory of `f` on `s` if `x`
has derivative `f (x t) (u t)` within `s` at every `t ∈ s`. -/
def IsForwardControlTrajectoryOn (f : X → U → X) (x : ℝ → X) (u : ℝ → U) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t)) s t

@[grind =]
theorem isForwardControlTrajectoryOn_iff {f : X → U → X} {x : ℝ → X} {u : ℝ → U} {s : Set ℝ} :
    IsForwardControlTrajectoryOn f x u s ↔ ∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t)) s t :=
  Iff.rfl

variable {f : X → U → X} {x : ℝ → X} {u : ℝ → U} {s s' : Set ℝ}

theorem IsForwardControlTrajectoryOn.mono (hx : IsForwardControlTrajectoryOn f x u s)
    (hss' : s' ⊆ s) : IsForwardControlTrajectoryOn f x u s' :=
  fun t ht ↦ (hx t (hss' ht)).mono hss'

theorem IsForwardControlTrajectoryOn.continuousOn (hx : IsForwardControlTrajectoryOn f x u s) :
    ContinuousOn x s :=
  fun t ht ↦ (hx t ht).continuousWithinAt

theorem IsForwardControlTrajectoryOn.of_hasDerivAt (hx : ∀ t ∈ s, HasDerivAt x (f (x t) (u t)) t) :
    IsForwardControlTrajectoryOn f x u s :=
  fun t ht ↦ (hx t ht).hasDerivWithinAt

theorem IsForwardControlTrajectoryOn.comp_add_right (hx : IsForwardControlTrajectoryOn f x u s)
    (τ : ℝ) : IsForwardControlTrajectoryOn f (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ))
      ((fun t ↦ t + τ) ⁻¹' s) := by
  intro t ht
  have h1 : HasDerivWithinAt x (f (x (t + τ)) (u (t + τ))) s (t + τ) := hx (t + τ) ht
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ t + τ) 1 ((fun t ↦ t + τ) ⁻¹' s) t :=
    (hasDerivWithinAt_id t _).add_const τ
  simpa only [Function.comp_def, one_smul] using h1.scomp t h2 (mapsTo_preimage _ s)

theorem IsForwardControlTrajectoryOn.shift_Ici {t₀ t₁ τ : ℝ}
    (hx : IsForwardControlTrajectoryOn f x u (Ici t₀)) (hshift : t₀ ≤ t₁ + τ) :
    IsForwardControlTrajectoryOn f (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ)) (Ici t₁) :=
  (hx.comp_add_right τ).mono fun _ ht ↦ hshift.trans (add_le_add (mem_Ici.mp ht) le_rfl)

theorem IsForwardControlTrajectoryOn.comp_continuousLinearEquiv [NormedAddCommGroup X']
    [NormedSpace ℝ X'] (hx : IsForwardControlTrajectoryOn f x u s) (e : X ≃L[ℝ] X') :
    IsForwardControlTrajectoryOn (fun x' v ↦ e (f (e.symm x') v)) (fun t ↦ e (x t)) u s := by
  intro t ht
  have h1 : HasDerivWithinAt (fun t ↦ e (x t)) (e (f (x t) (u t))) s t :=
    (e : X →L[ℝ] X').hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h1

end ForwardTrajectory

section PassivityStorage

variable {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Local input-strict passivity storage certificate for the system `(f, h)` around equilibrium
`(xStar, uStar)` with storage function `V`, dissipation function `θ`, and passivity index `η`. -/
structure HasLocalInputStrictPassivityStorage (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X)
    (uStar : ℝ) (Xset : Set X) (Uset : Set ℝ) (V : X → ℝ) (θ : ℝ → ℝ) (η : ℝ) : Prop where
  /-- The input-strict passivity index `η` is strictly positive. -/
  index_pos : 0 < η
  /-- The state neighborhood `Xset` is open. -/
  isOpen_state : IsOpen Xset
  /-- The equilibrium state `xStar` lies in `Xset`. -/
  mem_state : xStar ∈ Xset
  /-- The input neighborhood `Uset` is open. -/
  isOpen_input : IsOpen Uset
  /-- The equilibrium input `uStar` lies in `Uset`. -/
  mem_input : uStar ∈ Uset
  /-- The storage function `V` is `C^1` on `Xset`. -/
  contDiffOn : ContDiffOn ℝ 1 V Xset
  /-- The storage function vanishes at `xStar`. -/
  storage_zero : V xStar = 0
  /-- The storage function is strictly positive on `Xset \ {xStar}`. -/
  storage_pos : ∀ x ∈ Xset, x ≠ xStar → 0 < V x
  /-- The dissipation function vanishes at zero input error. -/
  dissipation_zero : θ 0 = 0
  /-- The dissipation function is everywhere nonnegative. -/
  dissipation_nonneg : ∀ e : ℝ, 0 ≤ θ e
  /-- The dissipation function dominates `η * e ^ 2`. -/
  dissipation_ge : ∀ e : ℝ, η * e ^ 2 ≤ θ e
  /-- Local input-strict passivity dissipation inequality on `Xset ×ˢ Uset`. -/
  supply_le : ∀ x ∈ Xset, ∀ u ∈ Uset,
    fderiv ℝ V x (f x u) ≤ (u - uStar) * (h x u - h xStar uStar) - θ (u - uStar)

namespace HasLocalInputStrictPassivityStorage

variable {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ}
  {V : X → ℝ} {θ : ℝ → ℝ} {η : ℝ}

theorem hasFDerivAt (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η)
    {x : X} (hx : x ∈ Xset) : HasFDerivAt V (fderiv ℝ V x) x :=
  ((hS.contDiffOn.differentiableOn (by simp)).differentiableAt
    (hS.isOpen_state.mem_nhds hx)).hasFDerivAt

end HasLocalInputStrictPassivityStorage

/-- A system `(f, h)` is locally input-strictly passive at `(xStar, uStar)` with index `η` if
there exist neighborhoods `Xset`, `Uset`, storage `V`, and dissipation `θ` certifying it. -/
def IsLocallyInputStrictlyPassive (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X) (uStar : ℝ)
    (η : ℝ) : Prop :=
  ∃ Xset Uset V θ, HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η

theorem HasLocalInputStrictPassivityStorage.isLocallyInputStrictlyPassive {f : X → ℝ → X}
    {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ} {V : X → ℝ}
    {θ : ℝ → ℝ} {η : ℝ}
    (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η) :
    IsLocallyInputStrictlyPassive f h xStar uStar η :=
  ⟨Xset, Uset, V, θ, hS⟩

theorem HasLocalInputStrictPassivityStorage.comp_continuousLinearEquiv [NormedAddCommGroup X']
    [NormedSpace ℝ X'] {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X}
    {Uset : Set ℝ} {V : X → ℝ} {θ : ℝ → ℝ} {η : ℝ}
    (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η) (e : X ≃L[ℝ] X') :
    HasLocalInputStrictPassivityStorage (fun x' u ↦ e (f (e.symm x') u))
      (fun x' u ↦ h (e.symm x') u) (e xStar) uStar (e.symm ⁻¹' Xset) Uset
      (fun x' ↦ V (e.symm x')) θ η where
  index_pos := hS.index_pos
  isOpen_state := hS.isOpen_state.preimage e.symm.continuous
  mem_state := by
    change e.symm (e xStar) ∈ Xset
    rw [e.symm_apply_apply]
    exact hS.mem_state
  isOpen_input := hS.isOpen_input
  mem_input := hS.mem_input
  contDiffOn := hS.contDiffOn.comp (e.symm : X' →L[ℝ] X).contDiff.contDiffOn
    (mapsTo_preimage _ _)
  storage_zero := by simp only [ContinuousLinearEquiv.symm_apply_apply, hS.storage_zero]
  storage_pos x' hx' hne := by
    refine hS.storage_pos (e.symm x') hx' ?_
    intro h_eq
    apply hne
    rw [← e.apply_symm_apply x', h_eq]
  dissipation_zero := hS.dissipation_zero
  dissipation_nonneg := hS.dissipation_nonneg
  dissipation_ge := hS.dissipation_ge
  supply_le x' hx' u hu := by
    have hfd : HasFDerivAt (fun y ↦ V (e.symm y))
        ((fderiv ℝ V (e.symm x')).comp (e.symm : X' →L[ℝ] X)) x' :=
      (hS.hasFDerivAt hx').comp x' (e.symm : X' →L[ℝ] X).hasFDerivAt
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    have h1 : (e.symm : X' →L[ℝ] X) (e (f (e.symm x') u)) = f (e.symm x') u :=
      e.symm_apply_apply _
    have h2 : e.symm (e xStar) = xStar := e.symm_apply_apply xStar
    rw [h1, h2]
    exact hS.supply_le (e.symm x') hx' u hu

end PassivityStorage

section IntegratorAugment

/-- Augmented vector field adding an integrator state `p.2` with derivative `υ⁻¹ * (u - uRef)`. -/
noncomputable def integratorAugmentDrift {X : Type*} (f : X → ℝ → X) (υ uRef : ℝ) (p : X × ℝ)
    (u : ℝ) : X × ℝ := (f p.1 u, υ⁻¹ * (u - uRef))

/-- Augmented output adding the integrator state `p.2` to `h p.1 u`. -/
def integratorAugmentOutput {X : Type*} (h : X → ℝ → ℝ) (p : X × ℝ) (u : ℝ) : ℝ := h p.1 u + p.2

/-- Augmented storage function adding `(υ / 2) * (p.2 - zStar) ^ 2` to `V p.1`. -/
noncomputable def integratorAugmentStorage {X : Type*} (V : X → ℝ) (υ zStar : ℝ) (p : X × ℝ) : ℝ :=
  V p.1 + (υ / 2) * (p.2 - zStar) ^ 2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem HasLocalInputStrictPassivityStorage.integratorAugment {f : X → ℝ → X} {h : X → ℝ → ℝ}
    {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ} {V : X → ℝ} {θ : ℝ → ℝ} {η : ℝ}
    (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η) {υ : ℝ}
    (hυ : 0 < υ) (zStar : ℝ) :
    HasLocalInputStrictPassivityStorage (integratorAugmentDrift f υ uStar)
      (integratorAugmentOutput h) (xStar, zStar) uStar (Xset ×ˢ univ) Uset
      (integratorAugmentStorage V υ zStar) θ η where
  index_pos := hS.index_pos
  isOpen_state := hS.isOpen_state.prod isOpen_univ
  mem_state := ⟨hS.mem_state, mem_univ _⟩
  isOpen_input := hS.isOpen_input
  mem_input := hS.mem_input
  contDiffOn := by
    have h1 : ContDiffOn ℝ 1 (fun p : X × ℝ ↦ V p.1) (Xset ×ˢ univ) :=
      hS.contDiffOn.comp (ContinuousLinearMap.fst ℝ X ℝ).contDiff.contDiffOn (fun _ hp ↦ hp.1)
    have h2 : ContDiffOn ℝ 1 (fun p : X × ℝ ↦ (υ / 2) * (p.2 - zStar) ^ 2) (Xset ×ˢ univ) :=
      (contDiff_const.mul
        (((ContinuousLinearMap.snd ℝ X ℝ).contDiff.sub contDiff_const).pow 2)).contDiffOn
    exact h1.add h2
  storage_zero := by
    simp only [integratorAugmentStorage, hS.storage_zero, sub_self, zero_pow two_ne_zero, mul_zero,
      add_zero]
  storage_pos := by
    rintro ⟨x, z⟩ ⟨hx, _⟩ hne
    have hV : 0 ≤ V x := by
      by_cases hxeq : x = xStar
      · subst hxeq; exact hS.storage_zero.ge
      · exact (hS.storage_pos x hx hxeq).le
    have hq_nonneg : 0 ≤ (υ / 2) * (z - zStar) ^ 2 :=
      mul_nonneg (half_pos hυ).le (sq_nonneg _)
    by_cases hxeq : x = xStar
    · have hz : z ≠ zStar := fun hzeq ↦ hne (Prod.ext hxeq hzeq)
      have hq_pos : 0 < (υ / 2) * (z - zStar) ^ 2 :=
        mul_pos (half_pos hυ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
      exact add_pos_of_nonneg_of_pos hV hq_pos
    · exact add_pos_of_pos_of_nonneg (hS.storage_pos x hx hxeq) hq_nonneg
  dissipation_zero := hS.dissipation_zero
  dissipation_nonneg := hS.dissipation_nonneg
  dissipation_ge := hS.dissipation_ge
  supply_le := by
    intro p hp u hu
    have hfd1 : HasFDerivAt (fun q : X × ℝ ↦ V q.1)
        ((fderiv ℝ V p.1).comp (ContinuousLinearMap.fst ℝ X ℝ)) p :=
      (hS.hasFDerivAt hp.1).comp p (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt
    have hderiv_quad : HasDerivAt (fun r : ℝ ↦ (υ / 2) * (r - zStar) ^ 2)
        (υ * (p.2 - zStar)) p.2 := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - zStar) 1 p.2 := (hasDerivAt_id p.2).sub_const zStar
      have hmul : HasDerivAt (fun r : ℝ ↦ (r - zStar) * (r - zStar))
          (1 * (p.2 - zStar) + (p.2 - zStar) * 1) p.2 := hsub.mul hsub
      have hcmul : HasDerivAt (fun r : ℝ ↦ (υ / 2) * ((r - zStar) * (r - zStar)))
          ((υ / 2) * (1 * (p.2 - zStar) + (p.2 - zStar) * 1)) p.2 := hmul.const_mul (υ / 2)
      have hfn : (fun r : ℝ ↦ (υ / 2) * ((r - zStar) * (r - zStar))) =
          (fun r : ℝ ↦ (υ / 2) * (r - zStar) ^ 2) := by
        ext r; rw [sq]
      have hval : (υ / 2) * (1 * (p.2 - zStar) + (p.2 - zStar) * 1) = υ * (p.2 - zStar) := by
        rw [one_mul, mul_one, ← two_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
      rw [hfn, hval] at hcmul
      exact hcmul
    have hfd2 : HasFDerivAt (fun q : X × ℝ ↦ (υ / 2) * (q.2 - zStar) ^ 2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (υ * (p.2 - zStar))).comp
          (ContinuousLinearMap.snd ℝ X ℝ)) p :=
      hderiv_quad.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt
    have hfd : HasFDerivAt (integratorAugmentStorage V υ zStar)
        ((fderiv ℝ V p.1).comp (ContinuousLinearMap.fst ℝ X ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (υ * (p.2 - zStar))).comp
            (ContinuousLinearMap.snd ℝ X ℝ)) p :=
      hfd1.add hfd2
    rw [hfd.fderiv]
    simp only [integratorAugmentDrift, integratorAugmentOutput, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    change (fderiv ℝ V p.1) (f p.1 u) + υ⁻¹ * (u - uStar) * (υ * (p.2 - zStar)) ≤
      (u - uStar) * (h p.1 u + p.2 - (h xStar uStar + zStar)) - θ (u - uStar)
    have hmul : υ⁻¹ * (u - uStar) * (υ * (p.2 - zStar)) = (u - uStar) * (p.2 - zStar) := by
      calc υ⁻¹ * (u - uStar) * (υ * (p.2 - zStar))
          = (υ⁻¹ * υ) * ((u - uStar) * (p.2 - zStar)) := by ac_rfl
        _ = (u - uStar) * (p.2 - zStar) := by rw [inv_mul_cancel₀ hυ.ne', one_mul]
    have hrhs : (u - uStar) * (h p.1 u + p.2 - (h xStar uStar + zStar)) - θ (u - uStar) =
        ((u - uStar) * (h p.1 u - h xStar uStar) - θ (u - uStar)) +
          (u - uStar) * (p.2 - zStar) := by
      rw [add_sub_add_comm, mul_add, add_sub_right_comm]
    rw [hmul, hrhs]
    exact add_le_add (hS.supply_le p.1 hp.1 u hu) le_rfl

end IntegratorAugment

section StaticPassivity

end StaticPassivity

section WeightedYoung

end WeightedYoung

section BoundedReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bounded-real (L₂-gain) storage certificate for `(f, h)` around equilibrium `(xStar, vStar)`
with gain bound `K` and storage function `W`. -/
structure HasBoundedRealStorage (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X) (vStar : ℝ) (K : ℝ)
    (Xset : Set X) (Vset : Set ℝ) (W : X → ℝ) : Prop where
  /-- The L₂-gain bound `K` is strictly positive. -/
  gain_pos : 0 < K
  /-- The state neighborhood `Xset` is open. -/
  isOpen_state : IsOpen Xset
  /-- The equilibrium state `xStar` lies in `Xset`. -/
  mem_state : xStar ∈ Xset
  /-- The input neighborhood `Vset` is open. -/
  isOpen_input : IsOpen Vset
  /-- The equilibrium input `vStar` lies in `Vset`. -/
  mem_input : vStar ∈ Vset
  /-- The storage function `W` is `C^1` on `Xset`. -/
  contDiffOn : ContDiffOn ℝ 1 W Xset
  /-- The storage function vanishes at `xStar`. -/
  storage_zero : W xStar = 0
  /-- The storage function is strictly positive on `Xset \ {xStar}`. -/
  storage_pos : ∀ x ∈ Xset, x ≠ xStar → 0 < W x
  /-- Bounded-real dissipation inequality on `Xset ×ˢ Vset`. -/
  dissipation_le : ∀ x ∈ Xset, ∀ v ∈ Vset,
    fderiv ℝ W x (f x v) + (h x v - h xStar vStar) ^ 2 ≤ K ^ 2 * (v - vStar) ^ 2

namespace HasBoundedRealStorage

variable {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {vStar K : ℝ} {Xset : Set X} {Vset : Set ℝ}
  {W : X → ℝ}

theorem hasFDerivAt (hW : HasBoundedRealStorage f h xStar vStar K Xset Vset W)
    {x : X} (hx : x ∈ Xset) : HasFDerivAt W (fderiv ℝ W x) x :=
  ((hW.contDiffOn.differentiableOn (by simp)).differentiableAt
    (hW.isOpen_state.mem_nhds hx)).hasFDerivAt

end HasBoundedRealStorage

end BoundedReal

section ClampedRamp

end ClampedRamp

section Witnesses

end Witnesses

end PaperLib.Dynamics

end
