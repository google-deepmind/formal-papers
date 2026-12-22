/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Extended Class-$\mathcal{K}$ Functions and Zeroing Control Barrier Functions

Under standard Lean axioms, foundational definitions and safety-filter theorems for zeroing
control barrier functions (ZCBFs) on real normed spaces:

1. **Extended class-$\mathcal{K}$ comparison functions (`ExtendedClassK`)**:
   - `ODE.IsExtendedClassK`: continuous, strictly increasing functions
     $\alpha : \mathbb{R} \to \mathbb{R}$ with $\alpha(0) = 0$, bridging to `ODE.IsClassK` on
     sign-preservation and closure under composition, positive scalar multiplication, and pointwise
     addition.
2. **Zeroing control barrier functions and forward invariance (`ZeroingCBF`)**:
   - `ODE.zeroingSafeSet`, `ODE.zeroingCbfInputSet`, and `ODE.IsZeroingControlBarrier`;
   - forward invariance `ODE.isForwardInvariantOn_zeroingSafeSet_of_fderiv` and
     `ODE.isForwardInvariantOn_zeroingSafeSet_of_zcb` of $\{x \in X \mid B(x) \le 0\}$ without
     requiring local Lipschitz continuity of $\alpha$;
   - safety guarantee `ODE.safe_trajectory_of_zcb` avoiding the unsafe set $A$.
3. **Control barrier quadratic program (`ZeroingCBFQP`)**:
   - convexity `ODE.convex_zeroingCbfInputSet` and closedness `ODE.isClosed_zeroingCbfInputSet` of
     the admissible CBF input set;
   - existence, uniqueness, and minimal invasiveness `ODE.existsUnique_zeroingCbfQp` and
     `ODE.zeroingCbfQp_eq_nominal_of_mem` of the minimum-norm CBF safety filter in a Hilbert
     control space.
4. **Non-vacuity and sharpness witnesses (`Witnesses`)**:
   - boundary counterexamples `ODE.not_isExtendedClassK_const_zero` and
     `ODE.not_isForwardInvariant_zeroingSafeSet_of_violated_descent`, plus an internal planar
     zeroing CBF and QP non-vacuity check.

## Main declarations

* `ODE.IsExtendedClassK`, `ODE.IsExtendedClassK.isClassK`, `ODE.isExtendedClassK_id`,
  `ODE.isExtendedClassK_mul_left`, `ODE.isExtendedClassK_odd_pow`.
* `ODE.zeroingSafeSet`, `ODE.zeroingCbfInputSet`, `ODE.IsZeroingControlBarrier`.
* `ODE.isForwardInvariantOn_zeroingSafeSet_of_fderiv`,
  `ODE.isForwardInvariantOn_zeroingSafeSet_of_zcb`, `ODE.safe_trajectory_of_zcb`.
* `ODE.existsUnique_zeroingCbfQp`, `ODE.zeroingCbfQp_eq_nominal_of_mem`.
* `ODE.not_isExtendedClassK_const_zero`,
  `ODE.not_isForwardInvariant_zeroingSafeSet_of_violated_descent`.

## References

* Oswin So, Zachary Serlin, Makai Mann, Jake Gonzales, Kwesi Rutledge, et al., *How to Train
  Your Neural Control Barrier Function: Learning Safety Filters for Complex Input-Constrained
  Systems*, arXiv:2310.15478 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace ODE

/-! ## 1. Extended Class-$\mathcal{K}$ Comparison Functions -/

section ExtendedClassK

/-- Extended class-$\mathcal{K}$: continuous, strictly increasing functions `α : ℝ → ℝ` with
`α 0 = 0`. -/
@[expose] def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α

/-- Definitional equality for `ODE.IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α) := rfl

/-- Unfolding characterization of `ODE.IsExtendedClassK`. -/
@[simp, grind =] theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α := Iff.rfl

namespace IsExtendedClassK

variable {α α₁ α₂ : ℝ → ℝ}

/-- Continuity of an extended class-$\mathcal{K}$ function on `ℝ`. -/
theorem continuous (h : IsExtendedClassK α) : Continuous α := h.1

/-- Vanishing at the origin for an extended class-$\mathcal{K}$ function. -/
theorem map_zero (h : IsExtendedClassK α) : α 0 = 0 := h.2.1

/-- Strict monotonicity of an extended class-$\mathcal{K}$ function on `ℝ`. -/
theorem strictMono (h : IsExtendedClassK α) : StrictMono α := h.2.2

/-- Monotonicity of an extended class-$\mathcal{K}$ function on `ℝ`. -/
theorem monotone (h : IsExtendedClassK α) : Monotone α := h.strictMono.monotone

/-- Every extended class-$\mathcal{K}$ function restricts to a class-$\mathcal{K}$ function on
`[0, ∞)`. -/
theorem isClassK (h : IsExtendedClassK α) : IsClassK α :=
  ⟨h.continuous.continuousOn, h.map_zero, fun _ _ _ _ hab ↦ h.strictMono hab⟩

/-- Sign preservation for nonpositive inputs: `r ≤ 0 → α r ≤ 0`. -/
theorem nonpos_of_nonpos (h : IsExtendedClassK α) {r : ℝ} (hr : r ≤ 0) : α r ≤ 0 :=
  h.map_zero ▸ h.monotone hr

/-- Sign preservation for negative inputs: `r < 0 → α r < 0`. -/
theorem neg_of_neg (h : IsExtendedClassK α) {r : ℝ} (hr : r < 0) : α r < 0 :=
  h.map_zero ▸ h.strictMono hr

/-- Sign preservation for nonnegative inputs: `0 ≤ r → 0 ≤ α r`. -/
theorem nonneg_of_nonneg (h : IsExtendedClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r :=
  h.map_zero ▸ h.monotone hr

/-- Sign preservation for positive inputs: `0 < r → 0 < α r`. -/
theorem pos_of_pos (h : IsExtendedClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r :=
  h.map_zero ▸ h.strictMono hr

/-- Negated value is nonnegative for nonpositive inputs: `r ≤ 0 → 0 ≤ -α r`. -/
theorem zero_le_neg_of_nonpos (h : IsExtendedClassK α) {r : ℝ} (hr : r ≤ 0) : 0 ≤ -α r :=
  neg_nonneg.mpr (h.nonpos_of_nonpos hr)

/-- Negated value is strictly negative for positive inputs: `0 < r → -α r < 0`. -/
theorem neg_lt_zero_of_pos (h : IsExtendedClassK α) {r : ℝ} (hr : 0 < r) : -α r < 0 :=
  neg_lt_zero.mpr (h.pos_of_pos hr)

/-- Composition preserves `ODE.IsExtendedClassK`. -/
theorem comp (h₁ : IsExtendedClassK α₁) (h₂ : IsExtendedClassK α₂) :
    IsExtendedClassK (α₁ ∘ α₂) :=
  ⟨h₁.continuous.comp h₂.continuous, by simp [h₂.map_zero, h₁.map_zero],
    h₁.strictMono.comp h₂.strictMono⟩

/-- Positive scalar multiplication preserves `ODE.IsExtendedClassK`. -/
theorem const_mul (h : IsExtendedClassK α) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassK (fun r ↦ c * α r) :=
  ⟨continuous_const.mul h.continuous, by simp [h.map_zero],
    fun _ _ hab ↦ mul_lt_mul_of_pos_left (h.strictMono hab) hc⟩

/-- Pointwise addition preserves `ODE.IsExtendedClassK`. -/
theorem add (h₁ : IsExtendedClassK α₁) (h₂ : IsExtendedClassK α₂) :
    IsExtendedClassK (fun r ↦ α₁ r + α₂ r) :=
  ⟨h₁.continuous.add h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    fun _ _ hab ↦ add_lt_add (h₁.strictMono hab) (h₂.strictMono hab)⟩

end IsExtendedClassK

/-- The identity function `ℝ → ℝ` belongs to extended class-$\mathcal{K}$. -/
theorem isExtendedClassK_id : IsExtendedClassK (id : ℝ → ℝ) :=
  ⟨continuous_id, rfl, strictMono_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to extended class-$\mathcal{K}$. -/
theorem isExtendedClassK_mul_left {c : ℝ} (hc : 0 < c) : IsExtendedClassK (fun r ↦ c * r) :=
  isExtendedClassK_id.const_mul hc

/-- Odd monomial powers `r ↦ r ^ (2 * k + 1)` belong to extended class-$\mathcal{K}$. -/
theorem isExtendedClassK_odd_pow (k : ℕ) : IsExtendedClassK (fun r : ℝ ↦ r ^ (2 * k + 1)) :=
  ⟨continuous_pow (2 * k + 1), zero_pow (Nat.succ_ne_zero _), (Odd.strictMono_pow ⟨k, rfl⟩)⟩

end ExtendedClassK

/-! ## 2. Zeroing Control Barrier Functions and Forward Invariance -/

section ZeroingCBF

variable {E U : Type*}

/-- Sublevel safe set `{x ∈ X | B x ≤ 0}` of a scalar zeroing barrier function `B`. -/
@[expose] def zeroingSafeSet (X : Set E) (B : E → ℝ) : Set E :=
  {x ∈ X | B x ≤ 0}

/-- Definitional equality for `ODE.zeroingSafeSet`. -/
theorem zeroingSafeSet_def (X : Set E) (B : E → ℝ) :
    zeroingSafeSet X B = {x ∈ X | B x ≤ 0} := rfl

/-- Membership characterization for `ODE.zeroingSafeSet`. -/
@[simp, grind =] theorem mem_zeroingSafeSet_iff {X : Set E} {B : E → ℝ} {x : E} :
    x ∈ zeroingSafeSet X B ↔ x ∈ X ∧ B x ≤ 0 := Iff.rfl

/-- Admissible control set at `x` for a scalar zeroing CBF `B` on control-affine dynamics
`f(x) + g(x) u` with comparison function `α` and input constraint set `Uset`. -/
@[expose] noncomputable def zeroingCbfInputSet [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (B : E → ℝ) (α : ℝ → ℝ) (Uset : Set U) (x : E) : Set U :=
  {u ∈ Uset | fderiv ℝ B x (f x + g x u) ≤ -α (B x)}

/-- Definitional equality for `ODE.zeroingCbfInputSet`. -/
theorem zeroingCbfInputSet_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (B : E → ℝ) (α : ℝ → ℝ) (Uset : Set U) (x : E) :
    zeroingCbfInputSet f g B α Uset x =
      {u ∈ Uset | fderiv ℝ B x (f x + g x u) ≤ -α (B x)} := rfl

/-- Membership characterization for `ODE.zeroingCbfInputSet`. -/
@[simp, grind =] theorem mem_zeroingCbfInputSet_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U} {x : E} {u : U} :
    u ∈ zeroingCbfInputSet f g B α Uset x ↔
      u ∈ Uset ∧ fderiv ℝ B x (f x + g x u) ≤ -α (B x) := Iff.rfl

/-- **Zeroing Control Barrier Function (ZCBF)** predicate on `X` relative to avoid set `A`,
extended class-$\mathcal{K}$ function `α`, and input constraint set `Uset`:
`B` is differentiable on `X`, strictly positive on `A`, and admits a feasible CBF control at
every `x ∈ X` with `B x ≤ 0`. -/
@[expose] def IsZeroingControlBarrier [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (X A : Set E) (B : E → ℝ) (α : ℝ → ℝ)
    (Uset : Set U) : Prop :=
  IsExtendedClassK α ∧ (∀ x ∈ X, DifferentiableAt ℝ B x) ∧ (∀ x ∈ A, 0 < B x) ∧
    ∀ x ∈ X, B x ≤ 0 → (zeroingCbfInputSet f g B α Uset x).Nonempty

/-- Definitional equality for `ODE.IsZeroingControlBarrier`. -/
theorem isZeroingControlBarrier_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (X A : Set E) (B : E → ℝ) (α : ℝ → ℝ) (Uset : Set U) :
    IsZeroingControlBarrier f g X A B α Uset =
      (IsExtendedClassK α ∧ (∀ x ∈ X, DifferentiableAt ℝ B x) ∧ (∀ x ∈ A, 0 < B x) ∧
        ∀ x ∈ X, B x ≤ 0 → (zeroingCbfInputSet f g B α Uset x).Nonempty) := rfl

/-- Unfolding characterization of `ODE.IsZeroingControlBarrier`. -/
@[simp, grind =] theorem isZeroingControlBarrier_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X A : Set E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U} :
    IsZeroingControlBarrier f g X A B α Uset ↔
      IsExtendedClassK α ∧ (∀ x ∈ X, DifferentiableAt ℝ B x) ∧ (∀ x ∈ A, 0 < B x) ∧
        ∀ x ∈ X, B x ≤ 0 → (zeroingCbfInputSet f g B α Uset x).Nonempty := Iff.rfl

/-- Any zeroing CBF separates its zero sublevel set `zeroingSafeSet X B` from the avoid set `A`. -/
theorem IsZeroingControlBarrier.subset_compl_avoid [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X A : Set E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hzcb : IsZeroingControlBarrier f g X A B α Uset) :
    zeroingSafeSet X B ⊆ X \ A := fun x hx ↦
  ⟨hx.1, fun hxA ↦ not_lt_of_ge hx.2 (hzcb.2.2.1 x hxA)⟩

private lemma nonpos_of_hasDerivWithinAt_le_neg_extendedClassK {y y' : ℝ → ℝ} {α : ℝ → ℝ} {T : ℝ}
    (hα : IsExtendedClassK α) (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy_le : ∀ s ∈ Ico 0 T, y' s ≤ -α (y s)) (hy0 : y 0 ≤ 0) :
    y T ≤ 0 := by
  by_contra hnot
  let Z : Set ℝ := {s ∈ Icc 0 T | y s ≤ 0}
  have hZ_closed : IsClosed Z :=
    hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hy0⟩
  have hZ_bdd : BddAbove Z := ⟨T, fun _ hs ↦ hs.1.2⟩
  let tstar := sSup Z
  have htstar_mem : tstar ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have htstar_lt : tstar < T :=
    lt_of_le_of_ne htstar_mem.1.2 fun hEq ↦ hnot (hEq ▸ htstar_mem.2)
  have hpos_after : ∀ s ∈ Ioc tstar T, 0 < y s := fun s hs ↦ by_contra fun hle ↦
    not_lt_of_ge (le_csSup hZ_bdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩) hs.1
  have hytstar_eq : y tstar = 0 := by
    refine le_antisymm htstar_mem.2 ?_
    have hne : (𝓝[Ioc tstar T] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]; infer_instance
    exact ge_of_tendsto
      ((hy_cont tstar htstar_mem.1).mono
        fun (s : ℝ) (hs : s ∈ Ioc tstar T) ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos_after s hs).le)
  let Δ : ℝ := T - tstar
  have hΔ_pos : 0 < Δ := sub_pos.mpr htstar_lt
  let w : ℝ → ℝ := fun r ↦ y (tstar + r)
  let w' : ℝ → ℝ := fun r ↦ y' (tstar + r)
  have hw_cont : ContinuousOn w (Ico 0 Δ) :=
    hy_cont.comp (continuousOn_const.add continuousOn_id) fun r hr ↦
      ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩
  have hw_deriv : ∀ r ∈ Ico 0 Δ, HasDerivWithinAt w (w' r) (Ici r) r := fun r hr ↦ by
    have hshift : MapsTo (fun u : ℝ ↦ tstar + u) (Ici r) (Ici (tstar + r)) :=
      fun u hu ↦ show tstar + r ≤ tstar + u by linarith [Set.mem_Ici.mp hu]
    have hd := (hy_deriv (tstar + r)
      ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩).comp r
      ((hasDerivWithinAt_id r (Ici r)).const_add tstar) hshift
    simpa [Function.comp_def, w, w'] using hd
  have hdec : ∀ r ∈ Ico 0 Δ, 0 < w r → w' r ≤ 0 := fun r hr hwr ↦
    (hy_le (tstar + r) ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩).trans
      (hα.neg_lt_zero_of_pos hwr).le
  have hw_le : ∀ r ∈ Ico 0 Δ, w r ≤ 0 :=
    le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv (by simpa [w] using hytstar_eq.le) hdec
  have hTendsto : Tendsto w (𝓝[Ico 0 Δ] Δ) (𝓝 (w Δ)) := by
    have hcontΔ : ContinuousWithinAt w (Icc 0 Δ) Δ :=
      (hy_cont (tstar + Δ) ⟨by linarith [htstar_mem.1.1], by simp [Δ]⟩).comp
        (continuousAt_const.add continuousAt_id).continuousWithinAt
        (fun r hr ↦ ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩)
    exact hcontΔ.mono Ico_subset_Icc_self
  have hneΔ : (𝓝[Ico 0 Δ] Δ).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hΔ_pos]; infer_instance
  have hwΔ_le : w Δ ≤ 0 := le_of_tendsto hTendsto (eventually_nhdsWithin_of_forall hw_le)
  have hwΔ_eq : w Δ = y T := by simp [w, Δ]
  exact hnot (hwΔ_eq ▸ hwΔ_le)

/-- **Zeroing CBF Forward Invariance (vector-field form)**: if `α` is extended class-$\mathcal{K}$
and `B` is differentiable on `X` with Lie derivative `fderiv ℝ B z (v z) ≤ -α (B z)` on `X`,
then `ODE.zeroingSafeSet X B` is forward-invariant under `v` on `X`. -/
theorem isForwardInvariantOn_zeroingSafeSet_of_fderiv [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {X : Set E} {B : E → ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassK α) (hB_diff : ∀ z ∈ X, DifferentiableAt ℝ B z)
    (hB_lie : ∀ z ∈ X, fderiv ℝ B z (v z) ≤ -α (B z)) :
    IsForwardInvariantOn v X (zeroingSafeSet X B) := fun x₀ hx₀ x hx t ht ↦ by
  refine ⟨hx.mem_domain ht, ?_⟩
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (B ∘ x) (fderiv ℝ B (x s) (v (x s))) (Ici 0) s := fun s hs ↦
    (hB_diff (x s) (hx.mem_domain hs)).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
  have hy0 : (B ∘ x) 0 ≤ 0 := by simpa only [Function.comp_def, hx.apply_zero] using hx₀.2
  exact nonpos_of_hasDerivWithinAt_le_neg_extendedClassK hα ht
    (fun s hs ↦ (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ hB_lie (x s) (hx.mem_domain hs.1)) hy0

/-- **Zeroing CBF Closed-Loop Forward Invariance**: for any zeroing CBF `B` and any feedback
controller `π : E → U` selecting an admissible CBF control `π z ∈ zeroingCbfInputSet f g B α Uset z`
on `X`, the zero sublevel set `zeroingSafeSet X B` is forward-invariant under `f + g ∘ π` on `X`. -/
theorem isForwardInvariantOn_zeroingSafeSet_of_zcb [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X A : Set E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hzcb : IsZeroingControlBarrier f g X A B α Uset) {π : E → U}
    (hπ : ∀ z ∈ X, π z ∈ zeroingCbfInputSet f g B α Uset z) :
    IsForwardInvariantOn (fun z ↦ f z + g z (π z)) X (zeroingSafeSet X B) :=
  isForwardInvariantOn_zeroingSafeSet_of_fderiv hzcb.1 hzcb.2.1 fun z hz ↦ (hπ z hz).2

/-- **Safety of Zeroing CBF Controllers**: every global trajectory of `f + g ∘ π` starting in
`zeroingSafeSet X B` remains in `X \ A` for all `t ≥ 0`. -/
theorem safe_trajectory_of_zcb [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X A : Set E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hzcb : IsZeroingControlBarrier f g X A B α Uset) {π : E → U}
    (hπ : ∀ z ∈ X, π z ∈ zeroingCbfInputSet f g B α Uset z)
    {x₀ : E} (hx₀ : x₀ ∈ zeroingSafeSet X B) {x : ℝ → E}
    (hx : IsGlobalForwardODESol (fun z ↦ f z + g z (π z)) X x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ X \ A :=
  hzcb.subset_compl_avoid (isForwardInvariantOn_zeroingSafeSet_of_zcb hzcb hπ x₀ hx₀ x hx t ht)

end ZeroingCBF

/-! ## 3. Control Barrier Quadratic Program (CBF-QP) -/

section ZeroingCBFQP

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ODE.zeroingCbfInputSet` is convex whenever `Uset` is convex. -/
theorem convex_zeroingCbfInputSet [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU : Convex ℝ Uset) (x : E) :
    Convex ℝ (zeroingCbfInputSet f g B α Uset x) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, ?_⟩
  have hvec : f x + g x (a • u₁ + b • u₂) =
      a • (f x + g x u₁) + b • (f x + g x u₂) := by
    rw [map_add, map_smul, map_smul]
    calc f x + (a • g x u₁ + b • g x u₂)
        = (a + b) • f x + (a • g x u₁ + b • g x u₂) := by rw [hab, one_smul]
      _ = (a • f x + a • g x u₁) + (b • f x + b • g x u₂) := by rw [add_smul]; abel
      _ = a • (f x + g x u₁) + b • (f x + g x u₂) := by rw [smul_add, smul_add]
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hu₁.2 ha
  have h2 := mul_le_mul_of_nonneg_left hu₂.2 hb
  have h3 : a * (-α (B x)) + b * (-α (B x)) = -α (B x) := by rw [← add_mul, hab, one_mul]
  linarith

/-- `ODE.zeroingCbfInputSet` is closed whenever `Uset` is closed. -/
theorem isClosed_zeroingCbfInputSet [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU : IsClosed Uset) (x : E) :
    IsClosed (zeroingCbfInputSet f g B α Uset x) := by
  have heq : zeroingCbfInputSet f g B α Uset x =
      Uset ∩ (fun u ↦ fderiv ℝ B x (f x + g x u)) ⁻¹' Iic (-α (B x)) := by
    ext u; simp
  rw [heq]
  exact hU.inter (isClosed_Iic.preimage
    ((fderiv ℝ B x).continuous.comp (continuous_const.add (g x).continuous)))

/-- **Existence and uniqueness of the CBF-QP safety filter control**: in a Hilbert control
space `U`, if `Uset` is closed and convex and `zeroingCbfInputSet f g B α Uset x` is nonempty,
then for every nominal control `u_nom : U` there exists a unique `u* ∈ zeroingCbfInputSet`
minimizing `‖u - u_nom‖` (and hence `‖u - u_nom‖ ^ 2`). -/
theorem existsUnique_zeroingCbfQp [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset) (x : E)
    (hne : (zeroingCbfInputSet f g B α Uset x).Nonempty) (u_nom : U) :
    ∃! ustar ∈ zeroingCbfInputSet f g B α Uset x,
      ∀ u ∈ zeroingCbfInputSet f g B α Uset x, ‖ustar - u_nom‖ ≤ ‖u - u_nom‖ := by
  let K := zeroingCbfInputSet f g B α Uset x
  have hK_closed : IsClosed K := isClosed_zeroingCbfInputSet hU_closed x
  have hK_conv : Convex ℝ K := convex_zeroingCbfInputSet hU_conv x
  obtain ⟨ustar, hustar_mem, hustar_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hK_closed.isComplete hK_conv u_nom
  let : Nonempty K := hne.to_subtype
  refine ⟨ustar, ⟨hustar_mem, fun u hu ↦ ?_⟩, fun v ⟨hv_mem, hv_min⟩ ↦ ?_⟩
  · rw [norm_sub_rev, hustar_min, norm_sub_rev]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨u, hu⟩ : K)
  · have hv_eq : ‖u_nom - v‖ = ⨅ w : K, ‖u_nom - w‖ := by
      refine le_antisymm (le_ciInf fun w ↦ ?_)
        (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨v, hv_mem⟩ : K))
      rw [norm_sub_rev, ← norm_sub_rev w.val u_nom]
      exact hv_min w.val w.property
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hustar_mem).mp hustar_min v hv_mem
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv_mem).mp hv_eq ustar hustar_mem
    have hsq : ‖ustar - v‖ ^ 2 ≤ 0 := by
      rw [real_inner_comm] at h2
      have hid : ustar - v = -(u_nom - ustar) + (u_nom - v) := by abel
      have hsub : inner ℝ (ustar - v) (ustar - v) ≤ 0 := by
        calc inner ℝ (ustar - v) (ustar - v)
            = inner ℝ (-(u_nom - ustar) + (u_nom - v)) (ustar - v) := by rw [hid]
          _ = -inner ℝ (u_nom - ustar) (ustar - v) + inner ℝ (u_nom - v) (ustar - v) := by
              rw [inner_add_left, inner_neg_left]
          _ = inner ℝ (u_nom - ustar) (v - ustar) + inner ℝ (ustar - v) (u_nom - v) := by
              rw [← neg_sub v ustar, inner_neg_right, neg_neg, real_inner_comm (u_nom - v)]
          _ ≤ 0 := by linarith
      rwa [real_inner_self_eq_norm_sq] at hsub
    have hnorm0 : ‖ustar - v‖ ≤ 0 := by nlinarith [norm_nonneg (ustar - v)]
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm

/-- **Minimal invasiveness of the CBF-QP safety filter**: if the nominal control `u_nom` already
belongs to `zeroingCbfInputSet f g B α Uset x`, then any minimum-norm CBF-QP control equals
`u_nom`. -/
theorem zeroingCbfQp_eq_nominal_of_mem [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U} {x : E}
    {u_nom ustar : U} (hnom : u_nom ∈ zeroingCbfInputSet f g B α Uset x)
    (hmin : ∀ u ∈ zeroingCbfInputSet f g B α Uset x, ‖ustar - u_nom‖ ≤ ‖u - u_nom‖) :
    ustar = u_nom := by
  have hle : ‖ustar - u_nom‖ ≤ 0 := by simpa only [sub_self, norm_zero] using hmin u_nom hnom
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end ZeroingCBFQP

/-! ## 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

/-- Negative witness: the constant zero function is not extended class-$\mathcal{K}$ because it
fails strict monotonicity. -/
theorem not_isExtendedClassK_const_zero : ¬ IsExtendedClassK (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦
  lt_irrefl (0 : ℝ) (h.strictMono zero_lt_one)

/-- Sharpness witness for the CBF descent condition: without the descent inequality on
`zeroingSafeSet`, forward invariance fails on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isForwardInvariant_zeroingSafeSet_of_violated_descent :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (B : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ z, DifferentiableAt ℝ B z) ∧
      ¬ IsForwardInvariant v (zeroingSafeSet univ B) := by
  let v : E2 → E2 := fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  refine ⟨v, fun z ↦ proj0 z, fun _ ↦ proj0.differentiableAt, fun hinv ↦ ?_⟩
  let x : ℝ → E2 := fun t ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hsol : IsGlobalForwardODESol v univ 0 x := by
    refine ⟨by simp [x], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hfun : x = ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := funext fun _ ↦ rfl
    rw [hfun]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasDerivWithinAt
  have hx0 : (0 : E2) ∈ zeroingSafeSet univ (fun z ↦ proj0 z) :=
    ⟨mem_univ _, by simp [proj0]⟩
  have hx1 : x 1 ∈ zeroingSafeSet univ (fun z ↦ proj0 z) :=
    hinv 0 hx0 x hsol 1 zero_le_one
  have hval : proj0 (x 1) = 1 := by
    change (x 1).ofLp 0 = 1
    simp [x]
  linarith [hx1.2]

/-- **Non-vacuity witness**: an actuated planar control-affine system on `EuclideanSpace ℝ (Fin 2)`
with box control constraints `[-1, 1]` and half-space avoid set `{z | 0 < z 0}` admits a valid
zeroing CBF, closed-loop forward invariance, and a unique CBF-QP safety filter. -/
private theorem exists_zeroingControlBarrier_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (X A : Set (EuclideanSpace ℝ (Fin 2))) (B : EuclideanSpace ℝ (Fin 2) → ℝ)
      (α : ℝ → ℝ) (Uset : Set ℝ) (π : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsZeroingControlBarrier f g X A B α Uset ∧
      (∀ z ∈ X, π z ∈ zeroingCbfInputSet f g B α Uset z) ∧
      IsForwardInvariantOn (fun z ↦ f z + g z (π z)) X (zeroingSafeSet X B) ∧
      (∀ z ∈ zeroingSafeSet X B,
        ∃! ustar ∈ zeroingCbfInputSet f g B α Uset z,
          ∀ u ∈ zeroingCbfInputSet f g B α Uset z, ‖ustar - (1 : ℝ)‖ ≤ ‖u - (1 : ℝ)‖) := by
  let f : E2 → E2 := fun _ ↦ 0
  let g : E2 → ℝ →L[ℝ] E2 := fun _ ↦
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let X : Set E2 := {z | proj0 z < 1}
  let A : Set E2 := {z | 0 < proj0 z ∧ proj0 z < 1}
  let B : E2 → ℝ := fun z ↦ proj0 z
  let α : ℝ → ℝ := id
  let Uset : Set ℝ := Icc (-1) 1
  let π : E2 → ℝ := fun z ↦ max (-1) (min 1 (-proj0 z))
  have hπ_mem : ∀ z ∈ X, π z ∈ zeroingCbfInputSet f g B α Uset z := fun z hz ↦ by
    refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
    have hfd : fderiv ℝ B z (f z + g z (π z)) = π z := by
      rw [proj0.hasFDerivAt.fderiv]
      change (0 + (π z) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = π z
      simp
    rw [hfd]
    change π z ≤ -proj0 z
    have hgt : -1 ≤ -proj0 z := by linarith [show proj0 z < 1 from hz]
    dsimp only [π]
    rcases le_total (-proj0 z) 1 with hle1 | hge1
    · rw [min_eq_right hle1, max_eq_right hgt]
    · rw [min_eq_left hge1, max_eq_right (by norm_num)]
      linarith
  have hzcb : IsZeroingControlBarrier f g X A B α Uset :=
    ⟨isExtendedClassK_id, fun _ _ ↦ proj0.differentiableAt, fun _ hzA ↦ hzA.1,
      fun z hzX _ ↦ ⟨π z, hπ_mem z hzX⟩⟩
  refine ⟨f, g, X, A, B, α, Uset, π, hzcb, hπ_mem,
    isForwardInvariantOn_zeroingSafeSet_of_zcb hzcb hπ_mem,
    fun z hz ↦ existsUnique_zeroingCbfQp isClosed_Icc (convex_Icc (-1) 1) z
      ⟨π z, hπ_mem z hz.1⟩ 1⟩

end Witnesses

end ODE
