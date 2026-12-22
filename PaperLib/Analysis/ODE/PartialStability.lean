module

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Movchan--Rumyantsev Partial Stability for Abstract Evolution Equations

This module formalizes the Movchan--Rumyantsev--Zuyev two-functional partial stability framework
for autonomous domain-restricted evolution equations `ξ'(t) = F(ξ(t))` on an arbitrary real normed
space `X`:

1. **Classical, generalized, and semiflow evolution trajectories (`ODE`)**:
   classical evolution trajectories on arbitrary subsets `I ⊆ ℝ` (`ODE.IsClassicalTrajectory`) and
   on `[0, +∞)` (`ODE.IsClassicalForwardTrajectory`), sequentially approximated generalized
   forward trajectories (`ODE.IsGeneralizedForwardTrajectory`), Hadamard global evolution semiflows
   (`ODE.IsGlobalEvolutionSemiflow`), global well-posedness (`ODE.IsGloballyWellPosed`),
   dense-domain generalized orbit generation, semiflow uniqueness, and equilibrium fixed points.
2. **Lyapunov monotonicity along classical and generalized trajectories**:
   Fréchet chain rule and antitonicity of `V ∘ ξ` along classical trajectories on convex intervals
   (`ODE.antitoneOn_comp_classicalTrajectory`), passing to generalized forward trajectories under
   continuity of `V` on `X` (`ODE.antitoneOn_comp_generalizedForwardTrajectory`).
3. **Partial stability hierarchy and Movchan--Zuyev quadratic criterion**:
   trajectory-family, classical, generalized, and semiflow partial stability predicates
   (`ODE.IsPartiallyStableFor`, `ODE.IsClassicallyPartiallyStable`,
   `ODE.IsGeneralizedPartiallyStable`, `ODE.IsSemiflowPartiallyStable`), full-norm Lyapunov
   stability specialization (`ODE.IsLyapunovStableFor`), dense-domain semiflow equivalence,
   quantitative quadratic two-functional stability with explicit threshold
   `√(α₁ / α₂) * ε` (`ODE.isClassicallyPartiallyStable_of_quadratic_lyapunov`,
   `ODE.isGeneralizedPartiallyStable_of_quadratic_lyapunov`,
   `ODE.isSemiflowPartiallyStable_of_quadratic_lyapunov`), and class-`𝒦` comparison stability
   (`ODE.isClassicallyPartiallyStable_of_classK`, `ODE.isGeneralizedPartiallyStable_of_classK`).
4. **Non-vacuity and hypothesis-sharpness witnesses**:
   planar hyperbolic saddle `F(x₁, x₂) = (-x₁, x₂)` on `EuclideanSpace ℝ (Fin 2)` separating
   partial stability with respect to `|x₁|` from full-norm Lyapunov stability, and linear growth
   `F(x) = x` on `ℝ` demonstrating sharpness of nonpositive dissipation.

## Main declarations

* `ODE.IsClassicalTrajectory`, `ODE.IsClassicalForwardTrajectory`,
  `ODE.IsGeneralizedForwardTrajectory`, `ODE.IsGlobalEvolutionSemiflow`,
  `ODE.IsGloballyWellPosed`.
* `ODE.IsGlobalEvolutionSemiflow.isGeneralizedForwardTrajectory_of_dense`,
  `ODE.IsGlobalEvolutionSemiflow.unique_of_dense`.
* `ODE.antitoneOn_comp_classicalTrajectory`, `ODE.antitoneOn_comp_generalizedForwardTrajectory`.
* `ODE.IsPartiallyStableFor`, `ODE.IsClassicallyPartiallyStable`,
  `ODE.IsGeneralizedPartiallyStable`, `ODE.IsSemiflowPartiallyStable`, `ODE.IsLyapunovStableFor`.
* `ODE.isGeneralizedPartiallyStable_iff_isSemiflowPartiallyStable`,
* `ODE.movchanZuyevRadius`, `ODE.abs_output_lt_of_quadratic_lyapunov_classical`,
  `ODE.abs_output_lt_of_quadratic_lyapunov_generalized`,
  `ODE.abs_output_lt_of_quadratic_lyapunov_semiflow`,
  `ODE.isClassicallyPartiallyStable_of_quadratic_lyapunov`,
  `ODE.isGeneralizedPartiallyStable_of_quadratic_lyapunov`,
  `ODE.isSemiflowPartiallyStable_of_quadratic_lyapunov`.
* `ODE.isClassK_monomial`, `ODE.isPartiallyStableFor_of_classK`,
  `ODE.isClassicallyPartiallyStable_of_classK`,
  `ODE.isGeneralizedPartiallyStable_of_classK`,
  `ODE.isSemiflowPartiallyStable_of_classK`,
  `ODE.isLyapunovStableFor_of_classK`,
  `ODE.isLyapunovStableFor_generalized_of_classK`.
* `ODE.saddleSemiflow`, `ODE.isGlobalEvolutionSemiflow_saddleSemiflow`,
  `ODE.saddle_partiallyStable`, `ODE.not_saddle_lyapunovStable`,
  `ODE.not_isClassicallyPartiallyStable_exp_growth`.

## References

* Julia Kalosha, Yevgeniia Yevgenieva, Alexander Zuyev, *Partial Stabilization of an Orbiting
  Satellite Model with a Flexible Attachment*, arXiv:2311.09691 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace ODE

section Trajectories

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical evolution trajectory of `ξ'(t) = F(ξ(t))` on `I ⊆ ℝ`: for every `t ∈ I`,
`ξ t ∈ D` and `ξ` has derivative `F ⟨ξ t, h⟩` within `I` at `t`. -/
@[expose] def IsClassicalTrajectory (D : Set X) (F : D → X) (I : Set ℝ) (ξ : ℝ → X) : Prop :=
  ∀ t ∈ I, ∃ h : ξ t ∈ D, HasDerivWithinAt ξ (F ⟨ξ t, h⟩) I t

/-- Classical forward evolution trajectory of `ξ'(t) = F(ξ(t))` on `[0, +∞)`. -/
@[expose] def IsClassicalForwardTrajectory (D : Set X) (F : D → X) (ξ : ℝ → X) : Prop :=
  IsClassicalTrajectory D F (Ici 0) ξ

/-- Generalized forward evolution trajectory of `ξ'(t) = F(ξ(t))` on `[0, +∞)`: a continuous
curve on `[0, +∞)` approximated pointwise on `[0, +∞)` by classical forward trajectories. -/
@[expose] def IsGeneralizedForwardTrajectory (D : Set X) (F : D → X) (ξ : ℝ → X) : Prop :=
  ContinuousOn ξ (Ici 0) ∧
    ∃ ξn : ℕ → ℝ → X, (∀ n, IsClassicalForwardTrajectory D F (ξn n)) ∧
      ∀ t ∈ Ici (0 : ℝ), Tendsto (fun n ↦ ξn n t) atTop (nhds (ξ t))

/-- Hadamard global evolution semiflow `S : ℝ → X → X` for `(D, F)` on `[0, +∞)`. -/
structure IsGlobalEvolutionSemiflow (D : Set X) (F : D → X) (S : ℝ → X → X) : Prop where
  /-- Identity at `t = 0`. -/
  zero : ∀ x : X, S 0 x = x
  /-- Semigroup composition law for `s, t ≥ 0`. -/
  add : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ∀ x : X, S (s + t) x = S s (S t x)
  /-- Continuity of each orbit `t ↦ S t x` on `[0, +∞)`. -/
  continuousOn_orbit : ∀ x : X, ContinuousOn (fun t ↦ S t x) (Ici 0)
  /-- Continuity of the time-`t` flow map `S t : X → X` for each `t ≥ 0`. -/
  continuous_state : ∀ t ∈ Ici (0 : ℝ), Continuous (S t)
  /-- Classical generation on the domain `D`. -/
  classical_of_mem : ∀ x₀ ∈ D, IsClassicalForwardTrajectory D F (fun t ↦ S t x₀)
  /-- Uniqueness of classical forward trajectories on `[0, +∞)`. -/
  eq_of_classical : ∀ ξ : ℝ → X, IsClassicalForwardTrajectory D F ξ →
    ∀ t ∈ Ici (0 : ℝ), ξ t = S t (ξ 0)

/-- Global well-posedness of `ξ'(t) = F(ξ(t))` on `[0, +∞)` in the sense of Hadamard: existence of
a global evolution semiflow `S : ℝ → X → X` for `(D, F)`. -/
@[expose] def IsGloballyWellPosed (D : Set X) (F : D → X) : Prop :=
  ∃ S : ℝ → X → X, IsGlobalEvolutionSemiflow D F S

/-- Every classical evolution trajectory on `I ⊆ ℝ` is continuous on `I`. -/
theorem IsClassicalTrajectory.continuousOn {D : Set X} {F : D → X} {I : Set ℝ} {ξ : ℝ → X}
    (hξ : IsClassicalTrajectory D F I ξ) : ContinuousOn ξ I := fun t ht ↦
  (hξ t ht).2.continuousWithinAt

/-- Restricting a classical evolution trajectory on `I` to any subset `J ⊆ I` yields a classical
evolution trajectory on `J`. -/
theorem IsClassicalTrajectory.mono {D : Set X} {F : D → X} {I J : Set ℝ} {ξ : ℝ → X}
    (hξ : IsClassicalTrajectory D F I ξ) (hJI : J ⊆ I) : IsClassicalTrajectory D F J ξ :=
  fun t ht ↦ let ⟨h, hd⟩ := hξ t (hJI ht); ⟨h, hd.mono hJI⟩

/-- A constant equilibrium curve `t ↦ xEq` with `F ⟨xEq, hx⟩ = 0` is a classical trajectory on every
subset `I ⊆ ℝ`. -/
theorem isClassicalTrajectory_const {D : Set X} {F : D → X} {xEq : X} (hx : xEq ∈ D)
    (heq : F ⟨xEq, hx⟩ = 0) (I : Set ℝ) :
    IsClassicalTrajectory D F I (fun _ ↦ xEq) := fun t _ ↦
  ⟨hx, heq ▸ hasDerivWithinAt_const t I xEq⟩

/-- Every classical forward trajectory on `[0, +∞)` is differentiable at every interior time
`t > 0` with two-sided derivative `F ⟨ξ t, h⟩`. -/
theorem IsClassicalForwardTrajectory.hasDerivAt_of_pos {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsClassicalForwardTrajectory D F ξ) {t : ℝ} (ht : 0 < t) :
    ∃ h : ξ t ∈ D, HasDerivAt ξ (F ⟨ξ t, h⟩) t := by
  rcases hξ t ht.le with ⟨h, hd⟩
  exact ⟨h, hd.hasDerivAt (Ici_mem_nhds ht)⟩

/-- Every classical forward trajectory on `[0, +∞)` is a generalized forward trajectory. -/
theorem IsClassicalForwardTrajectory.isGeneralizedForwardTrajectory {D : Set X} {F : D → X}
    {ξ : ℝ → X} (hξ : IsClassicalForwardTrajectory D F ξ) :
    IsGeneralizedForwardTrajectory D F ξ :=
  ⟨hξ.continuousOn, fun _ ↦ ξ, fun _ ↦ hξ, fun _ _ ↦ tendsto_const_nhds⟩

/-- Autonomous forward time-shift invariance for classical forward trajectories. -/
theorem IsClassicalForwardTrajectory.shift {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsClassicalForwardTrajectory D F ξ) {s : ℝ} (hs : 0 ≤ s) :
    IsClassicalForwardTrajectory D F (fun t ↦ ξ (t + s)) := by
  intro t ht
  have hts : t + s ∈ Ici (0 : ℝ) := add_nonneg ht hs
  rcases hξ (t + s) hts with ⟨hdom, hd⟩
  refine ⟨hdom, ?_⟩
  have hadd : HasDerivWithinAt (fun τ ↦ τ + s) 1 (Ici 0) t :=
    ((hasDerivAt_id t).add_const s).hasDerivWithinAt
  have hcomp := hd.scomp t hadd (fun τ hτ ↦ mem_Ici.mpr (add_nonneg hτ hs))
  simpa only [Function.comp_def, one_smul] using hcomp

/-- Autonomous forward time-shift invariance for generalized forward trajectories. -/
theorem IsGeneralizedForwardTrajectory.shift {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsGeneralizedForwardTrajectory D F ξ) {s : ℝ} (hs : 0 ≤ s) :
    IsGeneralizedForwardTrajectory D F (fun t ↦ ξ (t + s)) := by
  rcases hξ with ⟨hcont, ξn, hcl, hlim⟩
  refine ⟨hcont.comp (continuous_id.add continuous_const).continuousOn
      (fun τ hτ ↦ mem_Ici.mpr (add_nonneg hτ hs)),
    fun n t ↦ ξn n (t + s), fun n ↦ (hcl n).shift hs, fun t ht ↦ ?_⟩
  exact hlim (t + s) (add_nonneg ht hs)

/-- Forward domain invariance along semiflow orbits starting in `D`. -/
theorem IsGlobalEvolutionSemiflow.mem_domain {D : Set X} {F : D → X} {S : ℝ → X → X}
    (hS : IsGlobalEvolutionSemiflow D F S) {x₀ : X} (hx₀ : x₀ ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    S t x₀ ∈ D :=
  (hS.classical_of_mem x₀ hx₀ t ht).1

/-- Any equilibrium `xEq ∈ D` with `F ⟨xEq, hx⟩ = 0` is a fixed point of the semiflow `S t` for all
`t ≥ 0`. -/
theorem IsGlobalEvolutionSemiflow.fixedPoint_of_eq_zero {D : Set X} {F : D → X} {S : ℝ → X → X}
    (hS : IsGlobalEvolutionSemiflow D F S) {xEq : X} (hx : xEq ∈ D) (heq : F ⟨xEq, hx⟩ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    S t xEq = xEq :=
  (hS.eq_of_classical (fun _ ↦ xEq) (isClassicalTrajectory_const hx heq (Ici 0)) t ht).symm

/-- Every generalized forward trajectory on `[0, +∞)` agrees with the semiflow orbit `S t (ξ 0)`. -/
theorem IsGlobalEvolutionSemiflow.eq_of_isGeneralizedForwardTrajectory {D : Set X} {F : D → X}
    {S : ℝ → X → X} (hS : IsGlobalEvolutionSemiflow D F S) {ξ : ℝ → X}
    (hξ : IsGeneralizedForwardTrajectory D F ξ) {t : ℝ} (ht : 0 ≤ t) :
    ξ t = S t (ξ 0) := by
  rcases hξ with ⟨_, ξn, hcl, hlim⟩
  have h0 : Tendsto (fun n ↦ ξn n 0) atTop (nhds (ξ 0)) := hlim 0 le_rfl
  have hS0 : Tendsto (fun n ↦ S t (ξn n 0)) atTop (nhds (S t (ξ 0))) :=
    ((hS.continuous_state t ht).tendsto (ξ 0)).comp h0
  have hlimt : Tendsto (fun n ↦ S t (ξn n 0)) atTop (nhds (ξ t)) := by
    convert hlim t ht using 1
    ext n
    exact (hS.eq_of_classical (ξn n) (hcl n) t ht).symm
  exact tendsto_nhds_unique hlimt hS0

/-- When `D` is dense in `X`, every semiflow orbit `t ↦ S t x₀` (`x₀ ∈ X`) is a generalized
forward evolution trajectory on `[0, +∞)`. -/
theorem IsGlobalEvolutionSemiflow.isGeneralizedForwardTrajectory_of_dense {D : Set X} {F : D → X}
    {S : ℝ → X → X} (hS : IsGlobalEvolutionSemiflow D F S) (hD : Dense D) (x₀ : X) :
    IsGeneralizedForwardTrajectory D F (fun t ↦ S t x₀) := by
  rcases mem_closure_iff_seq_limit.mp (hD x₀) with ⟨u, huD, hulim⟩
  refine ⟨hS.continuousOn_orbit x₀, fun n t ↦ S t (u n),
    fun n ↦ hS.classical_of_mem (u n) (huD n), fun t ht ↦ ?_⟩
  exact ((hS.continuous_state t ht).tendsto x₀).comp hulim

/-- When `D` is dense in `X`, a global evolution semiflow for `(D, F)` is uniquely determined on
`[0, +∞) × X`. -/
theorem IsGlobalEvolutionSemiflow.unique_of_dense {D : Set X} {F : D → X} {S₁ S₂ : ℝ → X → X}
    (hS₁ : IsGlobalEvolutionSemiflow D F S₁) (hS₂ : IsGlobalEvolutionSemiflow D F S₂)
    (hD : Dense D) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    S₁ t x = S₂ t x := by
  have hagree : EqOn (S₁ t) (S₂ t) D := fun y hy ↦ by
    have hcl := hS₁.classical_of_mem y hy
    have h2 := hS₂.eq_of_classical (fun s ↦ S₁ s y) hcl t ht
    simpa only [hS₁.zero y] using h2
  exact hagree.of_subset_closure (hS₁.continuous_state t ht).continuousOn
    (hS₂.continuous_state t ht).continuousOn (subset_univ D)
    (fun z _ ↦ by rw [hD.closure_eq]; exact mem_univ z) (mem_univ x)

/-- Every classical evolution trajectory on `I ⊆ ℝ` remains inside the operator domain `D` at
every `t ∈ I`. -/
theorem IsClassicalTrajectory.mem_domain {D : Set X} {F : D → X} {I : Set ℝ} {ξ : ℝ → X}
    (hξ : IsClassicalTrajectory D F I ξ) {t : ℝ} (ht : t ∈ I) : ξ t ∈ D :=
  (hξ t ht).1

end Trajectories

section LyapunovMonotonicity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fréchet chain rule along a classical evolution trajectory: if `V` has Fréchet derivative
`V' u` at every `u : D`, then `V ∘ ξ` has derivative `V' ⟨ξ t, h⟩ (F ⟨ξ t, h⟩)` within `I` at
every `t ∈ I`. -/
theorem hasDerivWithinAt_comp_classicalTrajectory {D : Set X} {F : D → X} {I : Set ℝ} {ξ : ℝ → X}
    (hξ : IsClassicalTrajectory D F I ξ) {V : X → ℝ} {V' : D → X →L[ℝ] ℝ}
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) {t : ℝ} (ht : t ∈ I) :
    ∃ h : ξ t ∈ D, HasDerivWithinAt (V ∘ ξ) (V' ⟨ξ t, h⟩ (F ⟨ξ t, h⟩)) I t := by
  rcases hξ t ht with ⟨h, hd⟩
  refine ⟨h, ?_⟩
  have hcomp := (hV ⟨ξ t, h⟩).comp_hasDerivWithinAt t hd
  simpa only [Function.comp_def] using hcomp

/-- Antitonicity of `V ∘ ξ` along a classical evolution trajectory on a convex interval `I ⊆ ℝ`
whenever `V' u (F u) ≤ 0` for all `u : D`. -/
theorem antitoneOn_comp_classicalTrajectory {D : Set X} {F : D → X} {I : Set ℝ} (hI : Convex ℝ I)
    {ξ : ℝ → X} (hξ : IsClassicalTrajectory D F I ξ) {V : X → ℝ} {V' : D → X →L[ℝ] ℝ}
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    AntitoneOn (V ∘ ξ) I := by
  refine antitoneOn_of_deriv_nonpos hI ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivWithinAt_comp_classicalTrajectory hξ hV ht).2.continuousWithinAt
  · intro t ht
    rcases hasDerivWithinAt_comp_classicalTrajectory hξ hV (interior_subset ht) with ⟨_, hd⟩
    exact (hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rcases hasDerivWithinAt_comp_classicalTrajectory hξ hV (interior_subset ht) with ⟨h, hd⟩
    rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact hdiss ⟨ξ t, h⟩

/-- Antitonicity of `V ∘ ξ` along a classical forward evolution trajectory on `[0, +∞)`. -/
theorem antitoneOn_comp_classicalForwardTrajectory {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsClassicalForwardTrajectory D F ξ) {V : X → ℝ} {V' : D → X →L[ℝ] ℝ}
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    AntitoneOn (V ∘ ξ) (Ici 0) :=
  antitoneOn_comp_classicalTrajectory (convex_Ici 0) hξ hV hdiss

/-- Nonincrease from the initial state along a classical forward evolution trajectory:
`V (ξ t) ≤ V (ξ 0)` for all `t ≥ 0`. -/
theorem lyapunov_le_initial_classicalForwardTrajectory {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsClassicalForwardTrajectory D F ξ) {V : X → ℝ} {V' : D → X →L[ℝ] ℝ}
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    V (ξ t) ≤ V (ξ 0) :=
  antitoneOn_comp_classicalForwardTrajectory hξ hV hdiss le_rfl ht ht

/-- Sequential passage to the limit: when `V` is continuous on `X`, `V ∘ ξ` is antitone on
`[0, +∞)` along every generalized forward evolution trajectory `ξ`. -/
theorem antitoneOn_comp_generalizedForwardTrajectory {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsGeneralizedForwardTrajectory D F ξ) {V : X → ℝ} (hVcont : Continuous V)
    {V' : D → X →L[ℝ] ℝ} (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    AntitoneOn (V ∘ ξ) (Ici 0) := by
  rcases hξ with ⟨_, ξn, hcl, hlim⟩
  intro s hs t ht hst
  have hs_lim : Tendsto (fun n ↦ V (ξn n s)) atTop (nhds (V (ξ s))) :=
    (hVcont.tendsto (ξ s)).comp (hlim s hs)
  have ht_lim : Tendsto (fun n ↦ V (ξn n t)) atTop (nhds (V (ξ t))) :=
    (hVcont.tendsto (ξ t)).comp (hlim t ht)
  exact le_of_tendsto_of_tendsto' ht_lim hs_lim fun n ↦
    antitoneOn_comp_classicalForwardTrajectory (hcl n) hV hdiss hs ht hst

/-- Nonincrease from the initial state along a generalized forward evolution trajectory:
`V (ξ t) ≤ V (ξ 0)` for all `t ≥ 0`. -/
theorem lyapunov_le_initial_generalizedForwardTrajectory {D : Set X} {F : D → X} {ξ : ℝ → X}
    (hξ : IsGeneralizedForwardTrajectory D F ξ) {V : X → ℝ} (hVcont : Continuous V)
    {V' : D → X →L[ℝ] ℝ} (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    V (ξ t) ≤ V (ξ 0) :=
  antitoneOn_comp_generalizedForwardTrajectory hξ hVcont hV hdiss le_rfl ht ht

end LyapunovMonotonicity

section PartialStabilityDefinitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Movchan--Rumyantsev partial stability of `xEq ∈ X` with respect to an output functional
`y : X → ℝ` over a trajectory family `S_traj : (ℝ → X) → Prop`.
Here `y` is intended as a nonnegative partial-state measure or seminorm (such as `‖P (x - xEq)‖`);
for a general signed functional `y`, this predicate asserts the one-sided upper bound
`y (ξ t) < ε` (in contrast to the two-sided bound `|y (ξ t)| < ε` in
`abs_output_lt_of_quadratic_lyapunov_classical`). -/
@[expose] def IsPartiallyStableFor (S_traj : (ℝ → X) → Prop) (xEq : X) (y : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ ξ : ℝ → X, S_traj ξ → ‖ξ 0 - xEq‖ < δ → ∀ t ∈ Ici (0 : ℝ), y (ξ t) < ε

/-- Classical partial stability of `(D, F)` at `xEq` with respect to `y` on `[0, +∞)`. -/
@[expose] def IsClassicallyPartiallyStable (D : Set X) (F : D → X) (xEq : X) (y : X → ℝ) :
    Prop :=
  IsPartiallyStableFor (IsClassicalForwardTrajectory D F) xEq y

/-- Generalized partial stability of `(D, F)` at `xEq` with respect to `y` on `[0, +∞)`. -/
@[expose] def IsGeneralizedPartiallyStable (D : Set X) (F : D → X) (xEq : X) (y : X → ℝ) :
    Prop :=
  IsPartiallyStableFor (IsGeneralizedForwardTrajectory D F) xEq y

/-- Semiflow partial stability of `S : ℝ → X → X` at `xEq` with respect to `y` on `[0, +∞)`.
Here `y` is intended as a nonnegative partial-state measure or seminorm; for a general signed
functional `y`, this predicate asserts the one-sided upper bound `y (S t x₀) < ε` (in contrast to
the two-sided bound `|y (S t x₀)| < ε` in `abs_output_lt_of_quadratic_lyapunov_semiflow`). -/
@[expose] def IsSemiflowPartiallyStable (S : ℝ → X → X) (xEq : X) (y : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x₀ : X, ‖x₀ - xEq‖ < δ → ∀ t ∈ Ici (0 : ℝ), y (S t x₀) < ε

/-- Full-state Lyapunov stability of `xEq` for the trajectory family `S_traj`. -/
@[expose] def IsLyapunovStableFor (S_traj : (ℝ → X) → Prop) (xEq : X) : Prop :=
  IsPartiallyStableFor S_traj xEq (fun x ↦ ‖x - xEq‖)

omit [NormedSpace ℝ X] in
/-- Monotonicity of partial stability under shrinking the admissible trajectory family. -/
theorem IsPartiallyStableFor.mono_traj {S₁ S₂ : (ℝ → X) → Prop} {xEq : X} {y : X → ℝ}
    (h : IsPartiallyStableFor S₂ xEq y) (hsub : ∀ ξ, S₁ ξ → S₂ ξ) :
    IsPartiallyStableFor S₁ xEq y := fun ε hε ↦
  let ⟨δ, hδ, hstab⟩ := h ε hε
  ⟨δ, hδ, fun ξ hξ h0 t ht ↦ hstab ξ (hsub ξ hξ) h0 t ht⟩

/-- Generalized partial stability implies classical partial stability. -/
theorem IsGeneralizedPartiallyStable.isClassicallyPartiallyStable {D : Set X} {F : D → X} {xEq : X}
    {y : X → ℝ} (h : IsGeneralizedPartiallyStable D F xEq y) :
    IsClassicallyPartiallyStable D F xEq y :=
  h.mono_traj fun _ hξ ↦ hξ.isGeneralizedForwardTrajectory

omit [NormedSpace ℝ X] in
/-- Monotonicity of partial stability under pointwise domination of output functionals. -/
theorem IsPartiallyStableFor.mono_output {S_traj : (ℝ → X) → Prop} {xEq : X} {y₁ y₂ : X → ℝ}
    (h : IsPartiallyStableFor S_traj xEq y₂) (hle : ∀ x : X, y₁ x ≤ y₂ x) :
    IsPartiallyStableFor S_traj xEq y₁ := fun ε hε ↦
  let ⟨δ, hδ, hstab⟩ := h ε hε
  ⟨δ, hδ, fun ξ hξ h0 t ht ↦ (hle (ξ t)).trans_lt (hstab ξ hξ h0 t ht)⟩

omit [NormedSpace ℝ X] in
/-- Full-state Lyapunov stability implies partial stability with respect to any Lipschitz-dominated
output `y(x) ≤ L ‖x - xEq‖` (`L > 0`). -/
theorem IsLyapunovStableFor.isPartiallyStableFor_of_le_mul {S_traj : (ℝ → X) → Prop} {xEq : X}
    (h : IsLyapunovStableFor S_traj xEq) {y : X → ℝ} {L : ℝ} (hL : 0 < L)
    (hle : ∀ x : X, y x ≤ L * ‖x - xEq‖) :
    IsPartiallyStableFor S_traj xEq y := by
  intro ε hε
  rcases h (ε / L) (div_pos hε hL) with ⟨δ, hδ, hstab⟩
  refine ⟨δ, hδ, fun ξ hξ h0 t ht ↦ ?_⟩
  calc
    y (ξ t) ≤ L * ‖ξ t - xEq‖ := hle (ξ t)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (hstab ξ hξ h0 t ht) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Full-state Lyapunov stability implies partial stability with respect to every continuous linear
subsystem projection `x ↦ ‖P (x - xEq)‖`. -/
theorem IsLyapunovStableFor.isPartiallyStableFor_clm {S_traj : (ℝ → X) → Prop} {xEq : X}
    (h : IsLyapunovStableFor S_traj xEq) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y) :
    IsPartiallyStableFor S_traj xEq (fun x ↦ ‖P (x - xEq)‖) :=
  h.isPartiallyStableFor_of_le_mul (add_pos_of_nonneg_of_pos (norm_nonneg P) zero_lt_one)
    fun x ↦ (P.le_opNorm (x - xEq)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg (x - xEq)))

/-- Semiflow partial stability implies generalized partial stability. -/
theorem IsSemiflowPartiallyStable.isGeneralizedPartiallyStable {D : Set X} {F : D → X}
    {S : ℝ → X → X} (hS : IsGlobalEvolutionSemiflow D F S) {xEq : X} {y : X → ℝ}
    (h : IsSemiflowPartiallyStable S xEq y) :
    IsGeneralizedPartiallyStable D F xEq y := by
  intro ε hε
  rcases h ε hε with ⟨δ, hδ, hstab⟩
  refine ⟨δ, hδ, fun ξ hξ h0 t ht ↦ ?_⟩
  rw [hS.eq_of_isGeneralizedForwardTrajectory hξ ht]
  exact hstab (ξ 0) h0 t ht

/-- On a dense domain `D`, generalized partial stability of `(D, F)` is equivalent to semiflow
partial stability of `S`. -/
theorem isGeneralizedPartiallyStable_iff_isSemiflowPartiallyStable {D : Set X} {F : D → X}
    {S : ℝ → X → X} (hS : IsGlobalEvolutionSemiflow D F S) (hD : Dense D) {xEq : X}
    {y : X → ℝ} :
    IsGeneralizedPartiallyStable D F xEq y ↔ IsSemiflowPartiallyStable S xEq y := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ h.isGeneralizedPartiallyStable hS⟩
  rcases h ε hε with ⟨δ, hδ, hstab⟩
  refine ⟨δ, hδ, fun x₀ hx₀ t ht ↦ ?_⟩
  have horb := hS.isGeneralizedForwardTrajectory_of_dense hD x₀
  have horb0 : (fun s ↦ S s x₀) 0 = x₀ := hS.zero x₀
  exact hstab (fun s ↦ S s x₀) horb (by simpa only [horb0] using hx₀) t ht

end PartialStabilityDefinitions

section MovchanZuyevTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Explicit Movchan--Zuyev quadratic stability radius `δ(ε) = √(α₁ / α₂) * ε`. -/
@[expose] def movchanZuyevRadius (α₁ α₂ ε : ℝ) : ℝ :=
  Real.sqrt (α₁ / α₂) * ε

/-- Explicit formula for `movchanZuyevRadius`. -/
theorem movchanZuyevRadius_def (α₁ α₂ ε : ℝ) :
    movchanZuyevRadius α₁ α₂ ε = Real.sqrt (α₁ / α₂) * ε :=
  rfl

/-- Positivity of the Movchan--Zuyev quadratic stability radius `δ(ε) = √(α₁ / α₂) * ε`
when `α₁, α₂, ε > 0`. -/
theorem movchanZuyevRadius_pos {α₁ α₂ ε : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : 0 < ε) :
    0 < movchanZuyevRadius α₁ α₂ ε :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hα₁ hα₂)) hε

omit [NormedSpace ℝ X] in
private lemma abs_output_lt_of_quadratic_sandwich {xEq : X} {y V : X → ℝ} {α₁ α₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : 0 < ε)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    {ξ : ℝ → X} (hmono : ∀ t ∈ Ici (0 : ℝ), V (ξ t) ≤ V (ξ 0))
    (h0 : ‖ξ 0 - xEq‖ < movchanZuyevRadius α₁ α₂ ε) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |y (ξ t)| < ε := by
  have hsq0 : ‖ξ 0 - xEq‖ ^ 2 < (α₁ / α₂) * ε ^ 2 := by
    have hlt : ‖ξ 0 - xEq‖ ^ 2 < movchanZuyevRadius α₁ α₂ ε ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos (movchanZuyevRadius_pos hα₁ hα₂ hε)]
      exact h0
    rw [movchanZuyevRadius, mul_pow, Real.sq_sqrt (div_nonneg hα₁.le hα₂.le)] at hlt
    exact hlt
  have hchain : α₁ * |y (ξ t)| ^ 2 < α₁ * ε ^ 2 := by
    calc
      α₁ * |y (ξ t)| ^ 2 = α₁ * y (ξ t) ^ 2 := by rw [sq_abs]
      _ ≤ V (ξ t) := hlow (ξ t)
      _ ≤ V (ξ 0) := hmono t ht
      _ ≤ α₂ * ‖ξ 0 - xEq‖ ^ 2 := hhigh (ξ 0)
      _ < α₂ * ((α₁ / α₂) * ε ^ 2) := mul_lt_mul_of_pos_left hsq0 hα₂
      _ = α₁ * ε ^ 2 := by field_simp [hα₂.ne']
  have hysq : |y (ξ t)| ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hchain hα₁.le
  nlinarith [abs_nonneg (y (ξ t))]

/-- Quantitative Movchan--Zuyev quadratic bound along classical forward trajectories. -/
theorem abs_output_lt_of_quadratic_lyapunov_classical {D : Set X} {F : D → X} {xEq : X}
    {y V : X → ℝ} {V' : D → X →L[ℝ] ℝ} {α₁ α₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : 0 < ε)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0)
    {ξ : ℝ → X} (hξ : IsClassicalForwardTrajectory D F ξ)
    (h0 : ‖ξ 0 - xEq‖ < movchanZuyevRadius α₁ α₂ ε) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |y (ξ t)| < ε :=
  abs_output_lt_of_quadratic_sandwich hα₁ hα₂ hε hlow hhigh
    (fun t' ht' ↦ lyapunov_le_initial_classicalForwardTrajectory (t := t') hξ hV hdiss ht') h0 ht

/-- Quantitative Movchan--Zuyev quadratic bound along generalized forward trajectories. -/
theorem abs_output_lt_of_quadratic_lyapunov_generalized {D : Set X} {F : D → X} {xEq : X}
    {y V : X → ℝ} {V' : D → X →L[ℝ] ℝ} {α₁ α₂ ε : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : 0 < ε)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0)
    {ξ : ℝ → X} (hξ : IsGeneralizedForwardTrajectory D F ξ)
    (h0 : ‖ξ 0 - xEq‖ < movchanZuyevRadius α₁ α₂ ε) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |y (ξ t)| < ε :=
  abs_output_lt_of_quadratic_sandwich hα₁ hα₂ hε hlow hhigh
    (fun t' ht' ↦ lyapunov_le_initial_generalizedForwardTrajectory (t := t') hξ hVcont hV hdiss ht')
    h0 ht

/-- Quantitative Movchan--Zuyev quadratic bound along global evolution semiflow orbits on a
dense domain `D`. -/
theorem abs_output_lt_of_quadratic_lyapunov_semiflow {D : Set X} {F : D → X} {S : ℝ → X → X}
    (hS : IsGlobalEvolutionSemiflow D F S) (hD : Dense D) {xEq : X} {y V : X → ℝ}
    {V' : D → X →L[ℝ] ℝ} {α₁ α₂ ε : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε : 0 < ε)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) {x₀ : X}
    (h0 : ‖x₀ - xEq‖ < movchanZuyevRadius α₁ α₂ ε) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    |y (S t x₀)| < ε :=
  abs_output_lt_of_quadratic_lyapunov_generalized hα₁ hα₂ hε hlow hhigh hVcont hV hdiss
    (hS.isGeneralizedForwardTrajectory_of_dense hD x₀) (by simpa [hS.zero x₀] using h0) ht

/-- **Movchan--Zuyev quadratic two-functional partial stability (classical trajectories).** -/
theorem isClassicallyPartiallyStable_of_quadratic_lyapunov {D : Set X} {F : D → X} {xEq : X}
    {y V : X → ℝ} {V' : D → X →L[ℝ] ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsClassicallyPartiallyStable D F xEq y := fun ε hε ↦
  ⟨movchanZuyevRadius α₁ α₂ ε, movchanZuyevRadius_pos hα₁ hα₂ hε, fun ξ hξ h0 t ht ↦
    (le_abs_self (y (ξ t))).trans_lt
      (abs_output_lt_of_quadratic_lyapunov_classical hα₁ hα₂ hε hlow hhigh hV hdiss hξ h0 ht)⟩

/-- **Movchan--Zuyev quadratic two-functional partial stability (generalized trajectories).** -/
theorem isGeneralizedPartiallyStable_of_quadratic_lyapunov {D : Set X} {F : D → X} {xEq : X}
    {y V : X → ℝ} {V' : D → X →L[ℝ] ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsGeneralizedPartiallyStable D F xEq y := fun ε hε ↦
  ⟨movchanZuyevRadius α₁ α₂ ε, movchanZuyevRadius_pos hα₁ hα₂ hε, fun ξ hξ h0 t ht ↦
    (le_abs_self (y (ξ t))).trans_lt
      (abs_output_lt_of_quadratic_lyapunov_generalized hα₁ hα₂ hε hlow hhigh hVcont hV hdiss hξ
        h0 ht)⟩

/-- **Movchan--Zuyev quadratic two-functional partial stability (global evolution semiflow).** -/
theorem isSemiflowPartiallyStable_of_quadratic_lyapunov {D : Set X} {F : D → X}
    {S : ℝ → X → X} (hS : IsGlobalEvolutionSemiflow D F S) (hD : Dense D) {xEq : X}
    {y V : X → ℝ} {V' : D → X →L[ℝ] ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlow : ∀ x : X, α₁ * y x ^ 2 ≤ V x) (hhigh : ∀ x : X, V x ≤ α₂ * ‖x - xEq‖ ^ 2)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsSemiflowPartiallyStable S xEq y :=
  (isGeneralizedPartiallyStable_iff_isSemiflowPartiallyStable hS hD).mp
    (isGeneralizedPartiallyStable_of_quadratic_lyapunov hα₁ hα₂ hlow hhigh hVcont hV hdiss)

/-- Every positive monomial `r ↦ α * r ^ n` (`α > 0`, `n ≥ 1`) belongs to class `𝒦`. -/
theorem isClassK_monomial {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    IsClassK (fun r ↦ α * r ^ n) :=
  (isClassK_pow (Nat.ne_of_gt hn)).const_mul hα

omit [NormedSpace ℝ X] in
/-- **General class-`𝒦` comparison partial stability for an arbitrary trajectory family
`S_traj`.** -/
theorem isPartiallyStableFor_of_classK {S_traj : (ℝ → X) → Prop} {xEq : X} {y V : X → ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassK φ₁) (h₂ : IsClassK φ₂)
    (hlow : ∀ x : X, φ₁ (y x) ≤ V x) (hhigh : ∀ x : X, V x ≤ φ₂ ‖x - xEq‖)
    (hmono : ∀ ξ : ℝ → X, S_traj ξ → ∀ t ∈ Ici (0 : ℝ), V (ξ t) ≤ V (ξ 0)) :
    IsPartiallyStableFor S_traj xEq y := by
  intro ε hε
  rcases h₂.exists_pos_forall_lt (h₁.pos hε) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun ξ hξ h0 t ht ↦ ?_⟩
  by_cases hy : y (ξ t) < 0
  · exact hy.trans hε
  · push Not at hy
    have hφ₂0 : φ₂ ‖ξ 0 - xEq‖ < φ₁ ε := hball ‖ξ 0 - xEq‖ ⟨norm_nonneg _, h0⟩
    have hcmp : φ₁ (y (ξ t)) < φ₁ ε := by
      calc
        φ₁ (y (ξ t)) ≤ V (ξ t) := hlow (ξ t)
        _ ≤ V (ξ 0) := hmono ξ hξ t ht
        _ ≤ φ₂ ‖ξ 0 - xEq‖ := hhigh (ξ 0)
        _ < φ₁ ε := hφ₂0
    exact h₁.lt_of_apply_lt hy hε.le hcmp

/-- General class-`𝒦` comparison partial stability for classical forward trajectories. -/
theorem isClassicallyPartiallyStable_of_classK {D : Set X} {F : D → X} {xEq : X} {y V : X → ℝ}
    {V' : D → X →L[ℝ] ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassK φ₁) (h₂ : IsClassK φ₂)
    (hlow : ∀ x : X, φ₁ (y x) ≤ V x) (hhigh : ∀ x : X, V x ≤ φ₂ ‖x - xEq‖)
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsClassicallyPartiallyStable D F xEq y :=
  isPartiallyStableFor_of_classK h₁ h₂ hlow hhigh
    (fun _ hξ _ ht ↦ lyapunov_le_initial_classicalForwardTrajectory hξ hV hdiss ht)

/-- General class-`𝒦` comparison partial stability for generalized forward trajectories. -/
theorem isGeneralizedPartiallyStable_of_classK {D : Set X} {F : D → X} {xEq : X} {y V : X → ℝ}
    {V' : D → X →L[ℝ] ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassK φ₁) (h₂ : IsClassK φ₂)
    (hlow : ∀ x : X, φ₁ (y x) ≤ V x) (hhigh : ∀ x : X, V x ≤ φ₂ ‖x - xEq‖)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsGeneralizedPartiallyStable D F xEq y :=
  isPartiallyStableFor_of_classK h₁ h₂ hlow hhigh
    (fun _ hξ _ ht ↦ lyapunov_le_initial_generalizedForwardTrajectory hξ hVcont hV hdiss ht)

/-- General class-`𝒦` comparison partial stability for a global evolution semiflow on a dense
domain `D`. -/
theorem isSemiflowPartiallyStable_of_classK {D : Set X} {F : D → X} {S : ℝ → X → X}
    (hS : IsGlobalEvolutionSemiflow D F S) (hD : Dense D) {xEq : X} {y V : X → ℝ}
    {V' : D → X →L[ℝ] ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassK φ₁) (h₂ : IsClassK φ₂)
    (hlow : ∀ x : X, φ₁ (y x) ≤ V x) (hhigh : ∀ x : X, V x ≤ φ₂ ‖x - xEq‖)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsSemiflowPartiallyStable S xEq y :=
  (isGeneralizedPartiallyStable_iff_isSemiflowPartiallyStable hS hD).mp
    (isGeneralizedPartiallyStable_of_classK h₁ h₂ hlow hhigh hVcont hV hdiss)

/-- General class-`𝒦` comparison full-norm Lyapunov stability for classical trajectories. -/
theorem isLyapunovStableFor_of_classK {D : Set X} {F : D → X} {xEq : X} {V : X → ℝ}
    {V' : D → X →L[ℝ] ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassK φ₁) (h₂ : IsClassK φ₂)
    (hlow : ∀ x : X, φ₁ ‖x - xEq‖ ≤ V x) (hhigh : ∀ x : X, V x ≤ φ₂ ‖x - xEq‖)
    (hV : ∀ u : D, HasFDerivAt V (V' u) u.val) (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsLyapunovStableFor (IsClassicalForwardTrajectory D F) xEq :=
  isClassicallyPartiallyStable_of_classK h₁ h₂ hlow hhigh hV hdiss

/-- General class-`𝒦` comparison full-norm Lyapunov stability for generalized trajectories. -/
theorem isLyapunovStableFor_generalized_of_classK {D : Set X} {F : D → X} {xEq : X} {V : X → ℝ}
    {V' : D → X →L[ℝ] ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsClassK φ₁) (h₂ : IsClassK φ₂)
    (hlow : ∀ x : X, φ₁ ‖x - xEq‖ ≤ V x) (hhigh : ∀ x : X, V x ≤ φ₂ ‖x - xEq‖)
    (hVcont : Continuous V) (hV : ∀ u : D, HasFDerivAt V (V' u) u.val)
    (hdiss : ∀ u : D, V' u (F u) ≤ 0) :
    IsLyapunovStableFor (IsGeneralizedForwardTrajectory D F) xEq :=
  isGeneralizedPartiallyStable_of_classK h₁ h₂ hlow hhigh hVcont hV hdiss

end MovchanZuyevTheorems

section Witnesses

/-- Planar hyperbolic saddle semiflow `S(t)(x₁, x₂) = (e^{-t} x₁, e^{t} x₂)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def saddleSemiflow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp (-t) * x 0, Real.exp t * x 1]

/-- First coordinate of the planar hyperbolic saddle semiflow. -/
@[simp]
theorem saddleSemiflow_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleSemiflow t x 0 = Real.exp (-t) * x 0 :=
  rfl

/-- Second coordinate of the planar hyperbolic saddle semiflow. -/
@[simp]
theorem saddleSemiflow_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    saddleSemiflow t x 1 = Real.exp t * x 1 :=
  rfl

private def saddleField :
    ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
  fun u ↦ WithLp.toLp 2 ![-u.val 0, u.val 1]

private lemma hasDerivAt_saddleSemiflow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ saddleSemiflow s x)
      (saddleField ⟨saddleSemiflow t x, mem_univ _⟩) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 : HasDerivAt (fun s ↦ Real.exp (-s) * x 0) (-(Real.exp (-t) * x 0)) t :=
    (((hasDerivAt_id t).neg.exp).mul_const (x 0)).congr_deriv (by simp)
  have h1 : HasDerivAt (fun s ↦ Real.exp s * x 1) (Real.exp t * x 1) t :=
    (Real.hasDerivAt_exp t).mul_const (x 1)
  have hsum : HasDerivAt (fun s ↦ (Real.exp (-s) * x 0) • e₀ + (Real.exp s * x 1) • e₁)
      ((-(Real.exp (-t) * x 0)) • e₀ + (Real.exp t * x 1) • e₁) t :=
    (h0.smul_const e₀).add (h1.smul_const e₁)
  have hfun : (fun s ↦ saddleSemiflow s x) =
      fun s ↦ (Real.exp (-s) * x 0) • e₀ + (Real.exp s * x 1) • e₁ := by
    ext s i
    fin_cases i <;> simp [e₀, e₁]
  have hval : saddleField ⟨saddleSemiflow t x, mem_univ _⟩ =
      (-(Real.exp (-t) * x 0)) • e₀ + (Real.exp t * x 1) • e₁ := by
    ext i
    fin_cases i <;> simp [saddleField, e₀, e₁]
  rw [hfun, hval]
  exact hsum

private lemma isConst_of_hasDerivWithinAt_zero_Ici {g : ℝ → ℝ}
    (hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs ↦ (hd s hs).continuousWithinAt) ?_ ?_
    · intro s hs
      exact ((hd s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [((hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs ↦ (hd s hs).continuousWithinAt) ?_ ?_
    · intro s hs
      exact ((hd s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [((hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  exact le_antisymm (hanti le_rfl ht ht) (hmono le_rfl ht ht)

private def projPlane (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma eq_saddleSemiflow_of_classical {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hξ : IsClassicalForwardTrajectory Set.univ saddleField ξ) {t : ℝ} (ht : 0 ≤ t) :
    ξ t = saddleSemiflow t (ξ 0) := by
  have h0_const : Real.exp t * ξ t 0 = Real.exp 0 * ξ 0 0 := by
    refine isConst_of_hasDerivWithinAt_zero_Ici (g := fun τ ↦ Real.exp τ * ξ τ 0)
      (fun s hs ↦ ?_) ht
    have hd0 : HasDerivWithinAt (fun τ ↦ ξ τ 0) (-ξ s 0) (Ici 0) s := by
      rcases hξ s hs with ⟨_, hd⟩
      convert (projPlane 0).hasFDerivAt.comp_hasDerivWithinAt s hd using 1
      · rfl
      · simp [projPlane, saddleField]
    have hexp : HasDerivWithinAt Real.exp (Real.exp s) (Ici 0) s :=
      (Real.hasDerivAt_exp s).hasDerivWithinAt
    exact (hexp.mul hd0).congr_deriv (by ring)
  have h1_const : Real.exp (-t) * ξ t 1 = Real.exp (-0) * ξ 0 1 := by
    refine isConst_of_hasDerivWithinAt_zero_Ici (g := fun τ ↦ Real.exp (-τ) * ξ τ 1)
      (fun s hs ↦ ?_) ht
    have hd1 : HasDerivWithinAt (fun τ ↦ ξ τ 1) (ξ s 1) (Ici 0) s := by
      rcases hξ s hs with ⟨_, hd⟩
      convert (projPlane 1).hasFDerivAt.comp_hasDerivWithinAt s hd using 1
      · rfl
      · simp [projPlane, saddleField]
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) (Ici 0) s :=
      ((hasDerivAt_id s).neg.exp).hasDerivWithinAt.congr_deriv (by simp)
    exact (hexp.mul hd1).congr_deriv (by ring)
  ext i
  fin_cases i
  · simp only [Real.exp_zero, one_mul] at h0_const
    calc
      ξ t 0 = Real.exp (-t) * (Real.exp t * ξ t 0) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-t) * ξ 0 0 := by rw [h0_const]
  · simp only [neg_zero, Real.exp_zero, one_mul] at h1_const
    calc
      ξ t 1 = Real.exp t * (Real.exp (-t) * ξ t 1) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp t * ξ 0 1 := by rw [h1_const]

/-- `saddleSemiflow` is a global evolution semiflow for the planar hyperbolic saddle
`F(x₁, x₂) = (-x₁, x₂)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isGlobalEvolutionSemiflow_saddleSemiflow :
    IsGlobalEvolutionSemiflow Set.univ
      (fun u : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↦
        WithLp.toLp 2 ![-u.val 0, u.val 1])
      saddleSemiflow where
  zero x := by
    ext i
    fin_cases i <;> simp
  add s _ t _ x := by
    ext i
    fin_cases i
    · simp [Real.exp_add, mul_assoc, mul_left_comm]
    · simp [Real.exp_add, mul_assoc]
  continuousOn_orbit x := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hpi : Continuous (fun s (i : Fin 2) ↦ ![Real.exp (-s) * x 0, Real.exp s * x 1] i) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact (Real.continuous_exp.comp continuous_neg).mul continuous_const
      · exact Real.continuous_exp.mul continuous_const
    exact (e.continuous.comp hpi).continuousOn
  continuous_state t _ := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    let p := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
    have hpi : Continuous (fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
        ![Real.exp (-t) * x 0, Real.exp t * x 1] i) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const.mul ((continuous_apply 0).comp p.continuous)
      · exact continuous_const.mul ((continuous_apply 1).comp p.continuous)
    exact e.continuous.comp hpi
  classical_of_mem x₀ _ s _ :=
    ⟨mem_univ _, (hasDerivAt_saddleSemiflow s x₀).hasDerivWithinAt⟩
  eq_of_classical _ hξ _ ht := eq_saddleSemiflow_of_classical hξ ht

/-- The origin `(0, 0)` of the planar hyperbolic saddle is partially stable with respect to
`y(x₁, x₂) = |x₁|` in the semiflow, generalized, and classical senses. -/
theorem saddle_partiallyStable :
    IsSemiflowPartiallyStable saddleSemiflow 0 (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) ∧
      IsGeneralizedPartiallyStable Set.univ
        (fun u : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↦ WithLp.toLp 2 ![-u.val 0, u.val 1])
        0 (fun x ↦ |x 0|) ∧
      IsClassicallyPartiallyStable Set.univ
        (fun u : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↦ WithLp.toLp 2 ![-u.val 0, u.val 1])
        0 (fun x ↦ |x 0|) := by
  have hsemi : IsSemiflowPartiallyStable saddleSemiflow 0
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
    intro ε hε
    refine ⟨ε, hε, fun x₀ hx₀ t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hx0_le : |x₀ 0| ≤ ‖x₀‖ := by
      simpa using (PiLp.norm_apply_le x₀ 0)
    have hnorm0 : ‖x₀‖ < ε := by simpa using hx₀
    simp only [saddleSemiflow_apply_zero, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    calc
      Real.exp (-t) * |x₀ 0| ≤ 1 * |x₀ 0| :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)) (abs_nonneg _)
      _ = |x₀ 0| := one_mul _
      _ ≤ ‖x₀‖ := hx0_le
      _ < ε := hnorm0
  have hgen := hsemi.isGeneralizedPartiallyStable isGlobalEvolutionSemiflow_saddleSemiflow
  exact ⟨hsemi, hgen, hgen.isClassicallyPartiallyStable⟩

/-- The origin `(0, 0)` of the planar hyperbolic saddle is not Lyapunov stable in the full norm
of `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_saddle_lyapunovStable :
    ¬ IsLyapunovStableFor
        (IsClassicalForwardTrajectory Set.univ
          (fun u : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↦
            WithLp.toLp 2 ![-u.val 0, u.val 1]))
        0 := by
  intro hstab
  rcases hstab 1 zero_lt_one with ⟨δ, hδ, hbound⟩
  set c : ℝ := min (δ / 2) (1 / 2)
  have hc : 0 < c := lt_min (half_pos hδ) (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
  have hx₀_norm : ‖x₀ - 0‖ = c := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x₀, Real.norm_eq_abs, abs_of_pos hc, Real.sqrt_sq hc.le]
  have hx₀_lt : ‖x₀ - 0‖ < δ := by
    rw [hx₀_norm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hcl := isGlobalEvolutionSemiflow_saddleSemiflow.classical_of_mem x₀ (mem_univ x₀)
  have h0_saddle : saddleSemiflow 0 x₀ = x₀ := isGlobalEvolutionSemiflow_saddleSemiflow.zero x₀
  have ht_nonneg : 0 ≤ (2 / c : ℝ) := div_nonneg (by norm_num) hc.le
  have h1 := hbound (fun t ↦ saddleSemiflow t x₀) hcl
    (by simpa only [h0_saddle] using hx₀_lt) (2 / c) (mem_Ici.mpr ht_nonneg)
  have hge : (2 : ℝ) < ‖saddleSemiflow (2 / c) x₀ - 0‖ := by
    rw [sub_zero]
    have hcomp : |saddleSemiflow (2 / c) x₀ 1| ≤ ‖saddleSemiflow (2 / c) x₀‖ := by
      simpa using (PiLp.norm_apply_le (saddleSemiflow (2 / c) x₀) 1)
    have hexp : 1 + 2 / c ≤ Real.exp (2 / c) := add_comm 1 (2 / c) ▸ Real.add_one_le_exp (2 / c)
    have hmul : (1 + 2 / c) * c ≤ Real.exp (2 / c) * c :=
      mul_le_mul_of_nonneg_right hexp hc.le
    have hsimp : (1 + 2 / c) * c = c + 2 := by field_simp [hc.ne']
    have hval : saddleSemiflow (2 / c) x₀ 1 = Real.exp (2 / c) * c := rfl
    rw [hval, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hc] at hcomp
    linarith
  linarith

/-- Sharpness of the nonpositive dissipation condition: `x'(t) = x(t)` on `ℝ` is not classically
partially stable at `0` with respect to `|x|`. -/
theorem not_isClassicallyPartiallyStable_exp_growth :
    ¬ IsClassicallyPartiallyStable Set.univ
        (fun u : ↥(Set.univ : Set ℝ) ↦ u.val) 0 (fun x : ℝ ↦ |x|) := by
  intro hstab
  rcases hstab 1 zero_lt_one with ⟨δ, hδ, hbound⟩
  set c : ℝ := δ / 2
  have hc : 0 < c := half_pos hδ
  let ξ : ℝ → ℝ := fun t ↦ c * Real.exp t
  have hcl : IsClassicalForwardTrajectory Set.univ (fun u : ↥(Set.univ : Set ℝ) ↦ u.val) ξ := by
    intro t _
    refine ⟨mem_univ _, ?_⟩
    have hd : HasDerivAt ξ (ξ t) t := by
      simpa [ξ] using ((Real.hasDerivAt_exp t).const_mul c)
    exact hd.hasDerivWithinAt
  have h0 : |ξ 0 - 0| < δ := by
    simp [ξ, abs_of_pos hc, c, half_lt_self hδ]
  have ht_nonneg : 0 ≤ (2 / c : ℝ) := div_nonneg (by norm_num) hc.le
  have h1 := hbound ξ hcl h0 (2 / c) (mem_Ici.mpr ht_nonneg)
  have hexp : 1 + 2 / c ≤ Real.exp (2 / c) := add_comm 1 (2 / c) ▸ Real.add_one_le_exp (2 / c)
  have hmul : c * (1 + 2 / c) ≤ c * Real.exp (2 / c) :=
    mul_le_mul_of_nonneg_left hexp hc.le
  have hsimp : c * (1 + 2 / c) = c + 2 := by field_simp [hc.ne']
  simp only [ξ, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _)] at h1
  linarith

end Witnesses

end ODE
