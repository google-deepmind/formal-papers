/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Weighted Follow-the-Leader Microscopic Traffic Dynamics

Foundational well-posedness, discrete maximum principle, uniqueness, and discrete/Eulerian density
theory for the weighted Follow-the-Leader (FtL) ordinary differential system on $\mathbb{R}$:
$$
\dot{x}_n(t) = v_{\max}, \qquad
\dot{x}_i(t) = v\!\left(\frac{w_i}{x_{i+1}(t) - x_i(t)}\right), \quad i = 0, \dots, n - 1,
$$
with positive cell weights $w_i > 0$ and strictly ordered initial positions
$x_0(0) < x_1(0) < \dots < x_n(0)$.

## Main declarations

* `FollowTheLeader.IsFtLVelocity`, `FollowTheLeader.isFtLVelocity_def`,
  `FollowTheLeader.isFtLVelocity_iff`: velocity profile hypotheses ($v \in C^1([0, \infty))$,
  antitone on $[0, \infty)$, $v(0) = v_{\max}$), with continuity, upper bound, and closed-interval
  Lipschitz API.
* `FollowTheLeader.exists_contDiff_extension_Ici_one`: global $C^1(\mathbb{R})$ linear extension
  of a $C^1([0, \infty))$ function across $0$.
* `FollowTheLeader.ftlMaxInitialDensity`: initial maximum discrete density
  $M = \max_i w_i / (x_0(i+1) - x_0(i))$, with positivity and headway lower bounds.
* `FollowTheLeader.IsFtLSolutionOn` and `FollowTheLeader.IsFtLSolutionGlobal`: solution predicates
  on $[0, T]$ and $[0, \infty)$.
* `FollowTheLeader.ftlTraj`: global trajectory constructed via `TauCeti.flowOfLipschitz` for a
  clamped globally Lipschitz vector field on `Fin (n + 1) → ℝ`, with initial value
  (`ftlTraj_zero`), leader motion (`ftlTraj_leader_eq`), discrete maximum principle
  (`ftlTraj_discrete_max_principle`), unclamped ODE satisfaction (`hasDerivAt_ftlTraj_leader`,
  `hasDerivAt_ftlTraj_follower`), and uniqueness (`eq_ftlTraj_of_isFtLSolutionOn`,
  `eq_ftlTraj_of_isFtLSolutionGlobal`).
* `FollowTheLeader.ftlDiscreteDensity` and `FollowTheLeader.ftlEulerianDensity`: discrete and
  piecewise-constant Eulerian traffic densities, with positivity, $M$-bound, compact support,
  integrability, exact total mass $\sum_i w_i$, and the discrete density ODE
  (`hasDerivAt_ftlDiscreteDensity`).
* `FollowTheLeader.isFtLVelocity_one_sub`, `FollowTheLeader.ftlTraj_discrete_max_principle_witness`,
  and `FollowTheLeader.not_isFtLVelocity_id`: concrete active and negative witnesses.

## References

* Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy, *Traffic Flow Reconstruction from
  Limited Collected Data*, arXiv:2602.11336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FollowTheLeader

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 1. Velocity Profile and Global $C^1$ Extension -/

section Velocity

/-- A velocity profile `v : ℝ → ℝ` with free-flow speed `vMax` satisfies the Follow-the-Leader
structural hypotheses if it is `C¹` on `[0, ∞)`, antitone on `[0, ∞)`, and `v 0 = vMax`. -/
@[expose]
def IsFtLVelocity (v : ℝ → ℝ) (vMax : ℝ) : Prop :=
  ContDiffOn ℝ 1 v (Set.Ici 0) ∧ AntitoneOn v (Set.Ici 0) ∧ v 0 = vMax

/-- Definitional formula for `IsFtLVelocity`. -/
theorem isFtLVelocity_def (v : ℝ → ℝ) (vMax : ℝ) :
    IsFtLVelocity v vMax =
      (ContDiffOn ℝ 1 v (Set.Ici 0) ∧ AntitoneOn v (Set.Ici 0) ∧ v 0 = vMax) := rfl

@[simp, grind =]
theorem isFtLVelocity_iff (v : ℝ → ℝ) (vMax : ℝ) :
    IsFtLVelocity v vMax ↔
      ContDiffOn ℝ 1 v (Set.Ici 0) ∧ AntitoneOn v (Set.Ici 0) ∧ v 0 = vMax := Iff.rfl

namespace IsFtLVelocity

variable {v : ℝ → ℝ} {vMax : ℝ}

theorem contDiffOn (hv : IsFtLVelocity v vMax) : ContDiffOn ℝ 1 v (Set.Ici 0) := hv.1

theorem antitoneOn (hv : IsFtLVelocity v vMax) : AntitoneOn v (Set.Ici 0) := hv.2.1

theorem zero_eq (hv : IsFtLVelocity v vMax) : v 0 = vMax := hv.2.2

theorem continuousOn (hv : IsFtLVelocity v vMax) : ContinuousOn v (Set.Ici 0) :=
  hv.contDiffOn.continuousOn

theorem le_vMax (hv : IsFtLVelocity v vMax) {r : ℝ} (hr : 0 ≤ r) : v r ≤ vMax := by
  simpa only [hv.zero_eq] using hv.antitoneOn self_mem_Ici hr hr

theorem lipschitzOnWith_Icc (hv : IsFtLVelocity v vMax) {a b : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (Set.Icc a b) :=
  (hv.contDiffOn.mono (fun _ hx ↦ ha.trans hx.1 : Set.Icc a b ⊆ Set.Ici 0)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc a b) isCompact_Icc

end IsFtLVelocity

private lemma continuous_paste_zero {f l : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hl : Continuous l) (h0 : l 0 = f 0) :
    Continuous fun x ↦ if 0 ≤ x then f x else l x := by
  set F : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else l x
  have hR : Set.EqOn F f (Set.Ici 0) := fun x hx ↦ ite_eq_left hx
  have hL : Set.EqOn F l (Set.Iic 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simpa [F] using h0.symm
    · exact ite_eq_right (not_le.mpr hlt)
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact hl.continuousAt.congr (eventuallyEq_of_mem (Iic_mem_nhds hlt) hL).symm
  · have h1 := hl.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem
      (eventuallyEq_of_mem self_mem_nhdsWithin hL) self_mem_Iic
    have h2 := (hf 0 self_mem_Ici).congr_of_eventuallyEq_of_mem
      (eventuallyEq_of_mem self_mem_nhdsWithin hR) self_mem_Ici
    have hu := h1.union h2
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
  · exact ((hf x hgt.le).continuousAt (Ici_mem_nhds hgt)).congr
      (eventuallyEq_of_mem (Ici_mem_nhds hgt) hR).symm

private lemma hasDerivAt_paste_zero {f f' l l' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ici 0) x)
    (hl : ∀ x : ℝ, HasDerivAt l (l' x) x)
    (h0 : l 0 = f 0) (h0' : l' 0 = f' 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if 0 ≤ t then f t else l t) (if 0 ≤ x then f' x else l' x) x := by
  set F : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else l t
  have hR : Set.EqOn F f (Set.Ici 0) := fun t ht ↦ ite_eq_left ht
  have hL : Set.EqOn F l (Set.Iic 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simpa [F] using h0.symm
    · exact ite_eq_right (not_le.mpr hlt)
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [ite_eq_right (not_le.mpr hlt)]
    exact (hl x).congr_of_eventuallyEq (eventuallyEq_of_mem (Iic_mem_nhds hlt) hL)
  · rw [ite_eq_left le_rfl]
    have hleft : HasDerivWithinAt F (f' 0) (Set.Iic 0) 0 :=
      h0' ▸ (hl 0).hasDerivWithinAt.congr_of_mem hL self_mem_Iic
    have hright : HasDerivWithinAt F (f' 0) (Set.Ici 0) 0 :=
      (hf 0 self_mem_Ici).congr_of_mem hR self_mem_Ici
    have hu := hleft.union hright
    rw [Set.Iic_union_Ici] at hu
    exact hu.hasDerivAt Filter.univ_mem
  · rw [ite_eq_left hgt.le]
    exact ((hf x hgt.le).congr_of_mem hR hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- A `C¹` function on `[0, ∞)` extends to a globally `C¹` function on `ℝ` via its tangent line
at `0` on `(-∞, 0)`. -/
theorem exists_contDiff_extension_Ici_one {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Ici 0)) :
    ∃ vExt : ℝ → ℝ, ContDiff ℝ 1 vExt ∧ Set.EqOn vExt v (Set.Ici 0) := by
  set v' : ℝ → ℝ := derivWithin v (Set.Ici 0)
  set l : ℝ → ℝ := fun x ↦ v 0 + v' 0 * x
  set l' : ℝ → ℝ := fun _ ↦ v' 0
  set vExt : ℝ → ℝ := fun x ↦ if 0 ≤ x then v x else l x
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hv_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v (v' x) (Set.Ici 0) x :=
    fun x hx ↦ (hv.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hv'_cont : ContinuousOn v' (Set.Ici 0) := hv.continuousOn_derivWithin hu le_rfl
  have hl_deriv : ∀ x : ℝ, HasDerivAt l (l' x) x := fun x ↦
    ((hasDerivAt_const x (v 0)).add ((hasDerivAt_id x).const_mul (v' 0))).congr_deriv
      (by simp [l'])
  have hExt_deriv : ∀ x : ℝ, HasDerivAt vExt (if 0 ≤ x then v' x else l' x) x :=
    hasDerivAt_paste_zero hv_deriv hl_deriv (by simp [l]) rfl
  have hcont_deriv : Continuous (fun x ↦ if 0 ≤ x then v' x else l' x) :=
    continuous_paste_zero hv'_cont continuous_const rfl
  refine ⟨vExt, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hExt_deriv x).differentiableAt, ?_⟩,
    fun x hx ↦ ite_eq_left hx⟩
  simpa only [funext fun x ↦ (hExt_deriv x).deriv] using hcont_deriv

end Velocity

/-! ### 2. Initial Maximum Density -/

section InitialDensity

/-- The maximum initial discrete density `max_i w_i / (x₀ (i + 1) - x₀ i)` for `0 < n`. -/
@[expose]
def ftlMaxInitialDensity {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ w i / (x₀ i.succ - x₀ i.castSucc)

/-- Definitional formula for `ftlMaxInitialDensity`. -/
theorem ftlMaxInitialDensity_def {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) :
    ftlMaxInitialDensity hn w x₀ =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i ↦ w i / (x₀ i.succ - x₀ i.castSucc) := rfl

/-- Upper bound of every initial cell density by `ftlMaxInitialDensity`. -/
theorem div_le_ftlMaxInitialDensity {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ)
    (i : Fin n) :
    w i / (x₀ i.succ - x₀ i.castSucc) ≤ ftlMaxInitialDensity hn w x₀ :=
  Finset.le_sup' (fun j : Fin n ↦ w j / (x₀ j.succ - x₀ j.castSucc)) (Finset.mem_univ i)

/-- Positivity of `ftlMaxInitialDensity` for positive weights and strictly ordered initial
positions. -/
theorem ftlMaxInitialDensity_pos {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀) :
    0 < ftlMaxInitialDensity hn w x₀ := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hgap : 0 < x₀ i₀.succ - x₀ i₀.castSucc :=
    sub_pos.mpr (hx₀ i₀.castSucc_lt_succ)
  exact (div_pos (hw i₀) hgap).trans_le (div_le_ftlMaxInitialDensity hn w x₀ i₀)

/-- Initial cell headway lower bound `w_i / M ≤ x₀(i+1) - x₀(i)`. -/
theorem div_ftlMaxInitialDensity_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    {i : Fin n} (hwi : 0 < w i) (hx₀ : StrictMono x₀) :
    w i / ftlMaxInitialDensity hn w x₀ ≤ x₀ i.succ - x₀ i.castSucc := by
  have hgap : 0 < x₀ i.succ - x₀ i.castSucc := sub_pos.mpr (hx₀ i.castSucc_lt_succ)
  have hle : w i / (x₀ i.succ - x₀ i.castSucc) ≤ ftlMaxInitialDensity hn w x₀ :=
    div_le_ftlMaxInitialDensity hn w x₀ i
  have hM : 0 < ftlMaxInitialDensity hn w x₀ := (div_pos hwi hgap).trans_le hle
  exact (div_le_iff₀ hM).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hgap).mp hle)

end InitialDensity

/-! ### 3. Follow-the-Leader Solution Predicates and Barrier Principle -/

section SolutionPredicates

/-- A trajectory `x : ℝ → Fin (n + 1) → ℝ` is a Follow-the-Leader solution on `[0, T]` with
velocity `v`, leader speed `vMax`, cell weights `w`, and initial positions `x₀`. -/
@[expose]
def IsFtLSolutionOn {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ)
    (T : ℝ) (x : ℝ → Fin (n + 1) → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
    ∀ t ∈ Set.Ioc 0 T,
      HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
      ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i.castSucc) (v (w i / (x t i.succ - x t i.castSucc))) t

/-- Definitional formula for `IsFtLSolutionOn`. -/
theorem isFtLSolutionOn_def {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (T : ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsFtLSolutionOn v vMax w x₀ T x =
      (ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc) (v (w i / (x t i.succ - x t i.castSucc))) t) := rfl

@[simp, grind =]
theorem isFtLSolutionOn_iff {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (T : ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsFtLSolutionOn v vMax w x₀ T x ↔
      ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc) (v (w i / (x t i.succ - x t i.castSucc))) t :=
  Iff.rfl

/-- A trajectory `x : ℝ → Fin (n + 1) → ℝ` is a global Follow-the-Leader solution on `[0, ∞)`. -/
@[expose]
def IsFtLSolutionGlobal {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ)
    (x : ℝ → Fin (n + 1) → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Ici 0, StrictMono (x t)) ∧
    ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
      ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i.castSucc) (v (w i / (x t i.succ - x t i.castSucc))) t

/-- Definitional formula for `IsFtLSolutionGlobal`. -/
theorem isFtLSolutionGlobal_def {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsFtLSolutionGlobal v vMax w x₀ x =
      (ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Ici 0, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc) (v (w i / (x t i.succ - x t i.castSucc))) t) := rfl

@[simp, grind =]
theorem isFtLSolutionGlobal_iff {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsFtLSolutionGlobal v vMax w x₀ x ↔
      ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Ici 0, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc) (v (w i / (x t i.succ - x t i.castSucc))) t :=
  Iff.rfl

/-- Restricting a global Follow-the-Leader solution to `[0, T]` gives `IsFtLSolutionOn`. -/
theorem IsFtLSolutionGlobal.isFtLSolutionOn {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsFtLSolutionGlobal v vMax w x₀ x) (T : ℝ) :
    IsFtLSolutionOn v vMax w x₀ T x :=
  ⟨hx.1.mono fun _ ht ↦ ht.1, hx.2.1, fun t ht ↦ hx.2.2.1 t ht.1, fun t ht ↦ hx.2.2.2 t ht.1⟩

/-- Equivalence between `IsFtLSolutionGlobal` and `IsFtLSolutionOn` for all horizons `T ≥ 0`. -/
theorem isFtLSolutionGlobal_iff_forall_isFtLSolutionOn {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ} :
    IsFtLSolutionGlobal v vMax w x₀ x ↔ ∀ T ≥ 0, IsFtLSolutionOn v vMax w x₀ T x := by
  refine ⟨fun hx T _ ↦ hx.isFtLSolutionOn T, fun h ↦ ?_⟩
  have h0 := h 0 le_rfl
  refine ⟨fun t ht ↦ ?_, h0.2.1, fun t ht ↦ (h t ht).2.2.1 t ⟨ht, le_rfl⟩,
    fun t ht ↦ (h t ht.le).2.2.2 t ⟨ht, le_rfl⟩⟩
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  have hcont : ContinuousWithinAt x (Set.Icc 0 (t + 1)) t :=
    (h (t + 1) (by linarith)).1 t ⟨ht0, by linarith⟩
  have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (t + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith), ?_⟩
    rintro s ⟨hs1, hs2⟩
    exact ⟨Set.mem_Ici.mp hs2, (Set.mem_Iio.mp hs1).le⟩
  exact hcont.mono_of_mem_nhdsWithin hmem

/-- Restricting `IsFtLSolutionOn` from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsFtLSolutionOn.mono {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {T₁ T₂ : ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsFtLSolutionOn v vMax w x₀ T₂ x) (hT : T₁ ≤ T₂) :
    IsFtLSolutionOn v vMax w x₀ T₁ x :=
  ⟨hx.1.mono (Set.Icc_subset_Icc_right hT), hx.2.1,
    fun t ht ↦ hx.2.2.1 t ⟨ht.1, ht.2.trans hT⟩,
    fun t ht ↦ hx.2.2.2 t ⟨ht.1, ht.2.trans hT⟩⟩

/-- Exact linear leader trajectory `x_n(t) = x₀ n + vMax * t` along `IsFtLSolutionOn`. -/
theorem IsFtLSolutionOn.leader_eq {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {T : ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsFtLSolutionOn v vMax w x₀ T x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t ⟨n, Nat.lt_succ_self n⟩ = x₀ ⟨n, Nat.lt_succ_self n⟩ + vMax * t := by
  let g : ℝ → ℝ := fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩ - vMax * τ
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    ((continuous_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))).comp_continuousOn hx.1).sub
      (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt g 0 (Set.Ioo 0 T) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax s :=
      (hx.2.2.2 s ⟨hs.1, hs.2.le⟩).1
    have h2 : HasDerivAt (fun τ : ℝ ↦ vMax * τ) vMax s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul vMax
    have hd := (h1.fun_sub h2).congr_deriv (sub_self vMax)
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ ↦ 0) (convex_Icc 0 T) hg_cont ?_ ?_
    · simpa only [interior_Icc] using hg_deriv
    · intro _ _; exact le_rfl
  have hanti : AntitoneOn g (Set.Icc 0 T) := by
    intro a ha b hb hab
    have hm : MonotoneOn (-g) (Set.Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ ↦ 0)
        (convex_Icc 0 T) hg_cont.neg ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        simpa using (hg_deriv s hs).neg
      · intro _ _; exact le_rfl
    have hneg : -g a ≤ -g b := hm ha hb hab
    linarith
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hge : g 0 ≤ g t := hmono h0T ht ht.1
  have hle : g t ≤ g 0 := hanti h0T ht ht.1
  have hgt : g t = g 0 := le_antisymm hle hge
  have hx0 : x 0 ⟨n, Nat.lt_succ_self n⟩ = x₀ ⟨n, Nat.lt_succ_self n⟩ :=
    congrFun hx.2.1 ⟨n, Nat.lt_succ_self n⟩
  dsimp only [g] at hgt
  rw [hx0, mul_zero, sub_zero] at hgt
  linarith

/-- Lower barrier lemma on `[0, T]`: if `f` is continuous on `[0, T]`, starts at `δ ≤ f 0`,
and satisfies `0 ≤ f'(t)` whenever `t ∈ (0, T)` and `f(t) < δ`, then `δ ≤ f(t)` on `[0, T]`. -/
private lemma lower_barrier_of_deriv_nonneg_of_lt {f f' : ℝ → ℝ} {T δ : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hf' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t)
    (h0 : δ ≤ f 0)
    (hge : ∀ t ∈ Set.Ioo 0 T, f t < δ → 0 ≤ f' t) :
    ∀ t ∈ Set.Icc 0 T, δ ≤ f t := by
  intro t ht
  by_contra! hlt
  let S : Set ℝ := {s ∈ Set.Icc 0 t | δ ≤ f s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont_t : ContinuousOn f (Set.Icc 0 t) := hf.mono (Set.Icc_subset_Icc_right ht.2)
    have hsub : S = (Subtype.val : Set.Icc 0 t → ℝ) '' {p : Set.Icc 0 t | δ ≤ f p.val} := by
      ext s
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hs, hfs⟩ ↦ ⟨hs, hfs⟩⟩
    rw [hsub]
    have hcl_sub : IsClosed {p : Set.Icc 0 t | δ ≤ f p.val} :=
      isClosed_Ici.preimage hcont_t.domRestrict
    exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hcl_sub
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := by
    rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt'
    · exfalso; linarith [heq ▸ hs₀_mem.2]
    · exact hlt'
  have hsub : Set.Icc s₀ t ⊆ Set.Icc 0 T := fun s hs ↦
    ⟨hs₀_mem.1.1.trans hs.1, hs.2.trans ht.2⟩
  have hmono : MonotoneOn f (Set.Icc s₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc s₀ t) (hf.mono hsub) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hf' s ⟨hs₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_not : s ∉ S := fun hsS ↦ (le_csSup hS_bdd hsS).not_gt hs.1
      have hfs_lt : f s < δ := by
        by_contra! hle
        exact hs_not ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩
      exact hge s ⟨hs₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩ hfs_lt
  have hle : f s₀ ≤ f t := hmono (left_mem_Icc.mpr hs₀_lt.le) (right_mem_Icc.mpr hs₀_lt.le)
    hs₀_lt.le
  linarith [hs₀_mem.2]

private lemma isFtLSolutionOn_lower_bound {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {T : ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (hx : IsFtLSolutionOn v vMax w x₀ T x) :
    ∀ i : Fin n, ∀ t ∈ Set.Icc 0 T,
      w i / ftlMaxInitialDensity hn w x₀ ≤ x t i.succ - x t i.castSucc := by
  let M : ℝ := ftlMaxInitialDensity hn w x₀
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  have hback : ∀ k : ℕ, ∀ i : Fin n, n - i.val ≤ k → ∀ t ∈ Set.Icc 0 T,
      w i / M ≤ x t i.succ - x t i.castSucc := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exfalso
      omega
    | succ k ih =>
      intro i hi t ht
      have hnext_ge : ∀ s ∈ Set.Ioo 0 T,
          ∃ vnext : ℝ, HasDerivAt (fun τ ↦ x τ i.succ) vnext s ∧ v M ≤ vnext := by
        intro s hs
        have hder := hx.2.2.2 s ⟨hs.1, hs.2.le⟩
        by_cases htop : i.val + 1 = n
        · have hisucc : i.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp [htop])
          refine ⟨vMax, by simpa only [hisucc] using hder.1, ?_⟩
          simpa only [hv.zero_eq] using hv.antitoneOn self_mem_Ici hM.le hM.le
        · have hjlt : i.val + 1 < n := Nat.lt_of_le_of_ne i.isLt htop
          let j : Fin n := ⟨i.val + 1, hjlt⟩
          have hisucc : i.succ = j.castSucc := Fin.ext (by simp [j])
          have hnj : n - j.val ≤ k := by dsimp [j]; omega
          have hj_gap : w j / M ≤ x s j.succ - x s j.castSucc :=
            ih j hnj s (Set.Ioo_subset_Icc_self hs)
          have hgap_pos : 0 < x s j.succ - x s j.castSucc :=
            sub_pos.mpr (hx.2.2.1 s (Set.Ioo_subset_Icc_self hs) j.castSucc_lt_succ)
          have hrho_le : w j / (x s j.succ - x s j.castSucc) ≤ M := by
            rw [div_le_iff₀ hgap_pos]
            have := (div_le_iff₀ hM).mp hj_gap
            linarith
          have hrho_nn : 0 ≤ w j / (x s j.succ - x s j.castSucc) :=
            div_nonneg (hw j).le hgap_pos.le
          refine ⟨v (w j / (x s j.succ - x s j.castSucc)),
            by simpa only [hisucc] using hder.2 j, hv.antitoneOn hrho_nn hM.le hrho_le⟩
      choose vnext hvnext_der hvnext_ge using hnext_ge
      let f : ℝ → ℝ := fun τ ↦ x τ i.succ - x τ i.castSucc
      let f' : ℝ → ℝ := fun s ↦
        if hs : s ∈ Set.Ioo 0 T then
          vnext s hs - v (w i / (x s i.succ - x s i.castSucc))
        else 0
      have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
        ((continuous_apply i.succ).comp_continuousOn hx.1).sub
          ((continuous_apply i.castSucc).comp_continuousOn hx.1)
      have hf_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt f (f' s) s := fun s hs ↦ by
        dsimp only [f, f']
        rw [dite_eq_left hs]
        exact (hvnext_der s hs).sub ((hx.2.2.2 s ⟨hs.1, hs.2.le⟩).2 i)
      have hf_0 : w i / M ≤ f 0 := by
        dsimp only [f]
        rw [hx.2.1]
        exact div_ftlMaxInitialDensity_le hn (hw i) hx₀
      have hf_ge : ∀ s ∈ Set.Ioo 0 T, f s < w i / M → 0 ≤ f' s := fun s hs hlt ↦ by
        dsimp only [f', f] at hlt ⊢
        rw [dite_eq_left hs]
        have hgap_pos : 0 < x s i.succ - x s i.castSucc :=
          sub_pos.mpr (hx.2.2.1 s (Set.Ioo_subset_Icc_self hs) i.castSucc_lt_succ)
        have hM_le : M ≤ w i / (x s i.succ - x s i.castSucc) := by
          rw [le_div_iff₀ hgap_pos]
          have := (lt_div_iff₀ hM).mp hlt
          linarith
        have hrho_nn : 0 ≤ w i / (x s i.succ - x s i.castSucc) :=
          div_nonneg (hw i).le hgap_pos.le
        have hv_le : v (w i / (x s i.succ - x s i.castSucc)) ≤ v M :=
          hv.antitoneOn hM.le hrho_nn hM_le
        linarith [hvnext_ge s hs]
      exact lower_barrier_of_deriv_nonneg_of_lt hf_cont hf_deriv hf_0 hf_ge t ht
  exact fun i t ht ↦ hback n i (Nat.sub_le n i.val) t ht

end SolutionPredicates

/-! ### 4. Clamped Globally Lipschitz Flow and Uniqueness -/

section GlobalFlow

private noncomputable def ftlClampedField {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := by
  classical
  exact if h : 0 < n ∧ IsFtLVelocity v vMax ∧ (∀ i, 0 < w i) ∧ StrictMono x₀ then
    fun j ↦
      if hj : j.val < n then
        let i : Fin n := ⟨j.val, hj⟩
        v (w i / max (x i.succ - x i.castSucc) (w i / ftlMaxInitialDensity h.1 w x₀))
      else vMax
  else
    fun j ↦ if j.val < n then 0 else vMax

private lemma ftlClampedField_last {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    ftlClampedField v vMax w x₀ x ⟨n, Nat.lt_succ_self n⟩ = vMax := by
  classical
  unfold ftlClampedField
  by_cases h : 0 < n ∧ IsFtLVelocity v vMax ∧ (∀ i, 0 < w i) ∧ StrictMono x₀
  · rw [dite_eq_left h]
    exact dite_eq_right (Nat.lt_irrefl n)
  · rw [dite_eq_right h]
    exact ite_eq_right (Nat.lt_irrefl n)

private lemma ftlClampedField_castSucc {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (x : Fin (n + 1) → ℝ) (i : Fin n) :
    ftlClampedField v vMax w x₀ x i.castSucc =
      v (w i / max (x i.succ - x i.castSucc) (w i / ftlMaxInitialDensity hn w x₀)) := by
  classical
  have h : 0 < n ∧ IsFtLVelocity v vMax ∧ (∀ j, 0 < w j) ∧ StrictMono x₀ :=
    ⟨hn, hv, hw, hx₀⟩
  unfold ftlClampedField
  rw [dite_eq_left h]
  have hi_lt : (i.castSucc : Fin (n + 1)).val < n := by simp [Fin.val_castSucc]
  rw [dite_eq_left hi_lt]
  have hieq : (⟨(i.castSucc : Fin (n + 1)).val, hi_lt⟩ : Fin n) = i :=
    Fin.ext (Fin.val_castSucc i)
  rw [hieq]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [max_eq_right hac, max_eq_right hbc]
  · rw [max_eq_right hac, max_eq_left hcb, abs_of_nonpos (sub_nonpos.mpr hcb),
      abs_of_nonpos (sub_nonpos.mpr (hac.trans hcb))]
    linarith
  · rw [max_eq_left hca, max_eq_right hbc, abs_of_nonneg (sub_nonneg.mpr hca),
      abs_of_nonneg (sub_nonneg.mpr (hbc.trans hca))]
    linarith
  · simp [max_eq_left hca, max_eq_left hcb]

private lemma exists_lipschitzWith_ftlClampedField {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ)
    (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (ftlClampedField v vMax w x₀) := by
  classical
  by_cases h : 0 < n ∧ IsFtLVelocity v vMax ∧ (∀ i, 0 < w i) ∧ StrictMono x₀
  · rcases h with ⟨hn, hv, hw, hx₀⟩
    let M : ℝ := ftlMaxInitialDensity hn w x₀
    have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
    obtain ⟨Kv, hKv⟩ := hv.lipschitzOnWith_Icc (a := 0) (b := M) le_rfl
    let C : ℝ := (Kv : ℝ) * ∑ i : Fin n, 2 * w i / (w i / M) ^ 2
    have hC_nn : 0 ≤ C := mul_nonneg Kv.coe_nonneg
      (Finset.sum_nonneg fun k _ ↦ div_nonneg (by linarith [hw k]) (sq_nonneg _))
    refine ⟨⟨C, hC_nn⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (norm_nonneg _))).2 fun j ↦ ?_
    change |ftlClampedField v vMax w x₀ x j - ftlClampedField v vMax w x₀ y j| ≤ C * ‖x - y‖
    by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hj_eq : j = i.castSucc := Fin.ext (by simp [i])
      rw [hj_eq, ftlClampedField_castSucc hn hv hw hx₀ x i,
        ftlClampedField_castSucc hn hv hw hx₀ y i]
      let δ : ℝ := w i / M
      have hδ : 0 < δ := div_pos (hw i) hM
      let gx : ℝ := max (x i.succ - x i.castSucc) δ
      let gy : ℝ := max (y i.succ - y i.castSucc) δ
      have hgx : δ ≤ gx := le_max_right _ _
      have hgy : δ ≤ gy := le_max_right _ _
      have hgx_pos : 0 < gx := hδ.trans_le hgx
      have hgy_pos : 0 < gy := hδ.trans_le hgy
      have hrx_mem : w i / gx ∈ Set.Icc 0 M := by
        refine ⟨div_nonneg (hw i).le hgx_pos.le, ?_⟩
        rw [div_le_iff₀ hgx_pos]
        have h1 : w i = δ * M := (div_mul_cancel₀ (w i) hM.ne').symm
        nlinarith [hgx]
      have hry_mem : w i / gy ∈ Set.Icc 0 M := by
        refine ⟨div_nonneg (hw i).le hgy_pos.le, ?_⟩
        rw [div_le_iff₀ hgy_pos]
        have h1 : w i = δ * M := (div_mul_cancel₀ (w i) hM.ne').symm
        nlinarith [hgy]
      have hv_lip : |v (w i / gx) - v (w i / gy)| ≤ (Kv : ℝ) * |w i / gx - w i / gy| := by
        simpa only [Real.dist_eq] using hKv.dist_le_mul _ hrx_mem _ hry_mem
      have hdiv_eq : w i / gx - w i / gy = w i * (gy - gx) / (gx * gy) := by
        field_simp [hgx_pos.ne', hgy_pos.ne']
      have hdiv_le : |w i / gx - w i / gy| ≤ (w i / δ ^ 2) * |gx - gy| := by
        rw [hdiv_eq, abs_div, abs_mul, abs_of_pos (hw i), abs_of_pos (mul_pos hgx_pos hgy_pos),
          abs_sub_comm gy gx]
        have hsq : δ ^ 2 ≤ gx * gy := by
          rw [sq]
          exact mul_le_mul hgx hgy hδ.le hgx_pos.le
        have hnum_nn : 0 ≤ w i * |gx - gy| := mul_nonneg (hw i).le (abs_nonneg _)
        calc w i * |gx - gy| / (gx * gy)
            ≤ w i * |gx - gy| / δ ^ 2 := div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hδ) hsq
          _ = w i / δ ^ 2 * |gx - gy| := by ring
      have hgap_le : |gx - gy| ≤ 2 * ‖x - y‖ := by
        calc |gx - gy| ≤ |(x i.succ - x i.castSucc) - (y i.succ - y i.castSucc)| :=
              abs_max_sub_max_le _ _ _
          _ = |(x i.succ - y i.succ) - (x i.castSucc - y i.castSucc)| := by ring_nf
          _ ≤ |x i.succ - y i.succ| + |x i.castSucc - y i.castSucc| := abs_sub _ _
          _ ≤ ‖x - y‖ + ‖x - y‖ :=
              add_le_add (norm_le_pi_norm (x - y) i.succ) (norm_le_pi_norm (x - y) i.castSucc)
          _ = 2 * ‖x - y‖ := by ring
      have hsum_le : 2 * w i / δ ^ 2 ≤ ∑ k : Fin n, 2 * w k / (w k / M) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin n ↦ 2 * w k / (w k / M) ^ 2)
          (fun k _ ↦ div_nonneg (by linarith [hw k]) (sq_nonneg _)) (Finset.mem_univ i)
      have hwid_nn : 0 ≤ w i / δ ^ 2 := div_nonneg (hw i).le (sq_nonneg δ)
      have hterm_le : (Kv : ℝ) * (2 * w i / δ ^ 2) ≤ C := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_left hsum_le Kv.coe_nonneg
      calc |v (w i / gx) - v (w i / gy)|
          ≤ (Kv : ℝ) * |w i / gx - w i / gy| := hv_lip
        _ ≤ (Kv : ℝ) * ((w i / δ ^ 2) * |gx - gy|) :=
            mul_le_mul_of_nonneg_left hdiv_le Kv.coe_nonneg
        _ ≤ (Kv : ℝ) * ((w i / δ ^ 2) * (2 * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_le hwid_nn) Kv.coe_nonneg
        _ = (Kv : ℝ) * (2 * w i / δ ^ 2) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hterm_le (norm_nonneg _)
    · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by
        have hjlt : j.val < n + 1 := j.isLt
        have hjnot : ¬ j.val < n := hj
        exact Nat.eq_of_lt_succ_of_not_lt hjlt hjnot)
      rw [hj_eq, ftlClampedField_last, ftlClampedField_last, sub_self, abs_zero]
      exact mul_nonneg hC_nn (norm_nonneg _)
  · refine ⟨0, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [NNReal.coe_zero, zero_mul, dist_le_zero]
    ext j
    unfold ftlClampedField
    rw [dite_eq_right h, dite_eq_right h]

/-- Canonical global trajectory of the weighted Follow-the-Leader system, constructed as the
global flow (`TauCeti.flowOfLipschitz`) of the clamped globally Lipschitz vector field on
`Fin (n + 1) → ℝ`. -/
def ftlTraj {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ)
    (t : ℝ) : Fin (n + 1) → ℝ :=
  TauCeti.flowOfLipschitz (ftlClampedField v vMax w x₀)
    (exists_lipschitzWith_ftlClampedField v vMax w x₀).choose_spec t x₀

/-- Initial condition `ftlTraj v vMax w x₀ 0 = x₀`. -/
theorem ftlTraj_zero {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) :
    ftlTraj v vMax w x₀ 0 = x₀ := by
  unfold ftlTraj
  exact Flow.map_zero_apply _ x₀

private lemma hasDerivAt_ftlTraj_clamped {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (t : ℝ) :
    HasDerivAt (ftlTraj v vMax w x₀)
      (ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ t)) t := by
  unfold ftlTraj
  exact TauCeti.hasDerivAt_flowOfLipschitz
    (exists_lipschitzWith_ftlClampedField v vMax w x₀).choose_spec x₀ t

/-- Global time-continuity of `ftlTraj`. -/
theorem continuous_ftlTraj {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) :
    Continuous (ftlTraj v vMax w x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_ftlTraj_clamped v vMax w x₀ t).continuousAt

/-- Constant velocity `vMax` of the leader coordinate along `ftlTraj`. -/
theorem hasDerivAt_ftlTraj_leader {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ ftlTraj v vMax w x₀ τ ⟨n, Nat.lt_succ_self n⟩) vMax t := by
  have hd := (hasDerivAt_pi.mp (hasDerivAt_ftlTraj_clamped v vMax w x₀ t))
    ⟨n, Nat.lt_succ_self n⟩
  rwa [ftlClampedField_last] at hd

/-- Exact trajectory `x_n(t) = x₀ n + vMax * t` of the leader vehicle along `ftlTraj`. -/
theorem ftlTraj_leader_eq {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ)
    (t : ℝ) :
    ftlTraj v vMax w x₀ t ⟨n, Nat.lt_succ_self n⟩ = x₀ ⟨n, Nat.lt_succ_self n⟩ + vMax * t := by
  let g : ℝ → ℝ := fun τ ↦ ftlTraj v vMax w x₀ τ ⟨n, Nat.lt_succ_self n⟩ - vMax * τ
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ ↦ by
    have h1 : HasDerivAt (fun τ ↦ ftlTraj v vMax w x₀ τ ⟨n, Nat.lt_succ_self n⟩) vMax τ :=
      hasDerivAt_ftlTraj_leader v vMax w x₀ τ
    have h2 : HasDerivAt (fun τ : ℝ ↦ vMax * τ) vMax τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul vMax
    exact (h1.fun_sub h2).congr_deriv (sub_self vMax)
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv (fun _ ↦ le_rfl)
  have hanti : Antitone g := fun a b hab ↦ by
    have hm : Monotone (-g) := monotone_of_hasDerivAt_nonneg (fun τ ↦ (hg_deriv τ).neg)
      (fun _ ↦ by simp)
    have hneg : -g a ≤ -g b := hm hab
    linarith
  have heq : g t = g 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (hanti ht) (hmono ht)
    · exact le_antisymm (hmono ht) (hanti ht)
  dsimp only [g] at heq
  rw [ftlTraj_zero, mul_zero, sub_zero] at heq
  linarith

private lemma ftlClampedField_bounds {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    v (ftlMaxInitialDensity hn w x₀) ≤ ftlClampedField v vMax w x₀ x j ∧
      ftlClampedField v vMax w x₀ x j ≤ vMax := by
  let M : ℝ := ftlMaxInitialDensity hn w x₀
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val, hj⟩
    have hj_eq : j = i.castSucc := Fin.ext (by simp [i])
    rw [hj_eq, ftlClampedField_castSucc hn hv hw hx₀ x i]
    let g : ℝ := max (x i.succ - x i.castSucc) (w i / M)
    have hg_ge : w i / M ≤ g := le_max_right _ _
    have hg_pos : 0 < g := (div_pos (hw i) hM).trans_le hg_ge
    have hrho_nn : 0 ≤ w i / g := div_nonneg (hw i).le hg_pos.le
    have hrho_le : w i / g ≤ M := by
      rw [div_le_iff₀ hg_pos]
      have h1 : w i = (w i / M) * M := (div_mul_cancel₀ (w i) hM.ne').symm
      nlinarith [hg_ge]
    exact ⟨hv.antitoneOn hrho_nn hM.le hrho_le, hv.le_vMax hrho_nn⟩
  · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by
      have hjlt : j.val < n + 1 := j.isLt
      have hjnot : ¬ j.val < n := hj
      exact Nat.eq_of_lt_succ_of_not_lt hjlt hjnot)
    rw [hj_eq, ftlClampedField_last]
    exact ⟨hv.le_vMax hM.le, le_rfl⟩

/-- Discrete maximum principle along `ftlTraj`: spacing bounds `w_i / M ≤ x_{i+1}(t) - x_i(t) ≤
(x_n(0) - x_0(0)) + (vMax - v M) * t` for all `t ≥ 0`. -/
theorem ftlTraj_discrete_max_principle {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    let M := ftlMaxInitialDensity hn w x₀
    w i / M ≤ ftlTraj v vMax w x₀ t i.succ - ftlTraj v vMax w x₀ t i.castSucc ∧
      ftlTraj v vMax w x₀ t i.succ - ftlTraj v vMax w x₀ t i.castSucc ≤
        x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0 + (vMax - v M) * t := by
  intro M
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  have hlower : ∀ j : Fin n, w j / M ≤
      ftlTraj v vMax w x₀ t j.succ - ftlTraj v vMax w x₀ t j.castSucc := by
    intro j
    let f : ℝ → ℝ := fun τ ↦ ftlTraj v vMax w x₀ τ j.succ - ftlTraj v vMax w x₀ τ j.castSucc
    let f' : ℝ → ℝ := fun τ ↦
      ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) j.succ -
        ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) j.castSucc
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      (((continuous_apply j.succ).comp (continuous_ftlTraj v vMax w x₀)).sub
        ((continuous_apply j.castSucc).comp (continuous_ftlTraj v vMax w x₀))).continuousOn
    have hf_deriv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt f (f' τ) τ := fun τ _ ↦ by
      have hpi := hasDerivAt_pi.mp (hasDerivAt_ftlTraj_clamped v vMax w x₀ τ)
      exact (hpi j.succ).sub (hpi j.castSucc)
    have hf_0 : w j / M ≤ f 0 := by
      dsimp only [f]
      rw [ftlTraj_zero]
      exact div_ftlMaxInitialDensity_le hn (hw j) hx₀
    have hf_ge : ∀ τ ∈ Set.Ioo 0 t, f τ < w j / M → 0 ≤ f' τ := fun τ _ hlt ↦ by
      dsimp only [f] at hlt
      have hclamp : max (ftlTraj v vMax w x₀ τ j.succ - ftlTraj v vMax w x₀ τ j.castSucc)
          (w j / M) = w j / M := max_eq_right hlt.le
      have h_rhs : ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) j.castSucc = v M := by
        rw [ftlClampedField_castSucc hn hv hw hx₀ _ j, hclamp, div_div_cancel₀ (hw j).ne']
      have hnext := (ftlClampedField_bounds hn hv hw hx₀ (ftlTraj v vMax w x₀ τ) j.succ).1
      dsimp only [f']
      linarith
    exact lower_barrier_of_deriv_nonneg_of_lt hf_cont hf_deriv hf_0 hf_ge t ⟨ht, le_rfl⟩
  refine ⟨hlower i, ?_⟩
  have hstrict : StrictMono (ftlTraj v vMax w x₀ t) := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have hj_pos : 0 < w j / M := div_pos (hw j) hM
    linarith [hlower j]
  have hmono := hstrict.monotone
  have h0_le : ftlTraj v vMax w x₀ t 0 ≤ ftlTraj v vMax w x₀ t i.castSucc :=
    hmono (Fin.zero_le i.castSucc)
  have hsucc_le : ftlTraj v vMax w x₀ t i.succ ≤
      ftlTraj v vMax w x₀ t ⟨n, Nat.lt_succ_self n⟩ :=
    hmono (Nat.le_of_lt_succ i.succ.isLt)
  have hx0_lower : x₀ 0 + v M * t ≤ ftlTraj v vMax w x₀ t 0 := by
    let g : ℝ → ℝ := fun τ ↦ ftlTraj v vMax w x₀ τ 0 - v M * τ
    have hg_deriv : ∀ τ : ℝ, HasDerivAt g
        (ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) 0 - v M) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun s ↦ ftlTraj v vMax w x₀ s 0)
          (ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) 0) τ :=
        (hasDerivAt_pi.mp (hasDerivAt_ftlTraj_clamped v vMax w x₀ τ)) 0
      have h2 : HasDerivAt (fun s : ℝ ↦ v M * s) (v M) τ := by
        simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (v M)
      exact h1.fun_sub h2
    have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv fun τ ↦ by
      have hb := (ftlClampedField_bounds hn hv hw hx₀ (ftlTraj v vMax w x₀ τ) 0).1
      exact sub_nonneg.mpr hb
    have h0t := hg_mono ht
    dsimp only [g] at h0t
    rw [ftlTraj_zero, mul_zero, sub_zero] at h0t
    linarith
  have hlead := ftlTraj_leader_eq v vMax w x₀ t
  linarith

/-- Lower bound `x₀ 0 + v M * t ≤ ftlTraj v vMax w x₀ t 0` for the last follower. -/
theorem ftlTraj_zero_ge {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) :
    x₀ 0 + v (ftlMaxInitialDensity hn w x₀) * t ≤ ftlTraj v vMax w x₀ t 0 := by
  let M : ℝ := ftlMaxInitialDensity hn w x₀
  let g : ℝ → ℝ := fun τ ↦ ftlTraj v vMax w x₀ τ 0 - v M * τ
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g
      (ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) 0 - v M) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun s ↦ ftlTraj v vMax w x₀ s 0)
        (ftlClampedField v vMax w x₀ (ftlTraj v vMax w x₀ τ) 0) τ :=
      (hasDerivAt_pi.mp (hasDerivAt_ftlTraj_clamped v vMax w x₀ τ)) 0
    have h2 : HasDerivAt (fun s : ℝ ↦ v M * s) (v M) τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (v M)
    exact h1.fun_sub h2
  have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv fun τ ↦
    sub_nonneg.mpr (ftlClampedField_bounds hn hv hw hx₀ (ftlTraj v vMax w x₀ τ) 0).1
  have h0t := hg_mono ht
  dsimp only [g] at h0t
  rw [ftlTraj_zero, mul_zero, sub_zero] at h0t
  linarith

/-- Preservation of strict particle ordering along `ftlTraj` for all `t ≥ 0`. -/
theorem strictMono_ftlTraj {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) :
    StrictMono (ftlTraj v vMax w x₀ t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a b hab
    omega
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    have hpos : 0 < w i / ftlMaxInitialDensity hn w x₀ :=
      div_pos (hw i) (ftlMaxInitialDensity_pos hn hw hx₀)
    linarith [(ftlTraj_discrete_max_principle hn hv hw hx₀ ht i).1]

/-- Follower ODE derivative along `ftlTraj` for all `t ≥ 0` and `i : Fin n`. -/
theorem hasDerivAt_ftlTraj_follower {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j)
    (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    HasDerivAt (fun τ ↦ ftlTraj v vMax w x₀ τ i.castSucc)
      (v (w i / (ftlTraj v vMax w x₀ t i.succ - ftlTraj v vMax w x₀ t i.castSucc))) t := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hd := (hasDerivAt_pi.mp (hasDerivAt_ftlTraj_clamped v vMax w x₀ t)) i.castSucc
  have hmax : max (ftlTraj v vMax w x₀ t i.succ - ftlTraj v vMax w x₀ t i.castSucc)
      (w i / ftlMaxInitialDensity hn w x₀) =
      ftlTraj v vMax w x₀ t i.succ - ftlTraj v vMax w x₀ t i.castSucc :=
    max_eq_left (ftlTraj_discrete_max_principle hn hv hw hx₀ ht i).1
  rwa [ftlClampedField_castSucc hn hv hw hx₀ _ i, hmax] at hd

/-- `ftlTraj v vMax w x₀` solves the global weighted Follow-the-Leader ODE on `[0, ∞)`. -/
theorem isFtLSolutionGlobal_ftlTraj {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) :
    IsFtLSolutionGlobal v vMax w x₀ (ftlTraj v vMax w x₀) :=
  ⟨(continuous_ftlTraj v vMax w x₀).continuousOn, ftlTraj_zero v vMax w x₀,
    fun _ ht ↦ strictMono_ftlTraj hv hw hx₀ ht,
    fun t ht ↦ ⟨hasDerivAt_ftlTraj_leader v vMax w x₀ t,
      fun i ↦ hasDerivAt_ftlTraj_follower hv hw hx₀ (le_of_lt ht) i⟩⟩

/-- `ftlTraj v vMax w x₀` solves the weighted Follow-the-Leader ODE on `[0, T]`. -/
theorem isFtLSolutionOn_ftlTraj {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) (T : ℝ) :
    IsFtLSolutionOn v vMax w x₀ T (ftlTraj v vMax w x₀) :=
  (isFtLSolutionGlobal_ftlTraj hv hw hx₀).isFtLSolutionOn T

/-- Finite-horizon uniqueness: any `IsFtLSolutionOn` on `[0, T]` agrees with `ftlTraj`. -/
theorem eq_ftlTraj_of_isFtLSolutionOn {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {T : ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (hx : IsFtLSolutionOn v vMax w x₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t = ftlTraj v vMax w x₀ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro t ht
    ext k
    have hk : k = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    rw [hk, hx.leader_eq ht, ftlTraj_leader_eq]
  · intro t ht
    have hT : 0 ≤ T := ht.1.trans ht.2
    obtain ⟨K, hK⟩ := exists_lipschitzWith_ftlClampedField v vMax w x₀
    have hlow := isFtLSolutionOn_lower_bound hn hv hw hx₀ hx
    have hdiff_cont : ContinuousOn (fun τ ↦ x τ - ftlTraj v vMax w x₀ τ) (Set.Icc 0 T) :=
      hx.1.sub (continuous_ftlTraj v vMax w x₀).continuousOn
    have hderiv_x : ∀ τ ∈ Set.Ioo 0 T,
        HasDerivAt x (ftlClampedField v vMax w x₀ (x τ)) τ := fun τ hτ ↦ by
      have hder := hx.2.2.2 τ ⟨hτ.1, hτ.2.le⟩
      refine hasDerivAt_pi.mpr fun j ↦ ?_
      by_cases hj : j.val < n
      · let i : Fin n := ⟨j.val, hj⟩
        have hj_eq : j = i.castSucc := Fin.ext (by simp [i])
        have hmax : max (x τ i.succ - x τ i.castSucc)
            (w i / ftlMaxInitialDensity hn w x₀) = x τ i.succ - x τ i.castSucc :=
          max_eq_left (hlow i τ (Set.Ioo_subset_Icc_self hτ))
        rw [hj_eq, ftlClampedField_castSucc hn hv hw hx₀ _ i, hmax]
        exact hder.2 i
      · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by
          have hjlt : j.val < n + 1 := j.isLt
          have hjnot : ¬ j.val < n := hj
          exact Nat.eq_of_lt_succ_of_not_lt hjlt hjnot)
        rw [hj_eq, ftlClampedField_last]
        exact hder.1
    have hgronwall := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := T) (t₀ := 0)
      (δ := 0) (K := (K : ℝ)) (ε := 0) ⟨le_rfl, hT⟩ hdiff_cont
      (fun τ hτ ↦ (hderiv_x τ hτ).sub (hasDerivAt_ftlTraj_clamped v vMax w x₀ τ))
      (by simp [hx.2.1, ftlTraj_zero])
      (fun τ _ ↦ by
        rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
        exact hK.dist_le_mul _ _)
      t ht
    rw [gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hgronwall
    exact hgronwall

/-- Global uniqueness: any `IsFtLSolutionGlobal` coincides with `ftlTraj` for all `t ≥ 0`. -/
theorem eq_ftlTraj_of_isFtLSolutionGlobal {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (hx : IsFtLSolutionGlobal v vMax w x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = ftlTraj v vMax w x₀ t :=
  eq_ftlTraj_of_isFtLSolutionOn hv hw hx₀ (hx.isFtLSolutionOn t) t ⟨ht, le_rfl⟩

end GlobalFlow

/-! ### 5. Discrete and Eulerian Traffic Densities -/

section Densities

/-- Discrete traffic density `ρ_i = w_i / (x_{i+1} - x_i)` on cell `i`. -/
@[expose]
def ftlDiscreteDensity {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  w i / (x i.succ - x i.castSucc)

/-- Definitional formula for `ftlDiscreteDensity`. -/
theorem ftlDiscreteDensity_def {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    ftlDiscreteDensity w x i = w i / (x i.succ - x i.castSucc) := rfl

@[simp, grind =]
theorem ftlDiscreteDensity_apply {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    ftlDiscreteDensity w x i = w i / (x i.succ - x i.castSucc) := rfl

/-- Positivity of `ftlDiscreteDensity` for positive weights and strictly ordered positions. -/
theorem ftlDiscreteDensity_pos {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ} {i : Fin n}
    (hwi : 0 < w i) (hgap : x i.castSucc < x i.succ) :
    0 < ftlDiscreteDensity w x i :=
  div_pos hwi (sub_pos.mpr hgap)

/-- Positivity of discrete densities along `ftlTraj` for all `t ≥ 0`. -/
theorem ftlDiscreteDensity_ftlTraj_pos {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j)
    (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    0 < ftlDiscreteDensity w (ftlTraj v vMax w x₀ t) i :=
  ftlDiscreteDensity_pos (hw i) (strictMono_ftlTraj hv hw hx₀ ht i.castSucc_lt_succ)

/-- Discrete maximum principle bound `ρ_i(t) ≤ M` for cell densities along `ftlTraj`. -/
theorem ftlDiscreteDensity_le_ftlMaxInitialDensity {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ}
    {vMax : ℝ} {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j) (hx₀ : StrictMono x₀)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ftlDiscreteDensity w (ftlTraj v vMax w x₀ t) i ≤ ftlMaxInitialDensity hn w x₀ := by
  let M : ℝ := ftlMaxInitialDensity hn w x₀
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  have hlow := (ftlTraj_discrete_max_principle hn hv hw hx₀ ht i).1
  have hgap : 0 < ftlTraj v vMax w x₀ t i.succ - ftlTraj v vMax w x₀ t i.castSucc :=
    (div_pos (hw i) hM).trans_le hlow
  rw [ftlDiscreteDensity_apply, div_le_iff₀ hgap]
  have := (div_le_iff₀ hM).mp hlow
  linarith

private lemma hasDerivAt_ftlDiscreteDensity_aux {n : ℕ} {w : Fin n → ℝ}
    {x : ℝ → Fin (n + 1) → ℝ} {t vi vsucc : ℝ} {i : Fin n}
    (hwi : w i ≠ 0) (hgap : x t i.succ - x t i.castSucc ≠ 0)
    (hdi : HasDerivAt (fun τ ↦ x τ i.castSucc) vi t)
    (hdsucc : HasDerivAt (fun τ ↦ x τ i.succ) vsucc t) :
    HasDerivAt (fun τ ↦ ftlDiscreteDensity w (x τ) i)
      (-(ftlDiscreteDensity w (x t) i) ^ 2 / w i * (vsucc - vi)) t := by
  have hd_gap : HasDerivAt (fun τ ↦ x τ i.succ - x τ i.castSucc) (vsucc - vi) t :=
    hdsucc.sub hdi
  have hd_inv : HasDerivAt (fun τ ↦ (x τ i.succ - x τ i.castSucc)⁻¹)
      (-(vsucc - vi) / (x t i.succ - x t i.castSucc) ^ 2) t :=
    hd_gap.inv hgap
  have hd_mul := hd_inv.const_mul (w i)
  refine (hd_mul.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simp [ftlDiscreteDensity_apply, div_eq_mul_inv]
  · simp only [ftlDiscreteDensity_apply]
    field_simp [hwi, hgap]

/-- Coupled ODE for discrete densities: `dρ_i/dt = -(ρ_i^2 / w_i) * (v(ρ_{i+1}) - v(ρ_i))` with
boundary speed `vMax` at `i = n - 1`. -/
theorem hasDerivAt_ftlDiscreteDensity {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j)
    (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    let x := ftlTraj v vMax w x₀
    let vNext := if h : i.val + 1 < n then
      v (ftlDiscreteDensity w (x t) ⟨i.val + 1, h⟩) else vMax
    HasDerivAt (fun τ ↦ ftlDiscreteDensity w (x τ) i)
      (-(ftlDiscreteDensity w (x t) i) ^ 2 / w i *
        (vNext - v (ftlDiscreteDensity w (x t) i))) t := by
  intro x vNext
  have hgap : x t i.succ - x t i.castSucc ≠ 0 :=
    (sub_pos.mpr (strictMono_ftlTraj hv hw hx₀ ht i.castSucc_lt_succ)).ne'
  have hdi : HasDerivAt (fun τ ↦ x τ i.castSucc) (v (ftlDiscreteDensity w (x t) i)) t :=
    hasDerivAt_ftlTraj_follower hv hw hx₀ ht i
  have hdsucc : HasDerivAt (fun τ ↦ x τ i.succ) vNext t := by
    by_cases hlt : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hlt⟩
      have hisucc : i.succ = j.castSucc := Fin.ext (by simp [j])
      have hvnext : vNext = v (ftlDiscreteDensity w (x t) j) := dite_eq_left hlt
      rw [hvnext, hisucc]
      exact hasDerivAt_ftlTraj_follower hv hw hx₀ ht j
    · have hisucc : i.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by
        have hi := i.isLt
        dsimp only [Fin.val_succ]
        omega)
      have hvnext : vNext = vMax := dite_eq_right hlt
      rw [hvnext, hisucc]
      exact hasDerivAt_ftlTraj_leader v vMax w x₀ t
  exact hasDerivAt_ftlDiscreteDensity_aux (hw i).ne' hgap hdi hdsucc

/-- Piecewise-constant Eulerian discrete density associated to particle positions `x` and
cell weights `w`. -/
@[expose]
def ftlEulerianDensity {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin n, if z ∈ Set.Ico (x i.castSucc) (x i.succ) then ftlDiscreteDensity w x i else 0

/-- Definitional formula for `ftlEulerianDensity`. -/
theorem ftlEulerianDensity_def {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (z : ℝ) :
    ftlEulerianDensity w x z =
      ∑ i : Fin n,
        if z ∈ Set.Ico (x i.castSucc) (x i.succ) then ftlDiscreteDensity w x i else 0 := rfl

@[simp, grind =]
theorem ftlEulerianDensity_apply {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (z : ℝ) :
    ftlEulerianDensity w x z =
      ∑ i : Fin n,
        if z ∈ Set.Ico (x i.castSucc) (x i.succ) then ftlDiscreteDensity w x i else 0 := rfl

/-- Evaluation of `ftlEulerianDensity` inside cell `[x i, x (i + 1))`. -/
theorem ftlEulerianDensity_eq_of_mem_Ico {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {i : Fin n} {z : ℝ} (hz : z ∈ Set.Ico (x i.castSucc) (x i.succ)) :
    ftlEulerianDensity w x z = ftlDiscreteDensity w x i := by
  rw [ftlEulerianDensity_def, Finset.sum_eq_single i]
  · rw [ite_eq_left hz]
  · intro j _ hji
    refine ite_eq_right fun hzj ↦ hji ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exfalso
      have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      linarith [hz.1, hzj.2, hx hle]
    · rfl
    · exfalso
      have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      linarith [hz.2, hzj.1, hx hle]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Vanishing of `ftlEulerianDensity` outside `[x 0, x n)`. -/
theorem ftlEulerianDensity_eq_zero_of_notMem_Ico {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {z : ℝ} (hz : z ∉ Set.Ico (x 0) (x ⟨n, Nat.lt_succ_self n⟩)) :
    ftlEulerianDensity w x z = 0 := by
  rw [ftlEulerianDensity_def]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hzi ↦ ?_
  exfalso
  apply hz
  exact ⟨(hx (Fin.zero_le i.castSucc)).trans hzi.1,
    hzi.2.trans_le (hx (Nat.le_of_lt_succ i.succ.isLt))⟩

/-- Pointwise nonnegativity of `ftlEulerianDensity`. -/
theorem ftlEulerianDensity_nonneg {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : Monotone x) (z : ℝ) :
    0 ≤ ftlEulerianDensity w x z := by
  rw [ftlEulerianDensity_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with hzi
  · exact div_nonneg (hw i) (sub_nonneg.mpr (hx i.castSucc_lt_succ.le))
  · exact le_rfl

/-- Strict positivity of `ftlEulerianDensity` inside `[x 0, x n)`. -/
theorem ftlEulerianDensity_pos_of_mem_Ico {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hx : StrictMono x) {z : ℝ}
    (hz : z ∈ Set.Ico (x 0) (x ⟨n, Nat.lt_succ_self n⟩)) :
    0 < ftlEulerianDensity w x z := by
  by_cases hex : ∃ i : Fin n, z ∈ Set.Ico (x i.castSucc) (x i.succ)
  · rcases hex with ⟨i, hi⟩
    rw [ftlEulerianDensity_eq_of_mem_Ico hx.monotone hi]
    exact ftlDiscreteDensity_pos (hw i) (hx i.castSucc_lt_succ)
  · exfalso
    push Not at hex
    have hle : ∀ k : Fin (n + 1), x k ≤ z := by
      intro k
      induction k using Fin.induction with
      | zero => exact hz.1
      | succ i ih =>
        by_contra! hlt
        exact hex i ⟨ih, hlt⟩
    exact (hle ⟨n, Nat.lt_succ_self n⟩).not_gt hz.2

/-- Upper bound `ftlEulerianDensity w x z ≤ M` from cellwise bounds `ftlDiscreteDensity w x i ≤ M`.
-/
theorem ftlEulerianDensity_le_of_le {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hx : Monotone x) (hbound : ∀ i : Fin n, ftlDiscreteDensity w x i ≤ M)
    (z : ℝ) :
    ftlEulerianDensity w x z ≤ M := by
  by_cases hex : ∃ i : Fin n, z ∈ Set.Ico (x i.castSucc) (x i.succ)
  · rcases hex with ⟨i, hi⟩
    rw [ftlEulerianDensity_eq_of_mem_Ico hx hi]
    exact hbound i
  · push Not at hex
    rw [ftlEulerianDensity_def, Finset.sum_eq_zero]
    · exact hM
    · intro i _
      exact ite_eq_right (hex i)

/-- Global `L^∞` upper bound `ftlEulerianDensity ≤ M` along `ftlTraj`. -/
theorem ftlEulerianDensity_ftlTraj_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j) (hx₀ : StrictMono x₀)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z ≤ ftlMaxInitialDensity hn w x₀ :=
  ftlEulerianDensity_le_of_le (ftlMaxInitialDensity_pos hn hw hx₀).le
    (strictMono_ftlTraj hv hw hx₀ ht).monotone
    (fun i ↦ ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ ht i) z

/-- Finite-propagation support containment `[x₀ 0 + v M * t, x₀ n + vMax * t]` for
`ftlEulerianDensity` along `ftlTraj`. -/
theorem ftlEulerianDensity_ftlTraj_eq_zero_of_notMem_Icc {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ}
    {vMax : ℝ} {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {t : ℝ} (ht : 0 ≤ t) {z : ℝ}
    (hz : z ∉ Set.Icc (x₀ 0 + v (ftlMaxInitialDensity hn w x₀) * t)
      (x₀ ⟨n, Nat.lt_succ_self n⟩ + vMax * t)) :
    ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z = 0 := by
  refine ftlEulerianDensity_eq_zero_of_notMem_Ico (strictMono_ftlTraj hv hw hx₀ ht).monotone ?_
  intro hmem
  apply hz
  exact ⟨(ftlTraj_zero_ge hn hv hw hx₀ ht).trans hmem.1,
    hmem.2.le.trans_eq (ftlTraj_leader_eq v vMax w x₀ t)⟩

/-- Compact support of `ftlEulerianDensity`. -/
theorem hasCompactSupport_ftlEulerianDensity {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    HasCompactSupport (ftlEulerianDensity w x) := by
  let R : ℝ := ∑ k : Fin (n + 1), |x k|
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro z hz
  by_contra hnot
  apply hz
  rw [ftlEulerianDensity_def]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hzi ↦ hnot ?_
  have h1 : |x i.castSucc| ≤ R :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i.castSucc)
  have h2 : |x i.succ| ≤ R :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i.succ)
  exact ⟨by linarith [(abs_le.mp h1).1, hzi.1], by linarith [(abs_le.mp h2).2, hzi.2]⟩

private lemma ftlCell_eq_indicator {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    (fun z ↦ if z ∈ Set.Ico (x i.castSucc) (x i.succ) then ftlDiscreteDensity w x i else 0) =
      (Set.Ico (x i.castSucc) (x i.succ)).indicator fun _ ↦ ftlDiscreteDensity w x i := by
  ext z
  simp [Set.indicator_apply]

/-- Lebesgue integrability of `ftlEulerianDensity`. -/
theorem integrable_ftlEulerianDensity {n : ℕ} (w : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    Integrable (ftlEulerianDensity w x) volume := by
  have hdef : ftlEulerianDensity w x =
      ∑ i : Fin n, (Set.Ico (x i.castSucc) (x i.succ)).indicator
        (fun _ ↦ ftlDiscreteDensity w x i) := by
    ext z
    simp [Set.indicator_apply]
  rw [hdef]
  refine integrable_finsetSum' _ fun i _ ↦ ?_
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := measure_Ico_lt_top.ne)

/-- Total mass identity `∫ z, ftlEulerianDensity w x z = ∑ i, w i` for strictly ordered `x`. -/
theorem integral_ftlEulerianDensity_eq_sum {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) :
    ∫ z, ftlEulerianDensity w x z = ∑ i : Fin n, w i := by
  have hterm : ∀ i : Fin n,
      Integrable (fun z ↦ if z ∈ Set.Ico (x i.castSucc) (x i.succ) then
        ftlDiscreteDensity w x i else 0) volume := fun i ↦ by
    rw [ftlCell_eq_indicator, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hsum : ∫ z, ftlEulerianDensity w x z =
      ∑ i : Fin n, ∫ z, (if z ∈ Set.Ico (x i.castSucc) (x i.succ) then
        ftlDiscreteDensity w x i else 0) := by
    simpa only [ftlEulerianDensity_def] using
      integral_finsetSum Finset.univ fun i _ ↦ hterm i
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ftlCell_eq_indicator, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico]
  have hgap : 0 < x i.succ - x i.castSucc := sub_pos.mpr (hx i.castSucc_lt_succ)
  rw [max_eq_left hgap.le, smul_eq_mul, ftlDiscreteDensity_apply]
  exact mul_div_cancel₀ _ hgap.ne'

/-- Total mass conservation along `ftlTraj` for all `t ≥ 0`. -/
theorem integral_ftlEulerianDensity_ftlTraj_eq_sum {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z = ∑ i : Fin n, w i :=
  integral_ftlEulerianDensity_eq_sum (strictMono_ftlTraj hv hw hx₀ ht)

end Densities

/-! ### 6. Concrete Active and Negative Witnesses -/

section Witnesses

/-- Affine decreasing velocity `r ↦ 1 - r` is a valid FtL velocity with `vMax = 1`. -/
theorem isFtLVelocity_one_sub : IsFtLVelocity (fun r : ℝ ↦ 1 - r) 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · exact (contDiff_const.sub contDiff_id).contDiffOn
  · intro a _ b _ hab
    linarith

/-- Negative witness: `r ↦ r` is not antitone on `[0, ∞)`, hence not an FtL velocity. -/
theorem not_isFtLVelocity_id : ¬ IsFtLVelocity id 0 := by
  intro h
  have hle : (1 : ℝ) ≤ 0 := h.antitoneOn (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Active non-degenerate witness (`n = 2`, non-uniform weights `![1, 2]`, non-uniform initial
headways `![0, 1, 4]`, affine decreasing velocity `r ↦ 1 - r`): verifies `ftlMaxInitialDensity = 1`,
the discrete maximum principle bounds for all `t ≥ 0`, and mass conservation `= 3`. -/
theorem ftlTraj_discrete_max_principle_witness {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    let v : ℝ → ℝ := fun r ↦ 1 - r
    let w : Fin 2 → ℝ := ![1, 2]
    let x₀ : Fin 3 → ℝ := ![0, 1, 4]
    ftlMaxInitialDensity (n := 2) (by decide) w x₀ = 1 ∧
      w i ≤ ftlTraj v 1 w x₀ t i.succ - ftlTraj v 1 w x₀ t i.castSucc ∧
      ftlTraj v 1 w x₀ t i.succ - ftlTraj v 1 w x₀ t i.castSucc ≤ 4 + t ∧
      ∫ z, ftlEulerianDensity w (ftlTraj v 1 w x₀ t) z = 3 := by
  intro v w x₀
  have hw : ∀ j : Fin 2, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hx₀ : StrictMono x₀ := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> norm_num [x₀]
  have hM : ftlMaxInitialDensity (n := 2) (by decide) w x₀ = 1 := by
    rw [ftlMaxInitialDensity_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> norm_num [w, x₀]
    · have := Finset.le_sup'
        (fun j : Fin 2 ↦ w j / (x₀ j.succ - x₀ j.castSucc))
        (Finset.mem_univ (0 : Fin 2))
      simpa [w, x₀] using this
  have hdmp := ftlTraj_discrete_max_principle (n := 2) (by decide) isFtLVelocity_one_sub hw hx₀ ht i
  dsimp only at hdmp
  rw [hM, div_one] at hdmp
  have hupper : x₀ ⟨2, Nat.lt_succ_self 2⟩ - x₀ 0 + (1 - v 1) * t = 4 + t := by
    simp [x₀, v]
  rw [hupper] at hdmp
  have hmass : ∫ z, ftlEulerianDensity w (ftlTraj v 1 w x₀ t) z = 3 := by
    rw [integral_ftlEulerianDensity_ftlTraj_eq_sum isFtLVelocity_one_sub hw hx₀ ht]
    norm_num [w, Fin.sum_univ_two]
  exact ⟨hM, hdmp.1, hdmp.2, hmass⟩

end Witnesses

end FollowTheLeader
