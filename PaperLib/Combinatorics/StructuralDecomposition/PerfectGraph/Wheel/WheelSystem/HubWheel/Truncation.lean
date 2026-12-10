/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import Mathlib.Tactic.TypeStar

/-!
# Truncated wheel systems

Let `x₀, …, x_{t+1}` be a wheel system with hub `Y`. For `1 ≤ r ≤ t`, the sequence `x₀, …, x_r,
x_{t+1}` is a wheel system exactly when `x_{t+1}` has a neighbour in `A_r` and is not
`X_r`-complete, and then `Y` is a hub for it. For `r = t` this always holds. This file proves these
facts for the proof of the hub theorem.

## Main results

* `isWheelSystem_of_agrees`: the truncation is a wheel system
* `isHubForWheelSystem_of_agrees`: and `Y` is a hub for it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Truncation does not change `Xᵢ` or `Aᵢ` below the truncation point -/

omit [Fintype V] [DecidableEq V] in
/-- If `x'` agrees with `x` up to `r`, then `X'ᵢ = Xᵢ` for every `i ≤ r`. -/
theorem wheelSystemX_agrees {x x' : ℕ → V} {r i : ℕ} (hagree : ∀ j ≤ r, x' j = x j)
    (hi : i ≤ r) : wheelSystemX x' i = wheelSystemX x i := by
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, hagree j (hj.trans hi)⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (hagree j (hj.trans hi)).symm⟩

omit [DecidableEq V] [Fintype V] in
/-- If `x'` agrees with `x` up to `r`, then `A'ᵢ = Aᵢ` for every `i ≤ r`. -/
theorem wheelSystemA_agrees [Finite V] (G : SimpleGraph V) (z : V) (A₀ : Set V) {x x' : ℕ → V}
    {r i : ℕ}
    (hagree : ∀ j ≤ r, x' j = x j) (hi : i ≤ r) :
    wheelSystemA G z A₀ x' i = wheelSystemA G z A₀ x i := by
  classical
  have := Fintype.ofFinite V
  unfold wheelSystemA
  rw [wheelSystemX_agrees hagree hi]

/-! ## `r = t` always satisfies the condition the minimal `r` is chosen for -/

omit [Fintype V] [DecidableEq V] in
/-- If `x₀, …, x_{t+1}` is a wheel system with `t ≥ 1`, then `x_{t+1}` has a neighbour in `A_t` and
is not `X_t`-complete. -/
theorem adj_and_not_complete_last_term {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 1 ≤ t) :
    (∃ a ∈ wheelSystemA G z A₀ x t, G.Adj (x (t + 1)) a) ∧
      ¬ VertexComplete G (x (t + 1)) (wheelSystemX x t) := by
  obtain ⟨-, -, -, -, hcond2, hcond3, -⟩ := hws
  constructor
  · obtain ⟨B, hB0, hBc, ⟨b, hb, hab⟩, hBz, hBX⟩ := hcond2 (t + 1) (by omega) le_rfl
    refine ⟨b, ⟨B, ⟨hB0, hBc, hBz, ?_⟩, hb⟩, hab⟩
    simpa using hBX
  · simpa using hcond3 (t + 1) (by omega) le_rfl

/-! ## The truncated-and-extended sequence is a wheel system -/

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_{t+1}` be a wheel system, let `1 ≤ r ≤ t`, and let `x'` agree with `x` up to `r`
with `x'_{r+1} = x_{t+1}`. If `x_{t+1}` has a neighbour in `A_r` and is not `X_r`-complete, then
`x'₀, …, x'_{r+1}` is a wheel system. -/
theorem isWheelSystem_of_agrees [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x x' : ℕ → V}
    {t r : ℕ} (hws : IsWheelSystem G z A₀ x (t + 1)) (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (hagree : ∀ j ≤ r, x' j = x j) (htop : x' (r + 1) = x (t + 1))
    (hnb : ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (t + 1)) a)
    (hnc : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x r)) :
    IsWheelSystem G z A₀ x' (r + 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hdist, hnot, hcond1, hcond2, hcond3, hadjz⟩ := hws
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- distinctness
    intro j hj k hk hjk
    by_cases hjr : j ≤ r <;> by_cases hkr : k ≤ r
    · rw [hagree j hjr, hagree k hkr] at hjk
      exact hdist j (by omega) k (by omega) hjk
    · have hk' : k = r + 1 := by omega
      subst hk'
      rw [hagree j hjr, htop] at hjk
      have := hdist j (by omega) (t + 1) le_rfl hjk
      omega
    · have hj' : j = r + 1 := by omega
      subst hj'
      rw [hagree k hkr, htop] at hjk
      have := hdist (t + 1) le_rfl k (by omega) hjk
      omega
    · omega
  · -- outside `A₀ ∪ {z}`
    intro j hj
    by_cases hjr : j ≤ r
    · rw [hagree j hjr]; exact hnot j (by omega)
    · have hj' : j = r + 1 := by omega
      subst hj'
      rw [htop]; exact hnot (t + 1) le_rfl
  · -- condition 1 involves only `x₀, x₁`
    rw [hagree 0 (by omega), hagree 1 hr1]
    exact hcond1
  · -- condition 2
    intro i h2 hi
    by_cases hir : i ≤ r
    · obtain ⟨B, hB0, hBc, ⟨b, hb, hab⟩, hBz, hBX⟩ := hcond2 i h2 (by omega)
      refine ⟨B, hB0, hBc, ⟨b, hb, ?_⟩, hBz, ?_⟩
      · rw [hagree i hir]; exact hab
      · intro v hv
        rw [wheelSystemX_agrees hagree (show i - 1 ≤ r by omega)]
        exact hBX v hv
    · have hi' : i = r + 1 := by omega
      subst hi'
      obtain ⟨a, ⟨B, ⟨hB0, hBc, hBz, hBX⟩, haB⟩, hadj⟩ := hnb
      refine ⟨B, hB0, hBc, ⟨a, haB, ?_⟩, hBz, ?_⟩
      · rw [htop]; exact hadj
      · intro v hv
        rw [show r + 1 - 1 = r from rfl, wheelSystemX_agrees hagree (le_refl r)]
        exact hBX v hv
  · -- condition 3
    intro i h1 hi
    by_cases hir : i ≤ r
    · rw [hagree i hir, wheelSystemX_agrees hagree (show i - 1 ≤ r by omega)]
      exact hcond3 i h1 (by omega)
    · have hi' : i = r + 1 := by omega
      subst hi'
      rw [htop, show r + 1 - 1 = r from rfl, wheelSystemX_agrees hagree (le_refl r)]
      exact hnc
  · -- `z` is adjacent to every term
    intro j hj
    by_cases hjr : j ≤ r
    · rw [hagree j hjr]; exact hadjz j (by omega)
    · have hj' : j = r + 1 := by omega
      subst hj'
      rw [htop]; exact hadjz (t + 1) le_rfl

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_{t+1}` be a wheel system, let `1 ≤ r ≤ t`, and let `x'` agree with `x` up to `r`
with `x'_{r+1} = x_{t+1}`. If `Y` is a hub for `x₀, …, x_{t+1}`, and `x_{t+1}` has a neighbour in
`A_r` and is not `X_r`-complete, then `Y` is a hub for `x'₀, …, x'_{r+1}`. -/
theorem isHubForWheelSystem_of_agrees [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x x' :
    ℕ → V}
    {t r : ℕ} {Y : Set V} (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (hagree : ∀ j ≤ r, x' j = x j) (htop : x' (r + 1) = x (t + 1))
    (hnb : ∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (t + 1)) a)
    (hnc : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x r)) :
    IsHubForWheelSystem G z A₀ x' (r + 1) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, hYne, hYanti, hYsub, hzc, hxc, hxnc⟩ := hhub
  refine ⟨isWheelSystem_of_agrees hws hr1 hrt hagree htop hnb hnc, hYne, hYanti, hYsub, hzc,
    ?_, ?_⟩
  · intro i hi
    rw [hagree i (by omega)]
    exact hxc i (by omega)
  · rw [htop]; exact hxnc

/-! ## The hub avoids `z` and every term of the wheel system -/

omit [Fintype V] [DecidableEq V] in
/-- No member of a hub `Y` for `x₀, …, x_{t+1}` equals `z` or any term. For `j ≤ t` this holds
because `xⱼ` is `Y`-complete. If `x_{t+1}` were in `Y`, it would be `X_t`-complete, which a wheel
system forbids. -/
theorem not_mem_hub_of_isHubForWheelSystem {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t
    : ℕ} {Y : Set V}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y) :
    (z ∉ Y) ∧ ∀ j ≤ t + 1, x j ∉ Y := by
  obtain ⟨hws, _, _, _, hzc, hxc, _⟩ := hhub
  constructor
  · intro hz
    exact G.irrefl (hzc z hz)
  · intro j hj hmem
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · exact G.irrefl (hxc j hlt (x j) hmem)
    · have hj' : j = t + 1 := by omega
      subst hj'
      refine hws.not_vertexComplete (t + 1) (by omega) le_rfl ?_
      rintro w ⟨k, hk, rfl⟩
      have hkt : k < t + 1 := by
        have : k ≤ t + 1 - 1 := hk
        omega
      exact (hxc k hkt (x (t + 1)) hmem).symm

end PaperLib.PerfectGraph
