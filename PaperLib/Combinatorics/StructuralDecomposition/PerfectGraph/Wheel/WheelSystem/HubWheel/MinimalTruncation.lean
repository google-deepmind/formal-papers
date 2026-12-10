/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HubWheel.TruncatedSystems
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HubWheel.Truncation
import Mathlib.Tactic.TypeStar

/-!
# The hub theorem by truncation

This file proves the hub theorem. Suppose there is no wheel with hub `Y`. Choose `r` minimal such
that `x_{t+1}` has a neighbour in `A_r` and is not `X_r`-complete. The height-two theorem gives `r >
1`, and the last-term theorem gives `x_{t+1}` a neighbour in `A_{r−1}`. The diamond theorem then
shows that `x_{t+1}` is not `X_{r−1}`-complete, which contradicts the choice of `r`.

## Main results

* `exists_wheel_of_truncations`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 21.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₈`, let `(z, A₀)` be a frame, and let `x₀, …, x_{t+1}` be a wheel system with
hub `Y` and `t ≥ 1`. Suppose at most one member of `Y` has no neighbour in `A₁`. Suppose also that
for every `r` with `1 ≤ r ≤ t`, if `x₀, …, x_r, x_{t+1}` is a wheel system, then every member of `Y`
has a neighbour in `A_r ∪ {x_{t+1}}`. Then there is a wheel with hub `Y`. This is statement 21.3 of
Chudnovsky, Robertson, Seymour and Thomas (2006). The hub theorem
`exists_wheel_of_isHubForWheelSystem` has the same statement and is proved from this one. -/
theorem exists_wheel_of_truncations [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (t : ℕ) (Y : Set V) (ht : 1 ≤ t)
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) Y)
    (hone : Set.Subsingleton
      {y ∈ Y | VertexAnticomplete G y (wheelSystemA G z A₀ x 1)})
    (hr : ∀ r : ℕ, 1 ≤ r → r ≤ t →
      IsWheelSystem G z A₀ (fun j => if j ≤ r then x j else x (t + 1)) (r + 1) →
        ∀ y ∈ Y, ∃ a ∈ (wheelSystemA G z A₀ x r ∪ {x (t + 1)} : Set V), G.Adj y a) :
    ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  -- Suppose there is no wheel with hub `Y`.
  by_contra hno
  -- Choose `r` minimal with `1 ≤ r ≤ t` such that `x (t + 1)` has a neighbour in `A_r` and is not
  -- `X_r`-complete; `r = t` witnesses existence.
  have htp := adj_and_not_complete_last_term hhub.isWheelSystem ht
  have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧
      (∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (t + 1)) a) ∧
      ¬ VertexComplete G (x (t + 1)) (wheelSystemX x r) :=
    ⟨t, ht, le_rfl, htp.1, htp.2⟩
  obtain ⟨r, ⟨hr1, hrt, hnbA, hncX⟩, hmin⟩ :
      ∃ r : ℕ, (1 ≤ r ∧ r ≤ t ∧
          (∃ a ∈ wheelSystemA G z A₀ x r, G.Adj (x (t + 1)) a) ∧
          ¬ VertexComplete G (x (t + 1)) (wheelSystemX x r)) ∧
        ∀ m : ℕ, m < r → ¬ (1 ≤ m ∧ m ≤ t ∧
          (∃ a ∈ wheelSystemA G z A₀ x m, G.Adj (x (t + 1)) a) ∧
          ¬ VertexComplete G (x (t + 1)) (wheelSystemX x m)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  -- `x₀,…,x_r,x_{t+1}` is a wheel system of height `r+1`, with hub `Y`.
  have hagree : ∀ j ≤ r, (fun j => if j ≤ r then x j else x (t + 1)) j = x j :=
    fun j hj => ite_eq_left hj
  have htop : (fun j => if j ≤ r then x j else x (t + 1)) (r + 1) = x (t + 1) :=
    ite_eq_right (by omega)
  have hws' : IsWheelSystem G z A₀ (fun j => if j ≤ r then x j else x (t + 1)) (r + 1) :=
    isWheelSystem_of_agrees hhub.isWheelSystem hr1 hrt hagree htop hnbA hncX
  have hhub' : IsHubForWheelSystem G z A₀ (fun j => if j ≤ r then x j else x (t + 1)) (r + 1) Y :=
    isHubForWheelSystem_of_agrees hhub hr1 hrt hagree htop hnbA hncX
  -- Every member of `Y` has a neighbour in `A_r ∪ {x (t + 1)}`.
  have hnbr : ∀ y ∈ Y, ∃ a ∈ (wheelSystemA G z A₀ x r ∪ {x (t + 1)} : Set V), G.Adj y a :=
    hr r hr1 hrt hws'
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_or_ge r 2 with hlt | hge
    · exfalso
      have hr' : r = 1 := by omega
      subst hr'
      exact hno (exists_wheel_of_height_two_truncation hG.1 hframe ht hhub _ hagree htop hws' hnbr)
    · exact hge
  have hprev : ∃ a ∈ wheelSystemA G z A₀ x (r - 1), G.Adj (x (t + 1)) a :=
    exists_adj_last_term_of_truncation hG hframe hr2 _ hagree htop hhub' hone hnbr hno
  have hncprev : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (r - 1)) :=
    not_vertexComplete_last_term_of_truncation hG.1 hframe hr2 _ hagree htop hhub' hprev hno
  -- This contradicts the minimality of `r`.
  exact hmin (r - 1) (by omega) ⟨by omega, by omega, hprev, hncprev⟩

end PaperLib.PerfectGraph
