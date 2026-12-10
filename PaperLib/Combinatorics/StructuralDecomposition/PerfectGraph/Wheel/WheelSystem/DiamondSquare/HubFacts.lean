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
import Cslib.Tactic.Membership

/-!
# Small facts about hubs

This file gives two routine facts used for diamonds and squares. A wheel stays a wheel when its hub
is replaced by a smaller nonempty anticonnected set. And if `z ∉ Y` and the first `t` terms of a
wheel system of height `t ≥ 2` are `Y`-complete, then `Y` avoids `A₀ ∪ {z}`.

## Main results

* `isWheel_of_subset_hub`: shrinking the hub

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `VertexComplete` is monotone downward in its set argument. -/
theorem vertexComplete_mono {G : SimpleGraph V} {v : V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (h : VertexComplete G v Y') : VertexComplete G v Y :=
  fun y hy => h y (hsub hy)

omit [DecidableEq V] [Fintype V] in
/-- `EdgeComplete` is monotone downward in its set argument. -/
private theorem edgeComplete_mono {G : SimpleGraph V} {a b : V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (h : EdgeComplete G Y' a b) : EdgeComplete G Y a b :=
  ⟨h.1, vertexComplete_mono hsub h.2.1, vertexComplete_mono hsub h.2.2⟩

omit [DecidableEq V] [Fintype V] in
/-- A wheel with hub `Y'` is also a wheel with hub `Y`, for every nonempty anticonnected `Y ⊆ Y'`.
-/
theorem isWheel_of_subset_hub [Finite V] {G : SimpleGraph V} {C : List V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (hne : Y.Nonempty) (hanti : AnticonnectedSet G Y)
    (hW : IsWheel G C Y') : IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hhole, h6, -, -, hdisj, a, b, c, d, ha, hb, hc, hd, hab, hcd, h1, h2, h3, h4⟩ := hW
  refine ⟨hhole, h6, hne, hanti, fun v hv hvY => hdisj v hv (hsub hvY), a, b, c, d, ha, hb, hc,
    hd, edgeComplete_mono hsub hab, edgeComplete_mono hsub hcd, h1, h2, h3, h4⟩

omit [Fintype V] [DecidableEq V] in
/-- If `x₀,…,x_t` is a wheel system (with `t ≥ 2`), `z ∉ Y`, and `x₀,…,x_{t−1}`
are all `Y`-complete, then `Y ⊆ V(G) \ (A₀ ∪ {z})`. -/
theorem hub_avoids_frame_of_wheelSystem {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hws : IsWheelSystem G z A₀ x t) (ht : 2 ≤ t)
    (hzY : z ∉ Y) (hcomp : ∀ i < t, VertexComplete G (x i) Y) :
    ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z := by
  have ⟨_, _, hA₀⟩ := hws.start
  intro y hy
  refine ⟨?_, ?_⟩
  · intro hyA
    refine hA₀ y hyA ?_
    intro w hw
    rcases hw with hw | hw
    · subst hw
      exact ((hcomp 0 (by omega)) y hy).symm
    · simp only [Set.mem_singleton_iff] at hw
      subst hw
      exact ((hcomp 1 (by omega)) y hy).symm
  · rintro rfl
    exact hzY hy

end PaperLib.PerfectGraph
