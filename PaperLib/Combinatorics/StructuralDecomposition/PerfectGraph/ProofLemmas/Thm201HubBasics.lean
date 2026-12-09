/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems

/-!
# Bookkeeping facts used by the proof of 20.1

Two routine facts that the published proof of 20.1 uses without comment.

* `wheel_hub_mono` — a wheel `(C, Y')` is also a wheel `(C, Y)` whenever
  `Y ⊆ Y'` and `Y` is itself nonempty and anticonnected.  This is exactly the
  authors' own remark after 20.2: *"There is some annoying wastage in 20.2; we
  produce a wheel with hub `Y ∪ {x₃}`, and all we use in proving 20.1 is that
  there is a wheel with hub `Y`."*

* `hub_avoids_frame_of_wheelSystem` — if `x₀,…,x_t` is a wheel system with
  `t ≥ 2`, `z ∉ Y`, and `x₀,…,x_{t−1}` are all `Y`-complete, then
  `Y ⊆ V(G) \ (A₀ ∪ {z})`.  Indeed a vertex `y ∈ Y ∩ A₀` would be adjacent to
  both `x₀` and `x₁`, i.e. `X₁`-complete, contrary to the defining property of a
  frame recorded in `IsWheelSystem`.  This is the side condition that the printed
  proof of 20.1 tacitly assumes when it feeds the set `Y'` produced by 20.3 back
  into the induction (see the encoding note on 20.3).
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm201HubBasics

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `VertexComplete` is monotone downward in its set argument. -/
theorem vertexComplete_mono {G : SimpleGraph V} {v : V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (h : VertexComplete G v Y') : VertexComplete G v Y :=
  fun y hy => h y (hsub hy)

omit [DecidableEq V] [Fintype V] in
/-- `EdgeComplete` is monotone downward in its set argument. -/
@[nolint unusedArguments]
theorem edgeComplete_mono [Finite V] {G : SimpleGraph V} {a b : V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (h : EdgeComplete G Y' a b) : EdgeComplete G Y a b :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  ⟨h.1, vertexComplete_mono hsub h.2.1, vertexComplete_mono hsub h.2.2⟩

omit [DecidableEq V] [Fintype V] in
/-- A wheel with hub `Y'` is a wheel with hub any nonempty anticonnected
`Y ⊆ Y'`.  (The paper's "annoying wastage" remark, printed p. 126.) -/
theorem wheel_hub_mono [Finite V] {G : SimpleGraph V} {C : List V} {Y Y' : Set V}
    (hsub : Y ⊆ Y') (hne : Y.Nonempty) (hanti : AnticonnectedSet G Y)
    (hW : IsWheel G C Y') : IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hhole, ⟨-, -, hdisj⟩, a, b, c, d, ha, hb, hc, hd, hab, hcd, h1, h2, h3, h4⟩ := hW
  refine ⟨hhole, ⟨hne, hanti, fun v hv hvY => hdisj v hv (hsub hvY)⟩, a, b, c, d, ha, hb, hc,
    hd, edgeComplete_mono hsub hab, edgeComplete_mono hsub hcd, h1, h2, h3, h4⟩

omit [Fintype V] [DecidableEq V] in
/-- If `x₀,…,x_t` is a wheel system (with `t ≥ 2`), `z ∉ Y`, and `x₀,…,x_{t−1}`
are all `Y`-complete, then `Y ⊆ V(G) \ (A₀ ∪ {z})`. -/
theorem hub_avoids_frame_of_wheelSystem {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hws : IsWheelSystem G z A₀ x t) (ht : 2 ≤ t)
    (hzY : z ∉ Y) (hcomp : ∀ i < t, VertexComplete G (x i) Y) :
    ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z := by
  have hA₀ : ∀ a ∈ A₀, ¬ VertexComplete G a ({x 0, x 1} : Set V) := hws.2.2.2.1.2.2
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

end PaperLib.PerfectGraph.ProofLemmas.Thm201HubBasics
