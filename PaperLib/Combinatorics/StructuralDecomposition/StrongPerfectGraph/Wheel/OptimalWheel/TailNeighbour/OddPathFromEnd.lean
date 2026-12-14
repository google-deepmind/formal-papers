/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import Mathlib.Tactic.TypeStar

/-!
# An odd path from the end of the segment

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. A path
from `uₙ` through `A_t` to a `Y`-complete vertex, with no other `Y`-complete vertex, has odd length.

## Main results

* `odd_pathLength_from_segment_end`: the path is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A path between two distinct vertices has at least two vertices. -/
private theorem two_le_length_of_isPathFrom_ne {G : SimpleGraph V} {Q : List V} {u w : V}
    (hQ : IsPathFrom G Q u w) (hne : u ≠ w) : 2 ≤ Q.length := by
  have hpos : 0 < Q.length := path_length_pos hQ.1
  by_contra hlt
  have hone : Q.length = 1 := by omega
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hone
  exact hne ((Option.some_injective _ hQ.2.1).symm.trans (Option.some_injective _ hQ.2.2))

/-- A vertex anticomplete to a connected set containing another vertex cannot belong to that set. -/
private theorem notMem_of_connected_anticomplete {G : SimpleGraph V} {A : Set V} {z c : V}
    (hAconn : ConnectedSet G A) (hzA : VertexAnticomplete G z A)
    (hcA : c ∈ A) (hcz : c ≠ z) : z ∉ A := by
  intro hzA'
  obtain ⟨Q, hQ, hQmem⟩ := exists_isPathFrom_of_connected hAconn hzA' hcA
  have hQtwo : 2 ≤ Q.length := two_le_length_of_isPathFrom_ne hQ hcz.symm
  have hQpos : 0 < Q.length := by omega
  have hadj := path_adj_succ hQ.1 (i := 0) (hi := by omega)
  rw [getElem_zero_of_head? hQ.2.1 hQpos] at hadj
  exact hzA _ (hQmem _ (List.getElem_mem (show 1 < Q.length by omega))) hadj

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`. Let `u = u₁-⋯-uₙ` be a
minimal segment of the tail after `y`. Let `P` be a path from `uₙ` to a `Y`-complete vertex `p`,
with all vertices in `A_t ∪ {uₙ}` and no `Y`-complete vertex other than `p`. Then `P` has odd
length. -/
theorem odd_pathLength_from_segment_end [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C : List V}
    {Y : Set V}
    (hopt : OptimalWheel G C Y) {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    {un p : V} (hun : u.getLast? = some un)
    {P : List V} (hP : IsPathFrom G P un p)
    (hPsub : ∀ v ∈ P, v ∈ (wheelSystemA G z A₀ x t ∪ {un} : Set V))
    (hp : VertexComplete G p Y)
    (hPnc : ∀ v ∈ P, v ≠ p → ¬ VertexComplete G v Y) :
    Odd (pathLength P) := by
  classical
  let A := wheelSystemA G z A₀ x t
  let X := wheelSystemX x t
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, hframe, hA₀sub, -, hAconn, hzA, hAnoX, -, -, hXanti, -, -, -, -, -, hzXq,
      hzYy, hXY, -, -, hpath, hzu, -, -⟩ := hcons
  obtain ⟨-, -, huLast, -, huNotY⟩ := hu
  have hunmem : un ∈ u := mem_of_getLast?_eq_some hun
  have hunX : VertexComplete G un X := (huLast un (by simp [hun])).2
  have hunY : ¬ VertexComplete G un Y := huNotY un hunmem
  have hzneun : z ≠ un := fun h =>
    (List.nodup_cons.mp hpath.nodup).1 (List.mem_cons_of_mem y (h ▸ hunmem))
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hYanti : AnticonnectedSet G Y := wheel_hub_anticonnected (optimalWheel_isWheel hopt)
  have hzX : VertexComplete G z X := fun w hw => hzXq w (Or.inl hw)
  have hzY : VertexComplete G z Y := fun w hw => hzYy w (Or.inl hw)
  have hXYdisj : Disjoint X Y := Set.disjoint_left.mpr fun v hvX hvY => G.irrefl (hXY hvX hvY)
  have hunp : un ≠ p := fun h => hunY (h ▸ hp)
  have hzNotA : z ∉ A := by
    obtain ⟨c, hc⟩ := hframe.nonempty
    exact notMem_of_connected_anticomplete hAconn hzA (hA₀sub hc)
      (fun h => hframe.notMem (h ▸ hc))
  have hzP : VertexAnticomplete G z {v : V | v ∈ P} := by
    intro v hv
    rcases hPsub v hv with hvA | hvun
    · exact hzA v hvA
    · rw [Set.mem_singleton_iff.mp hvun]; exact hzu un hunmem
  have hPpos : 0 < pathLength P := by
    have hPtwo : 2 ≤ P.length := two_le_length_of_isPathFrom_ne hP hunp
    rw [pathLength.eq_1]; omega
  have hPXY : ∀ v ∈ P, v ∉ X ∪ Y := fun v hv hvXY =>
    hvXY.elim (fun hvX => hzP v hv (hzX v hvX)) (fun hvY => hzP v hv (hzY v hvY))
  have hXuniq : ∀ v ∈ P, (VertexComplete G v X ↔ v = un) := by
    intro v hv
    refine ⟨fun hvX => ?_, fun h => h ▸ hunX⟩
    rcases hPsub v hv with hvA | hvun
    · exact (hAnoX v hvA hvX).elim
    · exact Set.mem_singleton_iff.mp hvun
  have hYuniq : ∀ v ∈ P, (VertexComplete G v Y ↔ v = p) := fun v hv =>
    ⟨fun hvY => by by_contra hvnp; exact hPnc v hv hvnp hvY, fun h => h ▸ hp⟩
  have hzNotX : z ∉ X := fun hz => G.irrefl (hzX z hz)
  have hzNotY : z ∉ Y := fun hz => G.irrefl (hzY z hz)
  have hzNotPdropUn : z ∉ ({v : V | v ∈ P} \ {un}) := fun hz =>
    (hPsub z hz.1).elim hzNotA hz.2
  have hzNotPdropP : z ∉ ({v : V | v ∈ P} \ {p}) := fun hz =>
    (hPsub z hz.1).elim hzNotA (fun h => hzneun (Set.mem_singleton_iff.mp h))
  have hbalX : Balanced G ({v : V | v ∈ P} \ {un}) X :=
    balanced_of_complete_anticomplete_vertex G hBerge ({v : V | v ∈ P} \ {un}) X z
      (fun h => h.elim hzNotPdropUn hzNotX) hzX (fun v hv => hzP v hv.1)
  have hbalY : Balanced G ({v : V | v ∈ P} \ {p}) Y :=
    balanced_of_complete_anticomplete_vertex G hBerge ({v : V | v ∈ P} \ {p}) Y z
      (fun h => h.elim hzNotPdropP hzNotY) hzY (fun v hv => hzP v hv.1)
  by_contra hodd
  have heven : Even (pathLength P) := Nat.not_odd_iff_even.mp hodd
  have h29 := paths_or_antipaths_of_complete_pair G hBerge X Y
    hXYdisj hXanti hYanti hXY P un p hP.1 hPXY heven hPpos hP.2.1 hP.2.2 hXuniq hYuniq
  rcases h29.2 with hbadX | hbadY
  · exact hbadX hbalX
  · exact hbadY hbalY

end PaperLib.PerfectGraph
