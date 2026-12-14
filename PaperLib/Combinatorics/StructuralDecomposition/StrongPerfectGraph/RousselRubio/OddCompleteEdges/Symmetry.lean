/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Exchanging the two sets

Once `p₁` is the only `X`-complete vertex of the path, reversing the path and exchanging `X` and `Y`
gives another counterexample. All three measures of optimality are unchanged.

## Main definitions

* `swapCounterexample`: the reversed counterexample

## Main results

* `isOptimalCounterexample_swap`: optimality is kept

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The counterexample obtained by reversing the path and exchanging `X` and `Y`. It has no
`Y`-complete edge, since `pₙ` was the only `Y`-complete vertex. -/
@[expose] def swapCounterexample
    (G : SimpleGraph V) (z : V) (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁)) :
    EvenEdgeCounterexample G z := by
  classical
  have hpₙmem : c.core.pₙ ∈ c.core.p :=
    mem_of_getLast?_eq_some c.core.isPathFrom.getLast?_eq
  have hpₙY : VertexComplete G c.core.pₙ c.Y :=
    (c.core.vertexComplete_Y_iff c.core.pₙ hpₙmem).mpr rfl
  have hEmpty : {e : Sym2 V | ∃ u ∈ c.core.p.reverse,
      ∃ v ∈ c.core.p.reverse,
        e = s(u, v) ∧ EdgeComplete G c.Y u v} = ∅ := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hE⟩
      have huP : u ∈ c.core.p := List.mem_reverse.mp hu
      have hvP : v ∈ c.core.p := List.mem_reverse.mp hv
      have hueq : u = c.core.pₙ :=
        (c.core.vertexComplete_Y_iff u huP).mp hE.2.1
      have hveq : v = c.core.pₙ :=
        (c.core.vertexComplete_Y_iff v hvP).mp hE.2.2
      rw [hueq, hveq] at hE
      exact (G.irrefl hE.1).elim
    · simp
  have hEven : Even {e : Sym2 V | ∃ u ∈ c.core.p.reverse,
      ∃ v ∈ c.core.p.reverse,
        e = s(u, v) ∧ EdgeComplete G c.Y u v}.ncard := by
    rw [hEmpty]
    simp
  exact
    { X := c.Y
      Y := c.X
      core :=
        { p := c.core.p.reverse
          p₁ := c.core.pₙ
          pₙ := c.core.p₁
          isPathFrom := isPathFrom_reverse c.core.isPathFrom
          odd_pathLength := by
            rw [pathLength_reverse]
            exact c.core.odd_pathLength
          one_lt_pathLength := by
            rw [pathLength_reverse]
            exact c.core.one_lt_pathLength
          notMem_X := fun w hw => c.core.notMem_Y w (List.mem_reverse.mp hw)
          notMem_Y := fun w hw => c.core.notMem_X w (List.mem_reverse.mp hw)
          vertexComplete_p₁ := hpₙY
          vertexComplete_Y_iff := fun w hw => hfirst w (List.mem_reverse.mp hw)
          z_notMem := fun hw => c.core.z_notMem (List.mem_reverse.mp hw)
          vertexAnticomplete_z := fun w hw => c.core.vertexAnticomplete_z w (List.mem_reverse.mp hw)
          even_ncard := hEven }
      anticonnectedSet_X := c.anticonnectedSet_Y
      anticonnectedSet_Y := c.anticonnectedSet_X
      anticonnectedSet_union := by simpa [Set.union_comm] using c.anticonnectedSet_union
      z_notMem_union := by simpa [Set.union_comm] using c.z_notMem_union
      vertexComplete_z := by simpa [Set.union_comm] using c.vertexComplete_z }

/-- Reversing the path and exchanging `X` and `Y` keeps an optimal counterexample optimal. -/
theorem isOptimalCounterexample_swap
    (G : SimpleGraph V) (z : V) (c : EvenEdgeCounterexample G z)
    (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁)) :
    IsOptimalCounterexample (swapCounterexample G z c hfirst) := by
  classical
  have hlen : (swapCounterexample G z c hfirst).core.p.length =
      c.core.p.length := by
    simp [swapCounterexample]
  have hunion : ((swapCounterexample G z c hfirst).X ∪
      (swapCounterexample G z c hfirst).Y).ncard =
      (c.X ∪ c.Y).ncard := by
    simp [swapCounterexample, Set.union_comm]
  have htotal : (swapCounterexample G z c hfirst).X.ncard +
      (swapCounterexample G z c hfirst).Y.ncard =
      c.X.ncard + c.Y.ncard := by
    simp [swapCounterexample, Nat.add_comm]
  obtain ⟨hopt1, hopt2, hopt3⟩ := hopt
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    apply hopt1 d
    omega
  · intro d hd hdu
    apply hopt2 d
    · omega
    · omega
  · intro d hd hdu hdt
    apply hopt3 d
    · omega
    · omega
    · omega

end PaperLib.PerfectGraph
