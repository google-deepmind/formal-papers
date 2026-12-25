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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.HatCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.LastTermsPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.LeapCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# When the last two terms have no common neighbour

Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond. Let `F` be
a connected set with `A_{n+1} ⊆ F ⊆ A_{n+2}` that has neighbours of `x_{n+4}` and of `x_{n+3}`. This
file handles the case where no vertex of `F` is adjacent to both. A path from `x_{n+4}` to `x_{n+3}`
through `F` gives a hole through `z`, and `X_{n+2}` contains a hat or a leap for this hole at the
edge `zx_{n+4}`. Both give a wheel.

## Main results

* `IsYDiamond.exists_isWheel_of_no_common_neighbour`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
  {Y F : Set V}

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond. Let
`F` be a connected set with `A_{n+1} ⊆ F ⊆ A_{n+2}`. Suppose `x_{n+4}` and `x_{n+3}` have neighbours
in `F` but no common neighbour there. Then `z` is `Y`-complete and there is a wheel with hub `Y`. A
path `P` from `x_{n+4}` to `x_{n+3}` through `F` gives a hole `z-P`, and `z` and `x_{n+4}` are its
only `X_{n+2}`-complete vertices. So some vertex of `X_{n+2}` is a hat, or two of them form a
leap. -/
theorem IsYDiamond.exists_isWheel_of_no_common_neighbour (hG : InF7 G) (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 4) Y) (hF : IsIntermediateSet G z A₀ x n F)
    (h4F : ∃ f ∈ F, G.Adj (x (n + 4)) f) (h3F : ∃ f ∈ F, G.Adj (x (n + 3)) f)
    (hno : ¬ ∃ f ∈ F, G.Adj (x (n + 4)) f ∧ G.Adj (x (n + 3)) f) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have hws := hd.isWheelSystem
  obtain ⟨P, hP, hPF⟩ := hF.connectedSet.exists_path_interior_in h4F h3F
  have hPA := fun v hv => hF.subset_upper (hPF v hv)
  have hP' := hd.isLastTermsPath hG.isBerge hP hPA fun ⟨v, hv, h⟩ => hno ⟨v, hPF v hv, h⟩
  have hCX : ∀ w ∈ z :: P, w ∉ wheelSystemX x (n + 2) := by
    rintro _ hw ⟨j, hj, rfl⟩
    rcases List.mem_cons.mp hw with h | h
    · exact hws.ne_z j (by omega) h
    rcases hP.mem_ends_or_mem_of_interior_subset hPA h with h | h | h
    exacts [hws.term_ne (by omega) le_rfl (by omega) h,
      hws.term_ne (by omega) (Nat.le_succ _) (by omega) h,
      hws.term_notMem_wheelSystemA (by omega) h]
  rcases hat_or_leap_of_complete_edge G hG.isBerge (wheelSystemX x (n + 2))
      (hws.anticonnectedSet_wheelSystemX (n + 2) (by omega)) (z :: P) (hP'.isHoleList hws) hCX
      (Nat.lt_of_lt_of_le (by decide) hP'.six_le_length) z (x (n + 4)) List.mem_cons_self
      (List.mem_cons_of_mem _ hP.ends_mem.1) (hws.adj _ le_rfl)
      (hws.vertexComplete_z_wheelSystemX (by omega)) hd.vertexComplete_last
      (fun w hw hX => (List.mem_cons.mp hw).imp_right fun h =>
        (hP'.vertexComplete_iff hd h).mp hX) with ⟨h, hX, hhat⟩ | ⟨a, haX, b, hbX, hleap⟩
  · exact hP'.exists_isWheel_of_hat hG hframe hd hF hno h3F hX hhat
  · exact hP'.exists_isWheel_of_leap hG hd haX hbX hleap

end PaperLib.PerfectGraph
