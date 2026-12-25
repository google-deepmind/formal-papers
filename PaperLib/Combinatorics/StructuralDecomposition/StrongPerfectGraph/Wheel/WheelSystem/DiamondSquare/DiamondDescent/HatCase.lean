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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.LastTermsPath
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.HoleThroughCenter
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# The hat case

Let `x₀, …, x_{n+4}` be a `Y`-diamond, and let `P` be an even path of length at least four between
the last two terms with interior in `A_{n+2}`. Suppose some term `x_j` with `j ≤ n + 2` is a hat for
the hole `z-P` at the edge `zx_{n+4}`, so `x_{n+4}` is its only neighbour on `P`. The odd path
`x_j-P` shows that `z` is `Y`-complete. For the wheel, we take a path `S` from `x_j` to `x_{n+3}`
through a connected set. The paths `S` and `P` without their first vertices catch the triangle
`{z, x_{n+4}, x_j}`, and this gives a neighbour of `x_{n+4}` on `S`.

## Main results

* `IsLastTermsPath.exists_isWheel_of_hat`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n j : ℕ}
  {Y : Set V} {P S : List V}

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond, and let `P` be an even path from `x_{n+4}` to `x_{n+3}`
of length at least four with interior in `A_{n+2}`. If `j ≤ n + 2` and `x_{n+4}` is the only
neighbour of `x_j` on `P`, then `z` is `Y`-complete. Otherwise `Y ∪ {z}` is anticonnected, and the
ends of the odd path `x_j-P` are complete to it. So some internal vertex is complete to it too, but
`x_{n+4}` is not `Y`-complete, and the other internal vertices are not adjacent to `z`. -/
private theorem IsLastTermsPath.vertexComplete_center (hG : InF5 G)
    (hP : IsLastTermsPath G z A₀ x n P) (hd : IsYDiamond G z A₀ x (n + 4) Y) (hj : j ≤ n + 2)
    (hjP : ∀ v ∈ P, v ≠ x (n + 4) → ¬ G.Adj (x j) v) : VertexComplete G z Y := by
  by_contra hz
  have hws := hd.isWheelSystem
  have hPmem := fun v (hv : v ∈ P) =>
    hP.isPathFrom.mem_ends_or_mem_of_interior_subset hP.interior_mem hv
  have hjnP : x j ∉ P := fun h => by
    rcases hPmem _ h with h | h | h
    exacts [hws.term_ne (by omega) le_rfl (by omega) h,
      hws.term_ne (by omega) (Nat.le_succ _) (by omega) h,
      hws.term_notMem_wheelSystemA (by omega) h]
  have hQ : IsPathFrom G (x j :: P) (x j) (x (n + 3)) := hP.isPathFrom.cons
    (hd.vertexComplete_last _ (self_mem_wheelSystemX x hj)).symm hjnP hjP
  have h4 := hP.four_le
  have hlen : pathLength (x j :: P) = pathLength P + 1 := by
    rw [pathLength_cons, hP.isPathFrom.isPathList.length_eq_pathLength_add_one]
  have hc (i : ℕ) (hi : i < n + 4) : VertexComplete G (x i) (Y ∪ {z}) :=
    vertexComplete_union_singleton.mpr ⟨hd.vertexComplete_lt i hi, (hws.adj i hi.le).symm⟩
  obtain ⟨w, hw, hwc⟩ := exists_vertexComplete_interior_of_odd_path hG hQ (hlen ▸ hP.even.add_one)
    (by omega) (hd.anticonnected.union_singleton hz) (hc j (by omega))
    (hc (n + 3) (by omega))
  obtain ⟨hwY, hwz⟩ := vertexComplete_union_singleton.mp hwc
  obtain ⟨hw, hwj, hw3⟩ := hQ.mem_interior_iff.mp hw
  rcases hPmem w ((List.mem_cons.mp hw).resolve_left hwj) with h | h | h
  exacts [hd.not_vertexComplete_last (h ▸ hwY), hw3 h, wheelSystemA_no_nbr h hwz.symm]

/-- Let `P` be a path from `x_{n+4}` to `x_{n+3}` as in the previous statement, let `j ≤ n + 2`,
and let `x_{n+4}` be the only neighbour of `x_j` on `P`. Let `S` be a path from `x_j` to `x_{n+3}`
with interior in `A_{n+2}`. Then `x_{n+4}` has a neighbour on `S` other than `x_j`. The paths `S`
and `P` without their first vertices catch the triangle `{z, x_{n+4}, x_j}`, and `x_{n+3}` is the
only neighbour of `z` on them. -/
private theorem IsLastTermsPath.exists_adj_of_hat (hG : InF7 G) (hP : IsLastTermsPath G z A₀ x n P)
    (hd : IsYDiamond G z A₀ x (n + 4) Y) (hj : j ≤ n + 2)
    (hjP : ∀ v ∈ P, v ≠ x (n + 4) → ¬ G.Adj (x j) v) (hS : IsPathFrom G S (x j) (x (n + 3)))
    (hSA : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (n + 2)) :
    ∃ v ∈ S, v ≠ x j ∧ G.Adj (x (n + 4)) v := by
  have hws := hd.isWheelSystem
  have h43 : x (n + 4) ≠ x (n + 3) := hws.term_ne le_rfl (Nat.le_succ _) (by omega)
  have hj3 : x j ≠ x (n + 3) := hws.term_ne (by omega) (Nat.le_succ _) (by omega)
  have h3P := hP.isPathFrom.ends_mem.2
  have h3S := hS.ends_mem.2
  have hj3' := hjP _ h3P h43.symm
  have hF : ∀ v ∈ ({v | v ∈ S} \ {x j}) ∪ ({v | v ∈ P} \ {x (n + 4)}),
      v ∈ wheelSystemA G z A₀ x (n + 2) ∨ v = x (n + 3) := by
    rintro v (⟨hv, hne⟩ | ⟨hv, hne⟩)
    · exact ((hS.mem_ends_or_mem_of_interior_subset hSA hv).resolve_left hne).symm
    · exact ((hP.isPathFrom.mem_ends_or_mem_of_interior_subset hP.interior_mem hv).resolve_left
        hne).symm
  have hadj {T : List V} {i : ℕ} (hT : IsPathFrom G T (x i) (x (n + 3))) (h3 : 3 ≤ T.length) :
      ∃ v ∈ ({v | v ∈ T} \ {x i} : Set V), G.Adj (x i) v :=
    (hT.exists_interior_adj_head h3).imp fun v hv =>
      have h := hT.mem_interior_iff.mp hv.1
      ⟨⟨h.1, h.2.1⟩, hv.2⟩
  have hcatch := catches_of_adj (hws.adj _ le_rfl) (hws.adj j (by omega))
    (hd.vertexComplete_last _ (self_mem_wheelSystemX x hj))
    (hS.connectedSet_sdiff_first.union hP.isPathFrom.connectedSet_sdiff_first
      (Or.inl ⟨x (n + 3), ⟨h3S, hj3.symm⟩, h3P, h43.symm⟩))
    (fun h => (hF z h).elim (hws.z_notMem_wheelSystemA (by omega))
      (hws.ne_z _ (Nat.le_succ _)).symm)
    (fun h => (hF _ h).elim (hws.term_notMem_wheelSystemA le_rfl) h43)
    (fun h => (hF _ h).elim (hws.term_notMem_wheelSystemA (by omega)) hj3)
    ⟨x (n + 3), Or.inr ⟨h3P, h43.symm⟩, hws.adj _ (Nat.le_succ _)⟩
    ((hadj hP.isPathFrom (hP.isPathFrom.three_le_length_of_not_adj h43 hd.not_adj_last)).imp
      fun _ h => ⟨Or.inr h.1, h.2⟩)
    ((hadj hS (hS.three_le_length_of_not_adj hj3 hj3')).imp fun _ h => ⟨Or.inl h.1, h.2⟩)
  rcases cases_of_catches_of_unique_neighbour hG hcatch fun v hv h =>
      (hF v hv).resolve_left fun hvA => wheelSystemA_no_nbr hvA h with
    h | h | ⟨v, hv | hv, h4v, hjv⟩ | ⟨v, -, w, -, h⟩
  · exact (hd.not_adj_last h).elim
  · exact (hj3' h).elim
  · exact ⟨v, hv.1, hv.2, h4v⟩
  · exact (hjP v hv.1 hv.2 hjv).elim
  · exact (not_isReflectionOfTriangle_of_hole hG.toInF6 (hP.isHoleList hws)
      (Nat.lt_of_lt_of_le (by decide) hP.six_le_length) List.mem_cons_self
      (List.mem_cons_of_mem _ hP.isPathFrom.ends_mem.1)
      (Or.inl (List.mem_cons_of_mem _ h3P)) h).elim

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond with `z` `Y`-complete. Let `S` be a path from `x_j` to
`x_{n+3}` with interior in `A_{n+2}`, for some `j ≤ n + 2`, such that no internal vertex is adjacent
to both `x_{n+4}` and `x_{n+3}`. If `x_{n+4}` has a neighbour on `S` other than `x_j`, then `z-S` is
the rim of a wheel with hub `Y`. The part of `S` from the last neighbour of `x_{n+4}` on gives an
even path from `x_{n+4}` to `x_{n+3}`, and this path has a `Y`-complete edge. -/
private theorem IsYDiamond.isWheel_of_adj_path (hG : InF7 G) (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hz : VertexComplete G z Y) (hj : j ≤ n + 2) (hS : IsPathFrom G S (x j) (x (n + 3)))
    (hSA : ∀ v ∈ interior S, v ∈ wheelSystemA G z A₀ x (n + 2))
    (hno : ¬ ∃ v ∈ interior S, G.Adj (x (n + 4)) v ∧ G.Adj (x (n + 3)) v)
    (h4S : ∃ v ∈ S, v ≠ x j ∧ G.Adj (x (n + 4)) v) : IsWheel G (z :: S) Y := by
  have hws := hd.isWheelSystem
  obtain ⟨v, hvS, hvj, h4v⟩ := h4S
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hS.head?_eq
  have hvT := (List.mem_cons.mp hvS).resolve_left hvj
  obtain ⟨_, hT, hjT, -⟩ := hS.exists_of_cons (List.ne_nil_of_mem hvT)
  -- Let `R` be the part of `S` from the last neighbour of `x_{n+4}` on.
  obtain ⟨R, b, hRT, hR, h4R⟩ := hT.exists_suffix_from_last (Q := G.Adj (x (n + 4))) ⟨v, hvT, h4v⟩
  have h4 : x (n + 4) ∉ R := fun h => by
    rcases hS.mem_ends_or_mem_of_interior_subset hSA (List.mem_cons_of_mem _ (hRT.mem h)) with
      h | h | h
    exacts [hws.term_ne le_rfl (by omega) (by omega) h,
      hws.term_ne le_rfl (Nat.le_succ _) (by omega) h, hws.term_notMem_wheelSystemA le_rfl h]
  have hP : IsPathFrom G (x (n + 4) :: R) (x (n + 4)) (x (n + 3)) :=
    hR.cons_of_seesOnly ⟨h4, h4R⟩
  have hRS : ∀ w ∈ interior (x (n + 4) :: R), w ∈ interior (x j :: T) := fun w hw => by
    obtain ⟨hw, hw4, hw3⟩ := hP.mem_interior_iff.mp hw
    have hwT := hRT.mem ((List.mem_cons.mp hw).resolve_left hw4)
    exact hS.mem_interior_iff.mpr ⟨List.mem_cons_of_mem _ hwT, ne_of_mem_of_not_mem hwT hjT, hw3⟩
  have hP' := hd.isLastTermsPath hG.isBerge hP (fun w hw => hSA w (hRS w hw))
    fun ⟨w, hw, h⟩ => hno ⟨w, hRS w hw, h⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hP'.exists_completeEdge hG.toInF5 hd
  have hmem : ∀ w ∈ x (n + 4) :: R, VertexComplete G w Y → w ∈ x j :: T := fun w hw hwY =>
    List.mem_cons_of_mem _ (hRT.mem ((List.mem_cons.mp hw).resolve_left fun h =>
      hd.not_vertexComplete_last (h ▸ hwY)))
  have hlen := hP'.four_le
  rw [pathLength_cons] at hlen
  exact hd.isWheel_of_path hz (by omega) (by omega) (k := n + 2) (by omega) hS
    (by rw [pathLength_cons]; exact hlen.trans hRT.length_le) hSA
    ⟨u, hmem u hu huv.2.1, v, hmem v hv huv.2.2, huv⟩

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond. Let `F`
be a connected set with `A_{n+1} ⊆ F ⊆ A_{n+2}` and with no vertex adjacent to both `x_{n+4}` and
`x_{n+3}`. Let `P` be an even path from `x_{n+4}` to `x_{n+3}` of length at least four with interior
in `A_{n+2}`. If `x_{n+3}` has a neighbour in `F`, and some vertex `h` of `X_{n+2}` is a hat for the
hole `z-P` at the edge `zx_{n+4}`, then `z` is `Y`-complete and there is a wheel with hub `Y`. -/
theorem IsLastTermsPath.exists_isWheel_of_hat (hG : InF7 G) (hframe : IsFrame G z A₀)
    (hP : IsLastTermsPath G z A₀ x n P) (hd : IsYDiamond G z A₀ x (n + 4) Y) {F : Set V}
    (hF : IsIntermediateSet G z A₀ x n F)
    (hno : ¬ ∃ f ∈ F, G.Adj (x (n + 4)) f ∧ G.Adj (x (n + 3)) f)
    (h3F : ∃ f ∈ F, G.Adj (x (n + 3)) f) {h : V} (hX : h ∈ wheelSystemX x (n + 2))
    (hhat : IsHatForHole G (z :: P) z (x (n + 4)) h) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  obtain ⟨j, hj, rfl⟩ := id hX
  have hzP : z ∉ P := (List.nodup_cons.mp hhat.isHoleList.nodup).1
  have hjP : ∀ v ∈ P, v ≠ x (n + 4) → ¬ G.Adj (x j) v := fun v hv =>
    hhat.not_adj v (List.mem_cons_of_mem _ hv) (ne_of_mem_of_not_mem hv hzP)
  obtain ⟨S, hS, hSF⟩ :=
    hF.connectedSet.exists_path_interior_in (hF.exists_adj hframe hd.isWheelSystem hX) h3F
  have hSA := fun v hv => hF.subset_upper (hSF v hv)
  have hz := hP.vertexComplete_center hG.toInF5 hd hj hjP
  exact ⟨hz, _, hd.isWheel_of_adj_path hG hz hj hS hSA (fun ⟨v, hv, h⟩ => hno ⟨v, hSF v hv, h⟩)
    (hP.exists_adj_of_hat hG hd hj hjP hS hSA)⟩

end PaperLib.PerfectGraph
