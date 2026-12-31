/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Spoke
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.ExtendedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CenterPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.CompleteEnd
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.LastVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.WheelFromPath.CompleteEndsWheel
import Mathlib.Tactic.TypeStar

/-!
# Return paths

In the situation of the last-term theorem, let `d-f-⋯-l` be an attaching path such that some term is
adjacent to neither `d` nor `f`. A return path is a path through `A` and the attaching path from the
only neighbour of `c` on it to the only `X`-complete vertex on it. This file shows that a return
path has an odd number of vertices, at least three. The ends are different because no vertex of `B`
is complete to `X ∪ {c}`. If the return path is an edge `ar`, then there is an odd antipath from `c`
to `a` through `X`. The vertex `l` is `X`-complete, so it is adjacent to `c` or `a`, which is
impossible. So there are at least three vertices. With `z` and `c` in front, the return path is a
path with complete ends, and such a path has even length.

If the first vertex of a return path is `Y`-complete, then `z`, `c` and the return path give a
wheel. The file also shows that `d` is not `X`-complete when `e` is the only possible `X`-complete
vertex of an extended path `d-f-⋯-e`.

## Main definitions

* `IsReturnPath`: return paths

## Main results

* `IsReturnPath.three_le_length`, `IsReturnPath.odd_length`: the number of vertices of a return path
* `IsReturnPath.exists_wheel`: a return path whose first vertex is `Y`-complete
* `IsExtendedPath.not_vertexComplete_last_term`: the vertex `d` is not `X`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l e s a r v : V}
  {p q S : List V}

/-- Let `p` be an attaching path. The path `S` from `a` to `r` is a return path. It is contained in
`A` and `p`, and it is a spoke for `c`. So its only neighbour of `c` is `a`, and its only
`X`-complete vertex is `r`. -/
structure IsReturnPath (G : SimpleGraph V) (X A : Set V) (c : V) (p S : List V) (a r : V) :
    Prop extends IsSpoke G X c S a r where
  /-- The vertices are in `A` or on `p`. -/
  mem : ∀ v ∈ S, v ∈ A ∪ {v | v ∈ p}

/-- In the path graph `0-1-2`, the path with the single vertex `1` is a return path for the terms
`2` and `0`, because `1` is adjacent to both. -/
example : IsReturnPath (SimpleGraph.pathGraph 3) {2} ∅ 0 [1] [1] 1 1 where
  isPathFrom := isPathFrom_singleton _ 1
  mem := by simp
  adj_iff := by simp [SimpleGraph.pathGraph_adj]
  vertexComplete_iff := by simp [VertexComplete, SimpleGraph.pathGraph_adj]

namespace IsReturnPath

/-- A return path is contained in `B`. -/
theorem mem_right (hS : IsReturnPath G X A c p S a r) (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hv : v ∈ S) : v ∈ B :=
  hp.union_subset h (hS.mem v hv)

/-- The vertices `z` and `c` followed by a return path with at least three vertices form a path with
complete ends for `X` and `Y`. -/
private theorem isCompleteEndsPath (hS : IsReturnPath G X A c p S a r)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) (h3 : 3 ≤ S.length) :
    IsCompleteEndsPath G X Y (z :: c :: S) z r :=
  h.isCompleteEndsPath (Or.inl rfl) h.not_vertexComplete hS.toIsSpoke
    (fun _ => hS.mem_right hp h) h3

/-- A return path has at least three vertices. If it is an edge `ar`, then there is an odd antipath
from `c` to `a` through `X`. The `X`-complete vertex `l` is adjacent to neither `c` nor `a`, so this
is impossible. -/
theorem three_le_length [Finite V] (hS : IsReturnPath G X A c p S a r)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    (hs : ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f) : 3 ≤ S.length := by
  obtain ⟨haS, hrS⟩ := hS.isPathFrom.ends_mem
  have hca := hS.adj
  have hrX := hS.complete
  have hncX : ∀ {v}, v ∈ B → VertexComplete G v X → ¬ G.Adj c v := h.not_adj_of_vertexComplete
  have har : a ≠ r := fun har => hncX (hS.mem_right hp h hrS) hrX (har ▸ hca)
  have h2 := hS.isPathFrom.two_le_length_of_ends_ne har
  by_contra h3
  obtain ⟨Q, hQ, hQodd, hQX⟩ := h.exists_odd_antipath (hS.mem_right hp h haS)
    (hS.mem_right hp h hrS) hca
    (hS.isPathFrom.adj_ends_iff.mpr (by rw [pathLength]; omega)) hrX
  have hlB := hp.mem l hp.last_mem
  have hlX := hp.vertexComplete_last h
  exact Nat.not_even_iff_odd.mpr hQodd (even_pathLength_of_witness h.inF7.isBerge hca hlX
    (fun hlc => hncX hlB hlX hlc.symm)
    (fun hla => hp.not_adj_last_of_adj h hs (hS.mem a haS) hca hla.symm) hQ hQX)

/-- A return path has an odd number of vertices. -/
theorem odd_length [Finite V] (hS : IsReturnPath G X A c p S a r)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    (hs : ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f) : Odd S.length := by
  have heven := (hS.isCompleteEndsPath hp h (hS.three_le_length hp h hs)).even_pathLength
    h.inF7.toInF5
  rw [pathLength_cons, List.length_cons] at heven
  exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)

/-- If the first vertex `a` of a return path is `Y`-complete, then there is a wheel with hub `Y`.
The path `z-c-a-⋯-r` gives it, because its first three vertices are `Y`-complete. -/
theorem exists_wheel [Finite V] (hS : IsReturnPath G X A c p S a r)
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d)
    (hs : ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f) (ha : VertexComplete G a Y) :
    ∃ C, IsWheel G C Y := by
  have hP := hS.isCompleteEndsPath hp h (hS.three_le_length hp h hs)
  obtain ⟨S, rfl⟩ := List.head?_eq_some_iff.mp hS.isPathFrom.head?_eq
  exact exists_wheel_of_path_with_complete_ends h.inF7 hP
    (Or.inl ⟨z, c, a, ⟨S, rfl⟩, h.center_hub, h.term_hub c (Or.inr rfl), ha⟩)

end IsReturnPath

/-- Let `d-f-⋯-l` be an attaching path. A path from `c` to `l` through `A`, without `c`, is a return
path. The vertex `l` is `X`-complete, and no vertex of `A` is. -/
private theorem IsAttachingPath.exists_isReturnPath_to_last (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) :
    ∃ S a, IsReturnPath G X A c p S a l ∧ ∀ v ∈ S, v = l ∨ v ∈ A := by
  obtain ⟨R, hR, hRA⟩ := h.connectedSet_left.exists_path_interior_in
    (h.exists_adj_term c (Or.inr rfl)) hp.exists_adj_last
  have hcl : c ≠ l := fun hcl => h.term_notMem (Or.inr rfl) (hcl ▸ hp.mem l hp.last_mem)
  obtain ⟨S, rfl⟩ := List.head?_eq_some_iff.mp hR.head?_eq
  obtain ⟨a, hS, hcS, hca⟩ := hR.exists_of_cons (by
    rintro rfl
    exact hcl (by simpa using hR.getLast?_eq))
  have hSA : ∀ v ∈ S, v = l ∨ v ∈ A := fun v hv =>
    (hR.mem_ends_or_mem_of_interior_subset hRA (List.mem_cons_of_mem c hv)).resolve_left
      (ne_of_mem_of_not_mem hv hcS)
  exact ⟨S, a, ⟨⟨hS, hca, fun v hv =>
    ⟨fun hvX => (hSA v hv).resolve_right fun hvA => h.not_vertexComplete_left v hvA hvX,
      (· ▸ hp.vertexComplete_last h)⟩⟩,
    fun v hv => (hSA v hv).elim (fun hvl => Or.inr (hvl ▸ hp.last_mem)) Or.inl⟩, hSA⟩

/-- Let `d-f-⋯-e` be an extended path, and suppose no vertex between `f` and `e` other than `e` is
`X`-complete. Then `d` is not `X`-complete. Suppose it is. The term `s` is not adjacent to `d`, so
`s = c`. So `e` is not `X`-complete, and `l` is not on the extended path. Take a return path through
`A` that ends in `l`. Together with `d-f-⋯-e-c` it is an odd path, and its ends are its only
`X`-complete vertices. This is impossible. -/
theorem IsExtendedPath.not_vertexComplete_last_term [Finite V]
    (hq : IsExtendedPath G X A c d p q f e s) (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hno : ∀ v ∈ q, v ≠ e → ¬ VertexComplete G v X) :
    ¬ VertexComplete G d X := by
  intro hdX
  obtain rfl : s = c := hq.term_mem.resolve_left fun hsX => hq.not_adj_last (hdX s hsX).symm
  have hqX : ∀ v ∈ q, ¬ VertexComplete G v X := fun v hv hvX => by
    by_cases hve : v = e
    · exact h.not_adj_of_vertexComplete (hq.mem_right hp h hv) hvX (hve ▸ hq.adj_last)
    · exact hno v hv hve hvX
  have hlX := hp.vertexComplete_last h
  have hlq : l ∉ q := fun hl => hqX l hl hlX
  obtain ⟨S, a, hret, hSA⟩ := hp.exists_isReturnPath_to_last h
  -- The extended path is a proper initial part of the attaching path. Its vertices and `d` are not
  -- on `S` and have no neighbour there.
  have hdqS : ∀ v ∈ d :: q, v ∉ S ∧ ∀ w ∈ S, ¬ G.Adj v w := by
    obtain ⟨N, rfl⟩ := hq.isPrefix.resolve_right fun hpq => hlq (hpq.subset hp.last_mem)
    have hlN : l ∈ N := (List.mem_append.mp hp.last_mem).resolve_left hlq
    obtain ⟨n, N, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hlN)
    have hdq := h.isPathFrom_cons h.adj_last hq.isPathFrom (fun _ => hq.mem_right hp h) hq.adj_iff
    have hdp : IsPathFrom G ((d :: q) ++ n :: N) d l := hp.isPathFrom_cons h
    intro v hv
    obtain ⟨hvA, hva⟩ := hp.notMem_and_eq_last_of_adj h
      (List.mem_cons_of_mem z (List.mem_append_left (n :: N) hv))
    have hvl : v ≠ l := fun hvl => List.disjoint_of_nodup_append hdp.nodup (hvl ▸ hv) hlN
    refine ⟨fun hvS => (hSA v hvS).elim hvl hvA, fun w hw hvw => ?_⟩
    rcases hSA w hw with rfl | hwA
    · obtain rfl := ((hdp.isPathList.adj_iff_of_append hdq hdp.of_append_cons.2 hv hlN).mp hvw).1
      exact hp.not_adj_last_of_adj h hq.exists_not_adj
        (Or.inr (List.mem_append_left _ hq.last_mem)) hq.adj_last hvw
    · exact hvl (hva w hwA hvw)
  -- So `d-f-⋯-e-s` and `S` form a path. It is too long for a path of odd length whose ends are its
  -- only `X`-complete vertices.
  have hdqs := hq.isPathFrom_term hp h
  have hsdq : s ∉ d :: q := fun hs =>
    List.disjoint_of_nodup_append (l₁ := d :: q) hdqs.nodup hs (List.mem_singleton_self s)
  have hsplit : ∀ v ∈ d :: (q ++ [s]), v ∈ d :: q ∨ v = s := fun v hv => by
    simpa [or_assoc] using hv
  have hP := hdqs.append hret.isPathFrom (fun v hv => (hsplit v hv).elim (fun hv => (hdqS v hv).1)
    fun hvs hvS => h.term_notMem (Or.inr rfl) (hvs ▸ hret.mem_right hp h hvS)) fun v hv w hw => by
      rcases hsplit v hv with hv | rfl
      · exact iff_of_false ((hdqS v hv).2 w hw) fun hvs => hsdq (hvs.1 ▸ hv)
      · rw [hret.adj_iff w hw, and_iff_right rfl]
  have hlen : pathLength (d :: (q ++ [s]) ++ S) = q.length + S.length + 1 := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
    omega
  have h3 := hret.three_le_length hp h hq.exists_not_adj
  have heven := even_pathLength_of_complete_ends h.inF7.toInF5 hP (by omega) h.anticonnected
    (hP.not_vertexComplete_interior_of_only_ends fun w hw hwX => by
      rcases (by simpa [or_assoc] using hw : w = d ∨ w ∈ q ∨ w = s ∨ w ∈ S) with hw | hw | rfl | hw
      exacts [Or.inl hw, (hqX w hw hwX).elim, (h.not_vertexComplete hwX).elim,
        Or.inr ((hret.vertexComplete_iff w hw).mp hwX)]) hdX hlX
  rw [hlen] at heven
  exact Nat.not_odd_iff_even.mpr heven
    (((hq.odd_length hp h).add_odd (hret.odd_length hp h hq.exists_not_adj)).add_one)

end PaperLib.PerfectGraph
