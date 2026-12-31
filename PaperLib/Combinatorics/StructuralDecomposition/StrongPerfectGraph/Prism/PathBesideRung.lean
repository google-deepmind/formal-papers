/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import Mathlib.Tactic.TypeStar

/-!
# The parity of a path beside another path

Let `p` be a path from `u` to `v` and `R` a disjoint path from `a` to `b`, and suppose that the only
possible edges between them are `ua` and `vb`. In a prism or a hyperprism this happens for a path
`p` that joins the two triangles and for a path `R` of the prism. This file finds the parity of the
two paths together. If both edges are present, then the two paths form a hole, so in a Berge graph
they have an even number of vertices together. A missing edge is replaced by a detour through one
more vertex. So the number is even exactly when both edges are present or both are missing.

## Main definitions

* `MeetsRungAtEnds`: the path sees the other path at most at the two ends
* `IsDetour`: a vertex that sees one given vertex on each of the two paths

## Main results

* `MeetsRungAtEnds.even_length_add_iff`: the parity of the two paths together

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {p R : List V} {u v a b x y : V}

/-- The path `p` from `u` to `v` avoids `R`, and the only possible edges between `p` and `R` are
`u a` and `v b`. -/
structure MeetsRungAtEnds (G : SimpleGraph V) (p : List V) (u v : V) (R : List V) (a b : V) :
    Prop where
  /-- The list `p` is a path from `u` to `v`. -/
  isPathFrom : IsPathFrom G p u v
  /-- The path avoids `R`. -/
  notMem : ∀ z ∈ p, z ∉ R
  /-- The only possible edges between `p` and `R` are `u a` and `v b`. -/
  adj : ∀ z ∈ p, ∀ y ∈ R, G.Adj z y → (z = u ∧ y = a) ∨ (z = v ∧ y = b)

/-- The vertex `x` lies on neither of `p` and `R`. Its only neighbour on `p` is `u`, and its only
neighbour on `R` is `a`. -/
structure IsDetour (G : SimpleGraph V) (p : List V) (u : V) (R : List V) (a x : V) : Prop where
  /-- The only neighbour on `p` is `u`. -/
  seesOnly_path : SeesOnly G p u x
  /-- The only neighbour on `R` is `a`. -/
  seesOnly_rung : SeesOnly G R a x

/-- Reversing both paths keeps the condition on the edges between them. -/
private theorem MeetsRungAtEnds.reverse (h : MeetsRungAtEnds G p u v R a b) :
    MeetsRungAtEnds G p.reverse v u R.reverse b a where
  isPathFrom := h.isPathFrom.reverse
  notMem z hz hzR := h.notMem z (List.mem_reverse.mp hz) (List.mem_reverse.mp hzR)
  adj z hz y hy hadj :=
    (h.adj z (List.mem_reverse.mp hz) y (List.mem_reverse.mp hy) hadj).symm

/-- If `u a` is not an edge, then a detour from `u` to `a` can be put in front of the path. The
longer path starts with a neighbour of `a`. -/
private theorem MeetsRungAtEnds.cons (h : MeetsRungAtEnds G p u v R a b) (hua : ¬ G.Adj u a)
    (hx : IsDetour G p u R a x) : MeetsRungAtEnds G (x :: p) x v R a b where
  isPathFrom := h.isPathFrom.cons_of_seesOnly hx.seesOnly_path
  notMem := List.forall_mem_cons.mpr ⟨hx.seesOnly_rung.notMem, h.notMem⟩
  adj z hz y hy hadj := by
    rcases List.mem_cons.mp hz with hzx | hz
    · exact Or.inl ⟨hzx, (hx.seesOnly_rung.adj_iff y hy).mp (hzx ▸ hadj)⟩
    · rcases h.adj z hz y hy hadj with ⟨hzu, hya⟩ | hzv
      · rw [hzu, hya] at hadj
        exact absurd hadj hua
      · exact Or.inr hzv

/-- If both `u a` and `v b` are edges, then the two paths form a hole. -/
private theorem MeetsRungAtEnds.even_of_adj_of_adj (hG : IsBerge G)
    (h : MeetsRungAtEnds G p u v R a b) (hR : IsPathFrom G R a b) (hlen : 4 ≤ p.length + R.length)
    (hua : G.Adj u a) (hvb : G.Adj v b) : Even (p.length + R.length) := by
  refine even_length_add_of_ends_joined hG h.isPathFrom hR h.notMem
    (fun z hz y hy => ⟨h.adj z hz y hy, ?_⟩) hlen
  rintro (⟨hzu, hya⟩ | ⟨hzv, hyb⟩)
  · rw [hzu, hya]
    exact hua
  · rw [hzv, hyb]
    exact hvb

/-- If only `v b` is an edge, then a detour from `u` to `a` completes a hole. -/
private theorem MeetsRungAtEnds.not_even_of_not_adj_of_adj (hG : IsBerge G)
    (h : MeetsRungAtEnds G p u v R a b) (hR : IsPathFrom G R a b) (hlen : 4 ≤ p.length + R.length)
    (hua : ¬ G.Adj u a) (hvb : G.Adj v b) (hx : IsDetour G p u R a x) :
    ¬ Even (p.length + R.length) := by
  have heven := (h.cons hua hx).even_of_adj_of_adj hG hR (by rw [List.length_cons]; omega)
    ((hx.seesOnly_rung.adj_iff a hR.ends_mem.1).mpr rfl) hvb
  rwa [List.length_cons, Nat.add_right_comm, Nat.even_add_one] at heven

/-- If only `u a` is an edge, then a detour from `v` to `b` completes a hole. -/
private theorem MeetsRungAtEnds.not_even_of_adj_of_not_adj (hG : IsBerge G)
    (h : MeetsRungAtEnds G p u v R a b) (hR : IsPathFrom G R a b) (hlen : 4 ≤ p.length + R.length)
    (hua : G.Adj u a) (hvb : ¬ G.Adj v b) (hy : IsDetour G p v R b y) :
    ¬ Even (p.length + R.length) := by
  have hodd := h.reverse.not_even_of_not_adj_of_adj hG hR.reverse
    (by rwa [List.length_reverse, List.length_reverse]) hvb hua
    ⟨hy.seesOnly_path.reverse, hy.seesOnly_rung.reverse⟩
  rwa [List.length_reverse, List.length_reverse] at hodd

/-- In a Berge graph, let `p` be a path from `u` to `v` and `R` a disjoint path from `a` to `b` such
that the only possible edges between them are `u a` and `v b`. If `u a` is not an edge, let `x` be a
detour from `u` to `a`, and if `v b` is not an edge, let `y` be a detour from `v` to `b`. If both
are missing, suppose that `x` and `y` are different and nonadjacent. Then `p` and `R` have an even
number of vertices together exactly when both edges are present or both are missing. -/
theorem MeetsRungAtEnds.even_length_add_iff (hG : IsBerge G) (h : MeetsRungAtEnds G p u v R a b)
    (hR : IsPathFrom G R a b) (hlen : 4 ≤ p.length + R.length)
    (hx : ¬ G.Adj u a → IsDetour G p u R a x) (hy : ¬ G.Adj v b → IsDetour G p v R b y)
    (hxy : ¬ G.Adj u a → ¬ G.Adj v b → x ≠ y ∧ ¬ G.Adj x y) :
    Even (p.length + R.length) ↔ (G.Adj u a ↔ G.Adj v b) := by
  by_cases hua : G.Adj u a <;> by_cases hvb : G.Adj v b
  · exact iff_of_true (h.even_of_adj_of_adj hG hR hlen hua hvb) (iff_of_true hua hvb)
  · exact iff_of_false (h.not_even_of_adj_of_not_adj hG hR hlen hua hvb (hy hvb))
      fun hiff => hvb (hiff.mp hua)
  · exact iff_of_false (h.not_even_of_not_adj_of_adj hG hR hlen hua hvb (hx hua))
      fun hiff => hua (hiff.mpr hvb)
  · obtain ⟨hne, hnadj⟩ := hxy hua hvb
    have hx := hx hua
    have hy := hy hvb
    have hv := h.isPathFrom.ends_mem.2
    -- The vertex `y` is also a detour for the longer path `x :: p`.
    have hy' : IsDetour G (x :: p) v R b y :=
      ⟨⟨fun hmem => (List.mem_cons.mp hmem).elim (fun hyx => hne hyx.symm) hy.seesOnly_path.notMem,
        List.forall_mem_cons.mpr ⟨iff_of_false (fun hadj => hnadj hadj.symm)
          fun hxv => hx.seesOnly_path.notMem (hxv ▸ hv), hy.seesOnly_path.adj_iff⟩⟩,
        hy.seesOnly_rung⟩
    have hodd := (h.cons hua hx).not_even_of_adj_of_not_adj hG hR
      (by rw [List.length_cons]; omega)
      ((hx.seesOnly_rung.adj_iff a hR.ends_mem.1).mpr rfl) hvb hy'
    rw [List.length_cons, Nat.add_right_comm, Nat.even_add_one, not_not] at hodd
    exact iff_of_true hodd (iff_of_false hua hvb)

/-! ### Examples -/

/-- The graph used in the witnesses below: the cycle `0 1 3 2 4`. -/
private def besideRungWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y =>
    (x, y) ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 3), (3, 2), (2, 4), (4, 0)]

private instance : DecidableRel besideRungWitness.Adj := fun x y => by
  unfold besideRungWitness; infer_instance

/-- The only edge between the paths `0 1` and `2 3` joins their last vertices. -/
example : MeetsRungAtEnds besideRungWitness [0, 1] 0 1 [2, 3] 2 3 :=
  ⟨isPathFrom_pair (by decide), by decide, by decide⟩

/-- The vertex `4` is a detour from `0` to `2`. -/
example : IsDetour besideRungWitness [0, 1] 0 [2, 3] 2 4 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end PaperLib.PerfectGraph
