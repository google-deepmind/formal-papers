/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.PathBesideRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# The parity of a path beside a rung

Let `f` be a path outside a hyperprism, and let `p` be a rung such that the only possible edges
between `f` and `p` join their first vertices and their last vertices. If one of these two edges is
missing, suppose that the end of `f` is seen from another strip. Then the parity of `f` tells
whether both edges are present or missing, or only one of them is present. This follows from the
hole formed by `f`, the rung and the vertices of the other strips.

## Main definitions


## Main results

* `IsHyperprism.odd_length_iff`: the parity of a path beside a rung
* `IsRung.exists_of_adj`: an edge between two rungs of a strip, except at the last vertex of
  the first rung and at the first vertex of the second one, gives a rung from the first vertex of
  the first rung to the last vertex of the second one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {A B : Set V} {f p q : List V}
  {s t u x y x' y' : V} {i k : Fin 3}

/-- A vertex of `A` in another strip that sees only `s` on `f` is a detour from `s` to the first
vertex of the rung. -/
private theorem isDetour (h : IsHyperprism G S A B) (hp : IsRung G (S k) A B p x y) (hik : i ≠ k)
    (hu : u ∈ S i) (huA : u ∈ A) (honly : SeesOnly G f s u) : IsDetour G f s p x u where
  seesOnly_path := honly
  seesOnly_rung := by
    refine ⟨fun hup => h.disjoint hik hu (hp.subset hup), fun z hz => ?_⟩
    have huB := Set.disjoint_left.mp h.disjoint_ends huA
    rw [h.adj_iff hik u hu z (hp.subset hz), hp.mem_a_iff hz]
    simp [huA, huB]

/-- In a hyperprism of a Berge graph, let `p` be a rung from `x` to `y`, and let `f` be a path from
`s` to `t` disjoint from `p` such that the only possible edges between `f` and `p` are `s x` and
`t y`. Suppose that `s x` is an edge or `s` is the only neighbour on `f` of a vertex of `A` in
another strip, and similarly for `t y` and `B`. Then `f` has an odd number of vertices exactly when
both edges are present or both are missing. -/
theorem IsHyperprism.odd_length_iff (h : IsHyperprism G S A B) (hG : IsBerge G)
    (hp : IsRung G (S k) A B p x y) (hf : MeetsRungAtEnds G f s t p x y)
    (hs : G.Adj s x ∨ ∃ i, i ≠ k ∧ ∃ u ∈ S i, u ∈ A ∧ SeesOnly G f s u)
    (ht : G.Adj t y ∨ ∃ i, i ≠ k ∧ ∃ v ∈ S i, v ∈ B ∧ SeesOnly G f t v) :
    Odd f.length ↔ (G.Adj s x ↔ G.Adj t y) := by
  obtain ⟨u, hu⟩ : ∃ u, ¬ G.Adj s x → u ∈ A ∧ IsDetour G f s p x u := by
    rcases hs with hs | ⟨i, hik, u, hu, huA, honly⟩
    exacts [⟨s, absurd hs⟩, ⟨u, fun _ => ⟨huA, isDetour h hp hik hu huA honly⟩⟩]
  obtain ⟨v, hv⟩ : ∃ v, ¬ G.Adj t y → v ∈ B ∧ IsDetour G f t p y v := by
    rcases ht with ht | ⟨i, hik, v, hv, hvB, honly⟩
    · exact ⟨t, absurd ht⟩
    · have hd := (isDetour h.swap hp.swap hik hv hvB honly).seesOnly_rung
      exact ⟨v, fun _ => ⟨hvB, honly, hd.congr fun _ => List.mem_reverse.symm⟩⟩
  have hodd := h.odd_length hG hp
  have h2 := hp.isPathFrom.two_le_length_of_ends_ne (h.ne hp)
  have h1 := hf.isPathFrom.isPathList.length_pos
  rw [← hf.even_length_add_iff hG hp.isPathFrom
    (by rw [Nat.odd_iff] at hodd; omega) (fun hn => (hu hn).2) (fun hn => (hv hn).2) fun hn hn' =>
      ⟨fun he => Set.disjoint_left.mp h.disjoint_ends (hu hn).1 (he ▸ (hv hn').1),
        h.not_adj hG (hu hn).1 (hv hn').1⟩, Nat.even_add', iff_true_right hodd]

/-- Let `p` be a rung from `x` to `y`, and let `q` be a rung of the same strip from `x'` to `y'`. If
a vertex of `p` other than `y` is adjacent to a vertex of `q` other than `x'`, then there is a rung
from `x` to `y'`. -/
theorem IsRung.exists_of_adj {S : Set V} (hp : IsRung G S A B p x y)
    (hq : IsRung G S A B q x' y') (hxy : x ≠ y) (hxy' : x' ≠ y') {z w : V} (hz : z ∈ p)
    (hzy : z ≠ y) (hw : w ∈ q) (hwx : w ≠ x') (hzw : G.Adj z w) : ∃ l, IsRung G S A B l x y' := by
  obtain ⟨l, hl, hlS⟩ := ConnectedSet.exists_isPathFrom
    (hp.isPathFrom.connectedSet_sdiff_last.union hq.isPathFrom.connectedSet_sdiff_first
    (Or.inr ⟨z, ⟨hz, hzy⟩, w, ⟨hw, hwx⟩, hzw⟩)) (Or.inl ⟨hp.isPathFrom.ends_mem.1, hxy⟩)
    (Or.inr ⟨hq.isPathFrom.ends_mem.2, hxy'.symm⟩)
  refine ⟨l, hl, fun hv => ?_, fun {v} hv => ⟨fun hvA => ?_, fun he => he ▸ hp.a_mem⟩,
    fun {v} hv => ⟨fun hvB => ?_, fun he => he ▸ hq.b_mem⟩⟩
  · exact (hlS _ hv).elim (fun h => hp.subset h.1) fun h => hq.subset h.1
  · exact (hlS _ hv).elim (fun h => (hp.mem_a_iff h.1).mp hvA) fun h =>
      absurd ((hq.mem_a_iff h.1).mp hvA) h.2
  · exact (hlS _ hv).elim (fun h => absurd ((hp.mem_b_iff h.1).mp hvB) h.2) fun h =>
      (hq.mem_b_iff h.1).mp hvB

end PaperLib.PerfectGraph
