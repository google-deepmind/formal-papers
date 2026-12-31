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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Two vertices on the way to `A_{n+1}`

Let `x₀, …, x_{n+4}` be a `Y`-diamond for which no smaller system has a hub containing `Y`, and
suppose `x_{n+3}` has no neighbour in `A_{n+1}`. Let `q ∈ A_{n+2}` be adjacent to `x_{n+4}` and
`x_{n+3}`. On a path from `q` to `A_{n+1}`, let `c` be the second vertex, and let `S` be the union
of `A_{n+1}` and the later vertices. This file shows that `x_{n+3}` has no neighbour in `S ∪ {c}` if
`x_{n+4}` has none.

## Main results

* `IsYDiamond.not_adj_of_mem_union_singleton`: `x_{n+3}` has no neighbour in `S ∪ {c}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
  {Y S : Set V} {q c : V}

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond such that `x_{n+3}` has no neighbour in `A_{n+1}` and no
`Y' ⊇ Y` has a smaller system. Let `q ∈ A_{n+2}` be adjacent to `x_{n+4}` and `x_{n+3}`, and let
`S` be a connected set with `A_{n+1} ⊆ S ⊆ A_{n+2}`. If neither `q` nor `x_{n+4}` has a neighbour in
`S`, then `x_{n+3}` has none either. An even antipath from `q` to `x_{n+3}` becomes odd by adding
`x_{n+4}`. If `x_{n+3}` had a neighbour in `S`, then all internal vertices of the odd antipath
would have one, and so would one of its ends `q` and `x_{n+4}`. -/
private theorem IsYDiamond.not_adj_of_mem_set (hG : InF7 G) (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ (n + 4) Y')
    (h3A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 3)) a)
    (hq : q ∈ wheelSystemA G z A₀ x (n + 2)) (hq4 : G.Adj q (x (n + 4)))
    (hq3 : G.Adj q (x (n + 3))) (hS : IsIntermediateSet G z A₀ x n S)
    (hqS : ∀ s ∈ S, ¬ G.Adj q s) (h4S : ∀ s ∈ S, ¬ G.Adj (x (n + 4)) s) :
    ∀ s ∈ S, ¬ G.Adj (x (n + 3)) s := by
  intro s hs h3s
  have hws := hd.isWheelSystem
  have hzX := hws.vertexComplete_z_wheelSystemX (show n + 2 ≤ n + 4 by omega)
  obtain ⟨Q, hQ, hQX, heven⟩ :=
    hd.exists_even_antipath hG.isBerge hframe h3A hq hq3.symm hnone
  obtain ⟨hR, hRX, hlen⟩ := hQ.reverse.concat_of_vertexComplete
    (fun y hy => hQX y (mem_interior_reverse.mp hy)) hq4.symm hd.vertexComplete_last
    (hws.term_ne le_rfl (Nat.le_succ _) (by omega)) hd.not_adj_last
  rw [pathLength_reverse] at hlen
  rcases exists_adj_end_of_odd_antipath hG.isBerge hS.connectedSet (hS.center_notMem hws)
      (fun _ ha => hS.not_adj_center ha) hR (hlen ▸ heven.add_one) hq4
      (fun y hy => (hRX y hy).elim (hS.exists_adj hframe hws) fun h => ⟨s, hs, h ▸ h3s⟩)
      (fun y hy => (hRX y hy).elim (hzX y) fun h => h ▸ hws.adj _ (Nat.le_succ _)) with
    ⟨b, hb, h⟩ | ⟨b, hb, h⟩
  exacts [hqS b hb h, h4S b hb h]

/-- In the setting of `IsYDiamond.not_adj_of_mem_set`, let `c ∈ A_{n+2}` be adjacent to `q`, not
adjacent to `x_{n+4}`, and have a neighbour in `S`. If `x_{n+3}` has no neighbour in `S`, then it is
not adjacent to `c`. Otherwise an even antipath from `x_{n+3}` to `c` has just one internal vertex
`x_j`. The set `S ∪ {x_j, z, x_{n+4}}` then catches the triangle `{x_{n+3}, q, c}`. In it, `z` is
the only neighbour of `x_{n+3}`, and all neighbours of `c` are in `S`. So the set contains neither a
common neighbour of `q` and `c` nor a reflection of the triangle. -/
private theorem IsYDiamond.not_adj_second (hG : InF7 G) (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ (n + 4) Y')
    (hq : q ∈ wheelSystemA G z A₀ x (n + 2)) (hq4 : G.Adj q (x (n + 4))) (hq3 : G.Adj q (x (n + 3)))
    (hS : IsIntermediateSet G z A₀ x n S) (hqS : ∀ s ∈ S, ¬ G.Adj q s)
    (h3S : ∀ s ∈ S, ¬ G.Adj (x (n + 3)) s) (hc : c ∈ wheelSystemA G z A₀ x (n + 2))
    (hqc : G.Adj q c) (hcS : ∃ s ∈ S, G.Adj c s) (h4c : ¬ G.Adj (x (n + 4)) c) :
    ¬ G.Adj (x (n + 3)) c := by
  intro h3c
  have hws := hd.isWheelSystem
  have hle := Nat.le_succ (n + 3)
  have hzc : ¬ G.Adj z c := wheelSystemA_no_nbr hc
  obtain ⟨Q, hQ, hQX, heven⟩ := hd.exists_even_antipath hG.isBerge hframe
    (fun a ha => h3S a (hS.lower_subset ha)) hc h3c hnone
  obtain ⟨_, ⟨j, hj, rfl⟩, -, h3j, hjc, -⟩ := exists_middle_vertex_of_even_antipath hG.toInF5
    hS.connectedSet hQ hQX heven (hws.adj _ hle) (hws.vertexComplete_z_wheelSystemX (by omega)) hzc
    h3S (fun _ hs => hS.not_adj_center hs) hcS fun y hy => hS.exists_adj hframe hws hy
  have hF : ConnectedSet G (S ∪ {x j} ∪ {z} ∪ {x (n + 4)}) :=
    ConnectedSet.union_singleton (ConnectedSet.union_singleton
      (hS.connectedSet.union_singleton (hS.exists_adj hframe hws ⟨j, hj, rfl⟩))
      ⟨x j, Or.inr rfl, hws.adj j (by omega)⟩) ⟨z, Or.inr rfl, (hws.adj _ le_rfl).symm⟩
  have hmem : ∀ f ∈ S ∪ {x j} ∪ {z} ∪ {x (n + 4)}, f ∈ S ∨ f = x j ∨ f = z ∨ f = x (n + 4) := by
    intro f hf
    simpa only [Set.mem_union, Set.mem_singleton_iff, or_assoc] using hf
  have hnotF : ∀ f ∈ wheelSystemA G z A₀ x (n + 2), G.Adj (x (n + 3)) f →
      f ∉ S ∪ {x j} ∪ {z} ∪ {x (n + 4)} := by
    intro f hf h3f h
    rcases hmem f h with h | rfl | rfl | rfl
    exacts [h3S f h h3f, hws.term_notMem_wheelSystemA (by omega) hf,
      hws.z_notMem_wheelSystemA (by omega) hf, hws.term_notMem_wheelSystemA le_rfl hf]
  have h3F : x (n + 3) ∉ S ∪ {x j} ∪ {z} ∪ {x (n + 4)} := fun h => by
    rcases hmem _ h with h | h | h | h
    exacts [hS.term_notMem hws hle h, h3j.1 h, hws.ne_z _ hle h,
      hws.term_ne hle le_rfl (by omega) h]
  have hcatch : Catches G (S ∪ {x j} ∪ {z} ∪ {x (n + 4)}) {x (n + 3), q, c} :=
    catches_of_adj hq3.symm h3c hqc hF h3F (hnotF q hq hq3.symm) (hnotF c hc h3c)
      ⟨z, Or.inl (Or.inr rfl), (hws.adj _ hle).symm⟩ ⟨x (n + 4), Or.inr rfl, hq4⟩
      (hcS.imp fun _ h => ⟨Or.inl (Or.inl (Or.inl h.1)), h.2⟩)
  have h3z : ∀ f ∈ S ∪ {x j} ∪ {z} ∪ {x (n + 4)}, G.Adj (x (n + 3)) f → f = z := by
    intro f hf h
    rcases hmem f hf with hf | rfl | hf | rfl
    exacts [(h3S f hf h).elim, (h3j.2 h).elim, hf, (hd.not_adj_last h.symm).elim]
  have hcF : ∀ f ∈ S ∪ {x j} ∪ {z} ∪ {x (n + 4)}, G.Adj c f → f ∈ S := by
    intro f hf h
    rcases hmem f hf with hf | rfl | rfl | rfl
    exacts [hf, (hjc.2 h.symm).elim, (hzc h.symm).elim, (h4c h.symm).elim]
  rcases cases_of_catches_of_unique_neighbour hG hcatch h3z with
    h | h | ⟨f, hf, hqf, hcf⟩ | ⟨v, -, w, hw, h⟩
  exacts [wheelSystemA_no_nbr hq h.symm, hzc h.symm, hqS f (hcF f hf hcf) hqf,
    hS.not_adj_center (hcF w hw h.adj₃) h.reflection_adj₁₃]

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond such
that `x_{n+3}` has no neighbour in `A_{n+1}` and no `Y' ⊇ Y` has a diamond or square that is smaller
than one of height `n + 4`. Let `q ∈ A_{n+2}` be adjacent to `x_{n+4}` and `x_{n+3}`, and let
`c ∈ A_{n+2}` be adjacent to `q`. Let `S` be a connected set with `A_{n+1} ⊆ S ⊆ A_{n+2}` that
contains a neighbour of `c` but no neighbour of `q`. If `x_{n+4}` has no neighbour in `S ∪ {c}`,
then `x_{n+3}` has none either. -/
theorem IsYDiamond.not_adj_of_mem_union_singleton (hG : InF7 G) (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ (n + 4) Y')
    (h3A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 3)) a)
    (hq : q ∈ wheelSystemA G z A₀ x (n + 2)) (hq4 : G.Adj q (x (n + 4)))
    (hq3 : G.Adj q (x (n + 3))) (hS : IsIntermediateSet G z A₀ x n S)
    (hqS : ∀ s ∈ S, ¬ G.Adj q s) (hc : c ∈ wheelSystemA G z A₀ x (n + 2)) (hqc : G.Adj q c)
    (hcS : ∃ s ∈ S, G.Adj c s) (h4 : ∀ a ∈ S ∪ {c}, ¬ G.Adj (x (n + 4)) a) :
    ∀ a ∈ S ∪ {c}, ¬ G.Adj (x (n + 3)) a := by
  have h3S := hd.not_adj_of_mem_set hG hframe hnone h3A hq hq4 hq3 hS hqS fun s hs =>
    h4 s (Or.inl hs)
  rintro a (ha | rfl)
  exacts [h3S a ha, hd.not_adj_second hG hframe hnone hq hq4 hq3 hS hqS h3S hc hqc hcS
    (h4 _ (Or.inr rfl))]

end PaperLib.PerfectGraph
