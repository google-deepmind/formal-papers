/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.GraphMinor.TTree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Paths and holes after adjoining a vertex

The graph `G.attachCliqueGraph S` is `G` with one new vertex `none`, adjacent exactly to the
vertices of `S`. An old vertex `a` becomes `some a`. This file compares the paths, holes and
antiholes of `G` with those of the new graph.

## Main results

* `isPathFrom_map_some`: paths of `G` are those of `G.attachCliqueGraph S` that avoid the new vertex
* `even_length_of_attachCliqueGraph_hole`, `even_length_of_attachCliqueGraph_antihole`: if `G` is
  Berge, then holes and antiholes that avoid the new vertex are even
* `IsHoleList.exists_path_of_attachCliqueGraph`,
  `IsHoleList.exists_antipath_of_attachCliqueGraph_compl`: deleting the new vertex from a hole or an
  antihole leaves a path or an antipath of `G`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} (G : SimpleGraph V) (S : Set V)

/-- Paths of `G` from `u` to `v` are exactly the paths of `G.attachCliqueGraph S` from `some u` to
`some v` avoiding the new vertex. -/
theorem isPathFrom_map_some (p : List V) (u v : V) :
    IsPathFrom G p u v ↔ IsPathFrom (G.attachCliqueGraph S) (p.map some) (some u) (some v) :=
  (isPathFrom_map_iff (SimpleGraph.attachCliqueGraphSomeEmbedding G S)).symm

/-- A list avoiding the new vertex is the image of a list of old vertices. -/
private theorem exists_eq_map_some {ℓ : List (Option V)} (h : ∀ x ∈ ℓ, x ≠ none) :
    ∃ ℓ₀ : List V, ℓ₀.map some = ℓ := by
  rw [← Set.mem_range, Set.range_list_map]
  exact fun x hx => Option.ne_none_iff_exists.mp (h x hx)

/-! ### Holes and antiholes of the new graph -/

variable {G S} {c : List (Option V)}

/-- If `G` is Berge, then every hole of `G.attachCliqueGraph S` that avoids the new vertex is
even. -/
theorem even_length_of_attachCliqueGraph_hole (hG : IsBerge G)
    (hc : IsHoleList (G.attachCliqueGraph S) c) (hz : none ∉ c) : Even c.length := by
  obtain ⟨c, rfl⟩ := exists_eq_map_some fun x hx h => hz (h ▸ hx)
  rw [List.length_map]
  exact hG.even_of_isHoleList
    ((isHoleList_map_iff (SimpleGraph.attachCliqueGraphSomeEmbedding G S)).mp hc)

/-- If `G` is Berge, then every antihole of `G.attachCliqueGraph S` that avoids the new vertex is
even. -/
theorem even_length_of_attachCliqueGraph_antihole (hG : IsBerge G)
    (hc : IsHoleList (G.attachCliqueGraph S)ᶜ c) (hz : none ∉ c) : Even c.length := by
  obtain ⟨c, rfl⟩ := exists_eq_map_some fun x hx h => hz (h ▸ hx)
  rw [List.length_map]
  exact hG.even_of_isHoleList_compl ((isHoleList_map_iff (SimpleGraph.Embedding.complEquiv
    (SimpleGraph.attachCliqueGraphSomeEmbedding G S))).mp hc)

/-- Let the graph `K` contain `H` on its old vertices. Deleting the new vertex from a hole of `K`
leaves a path of `H`, and the new vertex sees its two ends but no internal vertex. -/
private theorem exists_path_of_hole {H : SimpleGraph V} {K : SimpleGraph (Option V)} (f : H ↪g K)
    (hf : ⇑f = some) (hc : IsHoleList K c) (hz : none ∈ c) :
    ∃ (q : List V) (a b : V), IsPathFrom H q a b ∧ q.length + 1 = c.length ∧ K.Adj none (some a) ∧
      K.Adj none (some b) ∧ ∀ w ∈ interior q, ¬ K.Adj none (some w) := by
  obtain ⟨q, a, b, hq, hqlen, hmem, hadj⟩ := hc.exists_path_minus_vertex hz
  obtain ⟨q, rfl⟩ := exists_eq_map_some fun x hx => ((hmem x).mp hx).2
  obtain ⟨ha, hb⟩ := hq.ends_mem
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hb
  have hqH : IsPathFrom H q a b := (isPathFrom_map_iff f).mp (by simpa only [hf] using hq)
  refine ⟨q, a, b, hqH, by rw [← hqlen, List.length_map], (hadj _ ha).mpr (Or.inl rfl),
    (hadj _ hb).mpr (Or.inr rfl), fun w hw hwz => ?_⟩
  obtain ⟨hwq, hwa, hwb⟩ := hqH.mem_interior_iff.mp hw
  exact ((hadj (some w) (List.mem_map_of_mem hwq)).mp hwz).elim
    (fun h => hwa (Option.some_injective _ h)) fun h => hwb (Option.some_injective _ h)

/-- Deleting the new vertex from a hole of `G.attachCliqueGraph S` leaves a path of `G`. Its two
ends lie in `S` and its internal vertices do not. -/
theorem IsHoleList.exists_path_of_attachCliqueGraph (hc : IsHoleList (G.attachCliqueGraph S) c)
    (hz : none ∈ c) :
    ∃ (q : List V) (a b : V), IsPathFrom G q a b ∧ q.length + 1 = c.length ∧ a ∈ S ∧ b ∈ S ∧
      ∀ w ∈ interior q, w ∉ S :=
  exists_path_of_hole (SimpleGraph.attachCliqueGraphSomeEmbedding G S) rfl hc hz

/-- Deleting the new vertex from an antihole of `G.attachCliqueGraph S` leaves an antipath of `G`.
Its two ends are adjacent and lie outside `S`, and its internal vertices lie in `S`. -/
theorem IsHoleList.exists_antipath_of_attachCliqueGraph_compl
    (hc : IsHoleList (G.attachCliqueGraph S)ᶜ c) (hz : none ∈ c) :
    ∃ (q : List V) (a b : V), IsAntipathFrom G q a b ∧ q.length + 1 = c.length ∧ a ∉ S ∧ b ∉ S ∧
      G.Adj a b ∧ ∀ w ∈ interior q, w ∈ S := by
  obtain ⟨q, a, b, hq, hqlen, ha, hb, hint⟩ := exists_path_of_hole (SimpleGraph.Embedding.complEquiv
    (SimpleGraph.attachCliqueGraphSomeEmbedding G S)) rfl hc hz
  have hq2 : 2 ≤ pathLength q := by
    have := hc.four_le_length
    rw [pathLength.eq_1]
    omega
  exact ⟨q, a, b, hq, hqlen, ha.2, hb.2, by_contra fun hab => hq.not_adj_of_two_le_pathLength hq2
    ⟨hq.ends_ne (by omega), hab⟩,
    fun w hw => by_contra fun hwS => hint w hw ⟨by simp, hwS⟩⟩

end PaperLib.PerfectGraph
