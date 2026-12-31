/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.AttachingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.OddLeapPath
import Mathlib.Tactic.TypeStar

/-!
# The hub sees the attaching path

In the situation of the last-term theorem, let `d-f-⋯-l` be an attaching path. Unless there is a
wheel with hub `Y`, some term is adjacent to neither `d` nor `f`. In this case the attaching path
can also be chosen so that every member of `Y` has a neighbour on `d-f-⋯-l` or in `A`.

## Main results

* `LastTermSetup.exists_wheel_or_exists_isAttachingPath`: the wheel or the attaching path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f g l s y : V} {p : List V}

/-- Let `d-f-⋯-l` be an attaching path. Then there is a wheel with hub `Y`, or some term is adjacent
to neither `d` nor `f`. An antipath from `d` to `f` through the terms gives this. If it is even, its
middle vertex is such a term. If it is odd, then `f` has a neighbour in `A`. In this case `c` is not
adjacent to `f`, and if `c` is adjacent to `d`, then there is a wheel. -/
private theorem IsAttachingPath.exists_wheel_or_exists_not_adj [Finite V]
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) :
    (∃ C, IsWheel G C Y) ∨ ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f := by
  have hfB := hp.mem f hp.first_mem
  obtain ⟨Q, hQ, hQX⟩ := h.anticonnected_union.exists_antipath_interior_in h.not_vertexComplete_last
    (h.not_vertexComplete_right f hfB)
  rcases Nat.even_or_odd (pathLength Q) with heven | hodd
  · obtain ⟨s, hs, -, h1, h2, -⟩ := exists_middle_vertex_of_even_antipath h.inF7.toInF5
      (hp.connectedSet_union_sdiff h) hQ hQX heven h.adj_last h.adj_term (h.not_adj f hfB)
      (fun a ha => hp.not_adj_of_mem_union_sdiff h ha)
      (fun a ha => h.not_adj a (hp.union_sdiff_subset h ha)) hp.exists_adj_union_sdiff
      fun w hw => (h.exists_adj_term w hw).imp fun a ha => ⟨Or.inl ha.1, ha.2⟩
    exact Or.inr ⟨s, hs, fun hadj => h1.2 hadj.symm, h2.2⟩
  · have hfA : ∃ a ∈ A, G.Adj f a :=
      (exists_adj_end_of_odd_antipath h.inF7.isBerge h.connectedSet_left
        (fun hz => h.center_notMem (h.subset hz)) (fun a ha => h.not_adj a (h.subset ha)) hQ hodd
        hp.adj_first (fun w hw => h.exists_adj_term w (hQX w hw))
        fun w hw => h.adj_term w (hQX w hw)).resolve_left
        fun ⟨a, ha, hda⟩ => h.not_adj_last a ha hda
    by_cases hcd : G.Adj c d
    · exact Or.inl (h.exists_wheel hcd ⟨f, hfB, hp.adj_first.symm, hfA⟩)
    · exact Or.inr ⟨c, Or.inr rfl, hcd, h.not_adj_of_vertexComplete hfB
        (h.vertexComplete_of_adj f hfB (hp.notMem f hp.first_mem) hfA)⟩

/-- Let `y ∈ Y` have no neighbour in `A ∪ {d}`, and let `y` have a neighbour in `p`. No other member
of `Y` misses `A ∪ {d}`, so every member of `Y` has a neighbour in `A ∪ {d} ∪ p`. -/
private theorem LastTermSetup.hubHasNeighbours_of_exceptional (h : LastTermSetup G Y X A B z c d)
    (hy : y ∈ Y) (hyd : ¬ G.Adj y d) (hyA : ∀ a ∈ A, ¬ G.Adj y a) (hyp : ∃ a ∈ p, G.Adj y a) :
    HubHasNeighbours G Y A d p := by
  have key : ∀ w, ¬ G.Adj w d → (∀ a ∈ A, ¬ G.Adj w a) → VertexAnticomplete G w (A ∪ {d}) :=
    fun w h1 h2 a ha => ha.elim (h2 a) fun had => had ▸ h1
  intro w hw
  by_contra! hno
  obtain rfl : w = y := h.subsingleton
    ⟨hw, key w hno.1 fun a ha => hno.2 a (Or.inl ha)⟩ ⟨hy, key y hyd hyA⟩
  obtain ⟨a, ha, hadj⟩ := hyp
  exact hno.2 a (Or.inr ha) hadj

/-- Let `d-f-⋯-l` be an attaching path. Let `y ∈ Y` have no neighbour in `A ∪ {d, f, …, l}`. Then
`y` and `d` have a common neighbour in `B`. To see this, add to `A ∪ {f, …, l}` a path from it to
`y` through `B`. The result is a connected set `F` in which `y` has just one neighbour. If a path
from `d` to `y` through `F` has more than three vertices, then some term `s` misses it. The triangle
`{z, s, y}` and the vertex `d` then give the common neighbour. -/
private theorem IsAttachingPath.exists_common_neighbour [Finite V]
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) (hy : y ∈ Y)
    (hyd : ¬ G.Adj y d) (hyD : ∀ a ∈ A ∪ {v | v ∈ p}, ¬ G.Adj y a) :
    ∃ g ∈ B, G.Adj y g ∧ G.Adj d g := by
  have hf : f ∈ A ∪ {v | v ∈ p} := Or.inr hp.first_mem
  have hyA : VertexAnticomplete G y (A ∪ {d}) := fun a ha =>
    ha.elim (fun ha => hyD a (Or.inl ha)) fun had => had ▸ hyd
  -- The path `W` runs from `y` to the first vertex in `A ∪ {f, …, l}`.
  obtain ⟨b, ⟨-, hbD⟩, W, hW, hW0, hWB, -⟩ := h.connectedSet_right.exists_path_to_first_target
    (B := A ∪ {v | v ∈ p}) (h.exists_adj_hub y hy hyA) ⟨f, hp.union_subset h hf, hf⟩ fun hm =>
    h.hub_notMem hy (hp.union_subset h hm)
  obtain ⟨W, rfl⟩ := List.head?_eq_some_iff.mp hW.head?_eq
  obtain ⟨r, hWr, hyW, hyr⟩ := hW.exists_of_cons (by rintro rfl; simp [pathLength] at hW0)
  have hrW := hWr.ends_mem.1
  have hF : ConnectedSet G ((A ∪ {v | v ∈ p}) ∪ {v | v ∈ W}) :=
    (hp.connectedSet h).union hWr.isPathList.connectedSet_setOf_mem
      (Or.inl ⟨b, hbD, hWr.ends_mem.2⟩)
  have hFB : (A ∪ {v | v ∈ p}) ∪ {v | v ∈ W} ⊆ B := Set.union_subset (hp.union_subset h) fun v hv =>
    hWB v (List.mem_cons_of_mem _ hv) (ne_of_mem_of_not_mem hv hyW)
  have hyF : ∀ v ∈ (A ∪ {v | v ∈ p}) ∪ {v | v ∈ W}, G.Adj y v → v = r := fun v hv hyv =>
    hv.elim (fun hv => (hyD v hv hyv).elim) fun hv => (hyr v hv).mp hyv
  -- Now take a path from `d` to `y` through this set.
  obtain ⟨L, hL, hLF⟩ := hF.exists_path_interior_in ⟨f, Or.inl hf, hp.adj_first⟩
    ⟨r, Or.inr hrW, (hyr r hrW).mpr rfl⟩
  have hdy : d ≠ y := fun hd => h.last_notMem_hub (hd ▸ hy)
  have hL3 : 3 ≤ L.length := hL.three_le_length_of_not_adj hdy fun hadj => hyd hadj.symm
  rcases Nat.lt_or_ge L.length 4 with hL4 | hL4
  · obtain ⟨g, rfl, h1, h2⟩ := hL.exists_eq_triple_of_length_two (by unfold pathLength; omega)
    exact ⟨g, hFB (hLF g (by simp [interior])), h2.symm, h1⟩
  obtain ⟨s, hs, hsL⟩ := h.exists_not_adj_of_path_to_hub hy hL (fun v hv => hFB (hLF v hv)) hL4
  obtain ⟨v, hv, hyv⟩ := hL.exists_interior_adj_last hL3
  rcases cases_of_attached_neighbour h.inF7 (h.adj_term s hs) (h.center_hub y hy)
      (h.term_hub s hs y hy) h.adj_last hF (fun hm => h.center_notMem (hFB hm))
      (fun g hg => h.not_adj g (hFB hg)) ⟨f, Or.inl hf, hp.adj_first⟩
      ((h.exists_adj_term s hs).imp fun a ha => ⟨Or.inl (Or.inl ha.1), ha.2⟩)
      ⟨r, Or.inr hrW, (hyr r hrW).mpr rfl⟩ with
    hc | hc | ⟨g, hg, hsg, hyg⟩ | ⟨_, -, w, hw, hr⟩
  · exact (hsL d hL.ends_mem.1 hdy hc).elim
  · exact (hyd hc).elim
  · refine (hsL v (interior_subset hv) hyv.ne' ?_).elim
    rwa [hyF v (hLF v hv) hyv, ← hyF g hg hyg]
  · exact ⟨w, hFB hw, hr.adj₃, hr.reflection_adj₁₃⟩

/-- Let `d-f-⋯-l` be an attaching path. Let `y ∈ Y` have no neighbour in `A ∪ {d, f, …, l}`, and let
`g ∈ B` be a common neighbour of `d` and `y` with no neighbour in `A`. Then `g` has a neighbour
among `f, …, l`. An antipath from `g` to `d` through the terms is even, because neither end has a
neighbour in `A`. With `y` at its end it becomes an odd antipath from `g` to `y`, so `g` or `y` has
a neighbour in `A ∪ {f, …, l}`. -/
private theorem IsAttachingPath.exists_adj_of_common_neighbour [Finite V]
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) (hy : y ∈ Y)
    (hyd : ¬ G.Adj y d) (hyD : ∀ a ∈ A ∪ {v | v ∈ p}, ¬ G.Adj y a) (hgB : g ∈ B) (hyg : G.Adj y g)
    (hdg : G.Adj d g) (hgA : ∀ a ∈ A, ¬ G.Adj g a) : ∃ a ∈ A ∪ {v | v ∈ p}, G.Adj g a := by
  have hBerge := h.inF7.isBerge
  have hDB := hp.union_subset h
  obtain ⟨Q, hQ, hQI⟩ := h.anticonnected_union.exists_antipath_interior_in
    (h.not_vertexComplete_right g hgB) h.not_vertexComplete_last
  have hQeven : Even (pathLength Q) := Nat.not_odd_iff_even.mp fun hodd =>
    (exists_adj_end_of_odd_antipath hBerge h.connectedSet_left
      (fun hz => h.center_notMem (h.subset hz)) (fun a ha => h.not_adj a (h.subset ha)) hQ hodd
      hdg.symm (fun w hw => h.exists_adj_term w (hQI w hw)) fun w hw =>
      h.adj_term w (hQI w hw)).elim (fun ⟨a, ha, hga⟩ => hgA a ha hga)
      fun ⟨a, ha, hda⟩ => h.not_adj_last a ha hda
  obtain ⟨hR, hRX, hlen⟩ := hQ.concat_of_vertexComplete hQI hyg
    (h.vertexComplete_of_mem_hub hy) (fun hyd => h.last_notMem_hub (hyd ▸ hy)) hyd
  exact (exists_adj_end_of_odd_antipath hBerge (hp.connectedSet h)
    (fun hz => h.center_notMem (hDB hz)) (fun a ha => h.not_adj a (hDB ha)) hR
    (hlen ▸ hQeven.add_one) hyg.symm
    (fun w hw => (hRX w hw).elim
      (fun hw => (h.exists_adj_term w hw).imp fun a ha => ⟨Or.inl ha.1, ha.2⟩)
      fun hw => hw ▸ ⟨f, Or.inr hp.first_mem, hp.adj_first⟩)
    fun w hw => (hRX w hw).elim (h.adj_term w) fun hw => hw ▸ h.adj_last).resolve_right
    fun ⟨a, ha, hya⟩ => hyD a ha hya

/-- Let `d-f-⋯-l` be an attaching path, and suppose some term `s` is adjacent to neither `d` nor
`f`. Then there is an attaching path that every member of `Y` sees. If not, some `y ∈ Y` has no
neighbour in `A ∪ {d, f, …, l}`, but it has a common neighbour `g` with `d` in `B`. No attaching
path contains `g`, so `f` is the only possible neighbour of `g` in `A ∪ {f, …, l}`. Two antipaths
show that `g` is adjacent to `f`. The triangle `{d, g, f}` and the vertex `z` then give a
contradiction. -/
private theorem IsAttachingPath.exists_hubHasNeighbours [Finite V]
    (hp : IsAttachingPath G A B d p f l) (h : LastTermSetup G Y X A B z c d) (hs : s ∈ X ∪ {c})
    (hsd : ¬ G.Adj s d) (hsf : ¬ G.Adj s f) :
    ∃ q f' l', IsAttachingPath G A B d q f' l' ∧ HubHasNeighbours G Y A d q := by
  by_contra! hno
  obtain ⟨y, hy, hyd, hyD⟩ : ∃ y ∈ Y, ¬ G.Adj y d ∧ ∀ a ∈ A ∪ {v | v ∈ p}, ¬ G.Adj y a := by
    simpa only [HubHasNeighbours, not_forall, not_or, not_exists, not_and, exists_prop] using
      hno p f l hp
  obtain ⟨g, hgB, hyg, hdg⟩ := hp.exists_common_neighbour h hy hyd hyD
  -- The connected set `T` consists of `A` and the vertices of the attaching path other than `f`.
  set T := A ∪ ({v | v ∈ p} \ {f})
  have hTB : T ⊆ B := hp.union_sdiff_subset h
  have hT : ConnectedSet G T := hp.connectedSet_union_sdiff h
  -- An attaching path through `g` would see all of `Y`.
  have hgT : ∀ a ∈ T, ¬ G.Adj g a := by
    intro a ha hga
    obtain ⟨q, f', l', hq, hqD⟩ := h.exists_isAttachingPath_subset
      (hT.union_singleton ⟨a, ha, hga⟩)
      (Set.union_subset hTB (Set.singleton_subset_iff.mpr hgB)) (fun v hv => Or.inl (Or.inl hv))
      ⟨g, Or.inr rfl, hdg⟩
    obtain rfl : f' = g := (hqD f' hq.first_mem).resolve_left fun hm =>
      hp.not_adj_of_mem_union_sdiff h hm hq.adj_first
    exact hno q _ l' hq (h.hubHasNeighbours_of_exceptional hy hyd (fun a ha => hyD a (Or.inl ha))
      ⟨_, hq.first_mem, hyg⟩)
  have hgf : G.Adj g f := by
    obtain ⟨b, hb, hgb⟩ := hp.exists_adj_of_common_neighbour h hy hyd hyD hgB hyg hdg
      fun a ha => hgT a (Or.inl ha)
    by_cases hbf : b = f
    · exact hbf ▸ hgb
    · exact (hgT b (hb.imp_right fun hb => ⟨hb, hbf⟩) hgb).elim
  -- The connected set `F` contains no neighbour of `d`.
  have hF : ConnectedSet G (T ∪ {s} ∪ {y}) :=
    ConnectedSet.union_singleton
      (hT.union_singleton ((h.exists_adj_term s hs).imp fun a ha => ⟨Or.inl ha.1, ha.2⟩))
      ⟨s, Or.inr rfl, (h.term_hub s hs y hy).symm⟩
  have hdF : ∀ v ∈ T ∪ {s} ∪ {y}, ¬ G.Adj d v := by
    rintro v ((hv | rfl) | rfl) hdv
    exacts [hp.not_adj_of_mem_union_sdiff h hv hdv, hsd hdv.symm, hyd hdv.symm]
  have hdF' : d ∉ T ∪ {s} ∪ {y} := by
    rintro ((hd | hd) | rfl)
    exacts [h.last_notMem (hTB hd), h.last_ne hs hd, h.last_notMem_hub hy]
  have hfF : ∀ v ∈ T ∪ {s} ∪ {y}, G.Adj f v → v ∈ T := by
    rintro v ((hv | rfl) | rfl) hfv
    exacts [hv, (hsf hfv.symm).elim, (hyD f (Or.inr hp.first_mem) hfv.symm).elim]
  rcases cases_of_attached_neighbour h.inF7 hdg hp.adj_first hgf h.adj_last.symm hF hdF' hdF
      ⟨s, Or.inl (Or.inr rfl), h.adj_term s hs⟩ ⟨y, Or.inr rfl, hyg.symm⟩
      (hp.exists_adj_union_sdiff.imp fun a ha => ⟨Or.inl (Or.inl ha.1), ha.2⟩) with
    hc | hc | ⟨v, hv, hgv, hfv⟩ | ⟨_, -, w, hw, hr⟩
  · exact h.not_adj g hgB hc.symm
  · exact h.not_adj f (hp.mem f hp.first_mem) hc.symm
  · exact hgT v (hfF v hv hfv) hgv
  · exact h.not_adj w (hTB (hfF w hw hr.adj₃)) hr.reflection_adj₁₃

/-- There is a wheel with hub `Y`, or there is an attaching path `d-f-⋯-l` with two properties.
Every member of `Y` has a neighbour in `A ∪ {d, f, …, l}`, and some term is adjacent to neither `d`
nor `f`. -/
theorem LastTermSetup.exists_wheel_or_exists_isAttachingPath [Finite V]
    (h : LastTermSetup G Y X A B z c d) :
    (∃ C, IsWheel G C Y) ∨ ∃ p f l, IsAttachingPath G A B d p f l ∧ HubHasNeighbours G Y A d p ∧
      ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f := by
  obtain ⟨p, f, l, hp, -⟩ :=
    h.exists_isAttachingPath_subset h.connectedSet_right subset_rfl h.subset h.exists_adj_last
  rcases hp.exists_wheel_or_exists_not_adj h with hwheel | ⟨s, hs, hsd, hsf⟩
  · exact Or.inl hwheel
  obtain ⟨q, f', l', hq, hqY⟩ := hp.exists_hubHasNeighbours h hs hsd hsf
  exact (hq.exists_wheel_or_exists_not_adj h).imp_right fun hs => ⟨q, f', l', hq, hqY, hs⟩

end PaperLib.PerfectGraph
