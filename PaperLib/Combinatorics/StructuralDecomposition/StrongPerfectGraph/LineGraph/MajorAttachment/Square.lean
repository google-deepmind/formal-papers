/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Squares of tracks in a subdivision of `K₄`

Suppose that the 3-connected graph `J` has only the four vertices `a, b, c, d`, and that the tracks
between consecutive ones have length one. This file collects what this says about `H`: the graph `J`
is `K₄`, the four edges form a cycle through all branch-vertices of `H`, and all other edges of `H`
lie on the two diagonal tracks.

## Main results

* `IsSquare.nonempty_iso_top`: the graph `J` is `K₄`
* `IsSquare.incidenceSet_eq`, `IsSquare.exists_diagonal`: where the edges of `H` lie
* `IsSquare.card_eq_six`: `H` has six vertices if both diagonals have length two
* `IsSquare.degenerateAppearance`: the line graph of `H` is degenerate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {a b c d : U}

namespace IsSquare

section

variable [Finite U]

/-- If a 3-connected graph `J` has four tracks of length one that form a square as in `IsSquare`,
then `J` is `K₄`. -/
theorem nonempty_iso_top (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) :=
  hJ.nonempty_iso_top_of_injective Function.injective_id h.cover

/-- Two different vertices of the square are adjacent in `J`, since `J` is `K₄`. -/
theorem adj (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3) {u v : U} (huv : u ≠ v) :
    J.Adj u v :=
  have ⟨g⟩ := h.nonempty_iso_top hJ
  g.map_adj_iff.mp (g.injective.ne huv)

omit [Finite U] in
/-- The square can be read from its second vertex on. -/
theorem rotate (h : IsSquare T a b c d) : IsSquare T b c d a :=
  ⟨by have := h.nodup; grind, fun z => by have := h.cover z; tauto, h.length_bc, h.length_cd,
    h.length_da, h.length_ab⟩

/-- The square can be read backwards. -/
theorem reflect (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3)
    (hS : SubdivWitness J H ι T) : IsSquare T b a d c := by
  have hnd := h.nodup
  have hcomm : ∀ {u v}, u ≠ v → pathLength (T u v) = 1 → pathLength (T v u) = 1 := fun huv h1 =>
    (hS.pathLength_track_comm (h.adj hJ huv)).trans h1
  exact ⟨by grind, fun z => by have := h.cover z; tauto, hcomm (by grind) h.length_ab,
    hcomm (by grind) h.length_da, hcomm (by grind) h.length_cd, hcomm (by grind) h.length_bc⟩

/-- The edges of `H` at the vertex `ι a` of the square are two edges of the square and the first
edge of a diagonal track. -/
theorem incidenceSet_eq (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3)
    (hS : IsSubdivisionWith J H ι T) :
    H.incidenceSet (ι a) = {s(ι d, ι a), s(ι a, ι b), startEdge ι T a c} := by
  have hW := hS.toSubdivWitness
  have hnd := h.nodup
  have hab := h.adj hJ (by grind : a ≠ b)
  have had := h.adj hJ (by grind : a ≠ d)
  have hac := h.adj hJ (by grind : a ≠ c)
  rw [← hW.startEdge_eq_of_length_one hab h.length_ab, Sym2.eq_swap (a := ι d),
    ← hW.startEdge_eq_of_length_one had ((hW.pathLength_track_comm had.symm).trans h.length_da)]
  refine Set.Subset.antisymm (fun e he => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := hS.exists_eq_startEdge he
    rcases h.cover v with rfl | rfl | rfl | rfl
    exacts [absurd rfl hv.ne, .inr (.inl rfl), .inr (.inr rfl), .inl rfl]
  · rintro _ (rfl | rfl | rfl)
    exacts [hW.startEdge_mem_incidenceSet had, hW.startEdge_mem_incidenceSet hab,
      hW.startEdge_mem_incidenceSet hac]

/-- Every edge of `H` is one of the four edges of the square or lies on one of the two diagonal
tracks. -/
theorem exists_diagonal (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3)
    (hS : IsSubdivisionWith J H ι T) {e : Sym2 W} (he : e ∈ H.edgeSet) :
    e = s(ι a, ι b) ∨ e = s(ι b, ι c) ∨ e = s(ι c, ι d) ∨ e = s(ι d, ι a) ∨
      e ∈ trackEdges (T a c) ∨ e ∈ trackEdges (T b d) := by
  obtain ⟨u, v, huv, heT⟩ := hS.mem_edgeSet_iff.mp he
  have h1 : ∀ {x y}, x ≠ y → pathLength (T x y) = 1 → trackEdges (T x y) = {s(ι x, ι y)} :=
    fun hxy hl => (hS.track _ _ (h.adj hJ hxy)).trackEdges_eq_singleton_of_length_one hl
  have hr : ∀ {x y}, x ≠ y → trackEdges (T y x) = trackEdges (T x y) := fun hxy => by
    rw [hS.rev _ _ (h.adj hJ hxy), trackEdges_reverse]
  have hnd := h.nodup
  have hab := h1 (by grind) h.length_ab
  have hbc := h1 (by grind) h.length_bc
  have hcd := h1 (by grind) h.length_cd
  have hda := h1 (by grind) h.length_da
  have hba := hr (by grind : a ≠ b)
  have hcb := hr (by grind : b ≠ c)
  have hdc := hr (by grind : c ≠ d)
  have had := hr (by grind : d ≠ a)
  have hca := hr (by grind : a ≠ c)
  have hdb := hr (by grind : b ≠ d)
  have hne := huv.ne
  have hu := h.cover u
  have hv := h.cover v
  clear h1 hr hS hJ h he
  grind

/-- If the two diagonal tracks have length two, then `H` has six vertices. -/
theorem card_eq_six (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3)
    (hS : IsSubdivisionWith J H ι T) (hac : pathLength (T a c) = 2) (hbd : pathLength (T b d) = 2) :
    Nat.card W = 6 := by
  classical
  have hnd := h.nodup
  have hac' : a ≠ c := by grind
  have hbd' : b ≠ d := by grind
  have hJac := h.adj hJ hac'
  have hJbd := h.adj hJ hbd'
  have hL : ([a, b, c, d].map ι ++ (interior (T a c) ++ interior (T b d))).Nodup := by
    refine List.nodup_append'.mpr ⟨h.nodup.map hS.inj, List.nodup_append'.mpr
      ⟨interior_nodup (hS.track _ _ hJac).nodup, interior_nodup (hS.track _ _ hJbd).nodup, ?_⟩, ?_⟩
    · exact fun x hx hx' => hS.disj a c b d hJac hJbd (by grind [Sym2.eq_iff]) x hx
        (interior_subset hx')
    · intro x hx hx'
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hx' with hx' | hx'
      exacts [hS.new _ _ hJac _ hx' ⟨u, rfl⟩, hS.new _ _ hJbd _ hx' ⟨u, rfl⟩]
  have hmem : ∀ w, w ∈ [a, b, c, d].map ι ++ (interior (T a c) ++ interior (T b d)) := fun w => by
    rcases hS.cover w with ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (by simpa using h.cover u))
    · refine List.mem_append_right _ (List.mem_append.mpr ?_)
      have h1 : ∀ {x y}, pathLength (T x y) = 1 → interior (T x y) = [] := fun hl =>
        List.length_eq_zero_iff.mp (by rw [length_interior]; rw [pathLength] at hl; omega)
      have hr : ∀ {x y}, x ≠ y → (w ∈ interior (T y x) ↔ w ∈ interior (T x y)) := fun hxy => by
        rw [hS.rev _ _ (h.adj hJ hxy), interior_reverse, List.mem_reverse]
      have hw' := (hr huv.ne).mpr hw
      have hab := h1 h.length_ab
      have hbc := h1 h.length_bc
      have hcd := h1 h.length_cd
      have hda := h1 h.length_da
      have hca := hr hac'
      have hdb := hr hbd'
      have hne := huv.ne
      have hu := h.cover u
      have hv := h.cover v
      clear h1 hr hS hJ h hL huv hJac hJbd
      grind
  rw [pathLength] at hac hbd
  rw [← Nat.card_congr (hL.getEquivOfForallMemList _ hmem), Nat.card_fin]
  simp only [List.length_append, List.length_map, length_interior, List.length_cons,
    List.length_nil]
  omega

/-- The four-cycle contains all branch-vertices of `H`, so the line graph of `H` is degenerate. -/
theorem degenerateAppearance (h : IsSquare T a b c d) (hJ : J.IsVertexConnected 3)
    (hS : IsSubdivisionWith J H ι T) : DegenerateAppearance J H := by
  have hnd := h.nodup
  have hadj : ∀ {x y}, x ≠ y → pathLength (T x y) = 1 → H.Adj (ι x) (ι y) := fun hxy hl =>
    hS.adj_iff.mpr ⟨_, _, h.adj hJ hxy, by
      rw [(hS.track _ _ (h.adj hJ hxy)).trackEdges_eq_singleton_of_length_one hl]; rfl⟩
  refine Or.inl ⟨h.nonempty_iso_top hJ, ι a, ι b, ι c, ι d, h.nodup.map hS.inj,
    hadj (by grind) h.length_ab, hadj (by grind) h.length_bc, hadj (by grind) h.length_cd,
    hadj (by grind) h.length_da, ?_⟩
  rw [branch_eq_range hJ hS]
  rintro _ ⟨u, rfl⟩
  rcases h.cover u with rfl | rfl | rfl | rfl <;> simp

end

/-- If the two diagonal tracks have no edge in `X`, then no track of length other than one has an
edge in `X`. -/
theorem disjoint_of_length_ne_one (h : IsSquare T a b c d) (hS : SubdivWitness J H ι T)
    {X : Set (Sym2 W)} (hD : Disjoint X (trackEdges (T a c) ∪ trackEdges (T b d))) {u v : U}
    (huv : J.Adj u v) (hne : pathLength (T u v) ≠ 1) : Disjoint X (trackEdges (T u v)) := by
  obtain ⟨hac, hbd⟩ := Set.disjoint_union_right.mp hD
  have hrev : trackEdges (T v u) = trackEdges (T u v) := by
    rw [hS.rev u v huv, trackEdges_reverse]
  have hlen := hS.pathLength_track_comm huv
  have := h.length_ab
  have := h.length_bc
  have := h.length_cd
  have := h.length_da
  have := huv.ne
  have := h.cover u
  have := h.cover v
  grind

end IsSquare

end PaperLib.PerfectGraph
