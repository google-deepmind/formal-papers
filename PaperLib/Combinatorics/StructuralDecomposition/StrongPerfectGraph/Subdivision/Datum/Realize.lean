/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.K4Datum
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Realizing a `K₄` datum as a subgraph

A `K₄` datum in `H` spans a subgraph of `H`: the union of its six tracks. This file shows that this
subgraph is a subdivision of `K₄`, so a datum always comes from a genuine subdivision inside `H`.
The subgraph is named, and its adjacency is given explicitly, so that callers can relate it to the
datum they built.

## Main definitions

* `dverts`: the vertices of the spanned subgraph
* `DatumAdj`: its adjacency
* `dsubgraph`: the spanned subgraph

## Main results

* `isSubdivision_dsubgraph`: the spanned subgraph is a subdivision
* `exists_subgraph_isSubdivision_of_hasK4Datum`: a datum gives a subdivision

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Some index of `Fin 4` other than `u`. -/
private def other (u : Fin 4) : Fin 4 := if u = 0 then 1 else 0

/-- `other u` is always distinct from `u`. -/
private theorem other_ne (u : Fin 4) : u ≠ other u := by
  unfold other
  split_ifs with h
  · subst h; decide
  · exact h

/-- The vertex set of the subgraph a datum spans. -/
@[expose] def dverts (T : Fin 4 → Fin 4 → List W) : Set W :=
  {w | ∃ u v : Fin 4, u ≠ v ∧ w ∈ T u v}

/-- Two vertices are adjacent in the spanned subgraph when they form an edge of one of the six
tracks. -/
@[expose] def DatumAdj (T : Fin 4 → Fin 4 → List W) (x y : W) : Prop :=
  ∃ u v : Fin 4, u ≠ v ∧ s(x, y) ∈ trackEdges (T u v)

/-- The subgraph of `H` spanned by the six tracks of a datum.

Public, so that a caller who built the datum can recognise the subgraph it gets back: see
`dsubgraph_adj` and `dsubgraph_verts`.  Without that, a caller holding
`DegenerateK4Appearance S.coe` has no way to relate the degenerate four-cycle to the `ι`, `T`
it constructed. -/
@[expose] def dsubgraph (H : SimpleGraph W) (ι : Fin 4 → W) (T : Fin 4 → Fin 4 → List W)
    (hd : IsK4Datum H ι T) : H.Subgraph where
  verts := dverts T
  Adj := DatumAdj T
  adj_sub := by
    rintro x y ⟨u, v, huv, i, hi, heq⟩
    obtain ⟨⟨-, -, hadjT⟩, -, -⟩ := hd.2.1 u v huv
    have hadj := hadjT i hi
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hadj
    · rw [h1, h2]; exact hadj.symm
  edge_vert := by
    rintro x y ⟨u, v, huv, i, hi, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨u, v, huv, by rw [h1]; exact List.getElem_mem _⟩
    · exact ⟨u, v, huv, by rw [h1]; exact List.getElem_mem _⟩
  symm := by
    refine ⟨?_⟩
    rintro x y ⟨u, v, huv, he⟩
    exact ⟨u, v, huv, by rwa [Sym2.eq_swap]⟩

/-- The six tracks, read inside the subtype `↥S.verts`. -/
private def dtracks (H : SimpleGraph W) (ι : Fin 4 → W) (T : Fin 4 → Fin 4 → List W)
    (hd : IsK4Datum H ι T) (u v : Fin 4) : List ↥(dsubgraph H ι T hd).verts :=
  if huv : u ≠ v then
    (T u v).attachWith (· ∈ (dsubgraph H ι T hd).verts) (fun _w hw => ⟨u, v, huv, hw⟩)
  else []

/-- Mapping `dtracks` by `Subtype.val` recovers `T`. -/
private lemma dtracks_map_val {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hd : IsK4Datum H ι T) {u v : Fin 4} (huv : u ≠ v) :
    (dtracks H ι T hd u v).map Subtype.val = T u v := by
  unfold dtracks; rw [dite_eq_left huv]; exact List.attachWith_map_subtype_val _

/-- Indexing into `dtracks` agrees with indexing into `T`. -/
private lemma dtracks_getElem_val {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hd : IsK4Datum H ι T) {u v : Fin 4} (huv : u ≠ v) (i : ℕ)
    (hi : i < (dtracks H ι T hd u v).length) (hi' : i < (T u v).length) :
    (((dtracks H ι T hd u v)[i]'hi : ↥(dsubgraph H ι T hd).verts) : W) = (T u v)[i]'hi' := by
  have h2 : ((dtracks H ι T hd u v)[i]?).map Subtype.val = (T u v)[i]? := by
    rw [← List.getElem?_map, dtracks_map_val hd huv]
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at h2
  simpa using h2

/-- Membership, interior membership, and edge membership transfer between `dtracks` and `T`. -/
private lemma dtracks_mem_specs {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hd : IsK4Datum H ι T) {u v : Fin 4} (huv : u ≠ v) :
    (∀ z : ↥(dsubgraph H ι T hd).verts, z ∈ dtracks H ι T hd u v ↔ (z : W) ∈ T u v) ∧
    (∀ z : ↥(dsubgraph H ι T hd).verts,
      z ∈ interior (dtracks H ι T hd u v) ↔ (z : W) ∈ interior (T u v)) ∧
    (∀ a b : ↥(dsubgraph H ι T hd).verts,
      s(a, b) ∈ trackEdges (dtracks H ι T hd u v) ↔ s((a : W), (b : W)) ∈ trackEdges (T u v)) := by
  have hmap := dtracks_map_val hd huv
  have hlen : (dtracks H ι T hd u v).length = (T u v).length := by rw [← hmap, List.length_map]
  refine ⟨fun z => ⟨fun hz => hmap ▸ List.mem_map_of_mem hz, fun hz => by
      rw [← hmap] at hz; obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hz
      exact (Subtype.ext hyz : y = z) ▸ hy⟩,
    fun z => ?_, fun a b => ?_⟩
  · have hkey : interior (T u v) = (interior (dtracks H ι T hd u v)).map Subtype.val := by
      rw [← hmap, interior_map]
    refine ⟨fun hz => hkey ▸ List.mem_map_of_mem hz, fun hz => by
      rw [hkey] at hz; obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hz
      exact (Subtype.ext hyz : y = z) ▸ hy⟩
  · constructor
    · rintro ⟨i, hi, heq⟩
      have hi' : i + 1 < (T u v).length := hlen ▸ hi
      refine ⟨i, hi', ?_⟩
      simpa [Sym2.map_mk, dtracks_getElem_val hd huv i (by omega) (by omega),
        dtracks_getElem_val hd huv (i + 1) hi hi'] using
          congrArg (Sym2.map (Subtype.val : ↥(dsubgraph H ι T hd).verts → W)) heq
    · rintro ⟨i, hi, heq⟩
      have hi' : i + 1 < (dtracks H ι T hd u v).length := hlen.symm ▸ hi
      refine ⟨i, hi', ?_⟩
      apply Sym2.map.injective (Subtype.val_injective : Function.Injective
        (Subtype.val : ↥(dsubgraph H ι T hd).verts → W))
      simpa [Sym2.map_mk, dtracks_getElem_val hd huv i (by omega) (by omega),
        dtracks_getElem_val hd huv (i + 1) hi' hi] using heq

/-- Each `dtracks u v` for `u ≠ v` is a track of `(dsubgraph H ι T hd).coe` between the lifted
branch-vertices `ι u` and `ι v`. -/
private lemma dtracks_isTrackFrom {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hd : IsK4Datum H ι T) {u v : Fin 4} (huv : u ≠ v)
    (hu : ι u ∈ (dsubgraph H ι T hd).verts) (hv : ι v ∈ (dsubgraph H ι T hd).verts) :
    IsTrackFrom (dsubgraph H ι T hd).coe (dtracks H ι T hd u v) ⟨ι u, hu⟩ ⟨ι v, hv⟩ := by
  obtain ⟨-, htrack, hlen, -, -, -⟩ := id hd
  have hmap := dtracks_map_val hd huv
  have hlenP : (dtracks H ι T hd u v).length = (T u v).length := by rw [← hmap, List.length_map]
  have hL : 2 ≤ (dtracks H ι T hd u v).length := by
    have := hlen u v huv; simp only [pathLength] at this; omega
  refine ⟨⟨fun hc => by rw [hc] at hL; simp at hL,
    List.Nodup.of_map _ (hmap.symm ▸ (htrack u v huv).nodup), ?_⟩, ?_, ?_⟩
  · intro i hi
    have hi' : i + 1 < (T u v).length := hlenP ▸ hi
    refine ⟨u, v, huv, i, hi', Sym2.eq_iff.mpr
      (Or.inl ⟨dtracks_getElem_val hd huv i (by omega) (by omega),
        dtracks_getElem_val hd huv (i + 1) hi hi'⟩)⟩
  · have h2 : ((dtracks H ι T hd u v).head?).map Subtype.val = (T u v).head? := by
      rw [← List.head?_map, hmap]
    rw [(htrack u v huv).head?_eq] at h2
    cases hcase : (dtracks H ι T hd u v).head? with
    | none => rw [hcase] at h2; simp at h2
    | some z =>
      rw [hcase] at h2; simp only [Option.map_some] at h2
      exact congrArg some (Subtype.ext (Option.some_injective _ h2))
  · have h2 : ((dtracks H ι T hd u v).getLast?).map Subtype.val = (T u v).getLast? := by
      rw [← List.getLast?_map, hmap]
    rw [(htrack u v huv).getLast?_eq] at h2
    cases hcase : (dtracks H ι T hd u v).getLast? with
    | none => rw [hcase] at h2; simp at h2
    | some z =>
      rw [hcase] at h2; simp only [Option.map_some] at h2
      exact congrArg some (Subtype.ext (Option.some_injective _ h2))

/-- The subgraph spanned by a `K₄` datum is a subdivision of `K₄`. -/
theorem isSubdivision_dsubgraph {H : SimpleGraph W} {ι : Fin 4 → W}
    {T : Fin 4 → Fin 4 → List W} (hd : IsK4Datum H ι T) :
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) (dsubgraph H ι T hd).coe := by
  classical
  obtain ⟨hι, htrack, hlen, hrev, hdisjint, hnew⟩ := id hd
  have hlen2 : ∀ u v : Fin 4, u ≠ v → 2 ≤ (T u v).length := fun u v huv => by
    have := hlen u v huv; simp only [pathLength] at this; omega
  set S := dsubgraph H ι T hd
  set P := dtracks H ι T hd
  have hιmem : ∀ u : Fin 4, ι u ∈ S.verts := fun u => by
    refine ⟨u, other u, other_ne u, ?_⟩
    have h0 : (T u (other u))[0]'(by have := hlen2 u (other u) (other_ne u); omega) = ι u :=
      track_head (htrack u (other u) (other_ne u))
        (by have := hlen2 u (other u) (other_ne u); omega)
    exact h0 ▸ List.getElem_mem _
  refine ⟨fun u => (⟨ι u, hιmem u⟩ : ↥S.verts), P,
    fun _ _ hxy => hι (congrArg Subtype.val hxy),
    fun u v huv => dtracks_isTrackFrom hd huv (hιmem u) (hιmem v),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have := hlen u v huv
    simp only [pathLength] at this ⊢
    rw [← dtracks_map_val hd huv, List.length_map] at this; omega
  · intro u v huv
    apply List.map_injective_iff.mpr (Subtype.val_injective : Function.Injective
      (Subtype.val : ↥S.verts → W))
    rw [dtracks_map_val hd (Ne.symm huv), List.map_reverse, dtracks_map_val hd huv, hrev u v huv]
  · intro u v u' v' huv hu'v' hs w hw hmem
    exact hdisjint u v u' v' huv hu'v' hs (w : W)
      ((dtracks_mem_specs hd huv).2.1 w |>.mp hw) ((dtracks_mem_specs hd hu'v').1 w |>.mp hmem)
  · intro u v huv w hw ⟨k, hk⟩
    exact hnew u v huv (w : W) ((dtracks_mem_specs hd huv).2.1 w |>.mp hw)
      ⟨k, congrArg Subtype.val hk⟩
  · intro w
    obtain ⟨u, v, huv, hw⟩ := w.property
    by_cases hint : (w : W) ∈ interior (T u v)
    · exact Or.inr ⟨u, v, huv, (dtracks_mem_specs hd huv).2.1 w |>.mpr hint⟩
    · rcases mem_ends_of_notMem_interior hw hint (by have := hlen2 u v huv; omega) with hend | hend
      · exact Or.inl ⟨u, Subtype.ext (by
          dsimp only; rw [hend]
          exact track_head (htrack u v huv) (by have := hlen2 u v huv; omega))⟩
      · exact Or.inl ⟨v, Subtype.ext (by
          dsimp only; rw [hend]
          exact track_getLast (htrack u v huv) (by have := hlen2 u v huv; omega))⟩
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion]
      constructor
      · rintro ⟨u, v, huv, he⟩
        exact ⟨u, v, huv, (dtracks_mem_specs hd huv).2.2 a b |>.mpr he⟩
      · rintro ⟨u, v, huv, he⟩
        exact ⟨u, v, huv, (dtracks_mem_specs hd huv).2.2 a b |>.mp he⟩

/-- A `K₄`-subdivision datum in `H` is realized by a subgraph of `H` which is a subdivision of
`K₄`. -/
theorem exists_subgraph_isSubdivision_of_hasK4Datum {H : SimpleGraph W} (h : HasK4Datum H) :
    ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe := by
  obtain ⟨ι, T, hd⟩ := h
  exact ⟨dsubgraph H ι T hd, isSubdivision_dsubgraph hd⟩

/-- The adjacency of the subgraph a datum spans, by construction. -/
theorem dsubgraph_adj {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hd : IsK4Datum H ι T) (x y : W) :
    (dsubgraph H ι T hd).Adj x y ↔ ∃ u v : Fin 4, u ≠ v ∧ s(x, y) ∈ trackEdges (T u v) :=
  Iff.rfl

/-- The vertex set of the subgraph a datum spans, by construction. -/
private theorem dsubgraph_verts {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hd : IsK4Datum H ι T) :
    (dsubgraph H ι T hd).verts = {w : W | ∃ u v : Fin 4, u ≠ v ∧ w ∈ T u v} :=
  rfl

end PaperLib.PerfectGraph
