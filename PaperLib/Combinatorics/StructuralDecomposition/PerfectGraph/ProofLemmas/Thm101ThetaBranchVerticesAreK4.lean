/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101ThetaOfPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101ThetaAddBranch
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionCounting
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionCompose
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionDatum
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.TrackSlice

/-!
# A theta graph plus one extra branch is a subdivision of `K₄`

Third of the five modules decomposing
`PaperLib.PerfectGraph.ProofLemmas.Thm101CaseOneK4AppearanceWitness`.

## What it discharges

The words *"bipartite subdivision of `K₄`"* in 10.1.1 (printed p. 56) — the **subdivision**
half; bipartiteness is `PaperLib.PerfectGraph.ProofLemmas.Thm101ThetaBipartite`.

The graph `H` built by `Thm101ThetaAddBranch` has exactly four vertices of degree three,
namely `ρ x`, `ρ y` (the two branch-vertices of the theta graph) and `ρ z`, `ρ z'` (the two
internal theta-vertices where the new track is attached), and its six branches are

| `K₄`-edge | branch of `H` | edges |
|---|---|---|
| `x y` | the whole track `Q 2` | `(Q 2).length - 1` |
| `x z` | the initial segment of `Q 0` up to `z` | `≥ 1` |
| `z y` | the final segment of `Q 0` from `z` | `≥ 1` |
| `x z'` | the initial segment of `Q 1` up to `z'` | `≥ 1` |
| `z' y` | the final segment of `Q 1` from `z'` | `≥ 1` |
| `z z'` | the new track `p` | `p.length - 1 ≥ 1` |

Six branches, four branch-vertices, every pair of branch-vertices joined by exactly one — that
is precisely `IsSubdivision (⊤ : SimpleGraph (Fin 4)) H`.

## How to prove it

`PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.range_subset_branchVertices` and
`.branchVertices_subset_range` are stated in exactly the shape the six clauses of
`IsSubdivision` deliver, so once the six tracks above are exhibited (splitting `Q 0` at `z`
and `Q 1` at `z'` with `List.take` / `List.drop`, and using
`PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.k4_three_connected` together with
`.three_le_degree_of_three_connected` to supply `hdeg`), those two lemmas give the
branch-vertex identity in both directions.

## Which `decide` in `NinePrismLineGraph` this generalises

**None** — and that is worth recording.  `NinePrismLineGraph` never mentions `IsSubdivision`
at all: the escape clause of 10.6 that it serves only needs `IsLineGraphOfBipartite`, for
which a bipartite host graph and a line-graph isomorphism suffice.  10.1.1, by contrast, asks
for a bipartite subdivision **of `K₄`**, so the subdivision structure has to be produced here
from scratch.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.ProofLemmas.ThetaData

private theorem mem_of_mem_trackInterior {W : Type*} {q : List W} {w : W}
    (h : w ∈ trackInterior q) : w ∈ q :=
  PaperLib.PerfectGraph.ProofLemmas.SubdivisionCompose.mem_of_mem_trackInterior h

private theorem member_eq_end_or_internal {W : Type*} {D : SimpleGraph W}
    {q : List W} {a b w : W} (hq : IsTrackFrom D q a b) (hw : w ∈ q) :
    w = a ∨ w = b ∨ w ∈ trackInterior q := by
  by_cases hint : w ∈ trackInterior q
  · exact Or.inr (Or.inr hint)
  · rcases PaperLib.PerfectGraph.ProofLemmas.SubdivisionCompose.mem_ends_of_mem
      hq.2.1 hq.2.2 hw hint with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem slice_interior_subset_interior {W : Type*} {q : List W}
    {a b : ℕ} (hb : b < q.length) (hab : a ≤ b)
    {w : W} (hw : w ∈ trackInterior (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q a b)) :
    w ∈ trackInterior q := by
  obtain ⟨k, hk, hak, hkb, rfl⟩ :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff hb hab).mp hw
  rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_iff]
  refine ⟨k - 1, by omega, ?_⟩
  exact PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.getElem_eq_of_index_eq q (by omega) _
      _

private theorem slice_interiors_disjoint {W : Type*} {q : List W} {k : ℕ}
    (hnd : q.Nodup) (hk : k < q.length) (hkLast : k < q.length - 1) {w : W}
    (hpre : w ∈ trackInterior (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q 0 k))
    (hsuf : w ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q k (q.length - 1))) : False := by
  obtain ⟨i, hi, -, hik, hiw⟩ :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff hk (by omega)).mp hpre
  obtain ⟨j, hj, hkj, -, hjw⟩ :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff (by omega)
        (by omega)).mp hsuf
  have := hnd.getElem_inj_iff.mp (hiw.trans hjw.symm)
  omega

private theorem trackEdges_slice_subset {W : Type*} (q : List W) {a b : ℕ}
    (hb : b < q.length) (hab : a ≤ b) :
    trackEdges (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q a b) ⊆ trackEdges q := by
  rintro e ⟨i, hi, rfl⟩
  have hlen := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice q hb hab
  have hia : a + i + 1 < q.length := by omega
  refine ⟨a + i, hia, ?_⟩
  rw [PaperLib.PerfectGraph.ProofLemmas.TrackSlice.getElem_slice q (by omega) (by omega),
    PaperLib.PerfectGraph.ProofLemmas.TrackSlice.getElem_slice q hi hia]
  congr 2

private theorem trackEdges_split {W : Type*} (q : List W) {k : ℕ}
    (hk : k < q.length) (hkLast : k < q.length - 1) :
    trackEdges q =
      trackEdges (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q 0 k) ∪
      trackEdges (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q k (q.length - 1)) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hik : i < k
    · left
      have hlen := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice q
        (i := 0) (j := k) hk (by omega)
      have hip : i + 1 < (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q 0 k).length := by
        rw [hlen]
        omega
      refine ⟨i, hip, ?_⟩
      rw [PaperLib.PerfectGraph.ProofLemmas.TrackSlice.getElem_slice q (by omega) (by omega),
        PaperLib.PerfectGraph.ProofLemmas.TrackSlice.getElem_slice q hip (by omega)]
      congr 2 <;> omega
    · right
      have hlen := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice q
        (i := k) (j := q.length - 1) (by omega) (by omega)
      have his : i - k + 1 <
          (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q k (q.length - 1)).length := by
        rw [hlen]
        omega
      refine ⟨i - k, his, ?_⟩
      rw [PaperLib.PerfectGraph.ProofLemmas.TrackSlice.getElem_slice q (by omega) (by omega),
        PaperLib.PerfectGraph.ProofLemmas.TrackSlice.getElem_slice q his (by omega)]
      congr 2 <;> omega
  · rintro (h | h)
    · exact trackEdges_slice_subset q hk (by omega) h
    · exact trackEdges_slice_subset q (by omega) (by omega) h

private theorem map_interior_disjoint {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) {q r : List X}
    (hqr : ∀ w ∈ trackInterior q, w ∉ trackInterior r) {w : Y}
    (hwq : w ∈ trackInterior (q.map f)) (hwr : w ∈ trackInterior (r.map f)) : False := by
  rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map] at hwq hwr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwq
  obtain ⟨v, hv, huv⟩ := List.mem_map.mp hwr
  exact hqr u hu (hf huv ▸ hv)

private theorem ne_getElem_of_mem_slice_interior {W : Type*} {q : List W}
    (hnd : q.Nodup) {a b t : ℕ} (hb : b < q.length) (hab : a ≤ b)
    (ht : t < q.length) (htout : ¬ (a < t ∧ t < b)) {w : W}
    (hw : w ∈ trackInterior (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice q a b)) :
    w ≠ q[t]'ht := by
  obtain ⟨j, hj, haj, hjb, hjw⟩ :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff hb hab).mp hw
  intro hwt
  have hjt : j = t := hnd.getElem_inj_iff.mp (hjw.trans hwt)
  exact htout ⟨hjt ▸ haj, hjt ▸ hjb⟩

private theorem map_interior_disjoint_of_cross {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) {q r a b : List X}
    (hcross : ∀ w ∈ trackInterior q, w ∉ r)
    (ha : ∀ w ∈ trackInterior a, w ∈ trackInterior q)
    (hb : ∀ w ∈ trackInterior b, w ∈ r) {w : Y}
    (hwa : w ∈ trackInterior (a.map f)) (hwb : w ∈ trackInterior (b.map f)) : False := by
  rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map] at hwa hwb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwa
  obtain ⟨v, hv, huv⟩ := List.mem_map.mp hwb
  exact hcross u (ha u hu) (hf huv ▸ hb v hv)

private theorem map_interior_disjoint_from_new {X Y : Type*} {f : X → Y}
    {q p : List Y} (hnew : ∀ w ∈ trackInterior p, w ∉ Set.range f)
    {w : Y} (hwq : w ∈ trackInterior q) (hwp : w ∈ trackInterior p)
    (hqrange : ∀ v ∈ trackInterior q, v ∈ Set.range f) : False :=
  hnew w hwp (hqrange w hwq)

private theorem map_interior_not_range_comp {X Y I : Type*} {f : X → Y} {g : I → X}
    (hf : Function.Injective f) {q : List X}
    (hnew : ∀ w ∈ trackInterior q, w ∉ Set.range g) {w : Y}
    (hw : w ∈ trackInterior (q.map f)) : w ∉ Set.range (f ∘ g) := by
  rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  rintro ⟨i, hi⟩
  exact hnew v hv ⟨i, hf hi⟩

/-- Explicit case split on `Fin 4`. -/
private theorem fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  rcases u with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-- Explicit case split on `Fin 3`. -/
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Branch-vertex lookup on `Fin 4`. -/
private def k4Vert {W : Type*} (a b c d : W) (u : Fin 4) : W :=
  match u.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Track assignment for the six edges of `K₄`, in both orientations. -/
private def k4Track {W : Type*} (C A0 B0 A1 B1 p : List W) (u v : Fin 4) : List W :=
  match u.val, v.val with
  | 0, 1 => C
  | 1, 0 => C.reverse
  | 0, 2 => A0
  | 2, 0 => A0.reverse
  | 0, 3 => A1
  | 3, 0 => A1.reverse
  | 1, 2 => B0.reverse
  | 2, 1 => B0
  | 1, 3 => B1.reverse
  | 3, 1 => B1
  | 2, 3 => p
  | 3, 2 => p.reverse
  | _, _ => []

/-- Unordered edge index `Fin 6` for a distinct pair in `Fin 4`. -/
private def k4EdgeIdx (u v : Fin 4) : Fin 6 :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 1, 2 | 2, 1 => 2
  | 0, 3 | 3, 0 => 3
  | 1, 3 | 3, 1 => 4
  | _, _ => 5

/-- The `K₄`-edge corresponding to a `Fin 6` edge index. -/
private def k4IdxEdge (e : Fin 6) : Sym2 (Fin 4) :=
  match e.val with
  | 0 => s(0, 1)
  | 1 => s(0, 2)
  | 2 => s(1, 2)
  | 3 => s(0, 3)
  | 4 => s(1, 3)
  | _ => s(2, 3)

/-- The canonical track corresponding to a `Fin 6` edge index. -/
private def k4EdgeTrack {W : Type*} (C A0 B0 A1 B1 p : List W) (e : Fin 6) : List W :=
  match e.val with
  | 0 => C
  | 1 => A0
  | 2 => B0
  | 3 => A1
  | 4 => B1
  | _ => p

/-- `k4IdxEdge` is a left inverse to `k4EdgeIdx` on distinct pairs. -/
private theorem k4IdxEdge_k4EdgeIdx {u v : Fin 4} (huv : u ≠ v) :
    k4IdxEdge (k4EdgeIdx u v) = s(u, v) := by
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first | exact (huv rfl).elim | rfl | exact Sym2.eq_swap

/-- Distinct `K₄`-edges receive distinct `Fin 6` indices. -/
private theorem k4EdgeIdx_ne {u v u' v' : Fin 4} (huv : u ≠ v) (huv' : u' ≠ v')
    (hs : s(u, v) ≠ s(u', v')) : k4EdgeIdx u v ≠ k4EdgeIdx u' v' := by
  intro heq
  apply hs
  rw [← k4IdxEdge_k4EdgeIdx huv, ← k4IdxEdge_k4EdgeIdx huv', heq]

/-- `k4Vert` is injective when its four values are pairwise distinct. -/
private theorem k4Vert_injective {W : Type*} {a b c d : W}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (k4Vert a b c d) := by
  intro u v huv
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact (hab huv).elim | exact (hab huv.symm).elim
    | exact (hac huv).elim | exact (hac huv.symm).elim
    | exact (had huv).elim | exact (had huv.symm).elim
    | exact (hbc huv).elim | exact (hbc huv.symm).elim
    | exact (hbd huv).elim | exact (hbd huv.symm).elim
    | exact (hcd huv).elim | exact (hcd huv.symm).elim

/-- Reversing orientation reverses the `k4Track` list. -/
private theorem k4Track_rev {W : Type*} (C A0 B0 A1 B1 p : List W) (u v : Fin 4) (huv : u ≠ v) :
    k4Track C A0 B0 A1 B1 p v u = (k4Track C A0 B0 A1 B1 p u v).reverse := by
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first | exact (huv rfl).elim | rfl | exact (List.reverse_reverse _).symm

/-- Every directed pair in `k4Track` is a track between the corresponding `k4Vert` ends. -/
private theorem k4Track_isTrackFrom {W : Type*} {H : SimpleGraph W}
    {a b c d : W} {C A0 B0 A1 B1 p : List W}
    (hC : IsTrackFrom H C a b) (hA0 : IsTrackFrom H A0 a c) (hB0 : IsTrackFrom H B0 c b)
    (hA1 : IsTrackFrom H A1 a d) (hB1 : IsTrackFrom H B1 d b) (hp : IsTrackFrom H p c d)
    (u v : Fin 4) (huv : u ≠ v) :
    IsTrackFrom H (k4Track C A0 B0 A1 B1 p u v) (k4Vert a b c d u) (k4Vert a b c d v) := by
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim
    | exact hC | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_reverse hC
    | exact hA0 | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_reverse hA0
    | exact hB0 | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_reverse hB0
    | exact hA1 | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_reverse hA1
    | exact hB1 | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_reverse hB1
    | exact hp | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_reverse hp

/-- Every track in `k4Track` has length at least one when the base tracks have `≥ 2` vertices. -/
private theorem k4Track_len {W : Type*} {C A0 B0 A1 B1 p : List W}
    (hC : 2 ≤ C.length) (hA0 : 2 ≤ A0.length) (hB0 : 2 ≤ B0.length)
    (hA1 : 2 ≤ A1.length) (hB1 : 2 ≤ B1.length) (hp : 2 ≤ p.length)
    (u v : Fin 4) (huv : u ≠ v) :
    1 ≤ trackLength (k4Track C A0 B0 A1 B1 p u v) := by
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact (huv rfl).elim
  · change 1 ≤ C.length - 1; omega
  · change 1 ≤ A0.length - 1; omega
  · change 1 ≤ A1.length - 1; omega
  · change 1 ≤ C.reverse.length - 1; rw [List.length_reverse]; omega
  · exact (huv rfl).elim
  · change 1 ≤ B0.reverse.length - 1; rw [List.length_reverse]; omega
  · change 1 ≤ B1.reverse.length - 1; rw [List.length_reverse]; omega
  · change 1 ≤ A0.reverse.length - 1; rw [List.length_reverse]; omega
  · change 1 ≤ B0.length - 1; omega
  · exact (huv rfl).elim
  · change 1 ≤ p.length - 1; omega
  · change 1 ≤ A1.reverse.length - 1; rw [List.length_reverse]; omega
  · change 1 ≤ B1.length - 1; omega
  · change 1 ≤ p.reverse.length - 1; rw [List.length_reverse]; omega
  · exact (huv rfl).elim

/-- Interior membership in `k4Track u v` matches interior membership in `k4EdgeTrack`. -/
private theorem k4Track_mem_interior {W : Type*} {C A0 B0 A1 B1 p : List W}
    {u v : Fin 4} (huv : u ≠ v) {w : W}
    (hw : w ∈ trackInterior (k4Track C A0 B0 A1 B1 p u v)) :
    w ∈ trackInterior (k4EdgeTrack C A0 B0 A1 B1 p (k4EdgeIdx u v)) := by
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim
    | exact hw
    | exact PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_reverse.mp hw

/-- The union of `trackEdges` over all directed `K₄`-edges equals the union of the six edge sets. -/
private theorem k4Track_iUnion_edges {W : Type*} (C A0 B0 A1 B1 p : List W) :
    (⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
      trackEdges (k4Track C A0 B0 A1 B1 p u v)) =
    trackEdges C ∪ (trackEdges A0 ∪ (trackEdges B0 ∪
      (trackEdges A1 ∪ (trackEdges B1 ∪ trackEdges p)))) := by
  ext e
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨u, v, huv, he⟩
    have huv' : u ≠ v := huv
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl
    · exact (huv' rfl).elim
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · change e ∈ trackEdges C.reverse at he
      rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_reverse] at he
      exact Or.inl he
    · exact (huv' rfl).elim
    · change e ∈ trackEdges B0.reverse at he
      rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_reverse] at he
      exact Or.inr (Or.inr (Or.inl he))
    · change e ∈ trackEdges B1.reverse at he
      rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_reverse] at he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
    · change e ∈ trackEdges A0.reverse at he
      rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_reverse] at he
      exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact (huv' rfl).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))
    · change e ∈ trackEdges A1.reverse at he
      rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_reverse] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
    · change e ∈ trackEdges p.reverse at he
      rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_reverse] at he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))
    · exact (huv' rfl).elim
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, 1, by decide, h⟩
    · exact ⟨0, 2, by decide, h⟩
    · exact ⟨2, 1, by decide, h⟩
    · exact ⟨0, 3, by decide, h⟩
    · exact ⟨3, 1, by decide, h⟩
    · exact ⟨2, 3, by decide, h⟩

/-- Pairwise disjointness of the six canonical track interiors yields disjointness for all edges. -/
private theorem k4EdgeTrack_disjoint {W : Type*} {C A0 B0 A1 B1 p : List W}
    (dCA0 : ∀ w, w ∈ trackInterior C → w ∈ trackInterior A0 → False)
    (dCB0 : ∀ w, w ∈ trackInterior C → w ∈ trackInterior B0 → False)
    (dCA1 : ∀ w, w ∈ trackInterior C → w ∈ trackInterior A1 → False)
    (dCB1 : ∀ w, w ∈ trackInterior C → w ∈ trackInterior B1 → False)
    (dA0B0 : ∀ w, w ∈ trackInterior A0 → w ∈ trackInterior B0 → False)
    (dA1B1 : ∀ w, w ∈ trackInterior A1 → w ∈ trackInterior B1 → False)
    (dA0A1 : ∀ w, w ∈ trackInterior A0 → w ∈ trackInterior A1 → False)
    (dA0B1 : ∀ w, w ∈ trackInterior A0 → w ∈ trackInterior B1 → False)
    (dB0A1 : ∀ w, w ∈ trackInterior B0 → w ∈ trackInterior A1 → False)
    (dB0B1 : ∀ w, w ∈ trackInterior B0 → w ∈ trackInterior B1 → False)
    (dCp : ∀ w, w ∈ trackInterior C → w ∈ trackInterior p → False)
    (dA0p : ∀ w, w ∈ trackInterior A0 → w ∈ trackInterior p → False)
    (dB0p : ∀ w, w ∈ trackInterior B0 → w ∈ trackInterior p → False)
    (dA1p : ∀ w, w ∈ trackInterior A1 → w ∈ trackInterior p → False)
    (dB1p : ∀ w, w ∈ trackInterior B1 → w ∈ trackInterior p → False)
    {e₁ e₂ : Fin 6} (hne : e₁ ≠ e₂) {w : W}
    (h1 : w ∈ trackInterior (k4EdgeTrack C A0 B0 A1 B1 p e₁))
    (h2 : w ∈ trackInterior (k4EdgeTrack C A0 B0 A1 B1 p e₂)) : False := by
  have fin6_cases : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by
    intro e
    rcases e with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · omega
  rcases fin6_cases e₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases e₂ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (hne rfl).elim
    | exact dCA0 w h1 h2 | exact dCA0 w h2 h1
    | exact dCB0 w h1 h2 | exact dCB0 w h2 h1
    | exact dCA1 w h1 h2 | exact dCA1 w h2 h1
    | exact dCB1 w h1 h2 | exact dCB1 w h2 h1
    | exact dA0B0 w h1 h2 | exact dA0B0 w h2 h1
    | exact dA1B1 w h1 h2 | exact dA1B1 w h2 h1
    | exact dA0A1 w h1 h2 | exact dA0A1 w h2 h1
    | exact dA0B1 w h1 h2 | exact dA0B1 w h2 h1
    | exact dB0A1 w h1 h2 | exact dB0A1 w h2 h1
    | exact dB0B1 w h1 h2 | exact dB0B1 w h2 h1
    | exact dCp w h1 h2 | exact dCp w h2 h1
    | exact dA0p w h1 h2 | exact dA0p w h2 h1
    | exact dB0p w h1 h2 | exact dB0p w h2 h1
    | exact dA1p w h1 h2 | exact dA1p w h2 h1
    | exact dB1p w h1 h2 | exact dB1p w h2 h1

/-- Avoid-set property for the six canonical tracks lifts to all directed `k4Track` interiors. -/
private theorem k4Track_new {W : Type*} {C A0 B0 A1 B1 p : List W} {S : Set W}
    (hC : ∀ w ∈ trackInterior C, w ∉ S) (hA0 : ∀ w ∈ trackInterior A0, w ∉ S)
    (hB0 : ∀ w ∈ trackInterior B0, w ∉ S) (hA1 : ∀ w ∈ trackInterior A1, w ∉ S)
    (hB1 : ∀ w ∈ trackInterior B1, w ∉ S) (hp : ∀ w ∈ trackInterior p, w ∉ S)
    (u v : Fin 4) (huv : u ≠ v) (w : W) (hw : w ∈ trackInterior (k4Track C A0 B0 A1 B1 p u v)) :
    w ∉ S := by
  have hw' := k4Track_mem_interior huv hw
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim
    | exact hC w hw' | exact hA0 w hw' | exact hB0 w hw'
    | exact hA1 w hw' | exact hB1 w hw' | exact hp w hw'

/-- The range of `k4Vert a b c d` is `{a, b, c, d}`. -/
private theorem range_k4Vert {W : Type*} (a b c d : W) :
    Set.range (k4Vert a b c d) = ({a, b, c, d} : Set W) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    rcases fin4_cases u with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- **The theta graph with an extra `z`–`z'` branch is a subdivision of `K₄`.**

Its four branch-vertices are `ρ x, ρ y, ρ z, ρ z'`, the images of the two theta
branch-vertices and of the two attachment points, and its six branches are the three theta
tracks — with `Q 0` split at `z` and `Q 1` split at `z'` — together with the new track `p`.

The hypotheses `hz`, `hz'` (the attachment points are *internal* to `Q 0` and `Q 1`, hence lie
on **distinct** branches) are what make the four branch-vertices distinct and the six branches
pairwise internally disjoint.

Generalises no `decide` of `NinePrismLineGraph`: that module never needs any
subdivision structure at all.  See the module docstring. -/
theorem Thm101ThetaBranchVerticesAreK4 {m m' : ℕ}
    (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (hΘ : IsThetaDatum Θ x y Q)
    (z z' : Fin m) (hz : z ∈ trackInterior (Q 0)) (hz' : z' ∈ trackInterior (Q 1))
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsThetaBranchExtension Θ z z' H ρ p) :
    branchVertices H = ({ρ x, ρ y, ρ z, ρ z'} : Set (Fin m')) ∧
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) H := by
  classical
  obtain ⟨j0, hj0, hzpos⟩ :=
    (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_iff (Q 0) z).mp hz
  obtain ⟨j1, hj1, hz'pos⟩ :=
    (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_iff (Q 1) z').mp hz'
  let k0 : ℕ := j0 + 1
  let k1 : ℕ := j1 + 1
  have hk0 : k0 < (Q 0).length := by dsimp [k0]; omega
  have hk0Last : k0 < (Q 0).length - 1 := by dsimp [k0]; omega
  have hk1 : k1 < (Q 1).length := by dsimp [k1]; omega
  have hk1Last : k1 < (Q 1).length - 1 := by dsimp [k1]; omega
  have hzpos' : (Q 0)[k0]'hk0 = z := by simpa [k0] using hzpos
  have hz'pos' : (Q 1)[k1]'hk1 = z' := by simpa [k1] using hz'pos
  have hQ0pos : 0 < (Q 0).length := by have := hΘ.2.2.1 0; omega
  have hQ1pos : 0 < (Q 1).length := by have := hΘ.2.2.1 1; omega
  have hhead0 : (Q 0)[0]'hQ0pos = x :=
    PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.track_head (hΘ.2.1 0) hQ0pos
  have hhead1 : (Q 1)[0]'hQ1pos = x :=
    PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.track_head (hΘ.2.1 1) hQ1pos
  have hlast0 : (Q 0)[(Q 0).length - 1]'(by omega) = y := by
    have h := (hΘ.2.1 0).2.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hlast1 : (Q 1)[(Q 1).length - 1]'(by omega) = y := by
    have h := (hΘ.2.1 1).2.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hz_ne_x : z ≠ x := (hΘ.2.2.2.2.1 0 z hz).1
  have hz_ne_y : z ≠ y := (hΘ.2.2.2.2.1 0 z hz).2
  have hz'_ne_x : z' ≠ x := (hΘ.2.2.2.2.1 1 z' hz').1
  have hz'_ne_y : z' ≠ y := (hΘ.2.2.2.2.1 1 z' hz').2
  have hz_ne_z' : z ≠ z' := by
    intro hzz'
    apply hΘ.2.2.2.1 0 1 (by decide) z hz
    rw [hzz']
    exact mem_of_mem_trackInterior hz'
  let A0 : List (Fin m') :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0).map ρ
  let B0 : List (Fin m') :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0 ((Q 0).length - 1)).map ρ
  let A1 : List (Fin m') :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1).map ρ
  let B1 : List (Fin m') :=
    (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1 ((Q 1).length - 1)).map ρ
  let C : List (Fin m') := (Q 2).map ρ
  let κ : Fin 4 → Fin m := k4Vert x y z z'
  let ι : Fin 4 → Fin m' := k4Vert (ρ x) (ρ y) (ρ z) (ρ z')
  let T : Fin 4 → Fin 4 → List (Fin m') := k4Track C A0 B0 A1 B1 p
  have hι_eq : ι = ρ ∘ κ := by
    funext u
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl
  have mapTrack : ∀ {q : List (Fin m)} {a b : Fin m},
      IsTrackFrom Θ q a b → IsTrackFrom H (q.map ρ) (ρ a) (ρ b) := fun hq =>
    PaperLib.PerfectGraph.ProofLemmas.SubdivisionDatum.isTrackFrom_of_injHom ρ hext.1 hext.2.1 hq
  have hA0 : IsTrackFrom H A0 (ρ x) (ρ z) := by
    have hs := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_slice
      (hΘ.2.1 0).1 (i := 0) (j := k0) hk0 (by omega)
    simpa only [A0, hhead0, hzpos'] using mapTrack hs
  have hB0 : IsTrackFrom H B0 (ρ z) (ρ y) := by
    have hs := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_slice
      (hΘ.2.1 0).1 (i := k0) (j := (Q 0).length - 1) (by omega) (by omega)
    simpa only [B0, hzpos', hlast0] using mapTrack hs
  have hA1 : IsTrackFrom H A1 (ρ x) (ρ z') := by
    have hs := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_slice
      (hΘ.2.1 1).1 (i := 0) (j := k1) hk1 (by omega)
    simpa only [A1, hhead1, hz'pos'] using mapTrack hs
  have hB1 : IsTrackFrom H B1 (ρ z') (ρ y) := by
    have hs := PaperLib.PerfectGraph.ProofLemmas.TrackSlice.isTrackFrom_slice
      (hΘ.2.1 1).1 (i := k1) (j := (Q 1).length - 1) (by omega) (by omega)
    simpa only [B1, hz'pos', hlast1] using mapTrack hs
  have hC : IsTrackFrom H C (ρ x) (ρ y) := mapTrack (hΘ.2.1 2)
  have hpTrack : IsTrackFrom H p (ρ z) (ρ z') := hext.2.2.1
  have hκ : Function.Injective κ :=
    k4Vert_injective hΘ.1 hz_ne_x.symm hz'_ne_x.symm hz_ne_y.symm hz'_ne_y.symm hz_ne_z'
  have hι : Function.Injective ι := by rw [hι_eq]; exact hext.1.comp hκ
  have htrack : ∀ u v : Fin 4, u ≠ v → IsTrackFrom H (T u v) (ι u) (ι v) :=
    k4Track_isTrackFrom hC hA0 hB0 hA1 hB1 hpTrack
  have hA0len : 2 ≤ A0.length := by
    rw [show A0.length = (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0).length from
      List.length_map _,
      PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice (Q 0) hk0 (by omega)]
    omega
  have hB0len : 2 ≤ B0.length := by
    rw [show B0.length =
        (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0 ((Q 0).length - 1)).length from
      List.length_map _,
      PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice (Q 0) (by omega) (by omega)]
    omega
  have hA1len : 2 ≤ A1.length := by
    rw [show A1.length = (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1).length from
      List.length_map _,
      PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice (Q 1) hk1 (by omega)]
    omega
  have hB1len : 2 ≤ B1.length := by
    rw [show B1.length =
        (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1 ((Q 1).length - 1)).length from
      List.length_map _,
      PaperLib.PerfectGraph.ProofLemmas.TrackSlice.length_slice (Q 1) (by omega) (by omega)]
    omega
  have hClen : 2 ≤ C.length := by
    rw [show C.length = (Q 2).length from List.length_map _]
    exact hΘ.2.2.1 2
  have hlen : ∀ u v : Fin 4, u ≠ v → 1 ≤ trackLength (T u v) :=
    k4Track_len hClen hA0len hB0len hA1len hB1len hext.2.2.2.1
  have hrev : ∀ u v : Fin 4, u ≠ v → T v u = (T u v).reverse :=
    k4Track_rev C A0 B0 A1 B1 p
  have notκ_of_ne : ∀ {c : Fin m}, c ≠ x → c ≠ y → c ≠ z → c ≠ z' →
      c ∉ Set.range κ := by
    intro c hcx hcy hcz hcz' hc
    obtain ⟨u, hu⟩ := hc
    rcases fin4_cases u with rfl | rfl | rfl | rfl
    · exact hcx hu.symm
    · exact hcy hu.symm
    · exact hcz hu.symm
    · exact hcz' hu.symm
  have sA0 : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0), c ∈ trackInterior (Q 0) :=
    fun _ hc => slice_interior_subset_interior hk0 (by omega) hc
  have sB0 : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0 ((Q 0).length - 1)),
      c ∈ trackInterior (Q 0) :=
    fun _ hc => slice_interior_subset_interior (by omega) (by omega) hc
  have sA1 : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1), c ∈ trackInterior (Q 1) :=
    fun _ hc => slice_interior_subset_interior hk1 (by omega) hc
  have sB1 : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1 ((Q 1).length - 1)),
      c ∈ trackInterior (Q 1) :=
    fun _ hc => slice_interior_subset_interior (by omega) (by omega) hc
  have hA0srcNew : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0), c ∉ Set.range κ := by
    intro c hc
    have hcwhole := sA0 c hc
    refine notκ_of_ne (hΘ.2.2.2.2.1 0 c hcwhole).1 (hΘ.2.2.2.2.1 0 c hcwhole).2 ?_ ?_
    · intro hcz
      exact (ne_getElem_of_mem_slice_interior (hΘ.2.1 0).1.2.1 hk0 (by omega)
        hk0 (by omega) hc) (hcz.trans hzpos'.symm)
    · intro hcz'
      exact hΘ.2.2.2.1 1 0 (by decide) z' hz' (hcz'.symm ▸ mem_of_mem_trackInterior hcwhole)
  have hB0srcNew : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0 ((Q 0).length - 1)),
      c ∉ Set.range κ := by
    intro c hc
    have hcwhole := sB0 c hc
    refine notκ_of_ne (hΘ.2.2.2.2.1 0 c hcwhole).1 (hΘ.2.2.2.2.1 0 c hcwhole).2 ?_ ?_
    · intro hcz
      exact (ne_getElem_of_mem_slice_interior (hΘ.2.1 0).1.2.1 (by omega) (by omega)
        hk0 (by omega) hc) (hcz.trans hzpos'.symm)
    · intro hcz'
      exact hΘ.2.2.2.1 1 0 (by decide) z' hz' (hcz'.symm ▸ mem_of_mem_trackInterior hcwhole)
  have hA1srcNew : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1), c ∉ Set.range κ := by
    intro c hc
    have hcwhole := sA1 c hc
    refine notκ_of_ne (hΘ.2.2.2.2.1 1 c hcwhole).1 (hΘ.2.2.2.2.1 1 c hcwhole).2 ?_ ?_
    · intro hcz
      exact hΘ.2.2.2.1 0 1 (by decide) z hz (hcz.symm ▸ mem_of_mem_trackInterior hcwhole)
    · intro hcz'
      exact (ne_getElem_of_mem_slice_interior (hΘ.2.1 1).1.2.1 hk1 (by omega)
        hk1 (by omega) hc) (hcz'.trans hz'pos'.symm)
  have hB1srcNew : ∀ c ∈ trackInterior
      (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1 ((Q 1).length - 1)),
      c ∉ Set.range κ := by
    intro c hc
    have hcwhole := sB1 c hc
    refine notκ_of_ne (hΘ.2.2.2.2.1 1 c hcwhole).1 (hΘ.2.2.2.2.1 1 c hcwhole).2 ?_ ?_
    · intro hcz
      exact hΘ.2.2.2.1 0 1 (by decide) z hz (hcz.symm ▸ mem_of_mem_trackInterior hcwhole)
    · intro hcz'
      exact (ne_getElem_of_mem_slice_interior (hΘ.2.1 1).1.2.1 (by omega) (by omega)
        hk1 (by omega) hc) (hcz'.trans hz'pos'.symm)
  have hCsrcNew : ∀ c ∈ trackInterior (Q 2), c ∉ Set.range κ := by
    intro c hc
    refine notκ_of_ne (hΘ.2.2.2.2.1 2 c hc).1 (hΘ.2.2.2.2.1 2 c hc).2 ?_ ?_
    · intro hcz
      exact hΘ.2.2.2.1 0 2 (by decide) z hz (hcz.symm ▸ mem_of_mem_trackInterior hc)
    · intro hcz'
      exact hΘ.2.2.2.1 1 2 (by decide) z' hz' (hcz'.symm ▸ mem_of_mem_trackInterior hc)
  have hA0new : ∀ w ∈ trackInterior A0, w ∉ Set.range ι := fun w hw => by
    rw [hι_eq]; exact map_interior_not_range_comp hext.1 hA0srcNew hw
  have hB0new : ∀ w ∈ trackInterior B0, w ∉ Set.range ι := fun w hw => by
    rw [hι_eq]; exact map_interior_not_range_comp hext.1 hB0srcNew hw
  have hA1new : ∀ w ∈ trackInterior A1, w ∉ Set.range ι := fun w hw => by
    rw [hι_eq]; exact map_interior_not_range_comp hext.1 hA1srcNew hw
  have hB1new : ∀ w ∈ trackInterior B1, w ∉ Set.range ι := fun w hw => by
    rw [hι_eq]; exact map_interior_not_range_comp hext.1 hB1srcNew hw
  have hCnew : ∀ w ∈ trackInterior C, w ∉ Set.range ι := fun w hw => by
    rw [hι_eq]; exact map_interior_not_range_comp hext.1 hCsrcNew hw
  have hpNew : ∀ w ∈ trackInterior p, w ∉ Set.range ι := fun w hw hr => by
    rw [hι_eq] at hr
    obtain ⟨u, hu⟩ := hr
    exact hext.2.2.2.2.1 w hw ⟨κ u, hu⟩
  have hnew : ∀ u v : Fin 4, u ≠ v →
      ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι :=
    k4Track_new hCnew hA0new hB0new hA1new hB1new hpNew
  have hmapRange : ∀ (q : List (Fin m)) (w : Fin m'),
      w ∈ trackInterior (q.map ρ) → w ∈ Set.range ρ := by
    intro q w hw
    rw [PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map] at hw
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
    exact ⟨c, rfl⟩
  have hdisj : ∀ u v u' v' : Fin 4, u ≠ v → u' ≠ v' →
      s(u, v) ≠ s(u', v') → ∀ w ∈ trackInterior (T u v), w ∉ T u' v' := by
    intro u v u' v' huv huv' hs w hw hmem
    rcases member_eq_end_or_internal (htrack u' v' huv') hmem with he | he | hint
    · exact hnew u v huv w hw ⟨u', he.symm⟩
    · exact hnew u v huv w hw ⟨v', he.symm⟩
    · refine k4EdgeTrack_disjoint
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 2 0 (by decide))
          (fun _ hc => hc) (fun c hc => mem_of_mem_trackInterior (sA0 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 2 0 (by decide))
          (fun _ hc => hc) (fun c hc => mem_of_mem_trackInterior (sB0 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 2 1 (by decide))
          (fun _ hc => hc) (fun c hc => mem_of_mem_trackInterior (sA1 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 2 1 (by decide))
          (fun _ hc => hc) (fun c hc => mem_of_mem_trackInterior (sB1 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint hext.1
          (fun _ hc hc' => slice_interiors_disjoint (hΘ.2.1 0).1.2.1 hk0 hk0Last hc hc') hw hw')
        (fun w hw hw' => map_interior_disjoint hext.1
          (fun _ hc hc' => slice_interiors_disjoint (hΘ.2.1 1).1.2.1 hk1 hk1Last hc hc') hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 0 1 (by decide))
          sA0 (fun c hc => mem_of_mem_trackInterior (sA1 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 0 1 (by decide))
          sA0 (fun c hc => mem_of_mem_trackInterior (sB1 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 0 1 (by decide))
          sB0 (fun c hc => mem_of_mem_trackInterior (sA1 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_of_cross hext.1 (hΘ.2.2.2.1 0 1 (by decide))
          sB0 (fun c hc => mem_of_mem_trackInterior (sB1 c hc)) hw hw')
        (fun w hw hw' => map_interior_disjoint_from_new hext.2.2.2.2.1 hw hw' (hmapRange _))
        (fun w hw hw' => map_interior_disjoint_from_new hext.2.2.2.2.1 hw hw' (hmapRange _))
        (fun w hw hw' => map_interior_disjoint_from_new hext.2.2.2.2.1 hw hw' (hmapRange _))
        (fun w hw hw' => map_interior_disjoint_from_new hext.2.2.2.2.1 hw hw' (hmapRange _))
        (fun w hw hw' => map_interior_disjoint_from_new hext.2.2.2.2.1 hw hw' (hmapRange _))
        (k4EdgeIdx_ne huv huv' hs)
        (k4Track_mem_interior huv hw) (k4Track_mem_interior huv' hint)
  have hcover : ∀ w : Fin m', (∃ u : Fin 4, w = ι u) ∨
      ∃ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v ∧
        w ∈ trackInterior (T u v) := by
    intro w
    rcases hext.2.2.2.2.2.1 w with hwold | hwp
    · obtain ⟨c, rfl⟩ := hwold
      rcases hΘ.2.2.2.2.2.1 c with rfl | rfl | ⟨i, hi⟩
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · rcases fin3_cases i with rfl | rfl | rfl
        · obtain ⟨j, hj, hjc⟩ :=
            (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_iff
              (Q 0) c).mp hi
          by_cases hjk : j + 1 < k0
          · right
            refine ⟨0, 2, by decide, ?_⟩
            have hs : c ∈ trackInterior
                (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0) :=
              (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff
                hk0 (by omega)).mpr ⟨j + 1, by omega, by omega, hjk, hjc⟩
            rw [show trackInterior (T 0 2) = (trackInterior
                (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0)).map ρ from
              PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map _ _]
            exact List.mem_map.mpr ⟨c, hs, rfl⟩
          · by_cases heq : j + 1 = k0
            · left
              refine ⟨2, ?_⟩
              have hcz : c = z := hjc.symm.trans
                ((PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.getElem_eq_of_index_eq
                  (Q 0) heq (by omega) hk0).trans hzpos')
              exact congrArg ρ hcz
            · right
              refine ⟨2, 1, by decide, ?_⟩
              have hs : c ∈ trackInterior
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0
                    ((Q 0).length - 1)) :=
                (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff
                  (by omega) (by omega)).mpr ⟨j + 1, by omega, by omega, by omega, hjc⟩
              rw [show trackInterior (T 2 1) = (trackInterior
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0
                    ((Q 0).length - 1))).map ρ from
                PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map _ _]
              exact List.mem_map.mpr ⟨c, hs, rfl⟩
        · obtain ⟨j, hj, hjc⟩ :=
            (PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.mem_trackInterior_iff
              (Q 1) c).mp hi
          by_cases hjk : j + 1 < k1
          · right
            refine ⟨0, 3, by decide, ?_⟩
            have hs : c ∈ trackInterior
                (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1) :=
              (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff
                hk1 (by omega)).mpr ⟨j + 1, by omega, by omega, hjk, hjc⟩
            rw [show trackInterior (T 0 3) = (trackInterior
                (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1)).map ρ from
              PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map _ _]
            exact List.mem_map.mpr ⟨c, hs, rfl⟩
          · by_cases heq : j + 1 = k1
            · left
              refine ⟨3, ?_⟩
              have hcz : c = z' := hjc.symm.trans
                ((PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.getElem_eq_of_index_eq
                  (Q 1) heq (by omega) hk1).trans hz'pos')
              exact congrArg ρ hcz
            · right
              refine ⟨3, 1, by decide, ?_⟩
              have hs : c ∈ trackInterior
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1
                    ((Q 1).length - 1)) :=
                (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.mem_trackInterior_slice_iff
                  (by omega) (by omega)).mpr ⟨j + 1, by omega, by omega, by omega, hjc⟩
              rw [show trackInterior (T 3 1) = (trackInterior
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1
                    ((Q 1).length - 1))).map ρ from
                PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map _ _]
              exact List.mem_map.mpr ⟨c, hs, rfl⟩
        · right
          refine ⟨0, 1, by decide, ?_⟩
          rw [show trackInterior (T 0 1) = (trackInterior (Q 2)).map ρ from
            PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackInterior_map _ _]
          exact List.mem_map.mpr ⟨c, hi, rfl⟩
    · exact Or.inr ⟨2, 3, by decide, hwp⟩
  let sixEdges : Set (Sym2 (Fin m')) :=
    trackEdges C ∪ (trackEdges A0 ∪ (trackEdges B0 ∪
      (trackEdges A1 ∪ (trackEdges B1 ∪ trackEdges p))))
  have hHsix : H.edgeSet = sixEdges := by
    ext e
    constructor
    · intro he
      rw [hext.2.2.2.2.2.2] at he
      rcases he with ⟨e0, he0, rfl⟩ | hpedge
      · rw [hΘ.2.2.2.2.2.2] at he0
        simp only [Set.mem_iUnion] at he0
        obtain ⟨i, hi⟩ := he0
        rcases fin3_cases i with rfl | rfl | rfl
        · rw [trackEdges_split (Q 0) hk0 hk0Last] at hi
          rcases hi with hi | hi
          · exact Or.inr (Or.inl (by
              rw [show trackEdges A0 = Sym2.map ρ '' trackEdges
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0) from
                PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _]
              exact ⟨e0, hi, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl (by
              rw [show trackEdges B0 = Sym2.map ρ '' trackEdges
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0
                    ((Q 0).length - 1)) from
                PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _]
              exact ⟨e0, hi, rfl⟩)))
        · rw [trackEdges_split (Q 1) hk1 hk1Last] at hi
          rcases hi with hi | hi
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by
              rw [show trackEdges A1 = Sym2.map ρ '' trackEdges
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1) from
                PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _]
              exact ⟨e0, hi, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
              rw [show trackEdges B1 = Sym2.map ρ '' trackEdges
                  (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1
                    ((Q 1).length - 1)) from
                PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _]
              exact ⟨e0, hi, rfl⟩)))))
        · exact Or.inl (by
            rw [show trackEdges C = Sym2.map ρ '' trackEdges (Q 2) from
              PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _]
            exact ⟨e0, hi, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpedge))))
    · intro he
      rw [hext.2.2.2.2.2.2]
      rcases he with h | h | h | h | h | h
      · rw [show trackEdges C = Sym2.map ρ '' trackEdges (Q 2) from
          PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _] at h
        obtain ⟨e0, he0, rfl⟩ := h
        exact Or.inl ⟨e0, by rw [hΘ.2.2.2.2.2.2]; exact Set.mem_iUnion.mpr ⟨2, he0⟩, rfl⟩
      · rw [show trackEdges A0 = Sym2.map ρ '' trackEdges
            (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) 0 k0) from
          PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _] at h
        obtain ⟨e0, he0, rfl⟩ := h
        exact Or.inl ⟨e0, by
          rw [hΘ.2.2.2.2.2.2]
          exact Set.mem_iUnion.mpr ⟨0, trackEdges_slice_subset (Q 0) hk0 (by omega) he0⟩, rfl⟩
      · rw [show trackEdges B0 = Sym2.map ρ '' trackEdges
            (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 0) k0
              ((Q 0).length - 1)) from
          PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _] at h
        obtain ⟨e0, he0, rfl⟩ := h
        exact Or.inl ⟨e0, by
          rw [hΘ.2.2.2.2.2.2]
          exact Set.mem_iUnion.mpr ⟨0, trackEdges_slice_subset (Q 0) (by omega) (by omega) he0⟩,
          rfl⟩
      · rw [show trackEdges A1 = Sym2.map ρ '' trackEdges
            (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) 0 k1) from
          PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _] at h
        obtain ⟨e0, he0, rfl⟩ := h
        exact Or.inl ⟨e0, by
          rw [hΘ.2.2.2.2.2.2]
          exact Set.mem_iUnion.mpr ⟨1, trackEdges_slice_subset (Q 1) hk1 (by omega) he0⟩, rfl⟩
      · rw [show trackEdges B1 = Sym2.map ρ '' trackEdges
            (PaperLib.PerfectGraph.ProofLemmas.TrackSlice.slice (Q 1) k1
              ((Q 1).length - 1)) from
          PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.trackEdges_map _ _] at h
        obtain ⟨e0, he0, rfl⟩ := h
        exact Or.inl ⟨e0, by
          rw [hΘ.2.2.2.2.2.2]
          exact Set.mem_iUnion.mpr ⟨1, trackEdges_slice_subset (Q 1) (by omega) (by omega) he0⟩,
          rfl⟩
      · exact Or.inr h
  have hedges : H.edgeSet =
      ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        trackEdges (T u v) := hHsix.trans (k4Track_iUnion_edges C A0 B0 A1 B1 p).symm
  have hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H :=
    ⟨ι, T, hι, fun u v h => htrack u v h, fun u v h => hlen u v h,
      fun u v h => hrev u v h, fun u v u' v' h h' => hdisj u v u' v' h h',
      fun u v h => hnew u v h, hcover, hedges⟩
  have hdeg : ∀ u : Fin 4,
      3 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard :=
    fun u =>
        PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.three_le_degree_of_three_connected
      (⊤ : SimpleGraph (Fin 4))
      PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.k4_three_connected u
  have hbLower : Set.range ι ⊆ branchVertices H :=
    PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.range_subset_branchVertices hι
      (fun u v h => htrack u v h) (fun u v h => hlen u v h)
      (fun u v u' v' h h' => hdisj u v u' v' h h')
      (fun u v h => hnew u v h) hdeg
  have hbUpper : branchVertices H ⊆ Set.range ι :=
    PaperLib.PerfectGraph.ProofLemmas.SubdivisionCounting.branchVertices_subset_range
      (fun u v h => htrack u v h) (fun u v h => hrev u v h)
      (fun u v u' v' h h' => hdisj u v u' v' h h')
      hcover hedges
  exact ⟨(Set.Subset.antisymm hbUpper hbLower).trans (range_k4Vert _ _ _ _), hsub⟩

end PaperLib.PerfectGraph.ProofLemmas
