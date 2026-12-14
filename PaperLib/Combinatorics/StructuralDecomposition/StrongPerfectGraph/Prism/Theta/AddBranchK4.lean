/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Theta.PrismLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A theta graph with an extra branch is a subdivision of `K₄`

Add a track between internal vertices `z` and `z'` of two different tracks of a theta graph. The
result has exactly four vertices of degree three, the two ends of the theta graph and `z`, `z'`. It
is a subdivision of `K₄` with six branches: the three theta tracks, two of them split at `z` and
`z'`, and the new track.

## Main results

* `isSubdivision_k4_of_thetaBranchExtension`: the extension is a subdivision of `K₄` with the
  expected branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

private theorem mem_of_mem_trackInterior {W : Type*} {q : List W} {w : W}
    (h : w ∈ trackInterior q) : w ∈ q :=
  mem_track_of_mem_trackInterior h

private theorem member_eq_end_or_internal {W : Type*} {D : SimpleGraph W}
    {q : List W} {a b w : W} (hq : IsTrackFrom D q a b) (hw : w ∈ q) :
    w = a ∨ w = b ∨ w ∈ trackInterior q := by
  by_cases hint : w ∈ trackInterior q
  · exact Or.inr (Or.inr hint)
  · rcases mem_ends_of_mem
      hq.2.1 hq.2.2 hw hint with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem slice_interior_subset_interior {W : Type*} {q : List W}
    {a b : ℕ} (hb : b < q.length) (hab : a ≤ b)
    {w : W} (hw : w ∈ trackInterior (trackSlice q a b)) :
    w ∈ trackInterior q := by
  obtain ⟨k, hk, hak, hkb, rfl⟩ :=
    (mem_trackInterior_trackSlice_iff hb hab).mp hw
  rw [mem_trackInterior_iff]
  refine ⟨k - 1, by omega, ?_⟩
  exact getElem_eq_of_index_eq q (by omega) _
      _

private theorem slice_interiors_disjoint {W : Type*} {q : List W} {k : ℕ}
    (hnd : q.Nodup) (hk : k < q.length) (hkLast : k < q.length - 1) {w : W}
    (hpre : w ∈ trackInterior (trackSlice q 0 k))
    (hsuf : w ∈ trackInterior
      (trackSlice q k (q.length - 1))) : False := by
  obtain ⟨i, hi, -, hik, hiw⟩ :=
    (mem_trackInterior_trackSlice_iff hk (by omega)).mp hpre
  obtain ⟨j, hj, hkj, -, hjw⟩ :=
    (mem_trackInterior_trackSlice_iff (by omega)
        (by omega)).mp hsuf
  have := hnd.getElem_inj_iff.mp (hiw.trans hjw.symm)
  omega

private theorem trackEdges_slice_subset {W : Type*} (q : List W) {a b : ℕ}
    (hb : b < q.length) (hab : a ≤ b) :
    trackEdges (trackSlice q a b) ⊆ trackEdges q := by
  rintro e ⟨i, hi, rfl⟩
  have hlen := length_trackSlice q hb hab
  have hia : a + i + 1 < q.length := by omega
  refine ⟨a + i, hia, ?_⟩
  rw [getElem_trackSlice q (by omega) (by omega),
    getElem_trackSlice q hi hia]
  congr 2

private theorem trackEdges_split {W : Type*} (q : List W) {k : ℕ}
    (hk : k < q.length) (hkLast : k < q.length - 1) :
    trackEdges q =
      trackEdges (trackSlice q 0 k) ∪
      trackEdges (trackSlice q k (q.length - 1)) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hik : i < k
    · left
      have hlen := length_trackSlice q
        (i := 0) (j := k) hk (by omega)
      have hip : i + 1 < (trackSlice q 0 k).length := by
        rw [hlen]
        omega
      refine ⟨i, hip, ?_⟩
      rw [getElem_trackSlice q (by omega) (by omega),
        getElem_trackSlice q hip (by omega)]
      congr 2 <;> omega
    · right
      have hlen := length_trackSlice q
        (i := k) (j := q.length - 1) (by omega) (by omega)
      have his : i - k + 1 <
          (trackSlice q k (q.length - 1)).length := by
        rw [hlen]
        omega
      refine ⟨i - k, his, ?_⟩
      rw [getElem_trackSlice q (by omega) (by omega),
        getElem_trackSlice q his (by omega)]
      congr 2 <;> omega
  · rintro (h | h)
    · exact trackEdges_slice_subset q hk (by omega) h
    · exact trackEdges_slice_subset q (by omega) (by omega) h

private theorem map_interior_disjoint {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) {q r : List X}
    (hqr : ∀ w ∈ trackInterior q, w ∉ trackInterior r) {w : Y}
    (hwq : w ∈ trackInterior (q.map f)) (hwr : w ∈ trackInterior (r.map f)) : False := by
  rw [trackInterior_map] at hwq hwr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwq
  obtain ⟨v, hv, huv⟩ := List.mem_map.mp hwr
  exact hqr u hu (hf huv ▸ hv)

private theorem ne_getElem_of_mem_slice_interior {W : Type*} {q : List W}
    (hnd : q.Nodup) {a b t : ℕ} (hb : b < q.length) (hab : a ≤ b)
    (ht : t < q.length) (htout : ¬ (a < t ∧ t < b)) {w : W}
    (hw : w ∈ trackInterior (trackSlice q a b)) :
    w ≠ q[t]'ht := by
  obtain ⟨j, hj, haj, hjb, hjw⟩ :=
    (mem_trackInterior_trackSlice_iff hb hab).mp hw
  intro hwt
  have hjt : j = t := hnd.getElem_inj_iff.mp (hjw.trans hwt)
  exact htout ⟨hjt ▸ haj, hjt ▸ hjb⟩

private theorem map_interior_disjoint_of_cross {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) {q r a b : List X}
    (hcross : ∀ w ∈ trackInterior q, w ∉ r)
    (ha : ∀ w ∈ trackInterior a, w ∈ trackInterior q)
    (hb : ∀ w ∈ trackInterior b, w ∈ r) {w : Y}
    (hwa : w ∈ trackInterior (a.map f)) (hwb : w ∈ trackInterior (b.map f)) : False := by
  rw [trackInterior_map] at hwa hwb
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
  rw [trackInterior_map] at hw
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
    | exact hC | exact isTrackFrom_reverse hC
    | exact hA0 | exact isTrackFrom_reverse hA0
    | exact hB0 | exact isTrackFrom_reverse hB0
    | exact hA1 | exact isTrackFrom_reverse hA1
    | exact hB1 | exact isTrackFrom_reverse hB1
    | exact hp | exact isTrackFrom_reverse hp

/-- Every track in `k4Track` has length at least one when the base tracks have `≥ 2` vertices. -/
private theorem k4Track_len {W : Type*} {C A0 B0 A1 B1 p : List W}
    (hC : 2 ≤ C.length) (hA0 : 2 ≤ A0.length) (hB0 : 2 ≤ B0.length)
    (hA1 : 2 ≤ A1.length) (hB1 : 2 ≤ B1.length) (hp : 2 ≤ p.length)
    (u v : Fin 4) (huv : u ≠ v) :
    1 ≤ trackLength (k4Track C A0 B0 A1 B1 p u v) := by
  have hbase : ∀ (q : List W), 2 ≤ q.length → 1 ≤ trackLength q ∧ 1 ≤ trackLength q.reverse :=
    fun q hq => by simp only [trackLength, List.length_reverse]; omega
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | exact (huv rfl).elim
    | exact (hbase _ hC).1 | exact (hbase _ hC).2
    | exact (hbase _ hA0).1 | exact (hbase _ hA0).2
    | exact (hbase _ hB0).1 | exact (hbase _ hB0).2
    | exact (hbase _ hA1).1 | exact (hbase _ hA1).2
    | exact (hbase _ hB1).1 | exact (hbase _ hB1).2
    | exact (hbase _ hp).1 | exact (hbase _ hp).2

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
    | exact mem_trackInterior_reverse.mp hw

/-- The union of `trackEdges` over all directed `K₄`-edges equals the union of the six edge sets. -/
private theorem k4Track_iUnion_edges {W : Type*} (C A0 B0 A1 B1 p : List W) :
    (⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
      trackEdges (k4Track C A0 B0 A1 B1 p u v)) =
    trackEdges C ∪ (trackEdges A0 ∪ (trackEdges B0 ∪
      (trackEdges A1 ∪ (trackEdges B1 ∪ trackEdges p)))) := by
  ext e
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨u, v, huv, he⟩
    have huv' : u ≠ v := huv
    have hrev : ∀ {q : List W}, e ∈ trackEdges q.reverse → e ∈ trackEdges q :=
      fun h => by rwa [trackEdges_reverse] at h
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl
    all_goals first
      | exact (huv' rfl).elim
      | exact Or.inl he | exact Or.inl (hrev he)
      | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl (hrev he))
      | exact Or.inr (Or.inr (Or.inl he)) | exact Or.inr (Or.inr (Or.inl (hrev he)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl he)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (hrev he))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hrev he)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hrev he)))))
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

/-- An interior vertex of a list lies in the prefix interior, at the split index `k`, or in the
suffix interior. -/
private theorem trackInterior_split_cases {W : Type*} {q : List W} {k : ℕ}
    (hk : k < q.length) (hkLast : k < q.length - 1) {c : W} (hc : c ∈ trackInterior q) :
    c ∈ trackInterior (trackSlice q 0 k) ∨ c = q[k]'hk ∨
      c ∈ trackInterior (trackSlice q k (q.length - 1)) := by
  obtain ⟨j, hj, hjc⟩ := (mem_trackInterior_iff q c).mp hc
  by_cases hjk : j + 1 < k
  · exact Or.inl ((mem_trackInterior_trackSlice_iff hk (by omega)).mpr
      ⟨j + 1, by omega, by omega, hjk, hjc⟩)
  · by_cases heq : j + 1 = k
    · exact Or.inr (Or.inl (hjc.symm.trans (getElem_eq_of_index_eq q heq (by omega) hk)))
    · exact Or.inr (Or.inr ((mem_trackInterior_trackSlice_iff (by omega) (by omega)).mpr
        ⟨j + 1, by omega, by omega, by omega, hjc⟩))

/-- The interiors of the six `K₄` subdivision tracks avoid the four branch vertices. -/
private theorem k4_tracks_avoid_branchVertices {m m' : ℕ}
    {Θ : SimpleGraph (Fin m)} {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hΘ : IsThetaDatum Θ x y Q) {z z' : Fin m}
    (hz : z ∈ trackInterior (Q 0)) (hz' : z' ∈ trackInterior (Q 1))
    {k0 k1 : ℕ} (hk0 : k0 < (Q 0).length) (hk1 : k1 < (Q 1).length)
    (hzpos : (Q 0)[k0]'hk0 = z) (hz'pos : (Q 1)[k1]'hk1 = z')
    {H : SimpleGraph (Fin m')} {ρ : Fin m → Fin m'} {p : List (Fin m')}
    (hext : IsBranchExtension Θ z z' H ρ p) :
    ∀ u v : Fin 4, u ≠ v →
      ∀ w ∈ trackInterior (k4Track ((Q 2).map ρ) ((trackSlice (Q 0) 0 k0).map ρ)
          ((trackSlice (Q 0) k0 ((Q 0).length - 1)).map ρ) ((trackSlice (Q 1) 0 k1).map ρ)
          ((trackSlice (Q 1) k1 ((Q 1).length - 1)).map ρ) p u v),
        w ∉ Set.range (k4Vert (ρ x) (ρ y) (ρ z) (ρ z')) := by
  obtain ⟨-, hQtrack, -, hQdisj, hQends, -, -⟩ := hΘ
  obtain ⟨hρ, -, -, -, hpNew, -, -⟩ := hext
  let κ : Fin 4 → Fin m := k4Vert x y z z'
  have hι_eq : k4Vert (ρ x) (ρ y) (ρ z) (ρ z') = ρ ∘ κ := by
    funext u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl
  have notκ : ∀ {c : Fin m}, c ≠ x → c ≠ y → c ≠ z → c ≠ z' → c ∉ Set.range κ := by
    rintro c hcx hcy hcz hcz' ⟨u, hu⟩
    rcases fin4_cases u with rfl | rfl | rfl | rfl
    · exact hcx hu.symm
    · exact hcy hu.symm
    · exact hcz hu.symm
    · exact hcz' hu.symm
  have ⟨⟨_, hQ0nd, _⟩, _, _⟩ := hQtrack 0
  have ⟨⟨_, hQ1nd, _⟩, _, _⟩ := hQtrack 1
  have hslice0 : ∀ {a b : ℕ} (hb : b < (Q 0).length) (hab : a ≤ b) (_ : ¬ (a < k0 ∧ k0 < b))
      {c : Fin m}, c ∈ trackInterior (trackSlice (Q 0) a b) → c ∉ Set.range κ := by
    intro a b hb hab hout c hc
    have hcw := slice_interior_subset_interior hb hab hc
    refine notκ (hQends 0 c hcw).1 (hQends 0 c hcw).2 (fun hcz => ?_) (fun hcz' => ?_)
    · exact ne_getElem_of_mem_slice_interior hQ0nd hb hab hk0 hout hc (hcz.trans hzpos.symm)
    · exact hQdisj 1 0 (by decide) z' hz' (hcz'.symm ▸ mem_of_mem_trackInterior hcw)
  have hslice1 : ∀ {a b : ℕ} (hb : b < (Q 1).length) (hab : a ≤ b) (_ : ¬ (a < k1 ∧ k1 < b))
      {c : Fin m}, c ∈ trackInterior (trackSlice (Q 1) a b) → c ∉ Set.range κ := by
    intro a b hb hab hout c hc
    have hcw := slice_interior_subset_interior hb hab hc
    refine notκ (hQends 1 c hcw).1 (hQends 1 c hcw).2 (fun hcz => ?_) (fun hcz' => ?_)
    · exact hQdisj 0 1 (by decide) z hz (hcz.symm ▸ mem_of_mem_trackInterior hcw)
    · exact ne_getElem_of_mem_slice_interior hQ1nd hb hab hk1 hout hc (hcz'.trans hz'pos.symm)
  have hCsrc : ∀ c ∈ trackInterior (Q 2), c ∉ Set.range κ := fun c hc =>
    notκ (hQends 2 c hc).1 (hQends 2 c hc).2
      (fun hcz => hQdisj 0 2 (by decide) z hz (hcz.symm ▸ mem_of_mem_trackInterior hc))
      (fun hcz' => hQdisj 1 2 (by decide) z' hz' (hcz'.symm ▸ mem_of_mem_trackInterior hc))
  rw [hι_eq]
  exact k4Track_new
    (fun _ hw => map_interior_not_range_comp hρ hCsrc hw)
    (fun _ hw => map_interior_not_range_comp hρ (fun _ => hslice0 hk0 (by omega) (by omega)) hw)
    (fun _ hw => map_interior_not_range_comp hρ
      (fun _ => hslice0 (by omega) (by omega) (by omega)) hw)
    (fun _ hw => map_interior_not_range_comp hρ (fun _ => hslice1 hk1 (by omega) (by omega)) hw)
    (fun _ hw => map_interior_not_range_comp hρ
      (fun _ => hslice1 (by omega) (by omega) (by omega)) hw)
    (fun w hw ⟨u, hu⟩ => hpNew w hw ⟨κ u, hu⟩)

/-- Every vertex of a branch extension is either one of the four branch vertices or an interior
vertex of one of the six `K₄` subdivision tracks. -/
private theorem k4_tracks_cover {m m' : ℕ}
    {Θ : SimpleGraph (Fin m)} {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hΘ : IsThetaDatum Θ x y Q) {z z' : Fin m}
    {k0 k1 : ℕ} (hk0 : k0 < (Q 0).length) (hk0Last : k0 < (Q 0).length - 1)
    (hk1 : k1 < (Q 1).length) (hk1Last : k1 < (Q 1).length - 1)
    (hzpos : (Q 0)[k0]'hk0 = z) (hz'pos : (Q 1)[k1]'hk1 = z')
    {H : SimpleGraph (Fin m')} {ρ : Fin m → Fin m'} {p : List (Fin m')}
    (hext : IsBranchExtension Θ z z' H ρ p) :
    ∀ w : Fin m',
      (∃ u : Fin 4, w = k4Vert (ρ x) (ρ y) (ρ z) (ρ z') u) ∨
      ∃ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v ∧
        w ∈ trackInterior (k4Track ((Q 2).map ρ) ((trackSlice (Q 0) 0 k0).map ρ)
          ((trackSlice (Q 0) k0 ((Q 0).length - 1)).map ρ) ((trackSlice (Q 1) 0 k1).map ρ)
          ((trackSlice (Q 1) k1 ((Q 1).length - 1)).map ρ) p u v) := by
  obtain ⟨-, -, -, -, -, hQcover, -⟩ := hΘ
  obtain ⟨-, -, -, -, -, hHcover, -⟩ := hext
  intro w
  rcases hHcover w with ⟨c, rfl⟩ | hwp
  · have hmem : ∀ {q : List (Fin m)}, c ∈ trackInterior q → ρ c ∈ trackInterior (q.map ρ) :=
      fun h => by rw [trackInterior_map]; exact List.mem_map.mpr ⟨c, h, rfl⟩
    rcases hQcover c with rfl | rfl | ⟨i, hi⟩
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · rcases fin3_cases i with rfl | rfl | rfl
      · rcases trackInterior_split_cases hk0 hk0Last hi with hpre | heq | hsuf
        · exact Or.inr ⟨0, 2, by decide, hmem hpre⟩
        · exact Or.inl ⟨2, congrArg ρ (heq.trans hzpos)⟩
        · exact Or.inr ⟨2, 1, by decide, hmem hsuf⟩
      · rcases trackInterior_split_cases hk1 hk1Last hi with hpre | heq | hsuf
        · exact Or.inr ⟨0, 3, by decide, hmem hpre⟩
        · exact Or.inl ⟨3, congrArg ρ (heq.trans hz'pos)⟩
        · exact Or.inr ⟨3, 1, by decide, hmem hsuf⟩
      · exact Or.inr ⟨0, 1, by decide, hmem hi⟩
  · exact Or.inr ⟨2, 3, by decide, hwp⟩

/-- The edge set of a branch extension is the union of the six `K₄` subdivision track edge sets. -/
private theorem k4_tracks_edgeSet {m m' : ℕ}
    {Θ : SimpleGraph (Fin m)} {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hΘ : IsThetaDatum Θ x y Q) {z z' : Fin m}
    {k0 k1 : ℕ} (hk0 : k0 < (Q 0).length) (hk0Last : k0 < (Q 0).length - 1)
    (hk1 : k1 < (Q 1).length) (hk1Last : k1 < (Q 1).length - 1)
    {H : SimpleGraph (Fin m')} {ρ : Fin m → Fin m'} {p : List (Fin m')}
    (hext : IsBranchExtension Θ z z' H ρ p) :
    H.edgeSet =
      trackEdges ((Q 2).map ρ) ∪ (trackEdges ((trackSlice (Q 0) 0 k0).map ρ) ∪
        (trackEdges ((trackSlice (Q 0) k0 ((Q 0).length - 1)).map ρ) ∪
          (trackEdges ((trackSlice (Q 1) 0 k1).map ρ) ∪
            (trackEdges ((trackSlice (Q 1) k1 ((Q 1).length - 1)).map ρ) ∪ trackEdges p)))) := by
  obtain ⟨-, -, -, -, -, -, hΘedges⟩ := hΘ
  obtain ⟨-, -, -, -, -, -, hHedges⟩ := hext
  rw [hHedges, hΘedges, trackEdges_map, trackEdges_map, trackEdges_map, trackEdges_map,
    trackEdges_map]
  ext e
  simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro (⟨e0, ⟨i, hi⟩, rfl⟩ | hpedge)
    · rcases fin3_cases i with rfl | rfl | rfl
      · rw [trackEdges_split (Q 0) hk0 hk0Last] at hi
        rcases hi with hi | hi
        · exact Or.inr (Or.inl ⟨e0, hi, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨e0, hi, rfl⟩))
      · rw [trackEdges_split (Q 1) hk1 hk1Last] at hi
        rcases hi with hi | hi
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, hi, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, hi, rfl⟩))))
      · exact Or.inl ⟨e0, hi, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpedge))))
  · rintro (⟨e0, h, rfl⟩ | ⟨e0, h, rfl⟩ | ⟨e0, h, rfl⟩ | ⟨e0, h, rfl⟩ | ⟨e0, h, rfl⟩ | h)
    · exact Or.inl ⟨e0, ⟨2, h⟩, rfl⟩
    · exact Or.inl ⟨e0, ⟨0, trackEdges_slice_subset (Q 0) hk0 (by omega) h⟩, rfl⟩
    · exact Or.inl ⟨e0, ⟨0, trackEdges_slice_subset (Q 0) (by omega) (by omega) h⟩, rfl⟩
    · exact Or.inl ⟨e0, ⟨1, trackEdges_slice_subset (Q 1) hk1 (by omega) h⟩, rfl⟩
    · exact Or.inl ⟨e0, ⟨1, trackEdges_slice_subset (Q 1) (by omega) (by omega) h⟩, rfl⟩
    · exact Or.inr h

/-- The six `K₄` subdivision track interiors are pairwise disjoint. -/
private theorem k4_tracks_disjoint {m m' : ℕ}
    {Θ : SimpleGraph (Fin m)} {x y : Fin m} {Q : Fin 3 → List (Fin m)}
    (hΘ : IsThetaDatum Θ x y Q) {z z' : Fin m}
    {k0 k1 : ℕ} (hk0 : k0 < (Q 0).length) (hk0Last : k0 < (Q 0).length - 1)
    (hk1 : k1 < (Q 1).length) (hk1Last : k1 < (Q 1).length - 1)
    {H : SimpleGraph (Fin m')} {ρ : Fin m → Fin m'} {p : List (Fin m')}
    (hext : IsBranchExtension Θ z z' H ρ p)
    {u v u' v' : Fin 4} (huv : u ≠ v) (huv' : u' ≠ v') (hs : s(u, v) ≠ s(u', v'))
    {w : Fin m'}
    (hw : w ∈ trackInterior (k4Track ((Q 2).map ρ) ((trackSlice (Q 0) 0 k0).map ρ)
        ((trackSlice (Q 0) k0 ((Q 0).length - 1)).map ρ) ((trackSlice (Q 1) 0 k1).map ρ)
        ((trackSlice (Q 1) k1 ((Q 1).length - 1)).map ρ) p u v))
    (hint : w ∈ trackInterior (k4Track ((Q 2).map ρ) ((trackSlice (Q 0) 0 k0).map ρ)
        ((trackSlice (Q 0) k0 ((Q 0).length - 1)).map ρ) ((trackSlice (Q 1) 0 k1).map ρ)
        ((trackSlice (Q 1) k1 ((Q 1).length - 1)).map ρ) p u' v')) : False := by
  obtain ⟨-, hQtrack, -, hQdisj, -, -, -⟩ := hΘ
  obtain ⟨hρ, -, -, -, hpNew, -, -⟩ := hext
  have ⟨⟨_, hQ0nd, _⟩, _, _⟩ := hQtrack 0
  have ⟨⟨_, hQ1nd, _⟩, _, _⟩ := hQtrack 1
  have sA0 : ∀ c ∈ trackInterior (trackSlice (Q 0) 0 k0), c ∈ trackInterior (Q 0) :=
    fun _ hc => slice_interior_subset_interior hk0 (by omega) hc
  have sB0 : ∀ c ∈ trackInterior (trackSlice (Q 0) k0 ((Q 0).length - 1)),
      c ∈ trackInterior (Q 0) :=
    fun _ hc => slice_interior_subset_interior (by omega) (by omega) hc
  have sA1 : ∀ c ∈ trackInterior (trackSlice (Q 1) 0 k1), c ∈ trackInterior (Q 1) :=
    fun _ hc => slice_interior_subset_interior hk1 (by omega) hc
  have sB1 : ∀ c ∈ trackInterior (trackSlice (Q 1) k1 ((Q 1).length - 1)),
      c ∈ trackInterior (Q 1) :=
    fun _ hc => slice_interior_subset_interior (by omega) (by omega) hc
  have hmapRange : ∀ (q : List (Fin m)) (w : Fin m'),
      w ∈ trackInterior (q.map ρ) → w ∈ Set.range ρ := by
    intro q w hw'
    rw [trackInterior_map] at hw'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw'
    exact ⟨c, rfl⟩
  exact k4EdgeTrack_disjoint
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 2 0 (by decide)) (fun _ hc => hc)
      (fun _ hc => mem_of_mem_trackInterior (sA0 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 2 0 (by decide)) (fun _ hc => hc)
      (fun _ hc => mem_of_mem_trackInterior (sB0 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 2 1 (by decide)) (fun _ hc => hc)
      (fun _ hc => mem_of_mem_trackInterior (sA1 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 2 1 (by decide)) (fun _ hc => hc)
      (fun _ hc => mem_of_mem_trackInterior (sB1 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint hρ
      (fun _ hc hc' => slice_interiors_disjoint hQ0nd hk0 hk0Last hc hc') h1 h2)
    (fun _ h1 h2 => map_interior_disjoint hρ
      (fun _ hc hc' => slice_interiors_disjoint hQ1nd hk1 hk1Last hc hc') h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 0 1 (by decide))
      sA0 (fun _ hc => mem_of_mem_trackInterior (sA1 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 0 1 (by decide))
      sA0 (fun _ hc => mem_of_mem_trackInterior (sB1 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 0 1 (by decide))
      sB0 (fun _ hc => mem_of_mem_trackInterior (sA1 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_of_cross hρ (hQdisj 0 1 (by decide))
      sB0 (fun _ hc => mem_of_mem_trackInterior (sB1 _ hc)) h1 h2)
    (fun _ h1 h2 => map_interior_disjoint_from_new hpNew h1 h2 (hmapRange _))
    (fun _ h1 h2 => map_interior_disjoint_from_new hpNew h1 h2 (hmapRange _))
    (fun _ h1 h2 => map_interior_disjoint_from_new hpNew h1 h2 (hmapRange _))
    (fun _ h1 h2 => map_interior_disjoint_from_new hpNew h1 h2 (hmapRange _))
    (fun _ h1 h2 => map_interior_disjoint_from_new hpNew h1 h2 (hmapRange _))
    (k4EdgeIdx_ne huv huv' hs) (k4Track_mem_interior huv hw) (k4Track_mem_interior huv' hint)

/-- If `z` is internal to the first track and `z'` is internal to the second track of a theta graph,
then a branch extension from `z` to `z'` has branch-vertices `ρ x, ρ y, ρ z, ρ z'` and is a
subdivision of `K₄`. -/
theorem isSubdivision_k4_of_thetaBranchExtension {m m' : ℕ}
    (Θ : SimpleGraph (Fin m)) (x y : Fin m) (Q : Fin 3 → List (Fin m))
    (hΘ : IsThetaDatum Θ x y Q)
    (z z' : Fin m) (hz : z ∈ trackInterior (Q 0)) (hz' : z' ∈ trackInterior (Q 1))
    (H : SimpleGraph (Fin m')) (ρ : Fin m → Fin m') (p : List (Fin m'))
    (hext : IsBranchExtension Θ z z' H ρ p) :
    branchVertices H = ({ρ x, ρ y, ρ z, ρ z'} : Set (Fin m')) ∧
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) H := by
  classical
  have ⟨hxy, hQtrack, hQlen, hQdisj, hQends, _, _⟩ := hΘ
  have ⟨hρ, hhom, hpTrack, hp2, _, _, _⟩ := hext
  obtain ⟨j0, hj0, hzpos⟩ := (mem_trackInterior_iff (Q 0) z).mp hz
  obtain ⟨j1, hj1, hz'pos⟩ := (mem_trackInterior_iff (Q 1) z').mp hz'
  let k0 : ℕ := j0 + 1
  let k1 : ℕ := j1 + 1
  have hk0 : k0 < (Q 0).length := by dsimp only [k0]; omega
  have hk0Last : k0 < (Q 0).length - 1 := by dsimp only [k0]; omega
  have hk1 : k1 < (Q 1).length := by dsimp only [k1]; omega
  have hk1Last : k1 < (Q 1).length - 1 := by dsimp only [k1]; omega
  have hQ0pos : 0 < (Q 0).length := by have := hQlen 0; omega
  have hQ1pos : 0 < (Q 1).length := by have := hQlen 1; omega
  have hhead0 : (Q 0)[0]'hQ0pos = x := track_head (hQtrack 0) hQ0pos
  have hhead1 : (Q 1)[0]'hQ1pos = x := track_head (hQtrack 1) hQ1pos
  have hlast0 : (Q 0)[(Q 0).length - 1]'(by omega) = y :=
    getElem_last_of_getLast? (hQtrack 0).2.2 hQ0pos
  have hlast1 : (Q 1)[(Q 1).length - 1]'(by omega) = y :=
    getElem_last_of_getLast? (hQtrack 1).2.2 hQ1pos
  have hz_ne_z' : z ≠ z' := fun hzz' =>
    hQdisj 0 1 (by decide) z hz (hzz' ▸ mem_of_mem_trackInterior hz')
  let A0 : List (Fin m') := (trackSlice (Q 0) 0 k0).map ρ
  let B0 : List (Fin m') := (trackSlice (Q 0) k0 ((Q 0).length - 1)).map ρ
  let A1 : List (Fin m') := (trackSlice (Q 1) 0 k1).map ρ
  let B1 : List (Fin m') := (trackSlice (Q 1) k1 ((Q 1).length - 1)).map ρ
  let C : List (Fin m') := (Q 2).map ρ
  let ι : Fin 4 → Fin m' := k4Vert (ρ x) (ρ y) (ρ z) (ρ z')
  let T : Fin 4 → Fin 4 → List (Fin m') := k4Track C A0 B0 A1 B1 p
  have mapTrack : ∀ {q : List (Fin m)} {a b : Fin m},
      IsTrackFrom Θ q a b → IsTrackFrom H (q.map ρ) (ρ a) (ρ b) := fun hq =>
    isTrackFrom_of_injHom ρ hρ hhom hq
  have hzpos' : (Q 0)[k0]'hk0 = z := hzpos
  have hz'pos' : (Q 1)[k1]'hk1 = z' := hz'pos
  have hA0 : IsTrackFrom H A0 (ρ x) (ρ z) := by
    simpa only [A0, hhead0, hzpos'] using
      mapTrack (isTrackFrom_trackSlice (hQtrack 0).1 (i := 0) (j := k0) hk0 (by omega))
  have hB0 : IsTrackFrom H B0 (ρ z) (ρ y) := by
    simpa only [B0, hzpos', hlast0] using
      mapTrack (isTrackFrom_trackSlice (hQtrack 0).1 (i := k0) (j := (Q 0).length - 1)
        (by omega) (by omega))
  have hA1 : IsTrackFrom H A1 (ρ x) (ρ z') := by
    simpa only [A1, hhead1, hz'pos'] using
      mapTrack (isTrackFrom_trackSlice (hQtrack 1).1 (i := 0) (j := k1) hk1 (by omega))
  have hB1 : IsTrackFrom H B1 (ρ z') (ρ y) := by
    simpa only [B1, hz'pos', hlast1] using
      mapTrack (isTrackFrom_trackSlice (hQtrack 1).1 (i := k1) (j := (Q 1).length - 1)
        (by omega) (by omega))
  have hι : Function.Injective ι := k4Vert_injective (hρ.ne hxy)
    (hρ.ne (hQends 0 z hz).1.symm) (hρ.ne (hQends 1 z' hz').1.symm)
    (hρ.ne (hQends 0 z hz).2.symm) (hρ.ne (hQends 1 z' hz').2.symm) (hρ.ne hz_ne_z')
  have htrack : ∀ u v : Fin 4, u ≠ v → IsTrackFrom H (T u v) (ι u) (ι v) :=
    k4Track_isTrackFrom (mapTrack (hQtrack 2)) hA0 hB0 hA1 hB1 hpTrack
  have hlen : ∀ u v : Fin 4, u ≠ v → 1 ≤ trackLength (T u v) :=
    k4Track_len (by simpa only [C, List.length_map] using hQlen 2)
      (by rw [List.length_map, length_trackSlice (Q 0) hk0 (by omega)]; dsimp only [k0]; omega)
      (by rw [List.length_map, length_trackSlice (Q 0) (by omega) (by omega)]; omega)
      (by rw [List.length_map, length_trackSlice (Q 1) hk1 (by omega)]; dsimp only [k1]; omega)
      (by rw [List.length_map, length_trackSlice (Q 1) (by omega) (by omega)]; omega) hp2
  have hrev : ∀ u v : Fin 4, u ≠ v → T v u = (T u v).reverse := k4Track_rev C A0 B0 A1 B1 p
  have hnew : ∀ u v : Fin 4, u ≠ v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι :=
    k4_tracks_avoid_branchVertices hΘ hz hz' hk0 hk1 hzpos hz'pos hext
  have hdisj : ∀ u v u' v' : Fin 4, u ≠ v → u' ≠ v' →
      s(u, v) ≠ s(u', v') → ∀ w ∈ trackInterior (T u v), w ∉ T u' v' := by
    intro u v u' v' huv huv' hs w hw hmem
    rcases member_eq_end_or_internal (htrack u' v' huv') hmem with he | he | hint
    · exact hnew u v huv w hw ⟨u', he.symm⟩
    · exact hnew u v huv w hw ⟨v', he.symm⟩
    · exact k4_tracks_disjoint hΘ hk0 hk0Last hk1 hk1Last hext huv huv' hs hw hint
  have hcover := k4_tracks_cover hΘ hk0 hk0Last hk1 hk1Last hzpos hz'pos hext
  have hedges : H.edgeSet =
      ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        trackEdges (T u v) :=
    (k4_tracks_edgeSet hΘ hk0 hk0Last hk1 hk1Last hext).trans
      (k4Track_iUnion_edges C A0 B0 A1 B1 p).symm
  have hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H :=
    ⟨ι, T, hι, fun u v h => htrack u v h, fun u v h => hlen u v h,
      fun u v h => hrev u v h, fun u v u' v' h h' => hdisj u v u' v' h h',
      fun u v h => hnew u v h, hcover, hedges⟩
  have hdeg : ∀ u : Fin 4, 3 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard :=
    fun u => three_le_degree_of_three_connected (⊤ : SimpleGraph (Fin 4)) k4_three_connected u
  have hbLower : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι (fun u v h => htrack u v h) (fun u v h => hlen u v h)
      (fun u v u' v' h h' => hdisj u v u' v' h h') (fun u v h => hnew u v h) hdeg
  have hbUpper : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range (fun u v h => htrack u v h) (fun u v h => hrev u v h)
      (fun u v u' v' h h' => hdisj u v u' v' h h') hcover hedges
  exact ⟨(Set.Subset.antisymm hbUpper hbLower).trans (range_k4Vert _ _ _ _), hsub⟩

end PaperLib.PerfectGraph
