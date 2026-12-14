/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.ShortTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Hanging edges on a track

This file collects track surgery for the four-cycle case of the major attachment theorem. It hangs
an extra vertex on each end of a track, lists the edges of the result, describes a bipartite `K₄`
subdivision whose branch-vertices form a four-cycle, and applies the Roussel–Rubio lemma to the
line-graph path of a track.

## Main results

* `hang_track`: hanging an edge on each end of a track gives a track
* `leap_of_odd_track_complete_ends`: an odd track with complete end edges gives a leap
* `k4_structure`: the shape of a `K₄` subdivision with a four-cycle of branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Equal indices give equal entries of a list. -/
theorem geq {α : Type*} (l : List α) {i j : ℕ} (h : i = j) (hi : i < l.length)
    (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst h; rfl

/-- If the head of `l` is `a`, then the first entry of `l` is `a`. -/
theorem head_getElem {α : Type*} {l : List α} {a : α} (h : l.head? = some a)
    (h0 : 0 < l.length) : l[0]'h0 = a := by
  cases l with
  | nil => simp at h0
  | cons x t => simpa using h

/-- If the last element of `l` is `a`, then the entry of `l` at position `l.length - 1` is `a`. -/
theorem last_getElem {α : Type*} {l : List α} {a : α} (h : l.getLast? = some a)
    (h0 : 0 < l.length) : l[l.length - 1]'(by omega) = a := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show l.length - 1 < l.length by
    omega)] at h
  exact Option.some_inj.mp h

/-- The edge set of a two-vertex track is the single edge joining its ends. -/
theorem trackEdges_of_len_two {W : Type*} {D : SimpleGraph W} {q : List W} {x y : W}
    (h : IsTrackFrom D q x y) (hlen : q.length = 2) :
    trackEdges q = ({s(x, y)} : Set (Sym2 W)) := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, q = [u, v] := by
    match q, hlen with
    | [u, v], _ => exact ⟨u, v, rfl⟩
  have hu : u = x := by simpa using h.head?_eq
  have hv : v = y := by simpa using h.getLast?_eq
  subst hu; subst hv
  ext e
  simp only [trackEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this
    rfl
  · rintro rfl
    exact ⟨0, by simp, rfl⟩

/-- Hanging one further vertex on the *front* of a track. -/
theorem isTrackFrom_cons {W : Type*} {D : SimpleGraph W} {q : List W} {a b x : W}
    (hq : IsTrackFrom D q a b) (hadj : D.Adj x a) (hx : x ∉ q) :
    IsTrackFrom D (x :: q) x b := by
  have hrev : IsTrackFrom D q.reverse b a := isTrackFrom_reverse hq
  have hxr : x ∉ q.reverse := by rwa [List.mem_reverse]
  have hcat : IsTrackFrom D (q.reverse ++ [x]) b x :=
    isTrackFrom_concat hrev hadj.symm hxr
  have h := isTrackFrom_reverse hcat
  rwa [List.reverse_append, List.reverse_reverse] at h

/-- **`u-B-v`**: hang one further vertex on each end of a track, with the index dictionary. -/
theorem hang_track {W : Type*} {D : SimpleGraph W} {B : List W} {x y u v : W}
    (hB : IsTrackFrom D B x y)
    (hu : D.Adj u x) (hv : D.Adj y v) (hun : u ∉ B) (hvn : v ∉ B) (huv : u ≠ v) :
    IsTrackFrom D (u :: (B ++ [v])) u v ∧
    (u :: (B ++ [v])).length = B.length + 2 ∧
    (∀ (k : ℕ) (hk : k < B.length) (hk' : k + 1 < (u :: (B ++ [v])).length),
      (u :: (B ++ [v]))[k + 1]'hk' = B[k]'hk) ∧
    (∀ h0 : 0 < (u :: (B ++ [v])).length, (u :: (B ++ [v]))[0]'h0 = u) ∧
    (∀ h : B.length + 1 < (u :: (B ++ [v])).length,
      (u :: (B ++ [v]))[B.length + 1]'h = v) := by
  have hlen : (u :: (B ++ [v])).length = B.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hvn' : v ∉ B := hvn
  have hcat : IsTrackFrom D (B ++ [v]) x v := isTrackFrom_concat hB hv hvn'
  have hun' : u ∉ B ++ [v] := by
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hun h
    · exact huv (List.eq_of_mem_singleton h)
  refine ⟨isTrackFrom_cons hcat hu hun', hlen, ?_, ?_, ?_⟩
  · intro k hk hk'
    rw [List.getElem_cons_succ, List.getElem_append_left hk]
  · intro h0
    rfl
  · intro h
    rw [List.getElem_cons_succ,
      List.getElem_append_right (show B.length ≤ B.length by omega)]
    simp

/-- The end edges of `u-B-v` are `ux` and `yv`, and its internal edges are exactly the edges of `B`.
-/
theorem hang_edges {W : Type*} {D : SimpleGraph W} {B : List W} {x y u v : W}
    (hB : IsTrackFrom D B x y) (hB2 : 2 ≤ B.length) :
    s((u :: (B ++ [v]))[0]'(by simp),
      (u :: (B ++ [v]))[1]'(by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega)) = s(u, x) ∧
    s((u :: (B ++ [v]))[(u :: (B ++ [v])).length - 2]'(by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega),
      (u :: (B ++ [v]))[(u :: (B ++ [v])).length - 1]'(by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega)) = s(y, v) ∧
    ∀ i : ℕ, 1 ≤ i → ∀ hi : i + 2 < (u :: (B ++ [v])).length,
      s((u :: (B ++ [v]))[i]'(by omega), (u :: (B ++ [v]))[i + 1]'(by omega))
        = s(B[i - 1]'(by
              simp only [List.length_cons, List.length_append, List.length_nil] at hi; omega),
            B[i]'(by
              simp only [List.length_cons, List.length_append, List.length_nil] at hi; omega)) := by
  have hlen : (u :: (B ++ [v])).length = B.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hpos : 0 < B.length := by omega
  have hx : B[0]'hpos = x := head_getElem hB.head?_eq hpos
  have hy : B[B.length - 1]'(by omega) = y := last_getElem hB.getLast?_eq hpos
  have hget : ∀ (k : ℕ) (hk : k < B.length) (hk' : k + 1 < (u :: (B ++ [v])).length),
      (u :: (B ++ [v]))[k + 1]'hk' = B[k]'hk := by
    intro k hk hk'
    rw [List.getElem_cons_succ, List.getElem_append_left hk]
  have hlast : ∀ h : B.length + 1 < (u :: (B ++ [v])).length,
      (u :: (B ++ [v]))[B.length + 1]'h = v := by
    intro h
    rw [List.getElem_cons_succ, List.getElem_append_right (show B.length ≤ B.length by omega)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (u :: (B ++ [v]))[1]'(by omega) = x := by
      have h := hget 0 hpos (show 0 + 1 < (u :: (B ++ [v])).length by omega)
      rw [hx] at h
      exact h
    rw [h1]
    rfl
  · have e1 : (u :: (B ++ [v]))[(u :: (B ++ [v])).length - 2]'(by omega) = y := by
      have h := hget (B.length - 1) (show B.length - 1 < B.length by omega)
        (show (B.length - 1) + 1 < (u :: (B ++ [v])).length by omega)
      rw [hy] at h
      rw [geq (u :: (B ++ [v]))
        (show (u :: (B ++ [v])).length - 2 = (B.length - 1) + 1 by omega) (by omega) (by omega)]
      exact h
    have e2 : (u :: (B ++ [v]))[(u :: (B ++ [v])).length - 1]'(by omega) = v := by
      rw [geq (u :: (B ++ [v]))
        (show (u :: (B ++ [v])).length - 1 = B.length + 1 by omega) (by omega) (by omega)]
      exact hlast (by omega)
    rw [e1, e2]
  · intro i hi1 hi
    have hi' : i + 2 < B.length + 2 := by rwa [hlen] at hi
    have e1 : (u :: (B ++ [v]))[i]'(by omega) = B[i - 1]'(by omega) := by
      rw [geq (u :: (B ++ [v])) (show i = (i - 1) + 1 by omega) (by omega) (by omega)]
      exact hget (i - 1) (by omega) (by omega)
    have e2 : (u :: (B ++ [v]))[i + 1]'(by omega) = B[i]'(by omega) :=
      hget i (by omega) (by omega)
    rw [e1, e2]

/-- Equal edges give equal elements of the edge set. -/
theorem edge_subtype_congr {W : Type*} {H : SimpleGraph W} {e f : Sym2 W}
    (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) (h : e = f) :
    (⟨e, he⟩ : ↥H.edgeSet) = ⟨f, hf⟩ := Subtype.ext h

/-- Let `T` be an odd track of `H` with at least five vertices whose two end edges are complete to
an anticonnected set `Z` outside `K`, while its internal edges are not. Then `Z` contains a leap for
the path `L(T)`. This is the Roussel–Rubio lemma applied to `L(T)`, where an edge of the path cannot
be `Z`-complete since it always contains an internal vertex. -/
theorem leap_of_odd_track_complete_ends
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    (Z : Set V) (hZanti : AnticonnectedSet G Z) (hZK : ∀ y ∈ Z, y ∉ K)
    (T : List (Fin n)) (hT : IsTrackList H T) (h5 : 5 ≤ T.length)
    (hpar : T.length % 2 = 1)
    (h0 : s(T[0]'(by omega), T[1]'(by omega)) ∈ completeEdges G H K φ Z)
    (hlast : s(T[T.length - 2]'(by omega), T[T.length - 1]'(by omega))
      ∈ completeEdges G H K φ Z)
    (hint : ∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < T.length,
      s(T[i]'(by omega), T[i + 1]'(by omega)) ∉ completeEdges G H K φ Z) :
    (5 ≤ pathLength (trackRung φ T hT) ∧
      ∃ α ∈ Z, ∃ β ∈ Z, IsLeapForPath G (trackRung φ T hT) α β) ∨
    (pathLength (trackRung φ T hT) = 3 ∧
      ∃ cc dd : V, interior (trackRung φ T hT) = [cc, dd] ∧
        ∃ qq : List V, IsAntipathFrom G qq cc dd ∧ Odd (pathLength qq) ∧
          ∀ w ∈ interior qq, w ∈ Z) := by
  classical
  set p : List V := trackRung φ T hT with hpdef
  have hlen : p.length = T.length - 1 := by
    simp [hpdef, trackRung_length, trackLength]
  have hplen : 4 ≤ p.length := by omega
  have hval : ∀ (i : ℕ) (hi : i < p.length) (hi' : i + 1 < T.length)
      (he : s(T[i]'(by omega), T[i + 1]'hi') ∈ H.edgeSet),
      p[i]'hi = (φ ⟨s(T[i]'(by omega), T[i + 1]'hi'), he⟩ : V) := by
    intro i hi hi' he
    exact trackRung_getElem φ T hT i hi hi' he
  have hpath : IsPathList G p := trackRung_isPathList φ T hT (by
    simp only [trackLength]; omega)
  have hpfrom : IsPathFrom G p (p[0]'(by omega)) (p[p.length - 1]'(by omega)) := by
    refine ⟨hpath, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < p.length by omega)]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show p.length - 1 < p.length by
        omega)]
  have hpK : ∀ x ∈ p, x ∈ K := trackRung_subset_K φ T hT
  have hend0 : VertexComplete G (p[0]'(by omega)) Z := by
    obtain ⟨he, hc⟩ := h0
    rw [hval 0 (by omega) (by omega) he]
    exact hc
  have hendl : VertexComplete G (p[p.length - 1]'(by omega)) Z := by
    obtain ⟨he, hc⟩ := hlast
    have hek : s(T[p.length - 1]'(show p.length - 1 < T.length by omega),
        T[p.length - 1 + 1]'(show p.length - 1 + 1 < T.length by omega)) ∈ H.edgeSet :=
      trackEdge_mem_edgeSet hT (p.length - 1) (by omega)
    have hEq : s(T[p.length - 1]'(show p.length - 1 < T.length by omega),
        T[p.length - 1 + 1]'(show p.length - 1 + 1 < T.length by omega))
        = s(T[T.length - 2]'(show T.length - 2 < T.length by omega),
            T[T.length - 1]'(show T.length - 1 < T.length by omega)) := by
      rw [geq T (show p.length - 1 = T.length - 2 by omega)
        (show p.length - 1 < T.length by omega) (show T.length - 2 < T.length by omega),
        geq T (show p.length - 1 + 1 = T.length - 1 by omega)
        (show p.length - 1 + 1 < T.length by omega) (show T.length - 1 < T.length by omega)]
    rw [hval (p.length - 1) (by omega) (by omega) hek, edge_subtype_congr hek he hEq]
    exact hc
  have hnotc : ∀ (i : ℕ) (hi : i < p.length), 1 ≤ i → i + 1 < p.length →
      ¬ VertexComplete G (p[i]'hi) Z := by
    intro i hi hi1 hi2 hcon
    refine hint i hi1 (by omega) ⟨trackEdge_mem_edgeSet hT i (by omega), ?_⟩
    rw [hval i hi (by omega) (trackEdge_mem_edgeSet hT i (by omega))] at hcon
    exact hcon
  have hpZ : ∀ w ∈ p, w ∉ Z := by
    intro w hw hwZ
    exact hZK w hwZ (hpK w hw)
  have hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G Z u v := by
    rintro ⟨u, hu, v, hv, hadj, hcu, hcv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hcons := (hpath.adj_iff hi hj).mp hadj
    rcases hcons with h | h
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hnotc j hj (by omega) (by omega) hcv
      · exact hnotc i hi hipos (by omega) hcu
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hnotc i hi (by omega) (by omega) hcu
      · exact hnotc j hj hjpos (by omega) hcv
  have hoddp : Odd (pathLength p) := by
    rw [pathLength, hlen]
    exact Nat.odd_iff.mpr (by omega)
  rcases completeEdge_or_leap_or_short_antipath G hG Z hZanti p (p[0]'(by omega))
      (p[p.length - 1]'(by omega)) hpfrom hpZ hoddp hend0 hendl with h | h | h
  · exact absurd h hnoedge
  · exact Or.inl h
  · exact Or.inr h

/-- The only edge of a track containing its first vertex is its first edge. -/
theorem trackEdge_at_head {W : Type*} {D : SimpleGraph W} {B : List W} {x y : W}
    (hB : IsTrackFrom D B x y) (h2 : 2 ≤ B.length)
    {e : Sym2 W} (he : e ∈ trackEdges B) (hx : x ∈ e) :
    e = s(B[0]'(by omega), B[1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  have hnd : B.Nodup := hB.nodup
  have hx0 : B[0]'(by omega) = x := head_getElem hB.head?_eq (by omega)
  have h : x = B[i]'(by omega) ∨ x = B[i + 1]'hi := by simpa using hx
  have hi0 : i = 0 := by
    rcases h with h | h
    · have := hnd.getElem_inj_iff.mp (hx0.trans h) ; omega
    · have := hnd.getElem_inj_iff.mp (hx0.trans h) ; omega
  subst hi0
  rfl

/-- The only edge of a track containing its last vertex is its last edge. -/
theorem trackEdge_at_last {W : Type*} {D : SimpleGraph W} {B : List W} {x y : W}
    (hB : IsTrackFrom D B x y) (h2 : 2 ≤ B.length)
    {e : Sym2 W} (he : e ∈ trackEdges B) (hy : y ∈ e) :
    e = s(B[B.length - 2]'(by omega), B[B.length - 1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  have hnd : B.Nodup := hB.nodup
  have hyl : B[B.length - 1]'(by omega) = y := last_getElem hB.getLast?_eq (by omega)
  have h : y = B[i]'(by omega) ∨ y = B[i + 1]'hi := by simpa using hy
  have hi0 : i = B.length - 2 := by
    rcases h with h | h
    · have := hnd.getElem_inj_iff.mp (hyl.trans h) ; omega
    · have := hnd.getElem_inj_iff.mp (hyl.trans h) ; omega
  subst hi0
  congr 1
  exact geq B (by omega) _ _

/-- An edge of a track never contains a vertex off the track. -/
theorem trackEdge_avoids {W : Type*} {B : List W} {v : W} (hv : v ∉ B)
    {e : Sym2 W} (he : e ∈ trackEdges B) : v ∉ e := by
  obtain ⟨i, hi, rfl⟩ := he
  intro hmem
  have h : v = B[i]'(by omega) ∨ v = B[i + 1]'hi := by simpa using hmem
  rcases h with rfl | rfl
  · exact hv (List.getElem_mem _)
  · exact hv (List.getElem_mem _)

/-- The two diagonal branches `T a₂ a₄` and `T a₃ a₁` of a `K₄` subdivision are vertex-disjoint
and each avoids the opposite branch-vertices. -/
private theorem k4_diagonals_disjoint_and_avoid {n : ℕ} {H : SimpleGraph (Fin n)}
    {ι : Fin 4 → Fin n} {T : Fin 4 → Fin 4 → List (Fin n)}
    (hdisjint : ∀ u v u' v' : Fin 4,
      (⊤ : SimpleGraph (Fin 4)).Adj u v → (⊤ : SimpleGraph (Fin 4)).Adj u' v' →
      s(u, v) ≠ s(u', v') → ∀ x ∈ trackInterior (T u v), x ∉ T u' v')
    (hnew : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      ∀ x ∈ trackInterior (T u v), x ∉ Set.range ι)
    {w₁ w₂ w₃ w₄ : Fin n} (hnd : [w₁, w₂, w₃, w₄].Nodup)
    {a₁ a₂ a₃ a₄ : Fin 4}
    (ha₁ : ι a₁ = w₁) (ha₂ : ι a₂ = w₂) (ha₃ : ι a₃ = w₃) (ha₄ : ι a₄ = w₄)
    (hrange : Set.range ι = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hBp : IsTrackFrom H (T a₂ a₄) w₂ w₄) (hBq : IsTrackFrom H (T a₃ a₁) w₃ w₁) :
    (∀ x ∈ T a₂ a₄, x ∉ T a₃ a₁) ∧
    (∀ x ∈ T a₂ a₄, x ≠ w₁ ∧ x ≠ w₃) ∧ (∀ x ∈ T a₃ a₁, x ≠ w₂ ∧ x ≠ w₄) := by
  have d12 : w₁ ≠ w₂ := by rintro rfl; simp at hnd
  have d13 : w₁ ≠ w₃ := by rintro rfl; simp at hnd
  have d14 : w₁ ≠ w₄ := by rintro rfl; simp at hnd
  have d23 : w₂ ≠ w₃ := by rintro rfl; simp at hnd
  have d24 : w₂ ≠ w₄ := by rintro rfl; simp at hnd
  have d34 : w₃ ≠ w₄ := by rintro rfl; simp at hnd
  have i12 : a₁ ≠ a₂ := fun h => d12 (by rw [← ha₁, ← ha₂, h])
  have i13 : a₁ ≠ a₃ := fun h => d13 (by rw [← ha₁, ← ha₃, h])
  have i23 : a₂ ≠ a₃ := fun h => d23 (by rw [← ha₂, ← ha₃, h])
  have i24 : a₂ ≠ a₄ := fun h => d24 (by rw [← ha₂, ← ha₄, h])
  have hposP : 0 < (T a₂ a₄).length := List.length_pos_of_ne_nil hBp.ne_nil
  have hposQ : 0 < (T a₃ a₁).length := List.length_pos_of_ne_nil hBq.ne_nil
  have hendsP : ∀ x ∈ T a₂ a₄, x ∈ trackInterior (T a₂ a₄) ∨ x = w₂ ∨ x = w₄ := by
    intro x hx
    by_cases hint : x ∈ trackInterior (T a₂ a₄)
    · exact Or.inl hint
    · rcases mem_ends_of_notMem_interior hx hint hposP with h | h
      · exact Or.inr (Or.inl (by rw [h, head_getElem hBp.head?_eq hposP]))
      · exact Or.inr (Or.inr (by rw [h, last_getElem hBp.getLast?_eq hposP]))
  have hendsQ : ∀ x ∈ T a₃ a₁, x ∈ trackInterior (T a₃ a₁) ∨ x = w₃ ∨ x = w₁ := by
    intro x hx
    by_cases hint : x ∈ trackInterior (T a₃ a₁)
    · exact Or.inl hint
    · rcases mem_ends_of_notMem_interior hx hint hposQ with h | h
      · exact Or.inr (Or.inl (by rw [h, head_getElem hBq.head?_eq hposQ]))
      · exact Or.inr (Or.inr (by rw [h, last_getElem hBq.getLast?_eq hposQ]))
  have hintP : ∀ x ∈ trackInterior (T a₂ a₄), x ∉ ({w₁, w₂, w₃, w₄} : Set (Fin n)) := by
    intro x hx; rw [← hrange]; exact hnew a₂ a₄ i24 x hx
  have hintQ : ∀ x ∈ trackInterior (T a₃ a₁), x ∉ ({w₁, w₂, w₃, w₄} : Set (Fin n)) := by
    intro x hx; rw [← hrange]; exact hnew a₃ a₁ i13.symm x hx
  have hpairne : s(a₂, a₄) ≠ s(a₃, a₁) := by
    intro hcon; rcases Sym2.eq_iff.mp hcon with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact i23 h1
    · exact i12 h1.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hx'
    rcases hendsP x hx with hint | hxw | hxw
    · exact hdisjint a₂ a₄ a₃ a₁ i24 i13.symm hpairne x hint hx'
    · rcases hendsQ x hx' with hint' | hxw' | hxw'
      · exact hintQ x hint' (by rw [hxw]; simp)
      · exact d23 (hxw.symm.trans hxw')
      · exact d12 (hxw.symm.trans hxw').symm
    · rcases hendsQ x hx' with hint' | hxw' | hxw'
      · exact hintQ x hint' (by rw [hxw]; simp)
      · exact d34 (hxw.symm.trans hxw').symm
      · exact d14 (hxw.symm.trans hxw').symm
  · intro x hx
    rcases hendsP x hx with hint | hxw | hxw
    · exact ⟨fun h => hintP x hint (by rw [h]; simp), fun h => hintP x hint (by rw [h]; simp)⟩
    · exact ⟨fun h => d12 (hxw.symm.trans h).symm, fun h => d23 (hxw.symm.trans h)⟩
    · exact ⟨fun h => d14 (hxw.symm.trans h).symm, fun h => d34 (hxw.symm.trans h).symm⟩
  · intro x hx
    rcases hendsQ x hx with hint | hxw | hxw
    · exact ⟨fun h => hintQ x hint (by rw [h]; simp), fun h => hintQ x hint (by rw [h]; simp)⟩
    · exact ⟨fun h => d23 (hxw.symm.trans h).symm, fun h => d34 (hxw.symm.trans h)⟩
    · exact ⟨fun h => d12 (hxw.symm.trans h), fun h => d14 (hxw.symm.trans h)⟩

/-- In a `K₄` subdivision whose four branch-vertices form a four-cycle, the edge set is the union
of the four cycle edges and the two diagonal branches. -/
private theorem k4_edgeSet_eq_cycle_union_diagonals {n : ℕ} {H : SimpleGraph (Fin n)}
    {ι : Fin 4 → Fin n} {T : Fin 4 → Fin 4 → List (Fin n)}
    (htrack : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      IsTrackFrom H (T u v) (ι u) (ι v))
    (hrev : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v → T v u = (T u v).reverse)
    (hedges : H.edgeSet = ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
      trackEdges (T u v))
    {w₁ w₂ w₃ w₄ : Fin n} {a₁ a₂ a₃ a₄ : Fin 4}
    (ha₁ : ι a₁ = w₁) (ha₂ : ι a₂ = w₂) (ha₃ : ι a₃ = w₃) (ha₄ : ι a₄ = w₄)
    (i12 : a₁ ≠ a₂) (i13 : a₁ ≠ a₃) (i14 : a₁ ≠ a₄)
    (i23 : a₂ ≠ a₃) (i24 : a₂ ≠ a₄) (i34 : a₃ ≠ a₄)
    (hs12 : (T a₁ a₂).length = 2) (hs23 : (T a₂ a₃).length = 2)
    (hs34 : (T a₃ a₄).length = 2) (hs41 : (T a₄ a₁).length = 2) :
    H.edgeSet =
      ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 (Fin n)))
        ∪ trackEdges (T a₂ a₄) ∪ trackEdges (T a₃ a₁) := by
  have top : ∀ u v : Fin 4, u ≠ v → (⊤ : SimpleGraph (Fin 4)).Adj u v := fun _ _ huv => huv
  have hall : ∀ x : Fin 4, x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ := by
    have huniv : ({a₁, a₂, a₃, a₄} : Finset (Fin 4)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [i12, i13, i14]),
        Finset.card_insert_of_notMem (by simp [i23, i24]),
        Finset.card_insert_of_notMem (by simp [i34]), Finset.card_singleton]
      simp
    intro x
    have hx : x ∈ ({a₁, a₂, a₃, a₄} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  have hE12 : trackEdges (T a₁ a₂) = ({s(w₁, w₂)} : Set (Sym2 (Fin n))) :=
    trackEdges_of_len_two (by have := htrack a₁ a₂ (top _ _ i12); rwa [ha₁, ha₂] at this) hs12
  have hE23 : trackEdges (T a₂ a₃) = ({s(w₂, w₃)} : Set (Sym2 (Fin n))) :=
    trackEdges_of_len_two (by have := htrack a₂ a₃ (top _ _ i23); rwa [ha₂, ha₃] at this) hs23
  have hE34 : trackEdges (T a₃ a₄) = ({s(w₃, w₄)} : Set (Sym2 (Fin n))) :=
    trackEdges_of_len_two (by have := htrack a₃ a₄ (top _ _ i34); rwa [ha₃, ha₄] at this) hs34
  have hE41 : trackEdges (T a₄ a₁) = ({s(w₄, w₁)} : Set (Sym2 (Fin n))) :=
    trackEdges_of_len_two (by have := htrack a₄ a₁ (top _ _ i14.symm); rwa [ha₄, ha₁] at this) hs41
  have hrevE : ∀ u v : Fin 4, u ≠ v → trackEdges (T v u) = trackEdges (T u v) := fun u v huv => by
    rw [hrev u v (top _ _ huv), trackEdges_reverse]
  rw [hedges]; ext e; simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨u, v, huv, hmem⟩
    have huv' : u ≠ v := by simpa using huv
    rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl huv'
        | (rw [hE12] at hmem; simp at hmem; simp [hmem])
        | (rw [hE23] at hmem; simp at hmem; simp [hmem])
        | (rw [hE34] at hmem; simp at hmem; simp [hmem])
        | (rw [hE41] at hmem; simp at hmem; simp [hmem])
        | (rw [hrevE _ _ i12, hE12] at hmem; simp at hmem; simp [hmem])
        | (rw [hrevE _ _ i23, hE23] at hmem; simp at hmem; simp [hmem])
        | (rw [hrevE _ _ i34, hE34] at hmem; simp at hmem; simp [hmem])
        | (rw [hrevE _ _ i14.symm, hE41] at hmem; simp at hmem; simp [hmem])
        | (exact Or.inl (Or.inr hmem))
        | (rw [hrevE _ _ i24] at hmem; exact Or.inl (Or.inr hmem))
        | (exact Or.inr hmem)
        | (rw [hrevE _ _ i13.symm] at hmem; exact Or.inr hmem)
  · rintro ((he | he) | he)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨a₁, a₂, top _ _ i12, by rw [hE12]; simp⟩
      · exact ⟨a₂, a₃, top _ _ i23, by rw [hE23]; simp⟩
      · exact ⟨a₃, a₄, top _ _ i34, by rw [hE34]; simp⟩
      · exact ⟨a₄, a₁, top _ _ i14.symm, by rw [hE41]; simp⟩
    · exact ⟨a₂, a₄, top _ _ i24, he⟩
    · exact ⟨a₃, a₁, top _ _ i13.symm, he⟩

/-- Let `H` be a bipartite subdivision of `K₄` whose branch-vertices `w₁, w₂, w₃, w₄` form a
four-cycle. Then the two other branches join `w₂` to `w₄` and `w₃` to `w₁`, and each has even length
at least two. -/
theorem k4_structure {n : ℕ} {H : SimpleGraph (Fin n)}
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H) (hbip : H.IsBipartite)
    (w₁ w₂ w₃ w₄ : Fin n) (hnd : [w₁, w₂, w₃, w₄].Nodup)
    (hbv : branchVertices H = ({w₁, w₂, w₃, w₄} : Set (Fin n)))
    (hc₁ : H.Adj w₁ w₂) (hc₂ : H.Adj w₂ w₃) (hc₃ : H.Adj w₃ w₄) (hc₄ : H.Adj w₄ w₁) :
    ∃ Bp Bq : List (Fin n),
      IsTrackFrom H Bp w₂ w₄ ∧ IsTrackFrom H Bq w₃ w₁ ∧
      2 ≤ trackLength Bp ∧ 2 ≤ trackLength Bq ∧
      Even (trackLength Bp) ∧ Even (trackLength Bq) ∧
      (∀ x ∈ Bp, x ∉ Bq) ∧
      (∀ x ∈ Bp, x ≠ w₁ ∧ x ≠ w₃) ∧ (∀ x ∈ Bq, x ≠ w₂ ∧ x ≠ w₄) ∧
      H.edgeSet =
        ({s(w₁, w₂), s(w₂, w₃), s(w₃, w₄), s(w₄, w₁)} : Set (Sym2 (Fin n)))
          ∪ trackEdges Bp ∪ trackEdges Bq := by
  classical
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisjint, hnew, hcover, hedges⟩ := hsub
  obtain ⟨col⟩ := hbip
  have top : ∀ u v : Fin 4, u ≠ v → (⊤ : SimpleGraph (Fin 4)).Adj u v := fun _ _ huv => huv
  have d12 : w₁ ≠ w₂ := by rintro rfl; simp at hnd
  have d13 : w₁ ≠ w₃ := by rintro rfl; simp at hnd
  have d14 : w₁ ≠ w₄ := by rintro rfl; simp at hnd
  have d23 : w₂ ≠ w₃ := by rintro rfl; simp at hnd
  have d24 : w₂ ≠ w₄ := by rintro rfl; simp at hnd
  have d34 : w₃ ≠ w₄ := by rintro rfl; simp at hnd
  have hdeg4 : ∀ u : Fin 4, 3 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard :=
    three_le_degree_of_three_connected (⊤ : SimpleGraph (Fin 4)) k4_three_connected
  have hrange : Set.range ι = ({w₁, w₂, w₃, w₄} : Set (Fin n)) := by
    rw [← hbv]
    exact Set.Subset.antisymm (range_subset_branchVertices hι htrack hlenT hdisjint hnew hdeg4)
      (branchVertices_subset_range htrack hrev hdisjint hcover hedges)
  obtain ⟨a₁, ha₁⟩ : w₁ ∈ Set.range ι := by rw [hrange]; simp
  obtain ⟨a₂, ha₂⟩ : w₂ ∈ Set.range ι := by rw [hrange]; simp
  obtain ⟨a₃, ha₃⟩ : w₃ ∈ Set.range ι := by rw [hrange]; simp
  obtain ⟨a₄, ha₄⟩ : w₄ ∈ Set.range ι := by rw [hrange]; simp
  have i12 : a₁ ≠ a₂ := fun h => d12 (by rw [← ha₁, ← ha₂, h])
  have i13 : a₁ ≠ a₃ := fun h => d13 (by rw [← ha₁, ← ha₃, h])
  have i14 : a₁ ≠ a₄ := fun h => d14 (by rw [← ha₁, ← ha₄, h])
  have i23 : a₂ ≠ a₃ := fun h => d23 (by rw [← ha₂, ← ha₃, h])
  have i24 : a₂ ≠ a₄ := fun h => d24 (by rw [← ha₂, ← ha₄, h])
  have i34 : a₃ ≠ a₄ := fun h => d34 (by rw [← ha₃, ← ha₄, h])
  have hshort : ∀ p q : Fin 4, H.Adj (ι p) (ι q) → (T p q).length = 2 := fun p q hpq =>
    adj_branch_forces_short_track hι htrack hrev hnew hedges hpq
  have hBp : IsTrackFrom H (T a₂ a₄) w₂ w₄ := by
    have := htrack a₂ a₄ (top _ _ i24); rwa [ha₂, ha₄] at this
  have hBq : IsTrackFrom H (T a₃ a₁) w₃ w₁ := by
    have := htrack a₃ a₁ (top _ _ i13.symm); rwa [ha₃, ha₁] at this
  have hcolval : ∀ u v : Fin n, H.Adj u v → (col u : ℕ) ≠ (col v : ℕ) :=
    fun u v h hcon => col.valid h (Fin.val_injective hcon)
  have hb1 := (col w₁).isLt; have hb2 := (col w₂).isLt
  have hb3 := (col w₃).isLt; have hb4 := (col w₄).isLt
  have hc24 : (col w₂ : ℕ) = (col w₄ : ℕ) := by
    have := hcolval w₁ w₂ hc₁; have := hcolval w₄ w₁ hc₄; omega
  have hc31 : (col w₃ : ℕ) = (col w₁ : ℕ) := by
    have := hcolval w₂ w₃ hc₂; have := hcolval w₁ w₂ hc₁; omega
  have hposP : 0 < (T a₂ a₄).length := List.length_pos_of_ne_nil hBp.ne_nil
  have hposQ : 0 < (T a₃ a₁).length := List.length_pos_of_ne_nil hBq.ne_nil
  have hevenP : Even (trackLength (T a₂ a₄)) := by
    have hcc := track_color col hBp.isTrackList ((T a₂ a₄).length - 1) (by omega) hposP
    rw [last_getElem hBp.getLast?_eq hposP, head_getElem hBp.head?_eq hposP] at hcc
    rw [trackLength, Nat.even_iff]; omega
  have hevenQ : Even (trackLength (T a₃ a₁)) := by
    have hcc := track_color col hBq.isTrackList ((T a₃ a₁).length - 1) (by omega) hposQ
    rw [last_getElem hBq.getLast?_eq hposQ, head_getElem hBq.head?_eq hposQ] at hcc
    rw [trackLength, Nat.even_iff]; omega
  have h1P : 1 ≤ trackLength (T a₂ a₄) := hlenT a₂ a₄ (top _ _ i24)
  have h1Q : 1 ≤ trackLength (T a₃ a₁) := hlenT a₃ a₁ (top _ _ i13.symm)
  have hpP : trackLength (T a₂ a₄) % 2 = 0 := Nat.even_iff.mp hevenP
  have hpQ : trackLength (T a₃ a₁) % 2 = 0 := Nat.even_iff.mp hevenQ
  obtain ⟨hdisjPQ, hPavoid, hQavoid⟩ :=
    k4_diagonals_disjoint_and_avoid hdisjint hnew hnd ha₁ ha₂ ha₃ ha₄ hrange hBp hBq
  refine ⟨T a₂ a₄, T a₃ a₁, hBp, hBq, by omega, by omega, hevenP, hevenQ, hdisjPQ, hPavoid,
    hQavoid, k4_edgeSet_eq_cycle_union_diagonals htrack hrev hedges ha₁ ha₂ ha₃ ha₄ i12 i13 i14
      i23 i24 i34 (hshort a₁ a₂ (by rw [ha₁, ha₂]; exact hc₁))
      (hshort a₂ a₃ (by rw [ha₂, ha₃]; exact hc₂))
      (hshort a₃ a₄ (by rw [ha₃, ha₄]; exact hc₃))
      (hshort a₄ a₁ (by rw [ha₄, ha₁]; exact hc₄))⟩

end PaperLib.PerfectGraph
