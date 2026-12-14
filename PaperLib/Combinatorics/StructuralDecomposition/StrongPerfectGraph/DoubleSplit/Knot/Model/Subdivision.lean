/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Host
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Chains
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The host graph is a subdivision of `K₄`

The host graph is the four-cycle `c₁c₂c₃c₄` together with a chain from `c₁` to `c₃` with `m` edges
and a chain from `c₂` to `c₄` with `n` edges. This file shows that it is a subdivision of `K₄`. The
edges `c₁c₂`, `c₂c₃`, `c₃c₄` and `c₄c₁` are not subdivided, and the edges `c₁c₃` and `c₂c₄` become
the two chains. It is bipartite when `m` and `n` are even. It has a four-cycle through its four
branch-vertices, so it gives a degenerate appearance, and the two chains are branches.

## Main definitions

* `knotCorner`: the corners indexed by the vertices of `K₄`
* `knotTrack`: the track subdividing an edge of `K₄`

## Main results

* `knotHost_isSubdivision`: the host graph subdivides `K₄`
* `knotHost_isBipartite`: the host graph is bipartite
* `knotHost_degenerate`: the appearance is degenerate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {m n : ℕ}

/-! ### Generalities on tracks -/

/-- The edge set of a two-vertex track `[x, y]` is `{s(x, y)}`. -/
private theorem trackEdges_pair {α : Type*} (x y : α) : trackEdges [x, y] = {s(x, y)} := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    simp
  · rintro rfl
    exact ⟨0, by simp, rfl⟩

/-- Every edge of a track belongs to the graph's edge set. -/
private theorem trackEdges_subset_edgeSet {α : Type*} {G : SimpleGraph α} {q : List α}
    (hq : IsTrackList G q) : trackEdges q ⊆ G.edgeSet := by
  rintro e ⟨i, hi, rfl⟩
  exact hq.2.2 i hi

/-! ### The two chains -/

/-- The first chain is a track in the host graph. -/
private theorem chainA_isTrackList : IsTrackList (knotHost m n) (knotChainA m n) := by
  refine ofFn_isTrackList _ (fun a b h => by simpa using h) ?_
  intro i
  simp [Fin.val_succ]

/-- The second chain is a track in the host graph. -/
private theorem chainB_isTrackList : IsTrackList (knotHost m n) (knotChainB m n) := by
  refine ofFn_isTrackList _ (fun a b h => by simpa using h) ?_
  intro i
  simp [Fin.val_succ]

/-- The first chain is a track from `c₁` to `c₃`. -/
theorem knotChainA_isTrackFrom : IsTrackFrom (knotHost m n) (knotChainA m n) (knotC₁ m n) (knotC₃
    m n) :=
  ⟨chainA_isTrackList, ofFn_head? _, ofFn_getLast? _⟩

/-- The second chain is a track from `c₂` to `c₄`. -/
theorem knotChainB_isTrackFrom : IsTrackFrom (knotHost m n) (knotChainB m n) (knotC₂ m n) (knotC₄
    m n) :=
  ⟨chainB_isTrackList, ofFn_head? _, ofFn_getLast? _⟩

/-- Vertices of `knotChainA` are the `Sum.inl` vertices of the host graph. -/
private theorem mem_chainA {w : KnotHost m n} : w ∈ knotChainA m n ↔ ∃ i : Fin (m + 1), Sum.inl i
    = w :=
  mem_ofFn

/-- Vertices of `knotChainB` are the `Sum.inr` vertices of the host graph. -/
private theorem mem_chainB {w : KnotHost m n} : w ∈ knotChainB m n ↔ ∃ i : Fin (n + 1), Sum.inr i
    = w :=
  mem_ofFn

/-- The edges of the first chain are the pairs of consecutive vertices on it. -/
theorem mem_trackEdges_knotChainA {e : Sym2 (KnotHost m n)} :
    e ∈ trackEdges (knotChainA m n) ↔
      ∃ i : Fin m, e = s((Sum.inl i.castSucc : KnotHost m n), Sum.inl i.succ) :=
  mem_trackEdges_ofFn

/-- The edges of the second chain are the pairs of consecutive vertices on it. -/
theorem mem_trackEdges_knotChainB {e : Sym2 (KnotHost m n)} :
    e ∈ trackEdges (knotChainB m n) ↔
      ∃ i : Fin n, e = s((Sum.inr i.castSucc : KnotHost m n), Sum.inr i.succ) :=
  mem_trackEdges_ofFn

/-- Interior vertices of `knotChainA` are `Sum.inl i` with `0 < i < m`. -/
private theorem mem_trackInterior_chainA {w : KnotHost m n} :
    w ∈ trackInterior (knotChainA m n) ↔
      ∃ i : Fin (m + 1), 0 < i.val ∧ i.val < m ∧ w = Sum.inl i :=
  mem_trackInterior_ofFn

/-- Interior vertices of `knotChainB` are `Sum.inr i` with `0 < i < n`. -/
private theorem mem_trackInterior_chainB {w : KnotHost m n} :
    w ∈ trackInterior (knotChainB m n) ↔
      ∃ i : Fin (n + 1), 0 < i.val ∧ i.val < n ∧ w = Sum.inr i :=
  mem_trackInterior_ofFn

/-! ### The subdivision data -/

/-- The four corners `c₁, c₂, c₃, c₄` of the host graph, indexed by the vertices `0, 1, 2, 3` of
`K₄`. -/
@[expose] def knotCorner (m n : ℕ) : Fin 4 → KnotHost m n :=
    ![knotC₁ m n, knotC₂ m n, knotC₃ m n, knotC₄ m n]

/-- The track of the host graph that subdivides the edge from `u` to `v` of `K₄`. The edges from `0`
to `2` and from `1` to `3` become the two chains, and the other four edges stay single edges of the
four-cycle. -/
@[expose] def knotTrack (m n : ℕ) (u v : Fin 4) : List (KnotHost m n) :=
  if u.val = 0 ∧ v.val = 2 then knotChainA m n
  else if u.val = 2 ∧ v.val = 0 then (knotChainA m n).reverse
  else if u.val = 1 ∧ v.val = 3 then knotChainB m n
  else if u.val = 3 ∧ v.val = 1 then (knotChainB m n).reverse
  else [knotCorner m n u, knotCorner m n v]

/-- A pair of adjacent vertices forms a track of length one. -/
private theorem isTrackFrom_pair {α : Type*} {G : SimpleGraph α} {x y : α} (h : G.Adj x y) :
    IsTrackFrom G [x, y] x y := by
  refine ⟨⟨by simp, by simp [h.ne], ?_⟩, rfl, rfl⟩
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  obtain rfl : i = 0 := by omega
  simpa using h

/-- For `m, n ≥ 2`, the four corners of the host graph are distinct. -/
private theorem corner_injective (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Injective (knotCorner m n) := by
  have hm0 : (0 : ℕ) ≠ m := by omega
  have hn0 : (0 : ℕ) ≠ n := by omega
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp_all [knotCorner, knotC₁, knotC₂, knotC₃, knotC₄, Fin.ext_iff, hm0.symm, hn0.symm]

/-- Any two non-opposite distinct corners of the host graph are adjacent. -/
private theorem corner_adj (u v : Fin 4)
    (h : ¬ (u.val = 0 ∧ v.val = 2)) (h2 : ¬ (u.val = 2 ∧ v.val = 0))
    (h3 : ¬ (u.val = 1 ∧ v.val = 3)) (h4 : ¬ (u.val = 3 ∧ v.val = 1)) (huv : u ≠ v) :
    (knotHost m n).Adj (knotCorner m n u) (knotCorner m n v) := by
  fin_cases u <;> fin_cases v <;>
    simp_all [knotCorner, knotC₁, knotC₂, knotC₃, knotC₄, Fin.ext_iff]

/-- The track from `0` to `2` is the first chain. -/
@[simp] theorem knotTrack_zero_two (m n : ℕ) : knotTrack m n 0 2 = knotChainA m n := by
  simp [knotTrack]

/-- The track from `2` to `0` is the first chain reversed. -/
@[simp] theorem knotTrack_two_zero (m n : ℕ) : knotTrack m n 2 0 = (knotChainA m n).reverse := by
  simp [knotTrack]

/-- The track from `1` to `3` is the second chain. -/
@[simp] theorem knotTrack_one_three (m n : ℕ) : knotTrack m n 1 3 = knotChainB m n := by
  simp [knotTrack]

/-- The track from `3` to `1` is the second chain reversed. -/
@[simp] theorem knotTrack_three_one (m n : ℕ) : knotTrack m n 3 1 = (knotChainB m n).reverse := by
  simp [knotTrack]

/-- For a non-opposite pair `(u, v)`, `knotTrack m n u v` is the two-vertex list of corners. -/
private theorem track_cross (m n : ℕ) (u v : Fin 4)
    (h : ¬ (u.val = 0 ∧ v.val = 2)) (h2 : ¬ (u.val = 2 ∧ v.val = 0))
    (h3 : ¬ (u.val = 1 ∧ v.val = 3)) (h4 : ¬ (u.val = 3 ∧ v.val = 1)) :
    knotTrack m n u v = [knotCorner m n u, knotCorner m n v] := by
  simp only [knotTrack]
  rw [ite_eq_right h, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- The first chain has `m + 1` vertices. -/
@[simp] theorem knotChainA_length (m n : ℕ) : (knotChainA m n).length = m + 1 := by
  simp [knotChainA]

/-- The second chain has `n + 1` vertices. -/
@[simp] theorem knotChainB_length (m n : ℕ) : (knotChainB m n).length = n + 1 := by
  simp [knotChainB]

/-- The corner indexed by `0` is `c₁`. -/
@[simp] theorem knotCorner_zero (m n : ℕ) : knotCorner m n 0 = knotC₁ m n := rfl
/-- The corner indexed by `1` is `c₂`. -/
@[simp] theorem knotCorner_one (m n : ℕ) : knotCorner m n 1 = knotC₂ m n := rfl
/-- The corner indexed by `2` is `c₃`. -/
@[simp] theorem knotCorner_two (m n : ℕ) : knotCorner m n 2 = knotC₃ m n := rfl
/-- The corner indexed by `3` is `c₄`. -/
@[simp] theorem knotCorner_three (m n : ℕ) : knotCorner m n 3 = knotC₄ m n := rfl

/-- Either the pair of `K₄`-vertices is one of the two subdivided edges, or its track is the
single edge joining the two corners. -/
private theorem track_cases (u v : Fin 4) :
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (knotTrack m n u v = [knotCorner m n u, knotCorner m n v] ∧
        knotTrack m n v u = [knotCorner m n v, knotCorner m n u] ∧
        (u ≠ v → (knotHost m n).Adj (knotCorner m n u) (knotCorner m n v))) := by
  by_cases h1 : u.val = 0 ∧ v.val = 2
  · exact Or.inl ⟨Fin.ext (by simpa using h1.1), Fin.ext (by simpa using h1.2)⟩
  by_cases h2 : u.val = 2 ∧ v.val = 0
  · exact Or.inr (Or.inl ⟨Fin.ext (by simpa using h2.1), Fin.ext (by simpa using h2.2)⟩)
  by_cases h3 : u.val = 1 ∧ v.val = 3
  · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext (by simpa using h3.1), Fin.ext (by simpa using h3.2)⟩))
  by_cases h4 : u.val = 3 ∧ v.val = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Fin.ext (by simpa using h4.1), Fin.ext (by simpa using h4.2)⟩)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨track_cross m n u v h1 h2 h3 h4,
    track_cross m n v u (fun h => h2 ⟨h.2, h.1⟩) (fun h => h1 ⟨h.2, h.1⟩)
      (fun h => h4 ⟨h.2, h.1⟩) (fun h => h3 ⟨h.2, h.1⟩), ?_⟩)))
  intro huv
  exact corner_adj u v h1 h2 h3 h4 huv

/-- Every distinct pair of `K₄`-vertices gives a track in the host graph between their corners. -/
private theorem track_isTrackFrom (u v : Fin 4) (huv : u ≠ v) :
    IsTrackFrom (knotHost m n) (knotTrack m n u v) (knotCorner m n u) (knotCorner m n v) := by
  rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨he, -, hadj⟩
  · rw [knotTrack_zero_two, knotCorner_zero, knotCorner_two]; exact knotChainA_isTrackFrom
  · rw [knotTrack_two_zero, knotCorner_zero, knotCorner_two]
    exact isTrackFrom_reverse knotChainA_isTrackFrom
  · rw [knotTrack_one_three, knotCorner_one, knotCorner_three]; exact knotChainB_isTrackFrom
  · rw [knotTrack_three_one, knotCorner_one, knotCorner_three]
    exact isTrackFrom_reverse knotChainB_isTrackFrom
  · rw [he]; exact isTrackFrom_pair (hadj huv)

/-! ### What can lie on a track other than a given one -/

/-- Any vertex on a track other than chain A lies on chain B or is a corner. -/
private theorem mem_track_of_ne_A {u v : Fin 4}
    (hne : s(u, v) ≠ s((0 : Fin 4), 2)) {w : KnotHost m n} (hw : w ∈ knotTrack m n u v) :
    w ∈ knotChainB m n ∨ w ∈ Set.range (knotCorner m n) := by
  rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨he, -, -⟩
  · exact absurd rfl hne
  · exact absurd (Sym2.eq_swap) hne
  · rw [knotTrack_one_three] at hw; exact Or.inl hw
  · rw [knotTrack_three_one, List.mem_reverse] at hw; exact Or.inl hw
  · rw [he] at hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inr ⟨u, rfl⟩
    · rcases List.mem_cons.mp hw' with rfl | hw''
      · exact Or.inr ⟨v, rfl⟩
      · exact absurd hw'' (by simp)

/-- Any vertex on a track other than chain B lies on chain A or is a corner. -/
private theorem mem_track_of_ne_B {u v : Fin 4}
    (hne : s(u, v) ≠ s((1 : Fin 4), 3)) {w : KnotHost m n} (hw : w ∈ knotTrack m n u v) :
    w ∈ knotChainA m n ∨ w ∈ Set.range (knotCorner m n) := by
  rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨he, -, -⟩
  · rw [knotTrack_zero_two] at hw; exact Or.inl hw
  · rw [knotTrack_two_zero, List.mem_reverse] at hw; exact Or.inl hw
  · exact absurd rfl hne
  · exact absurd (Sym2.eq_swap) hne
  · rw [he] at hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inr ⟨u, rfl⟩
    · rcases List.mem_cons.mp hw' with rfl | hw''
      · exact Or.inr ⟨v, rfl⟩
      · exact absurd hw'' (by simp)

/-- An interior vertex of chain A is not a corner. -/
private theorem inl_interior_not_corner {i : Fin (m + 1)}
    (h0 : 0 < i.val) (hi : i.val < m) :
    (Sum.inl i : KnotHost m n) ∉ Set.range (knotCorner m n) := by
  rintro ⟨k, hk⟩
  match k with
  | ⟨0, _⟩ => cases hk; simp at h0
  | ⟨1, _⟩ => cases hk
  | ⟨2, _⟩ => cases hk; simp at hi
  | ⟨3, _⟩ => cases hk

/-- An interior vertex of chain B is not a corner. -/
private theorem inr_interior_not_corner {i : Fin (n + 1)}
    (h0 : 0 < i.val) (hi : i.val < n) :
    (Sum.inr i : KnotHost m n) ∉ Set.range (knotCorner m n) := by
  rintro ⟨k, hk⟩
  match k with
  | ⟨0, _⟩ => cases hk
  | ⟨1, _⟩ => cases hk; simp at h0
  | ⟨2, _⟩ => cases hk
  | ⟨3, _⟩ => cases hk; simp at hi

/-- Interior vertices of a subdivision track of `knotHost` avoid all other subdivision tracks. -/
private theorem knotTrack_interior_disj {u v u' v' : Fin 4} (hne : s(u, v) ≠ s(u', v'))
    {w : KnotHost m n} (hw : w ∈ trackInterior (knotTrack m n u v)) :
    w ∉ knotTrack m n u' v' := by
  intro hmem
  rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨he, -, -⟩
  · rw [knotTrack_zero_two] at hw
    obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainA.mp hw
    rcases mem_track_of_ne_A (Ne.symm hne) hmem with hB | hR
    · obtain ⟨j, hj⟩ := mem_chainB.mp hB; exact absurd hj (by simp)
    · exact inl_interior_not_corner h0 hi hR
  · rw [knotTrack_two_zero, mem_trackInterior_reverse] at hw
    obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainA.mp hw
    rcases mem_track_of_ne_A (Ne.symm (Sym2.eq_swap ▸ hne)) hmem with hB | hR
    · obtain ⟨j, hj⟩ := mem_chainB.mp hB; exact absurd hj (by simp)
    · exact inl_interior_not_corner h0 hi hR
  · rw [knotTrack_one_three] at hw
    obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainB.mp hw
    rcases mem_track_of_ne_B (Ne.symm hne) hmem with hA | hR
    · obtain ⟨j, hj⟩ := mem_chainA.mp hA; exact absurd hj (by simp)
    · exact inr_interior_not_corner h0 hi hR
  · rw [knotTrack_three_one, mem_trackInterior_reverse] at hw
    obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainB.mp hw
    rcases mem_track_of_ne_B (Ne.symm (Sym2.eq_swap ▸ hne)) hmem with hA | hR
    · obtain ⟨j, hj⟩ := mem_chainA.mp hA; exact absurd hj (by simp)
    · exact inr_interior_not_corner h0 hi hR
  · rw [he] at hw; simp [trackInterior] at hw

/-- The edge set of `knotHost m n` is the union of the edge sets of its six subdivision tracks. -/
private theorem knotHost_edgeSet_eq :
    (knotHost m n).edgeSet =
      ⋃ (u : Fin 4) (v : Fin 4) (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        trackEdges (knotTrack m n u v) := by
  ext e
  simp only [Set.mem_iUnion]
  constructor
  · intro he
    obtain ⟨u, rfl⟩ := knotEdgeOf_surjective e he
    rcases u with i | j | k
    · exact ⟨0, 2, by simp,
        by rw [knotTrack_zero_two]; exact mem_trackEdges_knotChainA.mpr ⟨i, rfl⟩⟩
    · exact ⟨1, 3, by simp,
        by rw [knotTrack_one_three]; exact mem_trackEdges_knotChainB.mpr ⟨j, rfl⟩⟩
    · fin_cases k
      · refine ⟨0, 1, by simp, ?_⟩
        rw [track_cross m n 0 1 (by decide) (by decide) (by decide) (by decide),
          knotCorner_zero, knotCorner_one, trackEdges_pair]; rfl
      · refine ⟨0, 3, by simp, ?_⟩
        rw [track_cross m n 0 3 (by decide) (by decide) (by decide) (by decide),
          knotCorner_zero, knotCorner_three, trackEdges_pair]; rfl
      · refine ⟨2, 3, by simp, ?_⟩
        rw [track_cross m n 2 3 (by decide) (by decide) (by decide) (by decide),
          knotCorner_two, knotCorner_three, trackEdges_pair]; rfl
      · refine ⟨2, 1, by simp, ?_⟩
        rw [track_cross m n 2 1 (by decide) (by decide) (by decide) (by decide),
          knotCorner_two, knotCorner_one, trackEdges_pair]; rfl
  · rintro ⟨u, v, huv, hmem⟩
    exact trackEdges_subset_edgeSet
      (track_isTrackFrom u v (SimpleGraph.top_adj .. |>.mp huv)).1 hmem

/-! ### The subdivision -/

/-- For `m, n ≥ 2`, the host graph is a subdivision of `K₄`, with `knotTrack` as its tracks. -/
theorem knotHost_isSubdivision (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) (knotHost m n) := by
  refine ⟨knotCorner m n, knotTrack m n, corner_injective hm hn, ?_, ?_, ?_, ?_, ?_, ?_,
    knotHost_edgeSet_eq⟩
  · intro u v huv
    exact track_isTrackFrom u v (SimpleGraph.top_adj .. |>.mp huv)
  · intro u v _
    rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨he, -, -⟩
    · rw [knotTrack_zero_two, trackLength, knotChainA_length]; omega
    · rw [knotTrack_two_zero, trackLength, List.length_reverse, knotChainA_length]; omega
    · rw [knotTrack_one_three, trackLength, knotChainB_length]; omega
    · rw [knotTrack_three_one, trackLength, List.length_reverse, knotChainB_length]; omega
    · rw [he]; simp [trackLength]
  · intro u v _
    rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨he, he', -⟩
    · rw [knotTrack_zero_two, knotTrack_two_zero]
    · rw [knotTrack_zero_two, knotTrack_two_zero, List.reverse_reverse]
    · rw [knotTrack_one_three, knotTrack_three_one]
    · rw [knotTrack_one_three, knotTrack_three_one, List.reverse_reverse]
    · rw [he, he']; rfl
  · intro _ _ _ _ _ _ hne _ hw
    exact knotTrack_interior_disj hne hw
  · intro u v _ w hw
    rcases track_cases (m := m) (n := n) u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨he, -, -⟩
    · rw [knotTrack_zero_two] at hw
      obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainA.mp hw
      exact inl_interior_not_corner h0 hi
    · rw [knotTrack_two_zero, mem_trackInterior_reverse] at hw
      obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainA.mp hw
      exact inl_interior_not_corner h0 hi
    · rw [knotTrack_one_three] at hw
      obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainB.mp hw
      exact inr_interior_not_corner h0 hi
    · rw [knotTrack_three_one, mem_trackInterior_reverse] at hw
      obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainB.mp hw
      exact inr_interior_not_corner h0 hi
    · rw [he] at hw; simp [trackInterior] at hw
  · rintro (i | i)
    · by_cases h0 : i.val = 0
      · exact Or.inl ⟨0, by
          rw [knotCorner_zero]; exact congrArg Sum.inl (Fin.ext (by simpa using h0))⟩
      by_cases hM : i.val = m
      · exact Or.inl ⟨2, by
          rw [knotCorner_two]; exact congrArg Sum.inl (Fin.ext (by simpa using hM))⟩
      refine Or.inr ⟨0, 2, by simp, ?_⟩
      rw [knotTrack_zero_two]
      exact mem_trackInterior_chainA.mpr ⟨i, by omega, by have := i.isLt; omega, rfl⟩
    · by_cases h0 : i.val = 0
      · exact Or.inl ⟨1, by
          rw [knotCorner_one]; exact congrArg Sum.inr (Fin.ext (by simpa using h0))⟩
      by_cases hM : i.val = n
      · exact Or.inl ⟨3, by
          rw [knotCorner_three]; exact congrArg Sum.inr (Fin.ext (by simpa using hM))⟩
      refine Or.inr ⟨1, 3, by simp, ?_⟩
      rw [knotTrack_one_three]
      exact mem_trackInterior_chainB.mpr ⟨i, by omega, by have := i.isLt; omega, rfl⟩

/-! ### Bipartiteness -/

/-- If `m` and `n` are even, the host graph is bipartite. -/
theorem knotHost_isBipartite (hem : Even m) (hen : Even n) : (knotHost m n).IsBipartite := by
  have hm2 : m % 2 = 0 := Nat.even_iff.mp hem
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hen
  refine ⟨SimpleGraph.Coloring.mk
    (fun w => match w with
      | .inl i => (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)
      | .inr j => (⟨(j.val + 1) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) ?_⟩
  rintro (i | i) (j | j) hadj <;>
    simp only [knotHost_adj_inl_inl, knotHost_adj_inr_inr, knotHost_adj_inl_inr,
        knotHost_adj_inr_inl] at hadj <;>
    simp only [ne_eq, Fin.mk.injEq] <;> omega

/-! ### The degenerate four-cycle and the two branches -/

/-- For `m, n ≥ 2`, the four corners are distinct. -/
theorem knotCorners_nodup (hm : 2 ≤ m) (hn : 2 ≤ n) :
    [knotC₁ m n, knotC₂ m n, knotC₃ m n, knotC₄ m n].Nodup := by
  have hm0 : (0 : ℕ) ≠ m := by omega
  have hn0 : (0 : ℕ) ≠ n := by omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
    or_false, not_or]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [knotC₁, knotC₂, knotC₃, knotC₄, Fin.ext_iff, hm0, hn0]

/-- For `m, n ≥ 2`, the host graph has a four-cycle through all its branch-vertices, so the
appearance it gives is degenerate. -/
theorem knotHost_degenerate (hm : 2 ≤ m) (hn : 2 ≤ n) :
    DegenerateK4Appearance (knotHost m n) := by
  refine ⟨knotC₁ m n, knotC₂ m n, knotC₃ m n, knotC₄ m n, knotCorners_nodup hm hn, ?_, ?_, ?_,
      ?_, ?_⟩
  · simp [knotC₁, knotC₂]
  · simp [knotC₂, knotC₃, Fin.val_last]
  · simp [knotC₃, knotC₄, Fin.val_last]
  · simp [knotC₄, knotC₁, Fin.val_last]
  · rw [branchVertices_knotHost hm hn]

/-- For `m ≥ 2`, the first and third corners are distinct. -/
private theorem c1_ne_c3 (hm : 2 ≤ m) : (knotC₁ m n) ≠ knotC₃ m n := by
  have hm0 : (0 : ℕ) ≠ m := by omega
  simp [knotC₁, knotC₃, Fin.ext_iff, hm0]

/-- For `n ≥ 2`, the second and fourth corners are distinct. -/
private theorem c2_ne_c4 (hn : 2 ≤ n) : (knotC₂ m n) ≠ knotC₄ m n := by
  have hn0 : (0 : ℕ) ≠ n := by omega
  simp [knotC₂, knotC₄, Fin.ext_iff, hn0]

/-- For `m, n ≥ 2`, the first chain is a branch of the host graph. -/
theorem knotChainA_isBranch (hm : 2 ≤ m) (hn : 2 ≤ n) : IsBranch (knotHost m n) (knotChainA m
    n) := by
  refine isBranch_of_ends_branch knotChainA_isTrackFrom (c1_ne_c3 hm) ?_ ?_ ?_
  · intro w hw
    obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainA.mp hw
    rw [branchVertices_knotHost hm hn]
    intro hmem
    exact inl_interior_not_corner (n := n) h0 hi
      (by rcases hmem with h | h | h | h <;> [exact ⟨0, h.symm⟩; exact ⟨1, h.symm⟩;
        exact ⟨2, h.symm⟩; exact ⟨3, h.symm⟩])
  · rw [branchVertices_knotHost hm hn]; simp
  · rw [branchVertices_knotHost hm hn]; simp

/-- For `m, n ≥ 2`, the second chain is a branch of the host graph. -/
theorem knotChainB_isBranch (hm : 2 ≤ m) (hn : 2 ≤ n) : IsBranch (knotHost m n) (knotChainB m
    n) := by
  refine isBranch_of_ends_branch knotChainB_isTrackFrom (c2_ne_c4 hn) ?_ ?_ ?_
  · intro w hw
    obtain ⟨i, h0, hi, rfl⟩ := mem_trackInterior_chainB.mp hw
    rw [branchVertices_knotHost hm hn]
    intro hmem
    exact inr_interior_not_corner (m := m) h0 hi
      (by rcases hmem with h | h | h | h <;> [exact ⟨0, h.symm⟩; exact ⟨1, h.symm⟩;
        exact ⟨2, h.symm⟩; exact ⟨3, h.symm⟩])
  · rw [branchVertices_knotHost hm hn]; simp
  · rw [branchVertices_knotHost hm hn]; simp

end PaperLib.PerfectGraph
