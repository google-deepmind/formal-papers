/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.AdjacentPair
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# From a leap to a pair of adjacent vertices

Let `a` and `b` be vertices with no neighbour in `F`, such that `b-Q₁-a` and `b-Q₂-a` are paths in
the complement, where `Q₁` and `Q₂` are odd antipaths that are complete to each other. This file
shows that a leap in `F` for one of these paths gives an `AntipathEndPair`. That is a pair of
adjacent vertices of `F` whose neighbours in the complement are exactly one end each on `Q₁`, and
exactly one end each on `Q₂`. The leap gives this on its own antipath. On the other antipath, the
Roussel–Rubio lemma in the complement, applied to the two leap vertices, gives the same pattern in
one order or the other.

## Main results

* `antipathEndPair_of_leap`: a leap gives an `AntipathEndPair`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- In a leap on a path obtained by adding two ends, the leap vertices have one neighbour
each on the original path, at its respective ends. -/
private theorem leap_end_neighbors {G : SimpleGraph V} {Q : List V} {x y a b f g : V}
    (hQ : IsPathFrom G Q x y) (hleap : IsLeapForPath G (b :: (Q ++ [a])) f g) :
    (∀ w ∈ Q, G.Adj f w ↔ w = x) ∧ (∀ w ∈ Q, G.Adj g w ↔ w = y) := by
  obtain ⟨⟨-, hQnd, -⟩, hQhd, hQlt⟩ := id hQ
  obtain ⟨-, -, -, -, hfa, hgb⟩ := hleap
  have hl : (b :: (Q ++ [a])).length = Q.length + 2 := by simp
  have hpos := path_length_pos hQ.1
  have hx := getElem_zero_of_head? hQhd hpos
  have hy := getElem_last_of_getLast? hQlt hpos
  constructor
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have h := hfa (i + 1)
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
    rw [List.getElem_cons_succ, List.getElem_append_left hi] at h
    constructor
    · intro hadj
      have hidx := h.mp hadj
      have hi0 : i = 0 := by rw [hl] at hidx; omega
      subst i
      exact hx
    · intro heq
      have hi0 : i = 0 := hQnd.getElem_inj_iff.mp (heq.trans hx.symm)
      exact h.mpr (Or.inr (Or.inl (by omega)))
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have h := hgb (i + 1)
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
    rw [List.getElem_cons_succ, List.getElem_append_left hi] at h
    constructor
    · intro hadj
      have hidx := h.mp hadj
      have hi0 : i = Q.length - 1 := by rw [hl] at hidx; omega
      simpa only [hi0] using hy
    · intro heq
      have hi0 : i = Q.length - 1 := hQnd.getElem_inj_iff.mp (heq.trans hy.symm)
      exact h.mpr (Or.inr (Or.inl (by rw [hl]; omega)))

/-- The two vertices of a leap on an odd path `b-Q-a` have no common neighbour in any disjoint set
`Q'` anticomplete to `Q`. -/
private theorem no_common_neighbor {G : SimpleGraph V} (hG : IsBerge G)
    {Q Q' : List V} {x y a b f g : V}
    (hQ : IsPathFrom G Q x y) (hodd : Odd (pathLength Q))
    (hF : f ∉ Q) (hGQ : g ∉ Q) (hQlen : 1 ≤ pathLength Q)
    (hleap : IsLeapForPath G (b :: (Q ++ [a])) f g)
    (hdisj : ∀ w ∈ Q', w ∉ Q)
    (hanti : G.IsAntiCompleteBetween {v | v ∈ Q'} {v | v ∈ Q}) :
    ∀ w ∈ Q', ¬ (G.Adj f w ∧ G.Adj g w) := by
  obtain ⟨hf, hg⟩ := leap_end_neighbors hQ hleap
  obtain ⟨-, -, hfg_ne, hfg_nadj, -, -⟩ := hleap
  have hxf := (hf x (isPathFrom_ends_mem hQ).1).mpr rfl
  have hyg := (hg y (isPathFrom_ends_mem hQ).2).mpr rfl
  have hp := isPathFrom_cons_concat hQ hxf hyg hfg_nadj
    hfg_ne hF hGQ (fun v hv hne h => hne ((hf v hv).mp h))
    (fun v hv hne h => hne ((hg v hv).mp h))
  intro w hw ⟨hwf, hwg⟩
  have hwP : w ∉ f :: (Q ++ [g]) := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨hwf.ne.symm, hdisj w hw, hwg.ne.symm⟩
  have hev := even_of_path_closed_by_vertex hG hp
    (by simp only [List.length_cons, List.length_append, List.length_nil]
        unfold pathLength at hQlen; omega)
    hwP hwf.symm hwg.symm
    (by intro v hv; apply hanti hw; simpa [interior] using hv)
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, hj⟩ := hev
  simp only [List.length_cons, List.length_append, List.length_nil] at hj
  unfold pathLength at hk
  omega

/-- An odd antipath between adjacent vertices, with its interior in a two-vertex set,
uses both those vertices, in one order or the other. -/
private theorem antipath_two_interior {G : SimpleGraph V} {q : List V} {x y f g : V}
    (hq : IsAntipathFrom G q x y) (hodd : Odd (pathLength q)) (hxy : G.Adj x y)
    (hint : ∀ w ∈ interior q, w ∈ ({f, g} : Set V)) :
    q = [x, f, g, y] ∨ q = [x, g, f, y] := by
  obtain ⟨⟨-, hqnd, -⟩, hqhd, hqlt⟩ := id hq
  have hintlen : (interior q).length ≤ 2 := by
    have hnd : (interior q).Nodup := hqnd.sublist
        ((List.dropLast_sublist q.tail).trans (List.tail_sublist q))
    have hh : interior q ⊆ [f, g] := by
      intro w hw
      simpa only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hint w hw
    classical
    have hs : (interior q).toFinset ⊆ ({f, g} : Finset V) := by
      intro w hw
      simpa using hh (List.mem_toFinset.mp hw)
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hnd] at hc
    exact hc.trans Finset.card_le_two
  rw [length_interior] at hintlen
  have hn1 : pathLength q ≠ 1 := by
    intro h
    exact (isPathFrom_ends_adj_of_length_one hq h).2 hxy
  have hlen : q.length = 4 := by
    obtain ⟨k, hk⟩ := hodd
    unfold pathLength at hk hn1
    omega
  rcases q with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, tl⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have htl : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst tl
  have h0 : v0 = x := by simpa using hqhd
  have h3 : v3 = y := by simpa using hqlt
  subst v0
  subst v3
  have h1 : v1 = f ∨ v1 = g := hint v1 (by simp [interior])
  have h2 : v2 = f ∨ v2 = g := hint v2 (by simp [interior])
  have hne : v1 ≠ v2 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hqnd
    obtain ⟨-, ⟨hv12, -⟩, -⟩ := hqnd
    exact hv12
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact (hne rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hne rfl).elim

/-- In a four-vertex antipath `[x, f, g, y]`, `g` sees only `x` among `{x, y}` and `f` sees only
`y`. -/
private theorem four_antipath_neighbors {G : SimpleGraph V} {x y f g : V}
    (h : IsAntipathFrom G [x, f, g, y] x y) :
    (∀ w ∈ [x, y], G.Adj g w ↔ w = x) ∧
    (∀ w ∈ [x, y], G.Adj f w ↔ w = y) := by
  have hxf : ¬ G.Adj f x :=
    (path_adj_succ h.1 (i := 0) (by simp)).2 ∘ SimpleGraph.Adj.symm
  have hgy : ¬ G.Adj g y := (path_adj_succ h.1 (i := 2) (by simp)).2
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := id h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨-, hxg_ne, hxy_ne⟩, ⟨-, hfy_ne⟩, -⟩ := hnd
  have hxg : G.Adj g x := by
    have hn := path_not_adj_of_gap h.1 (i := 0) (j := 2)
      (by simp) (by simp) (by omega) (by omega)
    by_contra hh
    exact hn ⟨hxg_ne, fun h => hh h.symm⟩
  have hfy : G.Adj f y := by
    have hn := path_not_adj_of_gap h.1 (i := 1) (j := 3)
      (by simp) (by simp) (by omega) (by omega)
    by_contra hh
    exact hn ⟨hfy_ne, hh⟩
  constructor <;> intro w hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl
    · simp [hxg]
    · exact iff_of_false hgy (Ne.symm hxy_ne)
  · rcases hw with rfl | rfl
    · exact iff_of_false hxf hxy_ne
    · simp [hfy]

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- On an odd path `b-Q-a` whose ends are complete to a nonadjacent pair `{f, g}` with no common
neighbour on `Q`, `f` and `g` see the two ends of `Q` privately in some order. -/
private theorem second_pair_neighbors [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {Q : List V} {x y a b f g : V}
    (hQ : IsPathFrom G Q x y) (hodd : Odd (pathLength Q))
    (hp : IsPathFrom G (b :: (Q ++ [a])) b a)
    (hnfg : ¬ G.Adj f g)
    (hfp : f ∉ b :: (Q ++ [a])) (hgp : g ∉ b :: (Q ++ [a]))
    (ha : VertexComplete G a ({f, g} : Set V)) (hb : VertexComplete G b ({f, g} : Set V))
    (hcommon : ∀ w ∈ Q, ¬ (G.Adj f w ∧ G.Adj g w)) :
    ((∀ w ∈ Q, G.Adj f w ↔ w = x) ∧ (∀ w ∈ Q, G.Adj g w ↔ w = y)) ∨
    ((∀ w ∈ Q, G.Adj g w ↔ w = x) ∧ (∀ w ∈ Q, G.Adj f w ↔ w = y)) := by
  classical
  have := Fintype.ofFinite V
  have hanti : AnticonnectedSet G ({f, g} : Set V) := by
    intro u v
    have hu : (u : V) = f ∨ (u : V) = g := u.property
    have hv : (v : V) = f ∨ (v : V) = g := v.property
    by_cases heq : u = v
    · exact heq ▸ SimpleGraph.Reachable.refl u
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      refine ⟨fun h => heq (Subtype.ext h), ?_⟩
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
      · exact G.irrefl
      · exact hnfg
      · exact fun h => hnfg h.symm
      · exact G.irrefl
  have hlen : pathLength (b :: (Q ++ [a])) = pathLength Q + 2 := by
    have hpos := path_length_pos hQ.1
    rw [pathLength_cons_append_singleton]
    unfold pathLength
    omega
  have hnoedge : ¬ ∃ u ∈ b :: (Q ++ [a]), ∃ v ∈ b :: (Q ++ [a]),
      EdgeComplete G ({f, g} : Set V) u v := by
    apply no_complete_edge hp (by omega)
    intro w hw hc
    have hwQ : w ∈ Q := by simpa [interior] using hw
    exact hcommon w hwQ ⟨(hc f (by simp)).symm, (hc g (by simp)).symm⟩
  have hoff : ∀ w ∈ b :: (Q ++ [a]), w ∉ ({f, g} : Set V) := by
    intro w hw hwfg
    rcases hwfg with rfl | rfl
    exacts [hfp hw, hgp hw]
  have hpodd : Odd (pathLength (b :: (Q ++ [a]))) := by
    rw [hlen]
    exact hodd.add_even (by decide)
  rcases completeEdge_or_leap_or_short_antipath G hG ({f, g} : Set V) hanti
    (b :: (Q ++ [a])) b a hp hoff hpodd hb ha with h | ⟨_, u, hu, v, hv, hl⟩ | h
  · exact (hnoedge h).elim
  · obtain ⟨-, -, huv_ne, -⟩ := id hl
    have hu' : u = f ∨ u = g := hu
    have hv' : v = f ∨ v = g := hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact (huv_ne rfl).elim
    · exact Or.inl (leap_end_neighbors hQ hl)
    · exact Or.inr (leap_end_neighbors hQ hl)
    · exact (huv_ne rfl).elim
  · obtain ⟨h3, c, d, hint, R, hR, hRodd, hRint⟩ := h
    have hQlen : pathLength Q = 1 := by omega
    have hQeq := eq_pair_of_length_one hQ hQlen
    have hcd : Q = [c, d] := by simpa [interior] using hint
    have hc : c = x ∧ d = y := by simpa [hQeq] using hcd.symm
    rcases hc with ⟨rfl, rfl⟩
    have hxy := isPathFrom_ends_adj_of_length_one hQ hQlen
    rcases antipath_two_interior hR hRodd hxy hRint with hrEq | hrEq
    · rw [hrEq] at hR
      exact Or.inr (by simpa only [hQeq] using four_antipath_neighbors hR)
    · rw [hrEq] at hR
      exact Or.inl (by simpa only [hQeq] using four_antipath_neighbors hR)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `Q₁` from `x₁` to `y₁` and `Q₂` from `x₂` to `y₂` be disjoint odd
antipaths in `K` that are complete to each other, and let `a, b ∈ nonAttachments G K F`. Suppose
`b-Q₁-a` and `b-Q₂-a` are paths in the complement. If `F` contains a leap in the complement for one
of these two paths, then `F` has an `AntipathEndPair`. -/
theorem antipathEndPair_of_leap [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {Q₁ Q₂ : List V} {x₁ y₁ x₂ y₂ a b : V} {K F : Set V}
    (hF : F ⊆ Kᶜ)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hodd₁ : Odd (pathLength Q₁)) (hodd₂ : Odd (pathLength Q₂))
    (hp₁ : IsPathFrom Gᶜ (b :: (Q₁ ++ [a])) b a)
    (hp₂ : IsPathFrom Gᶜ (b :: (Q₂ ++ [a])) b a)
    (hQ₁K : ∀ w ∈ Q₁, w ∈ K) (hQ₂K : ∀ w ∈ Q₂, w ∈ K)
    (ha : a ∈ nonAttachments G K F) (hb : b ∈ nonAttachments G K F)
    (hdisj : ∀ w ∈ Q₁, w ∉ Q₂)
    (hcomp : G.IsCompleteBetween {v | v ∈ Q₁} {v | v ∈ Q₂})
    (hleap : (∃ f ∈ F, ∃ g ∈ F, IsLeapForPath Gᶜ (b :: (Q₁ ++ [a])) f g) ∨
      (∃ f ∈ F, ∃ g ∈ F, IsLeapForPath Gᶜ (b :: (Q₂ ++ [a])) f g)) :
    AntipathEndPair G Q₁ Q₂ x₁ y₁ x₂ y₂ F := by
  classical
  have := Fintype.ofFinite V
  have hGc := hG.compl
  have hpos₁ : 1 ≤ pathLength Q₁ := by obtain ⟨i, hi⟩ := hodd₁; omega
  have hpos₂ : 1 ≤ pathLength Q₂ := by obtain ⟨i, hi⟩ := hodd₂; omega
  have hoff : ∀ f ∈ F, ∀ Q : List V, (∀ w ∈ Q, w ∈ K) → f ∉ b :: (Q ++ [a]) := by
    intro f hf Q hQ hw
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with heq | hw | heq
    · exact hF hf (heq ▸ hb.1)
    · exact hF hf (hQ _ hw)
    · exact hF hf (heq ▸ ha.1)
  have hcomplete : ∀ f ∈ F, ∀ g ∈ F,
      VertexComplete Gᶜ a ({f, g} : Set V) ∧ VertexComplete Gᶜ b ({f, g} : Set V) := by
    intro f hf g hg
    constructor <;> intro w hw <;> rcases hw with rfl | rfl
    exacts [ha.2 _ hf, ha.2 _ hg, hb.2 _ hf, hb.2 _ hg]
  rcases hleap with ⟨f, hf, g, hg, hl⟩ | ⟨f, hf, g, hg, hl⟩
  · obtain ⟨hx, hy⟩ := leap_end_neighbors hQ₁ hl
    obtain ⟨-, -, hfg_ne, hfg_nadj, -⟩ := id hl
    have hfg : G.Adj f g := by
      by_contra h
      exact hfg_nadj ⟨hfg_ne, h⟩
    have hcommon := no_common_neighbor hGc hQ₁ hodd₁
      (fun h => hF hf (hQ₁K f h)) (fun h => hF hg (hQ₁K g h)) hpos₁ hl
      (fun w hw h => hdisj w h hw)
      (fun w hw v hv h => h.2 (hcomp hv hw).symm)
    have hsecond := second_pair_neighbors hGc hQ₂ hodd₂ hp₂ hfg_nadj
      (hoff f hf Q₂ hQ₂K) (hoff g hg Q₂ hQ₂K)
      (hcomplete f hf g hg).1 (hcomplete f hf g hg).2 hcommon
    refine ⟨f, hf, g, hg, hfg, hx, hy, ?_⟩
    rcases hsecond with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  · obtain ⟨hx, hy⟩ := leap_end_neighbors hQ₂ hl
    obtain ⟨-, -, hfg_ne, hfg_nadj, -⟩ := id hl
    have hfg : G.Adj f g := by
      by_contra h
      exact hfg_nadj ⟨hfg_ne, h⟩
    have hcommon := no_common_neighbor hGc hQ₂ hodd₂
      (fun h => hF hf (hQ₂K f h)) (fun h => hF hg (hQ₂K g h)) hpos₂ hl hdisj
      (fun w hw v hv h => h.2 (hcomp hw hv))
    have hsecond := second_pair_neighbors hGc hQ₁ hodd₁ hp₁ hfg_nadj
      (hoff f hf Q₁ hQ₁K) (hoff g hg Q₁ hQ₁K)
      (hcomplete f hf g hg).1 (hcomplete f hf g hg).2 hcommon
    rcases hsecond with h | h
    · exact ⟨f, hf, g, hg, hfg, h.1, h.2, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨g, hg, f, hf, hfg.symm, h.1, h.2, Or.inr ⟨hy, hx⟩⟩

end PaperLib.PerfectGraph
