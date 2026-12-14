/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Parity of complete edges

Let `P` be a path or hole off an anticonnected set `X`, and let `Q` be a subpath with `X`-complete
ends. Then the number of `X`-complete edges of `Q` has the parity of the length of `Q`, or the ends
of `Q` are the only `X`-complete vertices of `P`. For a hole, the number of complete edges is even,
or there are exactly two complete vertices and they are adjacent.

## Main results

* `completeEdge_parity`: the parity statement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Encoding infrastructure

The lemmas in this section are bookkeeping for the list encoding of paths, holes and their arcs,
plus the counting of `X`-complete edges. -/

section Helpers

variable {V : Type*}

/-- The set of `X`-complete edges spanned by a list of vertices. -/
private def completeEdgeSet (G : SimpleGraph V) (X : Set V) (l : List V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ u ∈ l, ∃ v ∈ l, e = s(u, v) ∧ EdgeComplete G X u v}

private theorem head?_eq (l : List V) (h : 0 < l.length) : l.head? = some (l[0]'h) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h]

private theorem getLast?_eq (l : List V) (h : 0 < l.length) :
    l.getLast? = some (l[l.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)]

private theorem mem_take_iff {l : List V} {k : ℕ} {w : V} :
    w ∈ l.take k ↔ ∃ (i : ℕ) (h : i < l.length), i < k ∧ l[i]'h = w := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hlt : i < l.length ∧ i < k := by
      simp only [List.length_take] at hi; omega
    exact ⟨i, hlt.1, hlt.2, by simp only [List.getElem_take]⟩
  · rintro ⟨i, h, hik, rfl⟩
    have hi : i < (l.take k).length := by simp only [List.length_take]; omega
    have he : (l.take k)[i]'hi = l[i]'h := by simp only [List.getElem_take]
    rw [← he]
    exact List.getElem_mem hi

private theorem mem_drop_iff {l : List V} {k : ℕ} {w : V} :
    w ∈ l.drop k ↔ ∃ (i : ℕ) (h : i < l.length), k ≤ i ∧ l[i]'h = w := by
  constructor
  · intro hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    have hj' : k + j < l.length := by simp only [List.length_drop] at hj; omega
    exact ⟨k + j, hj', by omega, by simp only [List.getElem_drop]⟩
  · rintro ⟨i, h, hik, rfl⟩
    have hi : i - k < (l.drop k).length := by simp only [List.length_drop]; omega
    have hki : k + (i - k) = i := by omega
    have he : (l.drop k)[i - k]'hi = l[i]'h := by
      simp only [List.getElem_drop, hki]
    rw [← he]
    exact List.getElem_mem hi

private theorem completeEdgeSet_congr {G : SimpleGraph V} {X : Set V} {l₁ l₂ : List V}
    (h : ∀ w, w ∈ l₁ ↔ w ∈ l₂) : completeEdgeSet G X l₁ = completeEdgeSet G X l₂ := by
  ext e
  constructor
  · rintro ⟨u, hu, v, hv, he, hE⟩
    exact ⟨u, (h u).mp hu, v, (h v).mp hv, he, hE⟩
  · rintro ⟨u, hu, v, hv, he, hE⟩
    exact ⟨u, (h u).mpr hu, v, (h v).mpr hv, he, hE⟩

private theorem completeEdgeSet_eq_empty {G : SimpleGraph V} {X : Set V} {l : List V}
    (h : ∀ u ∈ l, ∀ v ∈ l, G.Adj u v → ¬ (VertexComplete G u X ∧ VertexComplete G v X)) :
    completeEdgeSet G X l = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨u, hu, v, hv, -, hE⟩
  exact h u hu v hv hE.1 ⟨hE.2.1, hE.2.2⟩

private theorem completeEdgeSet_split [Finite V] {G : SimpleGraph V} {X : Set V} {q q₁ q₂ : List V}
    (hs1 : ∀ w ∈ q₁, w ∈ q) (hs2 : ∀ w ∈ q₂, w ∈ q)
    (hcover : ∀ u ∈ q, ∀ v ∈ q, G.Adj u v → ((u ∈ q₁ ∧ v ∈ q₁) ∨ (u ∈ q₂ ∧ v ∈ q₂)))
    (hdisj : ∀ u ∈ q₁, ∀ v ∈ q₁, u ∈ q₂ → v ∈ q₂ → ¬ G.Adj u v) :
    (completeEdgeSet G X q).ncard = (completeEdgeSet G X q₁).ncard + (completeEdgeSet G X
        q₂).ncard := by
  have hunion : completeEdgeSet G X q = completeEdgeSet G X q₁ ∪ completeEdgeSet G X q₂ := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hE⟩
      rcases hcover u hu v hv hE.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨u, h1, v, h2, rfl, hE⟩
      · exact Or.inr ⟨u, h1, v, h2, rfl, hE⟩
    · rintro (⟨u, hu, v, hv, he, hE⟩ | ⟨u, hu, v, hv, he, hE⟩)
      · exact ⟨u, hs1 u hu, v, hs1 v hv, he, hE⟩
      · exact ⟨u, hs2 u hu, v, hs2 v hv, he, hE⟩
  have hd : Disjoint (completeEdgeSet G X q₁) (completeEdgeSet G X q₂) := by
    rw [Set.disjoint_left]
    rintro e ⟨u, hu, v, hv, rfl, hE⟩ ⟨u', hu', v', hv', he, hE'⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj u hu v hv hu' hv' hE.1
    · exact hdisj u hu v hv hv' hu' hE.1
  rw [hunion, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]

/-- Index reading of hole-adjacency, with the modular arithmetic already discharged. -/
private theorem hole_adj_index {G : SimpleGraph V} {cl : List V} (hc : IsHoleList G cl)
    {i j : ℕ} (hi : i < cl.length) (hj : j < cl.length)
    (h : G.Adj ((cl)[i]'hi) ((cl)[j]'hj)) :
    j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = cl.length - 1) ∨ (j = 0 ∧ i = cl.length - 1) := by
  have hres := (hc.adj_iff hi hj).mp h
  have e1 : (i + 1) % cl.length = if i + 1 = cl.length then 0 else i + 1 := by
    by_cases h' : i + 1 = cl.length
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  have e2 : (j + 1) % cl.length = if j + 1 = cl.length then 0 else j + 1 := by
    by_cases h' : j + 1 = cl.length
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at hres
  split_ifs at hres <;> omega

/-- A hole has no triangle. -/
private theorem hole_no_triangle {G : SimpleGraph V} {cl : List V} (hc : IsHoleList G cl)
    {a b d : V} (ha : a ∈ cl) (hb : b ∈ cl) (hd : d ∈ cl)
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) : False := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
  have h1 := hole_adj_index hc hi hj hab
  have h2 := hole_adj_index hc hi hk had
  have h3 := hole_adj_index hc hj hk hbd
  have h4 : 4 ≤ cl.length := hc.1
  have hij : i ≠ j := by rintro rfl; exact G.irrefl hab
  have hik : i ≠ k := by rintro rfl; exact G.irrefl had
  have hjk : j ≠ k := by rintro rfl; exact G.irrefl hbd
  omega

/-- A proper arc of a hole (an initial segment shorter than the whole cycle) is a path. -/
private theorem isPathList_hole_take {G : SimpleGraph V} {cl : List V} (hc : IsHoleList G cl)
    {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 ≤ cl.length) : IsPathList G (cl.take t) := by
  obtain ⟨hlen, hnd, hadj⟩ := hc
  have hlt : (cl.take t).length = t := by simp only [List.length_take]; omega
  refine ⟨?_, List.Nodup.sublist (List.take_sublist t cl) hnd, ?_⟩
  · intro hnil
    rw [hnil] at hlt; simp only [List.length_nil] at hlt; omega
  · intro i j hi hj
    rw [hlt] at hi hj
    have hi' : i < cl.length := by omega
    have hj' : j < cl.length := by omega
    have ei : (cl.take t)[i]'(by omega) = ((cl)[i]'hi') := by simp only [List.getElem_take]
    have ej : (cl.take t)[j]'(by omega) = ((cl)[j]'hj') := by simp only [List.getElem_take]
    rw [ei, ej, hadj i j hi' hj',
      Nat.mod_eq_of_lt (show i + 1 < cl.length by omega),
      Nat.mod_eq_of_lt (show j + 1 < cl.length by omega)]
    omega

private theorem head?_take {l : List V} {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ l.length) :
    (l.take t).head? = some (l[0]'(by omega)) := by
  have hlt : (l.take t).length = t := by simp only [List.length_take]; omega
  rw [head?_eq _ (by omega)]
  congr 1
  simp only [List.getElem_take]

private theorem getLast?_take_eq_some {l : List V} {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ l.length) :
    (l.take t).getLast? = some (l[t - 1]'(by omega)) := by
  have hlt : (l.take t).length = t := by simp only [List.length_take]; omega
  rw [getLast?_eq _ (by omega)]
  congr 1
  simp only [hlt, List.getElem_take]

private theorem getElem_append_mid (s q t : List V) (i : ℕ) (hi : i < q.length)
    (h : s.length + i < (s ++ q ++ t).length) :
    (s ++ q ++ t)[s.length + i]'h = q[i]'hi := by
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  have e : s.length + i - s.length = i := by omega
  simp only [e]

private theorem length_eq_two' {α : Type*} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- Transport of the "no neighbour outside" property from a path `q` to a contiguous
block `q'` of it, described by an index window `[lo, hi]`. -/
private theorem sub_nbr_block {G : SimpleGraph V} {p q q' : List V} (hql : IsPathList G q)
    (hnbr : ∀ v ∈ p, v ∉ q → ∀ w ∈ interior q, ¬ G.Adj v w)
    {lo hi : ℕ} (hhi : hi < q.length)
    (hmem' : ∀ (c : ℕ) (hc : c < q.length), lo ≤ c → c ≤ hi → (q[c]'hc) ∈ q')
    (hint' : ∀ w ∈ interior q',
        ∃ (c : ℕ) (hc : c < q.length), lo < c ∧ c < hi ∧ (q[c]'hc) = w) :
    ∀ v ∈ p, v ∉ q' → ∀ w ∈ interior q', ¬ G.Adj v w := by
  classical
  intro v hv hvq' w hw hadj
  obtain ⟨c, hc, hlo, hhic, rfl⟩ := hint' w hw
  by_cases hvq : v ∈ q
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hvq
    have hrel := (hql.adj_iff hm hc).mp hadj
    exact hvq' (hmem' m hm (by omega) (by omega))
  · exact hnbr v hv hvq _ (getElem_mem_interior hql hc (by omega) (by omega)) hadj

/-- Splitting a path `q` at an interior index `i` partitions its `X`-complete edges between
`q.take (i + 1)` and `q.drop i`. -/
private theorem completeEdgeSet_split_path_at [Finite V] {G : SimpleGraph V} {X : Set V} {q :
    List V}
    (hql : IsPathList G q) {i : ℕ} (hi : i < q.length) :
    (completeEdgeSet G X q).ncard = (completeEdgeSet G X (q.take (i + 1))).ncard + (completeEdgeSet
        G X (q.drop i)).ncard := by
  have hboth : ∀ u : V, u ∈ q.take (i + 1) → u ∈ q.drop i → u = q[i]'hi := by
    intro u h1 h2
    obtain ⟨m, hm, hmlt, hme⟩ := mem_take_iff.mp h1
    obtain ⟨m', hm', hm'ge, hm'e⟩ := mem_drop_iff.mp h2
    have hmm : m = m' := by
      by_contra hne
      exact path_ne_of_ne_index hql hm hm' hne (hme.trans hm'e.symm)
    subst hmm
    have hmi : m = i := by omega
    subst hmi
    exact hme.symm
  refine completeEdgeSet_split (fun z hz => List.take_subset _ _ hz) (fun z hz =>
      List.drop_subset _ _ hz)
    ?_ ?_
  · intro u hu v hv huv
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hv
    have hrel := (hql.adj_iff hm hm').mp huv
    rcases le_or_gt (max m m') i with h | h
    · exact Or.inl ⟨mem_take_iff.mpr ⟨m, hm, by omega, rfl⟩,
        mem_take_iff.mpr ⟨m', hm', by omega, rfl⟩⟩
    · exact Or.inr ⟨mem_drop_iff.mpr ⟨m, hm, by omega, rfl⟩,
        mem_drop_iff.mpr ⟨m', hm', by omega, rfl⟩⟩
  · intro u hu1 v hv1 hu2 hv2 huv
    rw [hboth u hu1 hu2, hboth v hv1 hv2] at huv
    exact G.irrefl huv

/-- Base case of `key`: when no interior vertex of `q` is `X`-complete and the ends are adjacent,
`q` is the single edge `[a, b]` and the parity holds. -/
private theorem key_base_adj {G : SimpleGraph V} {X : Set V}
    {q : List V} {a b : V} (hq : IsPathFrom G q a b)
    (hca : VertexComplete G a X) (hcb : VertexComplete G b X) (hab : G.Adj a b) :
    (completeEdgeSet G X q).ncard % 2 = pathLength q % 2 := by
  have hql : IsPathList G q := hq.isPathList
  have hqpos : 0 < q.length := path_length_pos hql
  have hq0 : q[0]'hqpos = a := getElem_zero_of_head? hq.head?_eq hqpos
  have hqlast : q[q.length - 1]'(by omega) = b := getElem_last_of_getLast? hq.getLast?_eq hqpos
  have hlen2 : q.length = 2 := by
    by_contra hcon
    rcases (by omega : q.length = 1 ∨ 3 ≤ q.length) with h | h
    · exact G.ne_of_adj hab (by rw [← hq0, ← hqlast]; congr 1; omega)
    · refine path_ends_not_adj hql h ?_
      have e0 : q[0]'(by omega) = a := hq0
      have e1 : q[q.length - 1]'(by omega) = b := hqlast
      rw [e0, e1]; exact hab
  obtain ⟨x, y, hxy⟩ := length_eq_two' hlen2
  have hxa : x = a := by have hh := hq.head?_eq; rw [hxy] at hh; simpa using hh
  have hyb : y = b := by have hh := hq.getLast?_eq; rw [hxy] at hh; simpa using hh
  rw [hxa, hyb] at hxy
  have hXedeq : completeEdgeSet G X q = {s(a, b)} := by
    rw [hxy]; ext e; constructor
    · rintro ⟨u, hu, v, hv, rfl, hE⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd hE.1 G.irrefl
      · rfl
      · exact Sym2.eq_swap
      · exact absurd hE.1 G.irrefl
    · intro he
      rw [Set.mem_singleton_iff] at he
      exact ⟨a, by simp, b, by simp, he, hab, hca, hcb⟩
  rw [hXedeq, Set.ncard_singleton, pathLength.eq_1, hlen2]

/-- Base case of `key`: when no interior vertex of `q` is `X`-complete and the ends are
nonadjacent, either `q` is even (with no `X`-complete edges) or `a, b` are the only `X`-complete
vertices on `p`. -/
private theorem key_base_nonadj [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X) {p q : List V} {a b : V}
    (hpX : ∀ w ∈ p, w ∉ X) (hsub : ∀ w ∈ q, w ∈ p)
    (hnbr : ∀ v ∈ p, v ∉ q → ∀ w ∈ interior q, ¬ G.Adj v w)
    (hq : IsPathFrom G q a b) (hca : VertexComplete G a X) (hcb : VertexComplete G b X)
    (honly : ∀ u ∈ q, VertexComplete G u X → u = a ∨ u = b) (hab : ¬ G.Adj a b) :
    (completeEdgeSet G X q).ncard % 2 = pathLength q % 2 ∨
      ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b := by
  have hnoedge_fn : ∀ u ∈ q, ∀ v ∈ q, G.Adj u v →
      ¬ (VertexComplete G u X ∧ VertexComplete G v X) := by
    intro u hu v hv huv ⟨hcu, hcv⟩
    rcases honly u hu hcu with rfl | rfl <;> rcases honly v hv hcv with rfl | rfl
    · exact G.irrefl huv
    · exact hab huv
    · exact hab huv.symm
    · exact G.irrefl huv
  rcases Nat.even_or_odd (pathLength q) with hev | hoddq
  · left
    rw [completeEdgeSet_eq_empty hnoedge_fn, Set.ncard_empty, Nat.even_iff.mp hev]
  · right
    intro z hzp hcz
    by_contra hcon; push Not at hcon
    have hzq : z ∉ q := fun hz => (honly z hz hcz).elim hcon.1 hcon.2
    have hnoedge : ¬ ∃ u ∈ q, ∃ v ∈ q, EdgeComplete G X u v := fun ⟨u, hu, v, hv, hE⟩ =>
      hnoedge_fn u hu v hv hE.1 ⟨hE.2.1, hE.2.2⟩
    obtain ⟨y, hy, hadjy⟩ := exists_interior_adj_of_vertexComplete G hG X hX q a b hq
      (fun z hz => hpX z (hsub z hz)) hoddq hca hcb hnoedge z hcz
    exact hnbr z hzp hzq y hy hadjy

/-- The two facts extracted from "`Q` is a subpath of the path or hole `P`" are `hsub`
(vertices of `Q` are vertices of `P`) and `hnbr` (a vertex of `P` outside `Q` has no
neighbour in `Q*`); both are inherited by the two halves of `Q`. -/
private theorem key [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X)
    {p : List V} (hpX : ∀ w ∈ p, w ∉ X) :
    ∀ (n : ℕ) (q : List V) (a b : V), q.length ≤ n →
      (∀ w ∈ q, w ∈ p) →
      (∀ v ∈ p, v ∉ q → ∀ w ∈ interior q, ¬ G.Adj v w) →
      IsPathFrom G q a b → VertexComplete G a X → VertexComplete G b X →
      ((completeEdgeSet G X q).ncard % 2 = pathLength q % 2 ∨
        (∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro q a b hn _ _ hq _ _
    exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)) hq.ne_nil
  | succ n ih =>
    intro q a b hn hsub hnbr hq hca hcb
    have hql : IsPathList G q := hq.isPathList
    have hqpos : 0 < q.length := path_length_pos hql
    have hq0 : q[0]'hqpos = a := getElem_zero_of_head? hq.head?_eq hqpos
    have hqlast : q[q.length - 1]'(by omega) = b := getElem_last_of_getLast? hq.getLast?_eq hqpos
    by_cases hint : ∃ w ∈ interior q, VertexComplete G w X
    · obtain ⟨w, hw, hcw⟩ := hint
      obtain ⟨i, hi, hi1, hi2, rfl⟩ := exists_getElem_of_mem_interior hql hw
      have hq1len : (q.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
      have hq2len : (q.drop i).length = q.length - i := by simp only [List.length_drop]
      have hq1l : IsPathList G (q.take (i + 1)) := isPathList_take hql (by omega)
      have hq2l : IsPathList G (q.drop i) := isPathList_drop hql (by omega)
      have hq1from : IsPathFrom G (q.take (i + 1)) a (q[i]'hi) :=
        ⟨hq1l, by rw [head?_take (by omega) (by omega), hq0],
          by rw [getLast?_take_eq_some (by omega) (by omega)]; congr 1⟩
      have hq2from : IsPathFrom G (q.drop i) (q[i]'hi) b :=
        ⟨hq2l, by rw [List.head?_drop, List.getElem?_eq_getElem hi],
          by rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hq.getLast?_eq⟩
      have hnbr1 : ∀ v ∈ p, v ∉ q.take (i + 1) →
          ∀ z ∈ interior (q.take (i + 1)), ¬ G.Adj v z :=
        sub_nbr_block (lo := 0) (hi := i) hql hnbr hi
          (fun c hc _ hci => mem_take_iff.mpr ⟨c, hc, by omega, rfl⟩)
          (fun z hz => by
            obtain ⟨c, hc, hc1, hc2, hce⟩ := exists_getElem_of_mem_interior hq1l hz
            rw [hq1len] at hc2
            exact ⟨c, by omega, by omega, by omega, by rw [← hce]; simp only [List.getElem_take]⟩)
      have hnbr2 : ∀ v ∈ p, v ∉ q.drop i → ∀ z ∈ interior (q.drop i), ¬ G.Adj v z :=
        sub_nbr_block (lo := i) (hi := q.length - 1) hql hnbr (by omega)
          (fun c hc hci _ => mem_drop_iff.mpr ⟨c, hc, by omega, rfl⟩)
          (fun z hz => by
            obtain ⟨c, hc, hc1, hc2, hce⟩ := exists_getElem_of_mem_interior hq2l hz
            rw [hq2len] at hc2
            exact ⟨i + c, by omega, by omega, by omega,
              by rw [← hce]; simp only [List.getElem_drop]⟩)
      have hres1 := ih (q.take (i + 1)) a (q[i]'hi) (by omega)
        (fun z hz => hsub z (List.take_subset _ _ hz)) hnbr1 hq1from hca hcw
      have hres2 := ih (q.drop i) (q[i]'hi) b (by omega)
        (fun z hz => hsub z (List.drop_subset _ _ hz)) hnbr2 hq2from hcw hcb
      have hpar1 := hres1.resolve_right fun hcon => by
        rcases hcon b (hsub b (isPathFrom_ends_mem hq).2) hcb with h | h
        · rw [← hq0, ← hqlast] at h
          exact path_ne_of_ne_index hql (by omega) hqpos (by omega) h
        · rw [← hqlast] at h
          exact path_ne_of_ne_index hql (by omega) hi (by omega) h
      have hpar2 := hres2.resolve_right fun hcon => by
        rcases hcon a (hsub a (isPathFrom_ends_mem hq).1) hca with h | h
        · rw [← hq0] at h
          exact path_ne_of_ne_index hql hqpos hi (by omega) h
        · rw [← hq0, ← hqlast] at h
          exact path_ne_of_ne_index hql hqpos (by omega) (by omega) h
      have hsplit := completeEdgeSet_split_path_at (X := X) hql hi
      left
      rw [pathLength.eq_1] at hpar1 hpar2 ⊢
      rw [hq1len] at hpar1
      rw [hq2len] at hpar2
      omega
    · push Not at hint
      have honly : ∀ u ∈ q, VertexComplete G u X → u = a ∨ u = b := fun u hu hcu => by
        by_contra hcon; push Not at hcon
        exact hint u ((mem_interior_iff_of_pathFrom hq).mpr ⟨hu, hcon.1, hcon.2⟩) hcu
      by_cases hab : G.Adj a b
      · exact Or.inl (key_base_adj hq hca hcb hab)
      · exact key_base_nonadj hG hX hpX hsub hnbr hq hca hcb honly hab

private theorem getElem_eq_of_index_eq (l : List V) {c d : ℕ} (hc : c < l.length)
    (hd : d < l.length)
    (h : c = d) : (l[c]'hc) = (l[d]'hd) := by subst h; rfl

private theorem rotate_take_left (l : List V) {n t : ℕ} (hn : n ≤ l.length)
    (ht : t + n ≤ l.length) :
    (l.rotate n).take t = (l.drop n).take t := by
  rw [List.rotate_eq_drop_append_take hn,
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

private theorem rotate_take_right (l : List V) {n s : ℕ} (hn : n ≤ l.length) (hs : s ≤ n) :
    (l.rotate n).take (l.length - n + s) = l.drop n ++ l.take s := by
  rw [List.rotate_eq_drop_append_take hn, List.take_append]
  congr 1
  · exact List.take_of_length_le (by simp only [List.length_drop]; omega)
  · rw [show l.length - n + s - (l.drop n).length = s by simp only [List.length_drop]; omega,
      List.take_take, Nat.min_eq_left hs]

/-- A vertex of the path `P` outside a contiguous subpath `Q` has no neighbour in `Q*`. -/
private theorem path_infix_no_outside_nbr {G : SimpleGraph V} {p q : List V}
    (hp : IsPathList G p) (hq : IsPathList G q) (hinf : q <:+: p) :
    ∀ v ∈ p, v ∉ q → ∀ w ∈ interior q, ¬ G.Adj v w := by
  classical
  obtain ⟨s, t, hst⟩ := hinf
  subst hst
  intro v hv hvq w hw hadj
  obtain ⟨kk, hkk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hq hw
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
  have hlenp : (s ++ q ++ t).length = s.length + q.length + t.length := by
    simp only [List.length_append]
  have hsk : s.length + kk < (s ++ q ++ t).length := by omega
  have eqk : (s ++ q ++ t)[s.length + kk]'hsk = (q[kk]'hkk) :=
    getElem_append_mid s q t kk hkk hsk
  rw [← eqk] at hadj
  have hrel := (hp.adj_iff hm hsk).mp hadj
  obtain ⟨j, hj, hmj⟩ : ∃ (j : ℕ) (_ : j < q.length), m = s.length + j := by
    rcases hrel with h | h
    · exact ⟨kk - 1, by omega, by omega⟩
    · exact ⟨kk + 1, by omega, by omega⟩
  subst hmj
  exact hvq (by rw [getElem_append_mid s q t j hj hm]; exact List.getElem_mem hj)

/-- A vertex of the hole `C` outside an arc `Q` (an initial segment of `C`) has no
neighbour in `Q*`. -/
private theorem hole_prefix_no_outside_nbr {G : SimpleGraph V} {r q : List V}
    (hr : IsHoleList G r) (hq : IsPathList G q) (hpre : q <+: r) :
    ∀ v ∈ r, v ∉ q → ∀ w ∈ interior q, ¬ G.Adj v w := by
  classical
  intro v hv hvq w hw hadj
  obtain ⟨kk, hkk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hq hw
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
  have hql : q.length ≤ r.length := hpre.length_le
  have hkr : kk < r.length := by omega
  have eqk : (q[kk]'hkk) = (r[kk]'hkr) := hpre.getElem hkk
  rw [eqk] at hadj
  have hres := hole_adj_index hr hm hkr hadj
  have h4 : 4 ≤ r.length := hr.1
  have hmq : m < q.length := by omega
  have heq : (q[m]'hmq) = (r[m]'hm) := hpre.getElem hmq
  refine hvq ?_
  rw [← heq]
  exact List.getElem_mem hmq

/-- Splitting a hole `p` at two nonadjacent indices `ia < ib` partitions its `X`-complete edges
between the two complementary arcs. -/
private theorem completeEdgeSet_split_hole_at [Finite V] {G : SimpleGraph V} {X : Set V} {p :
    List V}
    (hphole : IsHoleList G p) {ia ib : ℕ} (hia : ia < p.length) (hib : ib < p.length)
    (h2 : ia + 2 ≤ ib) (hnab : ¬ G.Adj (p[ia]'hia) (p[ib]'hib)) :
    (completeEdgeSet G X p).ncard =
      (completeEdgeSet G X ((p.drop ia).take (ib - ia + 1))).ncard +
        (completeEdgeSet G X (p.drop ib ++ p.take (ia + 1))).ncard := by
  have hmemA1 : ∀ (c : ℕ) (hc : c < p.length), ia ≤ c → c ≤ ib →
      p[c]'hc ∈ (p.drop ia).take (ib - ia + 1) :=
    fun c hc h1 h2' => (mem_slice_iff p (by omega) hib).mpr ⟨c, hc, h1, h2', rfl⟩
  have hmemA2 : ∀ (c : ℕ) (hc : c < p.length), ib ≤ c ∨ c ≤ ia →
      p[c]'hc ∈ p.drop ib ++ p.take (ia + 1) := fun c hc h => by
    rcases h with h | h
    · exact List.mem_append_left _ (mem_drop_iff.mpr ⟨c, hc, h, rfl⟩)
    · exact List.mem_append_right _ (mem_take_iff.mpr ⟨c, hc, by omega, rfl⟩)
  have hkey1 : ∀ z, z ∈ (p.drop ia).take (ib - ia + 1) → z ∈ p.drop ib ++ p.take (ia + 1) →
      z = p[ia]'hia ∨ z = p[ib]'hib := by
    intro z hz1 hz2
    obtain ⟨c, hc, hc1, hc2, hce⟩ := (mem_slice_iff p (by omega) hib).mp hz1
    rcases List.mem_append.mp hz2 with h | h
    · obtain ⟨c', hc', hc'1, hc'e⟩ := mem_drop_iff.mp h
      have hcc : c = c' := by
        by_contra hne; exact hole_ne_of_ne_index hphole hc hc' hne (hce.trans hc'e.symm)
      exact Or.inr (hce.symm.trans (getElem_eq_of_index_eq p hc hib (by omega)))
    · obtain ⟨c', hc', hc'1, hc'e⟩ := mem_take_iff.mp h
      have hcc : c = c' := by
        by_contra hne; exact hole_ne_of_ne_index hphole hc hc' hne (hce.trans hc'e.symm)
      exact Or.inl (hce.symm.trans (getElem_eq_of_index_eq p hc hia (by omega)))
  refine completeEdgeSet_split (fun z hz => List.drop_subset _ _ (List.take_subset _ _ hz)) ?_ ?_ ?_
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact List.drop_subset _ _ h
    · exact List.take_subset _ _ h
  · intro u hu v hv huv
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hv
    have hrel := hole_adj_index hphole hm hm' huv
    by_cases hin : ia ≤ min m m' ∧ max m m' ≤ ib
    · exact Or.inl ⟨hmemA1 m hm (by omega) (by omega), hmemA1 m' hm' (by omega) (by omega)⟩
    · exact Or.inr ⟨hmemA2 m hm (by omega), hmemA2 m' hm' (by omega)⟩
  · intro u hu1 v hv1 hu2 hv2 huv
    rcases hkey1 u hu1 hu2 with h | h <;> rcases hkey1 v hv1 hv2 with h' | h' <;>
      rw [h, h'] at huv
    · exact G.irrefl huv
    · exact hnab huv
    · exact hnab huv.symm
    · exact G.irrefl huv

/-- If a hole has two nonadjacent `X`-complete vertices, it has an even number of `X`-complete
edges. -/
private theorem even_completeEdgeSet_of_nonadj_complete_pair [Finite V] {G : SimpleGraph V} (hG :
    IsBerge G)
    {X : Set V}
    {p : List V} (hphole : IsHoleList G p)
    (hfirst : ∀ (q : List V) (a b : V), (∃ k : ℕ, q <+: p.rotate k) → IsPathFrom G q a b →
        VertexComplete G a X → VertexComplete G b X →
        ((completeEdgeSet G X q).ncard % 2 = pathLength q % 2 ∨
          ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b))
    {ia ib : ℕ} (hia : ia < p.length) (hib : ib < p.length) (hlt : ia < ib)
    (hca : VertexComplete G (p[ia]'hia) X) (hcb : VertexComplete G (p[ib]'hib) X)
    (hnab : ¬ G.Adj (p[ia]'hia) (p[ib]'hib)) : Even (completeEdgeSet G X p).ncard := by
  have hL : 4 ≤ p.length := hphole.four_le_length
  have hnotsucc : ib ≠ ia + 1 := by rintro rfl; exact hnab (hole_adj_succ hphole hib)
  have hnotwrap : ¬ (ia = 0 ∧ ib = p.length - 1) := by
    rintro ⟨rfl, rfl⟩; exact hnab (hole_adj_wrap hphole).symm
  have h2 : ia + 2 ≤ ib := by omega
  have h4 : ib - ia + 2 ≤ p.length := by omega
  have hXfromOnly : (∀ w ∈ p, VertexComplete G w X → w = p[ia]'hia ∨ w = p[ib]'hib) →
      completeEdgeSet G X p = ∅ := fun honly =>
          completeEdgeSet_eq_empty fun u hu v hv huv hcuv => by
    rcases honly u hu hcuv.1 with hu' | hu' <;> rcases honly v hv hcuv.2 with hv' | hv' <;>
      rw [hu', hv'] at huv
    · exact G.irrefl huv
    · exact hnab huv
    · exact hnab huv.symm
    · exact G.irrefl huv
  have hA1path : IsPathList G ((p.drop ia).take (ib - ia + 1)) := by
    rw [← rotate_take_left p (by omega) (by omega)]
    exact isPathList_hole_take (isHoleList_rotate hphole ia) (by omega)
      (by rw [List.length_rotate]; omega)
  have hA2path : IsPathList G (p.drop ib ++ p.take (ia + 1)) := by
    rw [← rotate_take_right p (by omega) (by omega)]
    exact isPathList_hole_take (isHoleList_rotate hphole ib) (by omega)
      (by rw [List.length_rotate]; omega)
  have hA1from : IsPathFrom G ((p.drop ia).take (ib - ia + 1)) (p[ia]'hia) (p[ib]'hib) :=
    ⟨hA1path, head?_slice p (by omega) hib, getLast?_slice p (by omega) hib⟩
  have hA2from : IsPathFrom G (p.drop ib ++ p.take (ia + 1)) (p[ib]'hib) (p[ia]'hia) := by
    refine ⟨hA2path, ?_, ?_⟩
    · rw [List.head?_append, List.head?_drop, List.getElem?_eq_getElem hib]; rfl
    have hnenil : p.take (ia + 1) ≠ [] := fun hc => by
      have hz : (p.take (ia + 1)).length = 0 := by rw [hc]; rfl
      simp only [List.length_take] at hz; omega
    rw [List.getLast?_append_of_ne_nil _ hnenil, getLast?_take_eq_some (by omega) (by omega)]
    exact congrArg _ (getElem_eq_of_index_eq p (by omega) hia (by omega))
  have hpre1 : (p.drop ia).take (ib - ia + 1) <+: p.rotate ia := by
    rw [← rotate_take_left p (by omega) (by omega)]; exact List.take_prefix _ _
  have hpre2 : p.drop ib ++ p.take (ia + 1) <+: p.rotate ib := by
    rw [← rotate_take_right p (by omega) (by omega)]; exact List.take_prefix _ _
  have hsplit := completeEdgeSet_split_hole_at (X := X) hphole hia hib h2 hnab
  rcases hfirst _ _ _ ⟨ia, hpre1⟩ hA1from hca hcb with hp1 | honly
  · rcases hfirst _ _ _ ⟨ib, hpre2⟩ hA2from hcb hca with hp2 | honly
    · have hlen1 : ((p.drop ia).take (ib - ia + 1)).length = ib - ia + 1 :=
        length_slice p (by omega) hib
      have hlen2 : (p.drop ib ++ p.take (ia + 1)).length = (p.length - ib) + (ia + 1) := by
        simp only [List.length_append, List.length_drop, List.length_take]; omega
      rw [pathLength.eq_1, hlen1] at hp1
      rw [pathLength.eq_1, hlen2] at hp2
      have hevl : p.length % 2 = 0 := Nat.even_iff.mp (hG.even_of_isHoleList hphole)
      rw [Nat.even_iff]; omega
    · rw [hXfromOnly (fun w hw hcw => (honly w hw hcw).symm), Set.ncard_empty]; exact ⟨0, rfl⟩
  · rw [hXfromOnly honly, Set.ncard_empty]; exact ⟨0, rfl⟩

/-- If every pair of `X`-complete vertices on a hole is adjacent, then either there are no
`X`-complete edges or there are exactly two `X`-complete vertices and they are adjacent. -/
private theorem even_completeEdgeSet_or_unique_adj_pair_of_all_adj {G : SimpleGraph V}
    {X : Set V}
    {p : List V} (hphole : IsHoleList G p)
    (hna : ∀ (ia : ℕ) (hia : ia < p.length) (ib : ℕ) (hib : ib < p.length), ia < ib →
      VertexComplete G (p[ia]'hia) X → VertexComplete G (p[ib]'hib) X →
      G.Adj (p[ia]'hia) (p[ib]'hib)) :
    Even (completeEdgeSet G X p).ncard ∨
      ∃ a b : V, {w : V | w ∈ p ∧ VertexComplete G w X} = {a, b} ∧ a ≠ b ∧ G.Adj a b := by
  by_cases h2 : ∃ (ia : ℕ) (hia : ia < p.length) (ib : ℕ) (hib : ib < p.length), ia < ib ∧
      VertexComplete G (p[ia]'hia) X ∧ VertexComplete G (p[ib]'hib) X
  · obtain ⟨ia, hia, ib, hib, hlt, hca, hcb⟩ := h2
    right
    refine ⟨p[ia]'hia, p[ib]'hib, ?_, hole_ne_of_ne_index hphole hia hib (by omega),
      hna ia hia ib hib hlt hca hcb⟩
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hwp, hcw⟩
      by_contra hcon; push Not at hcon
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hwp
      have hcia : c ≠ ia := fun h => hcon.1 (getElem_eq_of_index_eq p hc hia h)
      have hcib : c ≠ ib := fun h => hcon.2 (getElem_eq_of_index_eq p hc hib h)
      have hadj : ∀ {r : ℕ} (hr : r < p.length), c ≠ r → VertexComplete G (p[r]'hr) X →
          G.Adj (p[r]'hr) (p[c]'hc) := fun {r} hr hcr hcrX => by
        rcases lt_or_gt_of_ne hcr with h | h
        · exact (hna c hc r hr h hcw hcrX).symm
        · exact hna r hr c hc h hcrX hcw
      exact hole_no_triangle hphole (List.getElem_mem hia) (List.getElem_mem hib)
        (List.getElem_mem hc) (hna ia hia ib hib hlt hca hcb) (hadj hia hcia hca)
        (hadj hib hcib hcb)
    · rintro (rfl | rfl)
      · exact ⟨List.getElem_mem hia, hca⟩
      · exact ⟨List.getElem_mem hib, hcb⟩
  · push Not at h2
    left
    have hemp : completeEdgeSet G X p = ∅ := completeEdgeSet_eq_empty fun u hu v hv huv hcuv => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hv
      have hmm : m ≠ m' := by rintro rfl; exact G.irrefl huv
      rcases lt_or_gt_of_ne hmm with h | h
      · exact h2 m hm m' hm' h hcuv.1 hcuv.2
      · exact h2 m' hm' m hm h hcuv.2 hcuv.1
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

/-- A hole in a Berge graph has either an even number of `X`-complete edges or exactly two
`X`-complete vertices that are adjacent. -/
private theorem even_completeEdgeSet_or_unique_adj_pair [Finite V] {G : SimpleGraph V} (hG :
    IsBerge G)
    {X : Set V}
    {p : List V} (hphole : IsHoleList G p)
    (hfirst : ∀ (q : List V) (a b : V), (∃ k : ℕ, q <+: p.rotate k) → IsPathFrom G q a b →
        VertexComplete G a X → VertexComplete G b X →
        ((completeEdgeSet G X q).ncard % 2 = pathLength q % 2 ∨
          ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b)) :
    (Even (completeEdgeSet G X p).ncard ∨
      ∃ a b : V, {w : V | w ∈ p ∧ VertexComplete G w X} = {a, b} ∧ a ≠ b ∧ G.Adj a b) := by
  by_cases hna : ∃ (ia : ℕ) (hia : ia < p.length) (ib : ℕ) (hib : ib < p.length), ia < ib ∧
      VertexComplete G (p[ia]'hia) X ∧ VertexComplete G (p[ib]'hib) X ∧
      ¬ G.Adj (p[ia]'hia) (p[ib]'hib)
  · obtain ⟨ia, hia, ib, hib, hlt, hca, hcb, hnab⟩ := hna
    exact Or.inl (even_completeEdgeSet_of_nonadj_complete_pair hG hphole hfirst hia hib hlt hca
        hcb hnab)
  · push Not at hna
    exact even_completeEdgeSet_or_unique_adj_pair_of_all_adj hphole hna

end Helpers

variable {V : Type*}
/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path or hole off `X`. For every
subpath `Q` of `P` from `a` to `b` with `a` and `b` `X`-complete, the number of `X`-complete edges
of `Q` has the same parity as the length of `Q`, or `a` and `b` are the only `X`-complete vertices
of `P`. Also, if `P` is a hole, then it has an even number of `X`-complete edges, or exactly two
`X`-complete vertices and they are adjacent. This is statement 2.3 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem completeEdge_parity [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : AnticonnectedSet G X) (p : List V)
    (hpX : ∀ w ∈ p, w ∉ X) :
    (∀ (q : List V) (a b : V),
        ((IsPathList G p ∧ q <:+: p) ∨ (IsHoleList G p ∧ ∃ k : ℕ, q <+: p.rotate k)) →
        IsPathFrom G q a b →
        VertexComplete G a X → VertexComplete G b X →
        ({e : Sym2 V | ∃ u ∈ q, ∃ v ∈ q, e = s(u, v) ∧ EdgeComplete G X u v}.ncard % 2
              = pathLength q % 2 ∨
          ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b)) ∧
    (IsHoleList G p →
      (Even {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard ∨
        ∃ a b : V, {w : V | w ∈ p ∧ VertexComplete G w X} = {a, b} ∧ a ≠ b ∧ G.Adj a b)) := by
  classical
  have hfirst : ∀ (q : List V) (a b : V),
      ((IsPathList G p ∧ q <:+: p) ∨ (IsHoleList G p ∧ ∃ k : ℕ, q <+: p.rotate k)) →
      IsPathFrom G q a b → VertexComplete G a X → VertexComplete G b X →
      ((completeEdgeSet G X q).ncard % 2 = pathLength q % 2 ∨
        ∀ w ∈ p, VertexComplete G w X → w = a ∨ w = b) := by
    intro q a b hsubq hqfrom hca hcb
    rcases hsubq with ⟨hppath, hinf⟩ | ⟨hphole, k, hpre⟩
    · exact key hG hX hpX q.length q a b le_rfl (fun w hw => hinf.subset hw)
        (path_infix_no_outside_nbr hppath hqfrom.1 hinf) hqfrom hca hcb
    · refine key hG hX hpX q.length q a b le_rfl (fun w hw => ?_) (fun v hv hvq w hw => ?_)
        hqfrom hca hcb
      · exact List.mem_rotate.mp (hpre.subset hw)
      · exact hole_prefix_no_outside_nbr (isHoleList_rotate hphole k) hqfrom.1 hpre
          v (List.mem_rotate.mpr hv) hvq w hw
  refine ⟨hfirst, ?_⟩
  intro hphole
  exact even_completeEdgeSet_or_unique_adj_pair hG hphole (fun q a b hpre hqfrom hca hcb =>
    hfirst q a b (Or.inr ⟨hphole, hpre⟩) hqfrom hca hcb)

end PaperLib.PerfectGraph
