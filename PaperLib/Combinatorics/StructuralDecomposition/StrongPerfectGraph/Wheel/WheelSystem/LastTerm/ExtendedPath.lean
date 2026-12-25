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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import Mathlib.Tactic.TypeStar

/-!
# Extended paths

In the situation of the last-term theorem, let `d-f-⋯-l` be an attaching path such that some term is
adjacent to neither `d` nor `f`. If needed, we continue the path from `l` inside `A` until every
term has a neighbour on it. An extended path is the shortest initial part `d-f-⋯-e` of the resulting
path that contains a neighbour of every term. Then some term `s` has `e` as its only neighbour on
`d-f-⋯-e`.

## Main definitions

* `IsExtendedPath`: extended paths

## Main results

* `IsAttachingPath.exists_isExtendedPath`: an extended path exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l e s : V} {p q : List V}

/-- Let `p` be an attaching path that starts at `f`. The path `q` from `f` to `e ≠ f` is an extended
path. It is an initial part of `p`, or `p` is an initial part of `q` and the new vertices are in
`A`. On `q` the term `s` is adjacent only to `e`, and `s` is not adjacent to `d`. Every term has a
neighbour on `d-f-⋯-e`. -/
structure IsExtendedPath (G : SimpleGraph V) (X A : Set V) (c d : V) (p q : List V) (f e s : V) :
    Prop where
  /-- The list `q` is a path from `f` to `e`. -/
  isPathFrom : IsPathFrom G q f e
  /-- The path has at least two vertices. -/
  ne : f ≠ e
  /-- One of the two paths is an initial part of the other. -/
  isPrefix : q <+: p ∨ p <+: q
  /-- The vertices of `q` outside `p` are in `A`. -/
  mem : ∀ v ∈ q, v ∈ A ∪ {v | v ∈ p}
  /-- The vertex `f` is the only neighbour of `d` on `q`. -/
  adj_iff : ∀ v ∈ q, (G.Adj d v ↔ v = f)
  /-- The vertex `s` is a term. -/
  term_mem : s ∈ X ∪ {c}
  /-- The term `s` is not adjacent to `d`. -/
  not_adj_last : ¬ G.Adj s d
  /-- The vertex `e` is the only neighbour of `s` on `q`. -/
  term_adj_iff : ∀ v ∈ q, (G.Adj s v ↔ v = e)
  /-- Every term has a neighbour on `d-f-⋯-e`. -/
  exists_adj : ∀ v ∈ X ∪ {c}, G.Adj v d ∨ ∃ w ∈ q, G.Adj v w

/-- In the path graph `0-1-2-3`, let `1` be an attaching path for `0` and the set `{2}`, and let `3`
be the only term. Then `1-2` is an extended path, because `2` is the only neighbour of `3`. -/
example : IsExtendedPath (SimpleGraph.pathGraph 4) {3} {2} 3 0 [1] [1, 2] 1 2 3 where
  isPathFrom := isPathFrom_pair (by simp [SimpleGraph.pathGraph_adj])
  ne := by decide
  isPrefix := Or.inr (by simp)
  mem := by simp
  adj_iff := by simp [SimpleGraph.pathGraph_adj]
  term_mem := by simp
  not_adj_last := by simp [SimpleGraph.pathGraph_adj]
  term_adj_iff := by simp [SimpleGraph.pathGraph_adj]
  exists_adj := by simp [SimpleGraph.pathGraph_adj]

namespace IsExtendedPath

/-- The first vertex is on the path. -/
theorem first_mem (hq : IsExtendedPath G X A c d p q f e s) : f ∈ q :=
  hq.isPathFrom.ends_mem.1

/-- The last vertex is on the path. -/
theorem last_mem (hq : IsExtendedPath G X A c d p q f e s) : e ∈ q :=
  hq.isPathFrom.ends_mem.2

/-- The first vertex is adjacent to `d`. -/
theorem adj_first (hq : IsExtendedPath G X A c d p q f e s) : G.Adj d f :=
  (hq.adj_iff f hq.first_mem).mpr rfl

/-- The last vertex is adjacent to `s`. -/
theorem adj_last (hq : IsExtendedPath G X A c d p q f e s) : G.Adj s e :=
  (hq.term_adj_iff e hq.last_mem).mpr rfl

/-- The path `q` is contained in `B`. -/
theorem mem_right (hq : IsExtendedPath G X A c d p q f e s) (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) {v : V} (hv : v ∈ q) : v ∈ B :=
  hp.union_subset h (hq.mem v hv)

/-- The term `s` is adjacent to neither `d` nor `f`. -/
theorem exists_not_adj (hq : IsExtendedPath G X A c d p q f e s) :
    ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f :=
  ⟨s, hq.term_mem, hq.not_adj_last, fun hsf => hq.ne ((hq.term_adj_iff f hq.first_mem).mp hsf)⟩

end IsExtendedPath

/-- Let `d-f-⋯-l` be an attaching path. Then some path from `d` starts with it, continues inside
`A`, and has a neighbour of every term. The vertex `l` is adjacent to all terms in `X`. If `c` has
no neighbour on `d-f-⋯-l`, then a path from `d` to `c` through `A` and the attaching path runs along
the attaching path first, and its internal vertices are the extension. -/
private theorem IsAttachingPath.exists_covering_path (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) :
    ∃ q, p <+: q ∧ IsPathList G (d :: q) ∧ (∀ v ∈ q, v ∈ A ∪ {v | v ∈ p}) ∧
      ∀ v ∈ X ∪ {c}, G.Adj v d ∨ ∃ w ∈ q, G.Adj v w := by
  suffices hs : ∃ q, p <+: q ∧ IsPathList G (d :: q) ∧ (∀ v ∈ q, v ∈ A ∪ {v | v ∈ p}) ∧
      ∃ w ∈ d :: q, G.Adj c w by
    obtain ⟨q, hpq, hq, hqD, w, hw, hcw⟩ := hs
    refine ⟨q, hpq, hq, hqD, fun v hv => hv.elim (fun hv => ?_) fun hvc => ?_⟩
    · exact Or.inr ⟨l, hpq.subset hp.last_mem, (hp.vertexComplete_last h v hv).symm⟩
    · obtain rfl : v = c := hvc
      exact (List.mem_cons.mp hw).imp (fun hwd => by rwa [hwd] at hcw) fun hw => ⟨w, hw, hcw⟩
  by_cases hcp : ∃ w ∈ d :: p, G.Adj c w
  · exact ⟨p, List.prefix_rfl, (hp.isPathFrom_cons h).isPathList, fun v hv => Or.inr hv, hcp⟩
  push Not at hcp
  have hcm : c ∉ d :: p := fun hm => (List.mem_cons.mp hm).elim (h.last_ne (Or.inr rfl)).symm
    fun hm => h.term_notMem (Or.inr rfl) (hp.mem c hm)
  obtain ⟨L, hL, hLD⟩ := (hp.connectedSet h).exists_path_interior_in
    ⟨f, Or.inr hp.first_mem, hp.adj_first⟩
    ((h.exists_adj_term c (Or.inr rfl)).imp fun a ha => ⟨Or.inl ha.1, ha.2⟩)
  obtain ⟨I, rfl⟩ : ∃ I, L = d :: (I ++ [c]) :=
    ⟨_, hL.eq_cons_interior_append (h.last_ne (Or.inr rfl))⟩
  rw [interior_cons_append_singleton] at hLD
  have hpre : d :: p <+: d :: (I ++ [c]) := hp.cons_isPrefix h List.prefix_rfl hp.isPathFrom hL
    (h.last_ne (Or.inr rfl)).symm (fun hcp => (hcm (List.mem_cons_of_mem d hcp)).elim)
    fun v hv hvd => by
      rcases mem_cons_append_singleton.mp hv with hv | hv | rfl
      exacts [(hvd hv).elim, (hLD v hv).imp_right Or.inl, Or.inr (Or.inr fun u hu _ => hcp u hu)]
  have hpI : p <+: I := (List.prefix_concat_iff.mp (List.cons_prefix_cons.mp hpre).2).resolve_left
    fun he => hcm (by simp [he])
  exact ⟨I, hpI, hL.isPathList.of_infix ⟨[], [c], by simp⟩ (by simp), hLD,
    IsPathList.exists_adj_of_append (L := d :: I) (M := []) (by simpa using hL.isPathList)
      (by simp)⟩

/-- If a list has a property that the empty list does not have, then some initial part `l ++ [a]` of
it has the property while `l` does not. -/
private theorem exists_concat_isPrefix {Q : List V → Prop} (hnil : ¬ Q []) :
    ∀ L : List V, Q L → ∃ l a, l ++ [a] <+: L ∧ Q (l ++ [a]) ∧ ¬ Q l := fun L => by
  induction L using List.reverseRecOn with
  | nil => exact fun hQ => (hnil hQ).elim
  | append_singleton L a ih =>
    intro hQ
    by_cases hL : Q L
    · obtain ⟨l, b, hl, hlb⟩ := ih hL
      exact ⟨l, b, hl.trans (List.prefix_append L [a]), hlb⟩
    · exact ⟨L, a, List.prefix_rfl, hQ, hL⟩

/-- Let `d-f-⋯-l` be an attaching path, and suppose some term is adjacent to neither `d` nor `f`.
Then there is an extended path. -/
theorem IsAttachingPath.exists_isExtendedPath (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hs : ∃ s ∈ X ∪ {c}, ¬ G.Adj s d ∧ ¬ G.Adj s f) :
    ∃ q e s, IsExtendedPath G X A c d p q f e s := by
  obtain ⟨s₀, hs₀, hsd, hsf⟩ := hs
  obtain ⟨L, hpL, hL, hLD, hLX⟩ := hp.exists_covering_path h
  obtain ⟨q, e, hqL, hqX, hno⟩ := exists_concat_isPrefix
    (Q := fun q => ∀ v ∈ X ∪ {c}, G.Adj v d ∨ ∃ w ∈ q, G.Adj v w)
    (fun hQ => by simpa [hsd] using hQ s₀ hs₀) L hLX
  push Not at hno
  obtain ⟨s, hs, hsd', hsq⟩ := hno
  -- The vertex `f` is the only neighbour of `d` on the long path, so `q` starts at `f`.
  have hdq : IsPathFrom G (d :: (q ++ [e])) d e :=
    ⟨hL.of_infix (List.cons_prefix_cons.mpr ⟨rfl, hqL⟩).isInfix (List.cons_ne_nil _ _),
      rfl, List.getLast?_concat (l := d :: q)⟩
  obtain ⟨f', hqf, -, hadj⟩ := hdq.exists_of_cons (by simp)
  obtain rfl : f = f' := by
    obtain ⟨M, rfl⟩ := List.head?_eq_some_iff.mp hp.isPathFrom.head?_eq
    obtain ⟨N, rfl⟩ := hpL
    obtain ⟨K, hK⟩ := List.head?_eq_some_iff.mp hqf.head?_eq
    rw [hK, List.cons_append, List.cons_prefix_cons] at hqL
    exact hqL.1.symm
  have hse : G.Adj s e := by
    obtain ⟨w, hw, hsw⟩ := (hqX s hs).resolve_left hsd'
    rcases List.mem_append.mp hw with hw | hw
    · exact (hsq w hw hsw).elim
    · exact List.mem_singleton.mp hw ▸ hsw
  refine ⟨q ++ [e], e, s, hqf, ?_, List.prefix_or_prefix_of_prefix hqL hpL,
    fun v hv => hLD v (hqL.subset hv), hadj, hs, hsd', fun v hv => ⟨fun hsv => ?_, ?_⟩, hqX⟩
  · rintro rfl
    rw [hqf.eq_singleton_of_self] at hqX
    simpa [hsd, hsf] using hqX s₀ hs₀
  · exact List.mem_singleton.mp ((List.mem_append.mp hv).resolve_left fun hv => hsq v hv hsv)
  · rintro rfl
    exact hse

end PaperLib.PerfectGraph
