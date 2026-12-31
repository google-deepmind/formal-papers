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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# An antipath across a path

Let `P-x-y-R` be a path in a Berge graph and let `x-q₁-⋯-qₙ-y` be an antipath, where `n ≥ 2` is odd
and each `qᵢ` has a neighbour in `P` and one in `R`. Then `x` and `y` lie in the middle of five
consecutive vertices of the path that have exactly three nonedges to the antipath.

In the complement, the sets of vertices of `P` and of `R` are anticonnected and complete to each
other. The result on such pairs of sets extends one end of the antipath through two vertices of `P`,
or the other end through two vertices of `R`. The second case is the first one for the reversed
path. In the first case the Roussel–Rubio lemma in the complement finds the next vertex of the five.

## Main results

* `antipath_across_path_split`: the nonedges between the antipath and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 3.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {P R q : List V} {x y c d : V}

/-- If a path is cut into three parts and the middle part is not empty, then the first part and the
last part are complete to each other in the complement. -/
private theorem isCompleteBetween_compl_of_append {L N M : List V}
    (h : IsPathList G (L ++ N ++ M)) (hN : N ≠ []) :
    Gᶜ.IsCompleteBetween {z | z ∈ L} {z | z ∈ M} := fun a ha b hb =>
  (G.compl_adj a b).mpr ⟨fun hab => List.disjoint_of_nodup_append h.nodup
    (List.mem_append_left N ha) (hab ▸ hb), h.not_adj_of_append hN ha hb⟩

/-- Let `P-x-y-R` be a path and let every vertex of `q` have a neighbour in `R`. Then, in the
complement, `x` is the only vertex among `x`, `y` and those of `q` that is complete to `R`. -/
private theorem vertexComplete_after_iff (hp : IsPathList G (P ++ x :: y :: R)) (hR0 : R ≠ [])
    (hR : ∀ z ∈ q, ∃ r ∈ R, G.Adj z r) :
    ∀ w ∈ x :: (q ++ [y]), (VertexComplete Gᶜ w {z | z ∈ R} ↔ w = x) := by
  refine fun w hw => ⟨fun hwR => ?_, ?_⟩
  · rcases mem_cons_append_singleton.mp hw with h | hwq | rfl
    · exact h
    · obtain ⟨r, hr, hwr⟩ := hR w hwq
      exact ((hwR r hr).2 hwr).elim
    · obtain ⟨r, R', rfl⟩ := List.exists_cons_of_ne_nil hR0
      have hwr : G.Adj w r := IsPathList.adj_of_append (L := P ++ [x]) (M := R') (by simpa using hp)
      exact ((hwR r List.mem_cons_self).2 hwr).elim
  · rintro rfl
    have hp' : IsPathList G ((P ++ [w]) ++ [y] ++ R) := by simpa using hp
    exact isCompleteBetween_compl_of_append hp' (by simp) (by simp)

/-- Let `P-x-y-R` be a path and `x-q-y` an antipath, where `q` goes from `c` to `d` and has odd
length at least three, and let every vertex of `q` have a neighbour in `R`. Suppose two adjacent
vertices `u, v` of `P` extend `x-q` to an antipath `u-x-q-v`. Then `v` is the last vertex of `P` and
`u` is the one before, because of their adjacencies. The Roussel–Rubio lemma for `u-x-q-v` in the
complement gives a leap, whose vertices are `y` and the first vertex `r` of `R`. So `u` and `r` are
complete to `q`, and `v` misses only `d`. -/
private theorem split_of_antipath_before [Finite V] (hG : IsBerge G) {u v : V}
    (hp : IsPathList G (P ++ x :: y :: R)) (hq : IsAntipathFrom G q c d) (h3 : 3 ≤ q.length)
    (hodd : Odd q.length) (hxq : IsAntipathFrom G (x :: q) x d)
    (hR : ∀ z ∈ q, ∃ r ∈ R, G.Adj z r) (hu : u ∈ P) (hv : v ∈ P) (huv : ¬ Gᶜ.Adj u v)
    (hW : IsPathList Gᶜ (u :: ((x :: q) ++ [v]))) :
    ∃ (P' : List V) (r : V) (R' : List V), P = P' ++ [u, v] ∧ R = r :: R' ∧
      ∀ z ∈ q, G.Adj u z ∧ G.Adj r z ∧ (¬ G.Adj v z ↔ z = d) := by
  have hW' : IsPathFrom Gᶜ (u :: ((x :: q) ++ [v])) u v :=
    ⟨hW, rfl, List.getLast?_concat (l := u :: x :: q)⟩
  have hxnq : x ∉ q := (List.nodup_cons.mp hxq.nodup).1
  have hxd : x ≠ d := fun h => hxnq (h ▸ hq.ends_mem.2)
  -- the neighbours of `u` and `v` on the antipath
  have hu' := hW'.adj_head_iff_of_cons_concat rfl
  have hv' := hW'.adj_last_iff_of_cons_concat hxq.getLast?_eq
  have hnd := hW.nodup
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨-, huq, hne⟩, ⟨-, hxv⟩, -, -, hqv⟩ := hnd
  -- so `P` ends with `u, v`
  obtain ⟨P₁, rfl⟩ := hp.exists_eq_concat_of_adj hv (adj_of_not_compl_adj (Ne.symm hxv)
    fun h => hxd ((hv' x List.mem_cons_self).mp h))
  obtain ⟨P', rfl⟩ := IsPathList.exists_eq_concat_of_adj (L := P₁) (x := v) (M := x :: y :: R)
    (by simpa using hp) ((List.mem_append.mp hu).resolve_right (by simpa using hne))
    (adj_of_not_compl_adj hne huv)
  -- the leap in the complement
  have hp₁ : IsPathList G ((P' ++ [u] ++ [v]) ++ [x] ++ y :: R) := by simpa using hp
  have hcomp := isCompleteBetween_compl_of_append hp₁ (by simp)
  have hint : ∀ w ∈ interior (u :: ((x :: q) ++ [v])), ¬ VertexComplete Gᶜ w {z | z ∈ y :: R} := by
    intro w hw hwT
    rw [interior_cons_append_singleton] at hw
    rcases List.mem_cons.mp hw with rfl | hwq
    · exact (hwT y List.mem_cons_self).2 hp.adj_of_append
    · obtain ⟨r, hr, hwr⟩ := hR w hwq
      exact (hwT r (List.mem_cons_of_mem y hr)).2 hwr
  have hlen : pathLength (u :: ((x :: q) ++ [v])) = q.length + 2 := by
    rw [pathLength_cons_append_singleton, List.length_cons]
  obtain ⟨a, ha, b, hb, hleap⟩ := exists_leap_of_long_odd_path hG.compl hW'
    (by rw [hlen]; exact hodd.add_even even_two) (by omega)
    (IsPathList.connectedSet_setOf_mem
      (hp₁.of_infix (List.suffix_append _ _).isInfix (by simp))).anticonnectedSet_compl
    hint (hcomp (by simp)) (hcomp (by simp))
  obtain ⟨haq, hbq⟩ := hleap.adj_iff_of_cons_concat hxq
  obtain ⟨haW, hbW⟩ := hleap.notMem
  simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at haW hbW
  obtain ⟨-, -, haP, -⟩ := haW
  -- one of its vertices is `y`, and the other one is the first vertex of `R`
  obtain ⟨M, hM⟩ := hp.exists_eq_cons_of_adj hb (adj_of_not_compl_adj hbW.2.1
    fun h => hxd ((hbq x List.mem_cons_self).mp h)).symm
  obtain rfl : y = b := (List.cons.inj hM).1
  obtain ⟨R', rfl⟩ := IsPathList.exists_eq_cons_of_adj (L := P' ++ [u] ++ [v] ++ [x]) (x := y)
    (by simpa using hp) ((List.mem_cons.mp ha).resolve_left hleap.ne)
    (adj_of_not_compl_adj hleap.ne hleap.not_adj).symm
  refine ⟨P', a, R', by simp, rfl, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact adj_of_not_compl_adj (fun h => huq (h ▸ hz)) fun h =>
      hxnq ((hu' z (List.mem_cons_of_mem x hz)).mp h ▸ hz)
  · exact adj_of_not_compl_adj (fun h => haP (h ▸ hz)) fun h =>
      hxnq ((haq z (List.mem_cons_of_mem x hz)).mp h ▸ hz)
  · rw [← hv' z (List.mem_cons_of_mem x hz), SimpleGraph.compl_adj]
    exact (and_iff_right fun h => hqv z hz v rfl h.symm).symm

/-- Let `P-x-y-R` be a path in a Berge graph. Let `q₁-⋯-qₙ` be an antipath with an odd number
`n ≥ 2` of vertices, on which `x` misses only `q₁` and `y` misses only `qₙ`. So `x-q₁-⋯-qₙ-y` is an
antipath. Assume that every `qᵢ` has a neighbour in `P` and one in `R`. Then one of two things
happens. Either the last two vertices of `P` are `p₂` and `p₁`, where `p₂` and the first vertex of
`R` are complete to the antipath and `p₁` misses only `qₙ`. Or the first two vertices of `R` are
`r₁` and `r₂`, where `r₂` and the last vertex of `P` are complete to the antipath and `r₁` misses
only `q₁`. This is statement 3.2 of Chudnovsky, Robertson, Seymour and Thomas (2006), with the path
`p₁-⋯-p_m` written as `P-x-y-R` for `x = p_s` and `y = p_{s+1}`. -/
theorem antipath_across_path_split [Finite V] (hG : IsBerge G) {q₁ qn : V}
    (hp : IsPathList G (P ++ x :: y :: R)) (hq : IsAntipathFrom G q q₁ qn) (hne : q₁ ≠ qn)
    (hodd : Odd q.length) (hxq₁ : x ≠ q₁) (hyqn : y ≠ qn) (hx : ∀ z ∈ q, (¬ G.Adj x z ↔ z = q₁))
    (hy : ∀ z ∈ q, (¬ G.Adj y z ↔ z = qn)) (hP : ∀ z ∈ q, ∃ p ∈ P, G.Adj z p)
    (hR : ∀ z ∈ q, ∃ r ∈ R, G.Adj z r) :
    (∃ (P' : List V) (p₂ p₁ r : V) (R' : List V), P = P' ++ [p₂, p₁] ∧ R = r :: R' ∧
        ∀ z ∈ q, G.Adj p₂ z ∧ G.Adj r z ∧ (¬ G.Adj p₁ z ↔ z = qn)) ∨
      ∃ (P' : List V) (p r₁ r₂ : V) (R' : List V), P = P' ++ [p] ∧ R = r₁ :: r₂ :: R' ∧
        ∀ z ∈ q, G.Adj p z ∧ G.Adj r₂ z ∧ (¬ G.Adj r₁ z ↔ z = q₁) := by
  obtain ⟨hq₁, hqn⟩ := hq.ends_mem
  have h3 : 3 ≤ q.length := by
    have := hq.two_le_length_of_ends_ne hne
    obtain ⟨k, hk⟩ := hodd
    omega
  have hP0 : P ≠ [] := by rintro rfl; simpa using hP q₁ hq₁
  have hR0 : R ≠ [] := by rintro rfl; simpa using hR q₁ hq₁
  have hxy : G.Adj x y := hp.adj_of_append
  have hyq : y ∉ q := fun h => hyqn ((hy y h).mp G.irrefl)
  have hxq : x ∉ q := fun h => hxq₁ ((hx x h).mp G.irrefl)
  have hxQ : IsAntipathFrom G (x :: q) x qn := hq.cons hxq₁ hx
  have hyQ : IsAntipathFrom G (y :: q.reverse) y q₁ :=
    hq.reverse.cons hyqn fun z hz => hy z (List.mem_reverse.mp hz)
  have hQ : IsAntipathFrom G (x :: (q ++ [y])) x y :=
    hxQ.concat hyqn fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact iff_of_false (not_not_intro hxy.symm) fun h => hxq (h ▸ hqn)
      · exact hy z hz
  have hp' : IsPathList G (R.reverse ++ y :: x :: P.reverse) := by simpa using hp.reverse
  have hright := vertexComplete_after_iff hp hR0 hR
  have hleft := vertexComplete_after_iff (q := q.reverse) hp' (by simpa using hP0)
    (by simpa using hP)
  have hRP := isCompleteBetween_compl_of_append (L := P) (N := [x, y]) (M := R)
    (by simpa using hp) (by simp)
  have hlen : pathLength (x :: (q ++ [y])) = q.length + 1 := pathLength_cons_append_singleton _ _ _
  rcases (paths_or_antipaths_of_complete_pair hG.compl
    (IsPathList.connectedSet_setOf_mem
      (hp.of_infix ⟨P ++ [x, y], [], by simp⟩ hR0)).anticonnectedSet_compl
    (IsPathList.connectedSet_setOf_mem
      (hp.of_infix ⟨[], x :: y :: R, by simp⟩ hP0)).anticonnectedSet_compl
    hRP.symm hQ (by rw [hlen]; exact hodd.add_one) (by omega) hright (fun w hw => by
      simpa using hleft w (by simpa [or_comm, or_left_comm, or_assoc] using hw))).1 with
    ⟨-, v, hv, u, hu, huv, hW⟩ | ⟨-, u, hu, v, hv, huv, hW⟩ | ⟨h2, -⟩
  · -- the reversed path and the reversed antipath
    obtain ⟨R', p, P', hR', hP', h⟩ := split_of_antipath_before hG hp' hq.reverse
      (by rwa [List.length_reverse]) (by rwa [List.length_reverse]) hyQ (by simpa using hP)
      (List.mem_reverse.mpr hu) (List.mem_reverse.mpr hv) (fun h => huv h.symm)
      (by simpa using hW.reverse)
    exact Or.inr ⟨P'.reverse, p, v, u, R'.reverse, by simpa using congrArg List.reverse hP',
      by simpa using congrArg List.reverse hR', fun z hz =>
        have h := h z (List.mem_reverse.mpr hz)
        ⟨h.2.1, h.1, h.2.2⟩⟩
  · obtain ⟨P', r, R', hP', hR', h⟩ := split_of_antipath_before hG hp hq h3 hodd hxQ hR hu hv huv
      (by simpa only [← List.cons_append, List.dropLast_concat] using hW)
    exact Or.inl ⟨P', u, v, r, R', hP', hR', h⟩
  · omega

end PaperLib.PerfectGraph
