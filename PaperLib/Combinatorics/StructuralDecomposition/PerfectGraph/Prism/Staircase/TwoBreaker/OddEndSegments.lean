/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The end segments of the banister are odd

Let `s` be the first vertex of a path complete to `Q`. A `Q`-complete vertex that sees only the
first vertex, and another that misses the segment before `s`, show that the segment up to `s` is
odd, by the attachment parity lemma. The same holds for the segment after the last `Q`-complete
vertex.

## Main results

* `odd_prefix_of_first_complete`: the segment up to `s` is odd
* `odd_suffix_of_last_complete`: the segment after `t` is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge, `Q` anticonnected, and `R` an induced path. Let `i > 0` be the first index
where `R` has a `Q`-complete vertex, and let no vertex of `R` lie in `Q`. Suppose `a` off `R` is
`Q`-complete and sees only the first vertex of `R`, and `b` is `Q`-complete with no neighbour among
the vertices before index `i`. Then `i` is odd. -/
theorem odd_prefix_of_first_complete [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (Q : Set V)
    (hQ : AnticonnectedSet G Q)
    (R : List V) (hR : IsPathList G R)
    (i : ℕ) (hi : i < R.length) (hi0 : 0 < i)
    (hcomp : VertexComplete G (R[i]'hi) Q)
    (hmin : ∀ (k : ℕ) (hk : k < R.length), k < i → ¬ VertexComplete G (R[k]'hk) Q)
    (hRQ : ∀ w ∈ R, w ∉ Q)
    (a : V) (haR : a ∉ R) (haQ : VertexComplete G a Q)
    (hadj : ∀ (k : ℕ) (hk : k < R.length), (G.Adj a (R[k]'hk) ↔ k = 0))
    (b : V) (hbQ : VertexComplete G b Q)
    (hbanti : ∀ (k : ℕ) (hk : k < R.length), k < i → ¬ G.Adj b (R[k]'hk)) :
    Odd i := by
  have := Fintype.ofFinite V
  classical
  have h0len : 0 < R.length := by omega
  -- the initial stretch `a₀`-`S`-`s` of `R`
  set S : List V := (R.drop 0).take (i - 0 + 1) with hSdef
  have hSlen : S.length = i - 0 + 1 := length_slice R (by omega) hi
  have hSmem : ∀ x ∈ S, ∃ (k : ℕ) (hk : k < R.length), k ≤ i ∧ (R[k]'hk) = x := by
    intro x hx
    obtain ⟨k, hk, -, hki, hkx⟩ := (mem_slice_iff R (by omega) hi).mp hx
    exact ⟨k, hk, hki, hkx⟩
  have hSsub : ∀ x ∈ S, x ∈ R := by
    intro x hx
    obtain ⟨k, hk, -, rfl⟩ := hSmem x hx
    exact List.getElem_mem hk
  have hSfrom : IsPathFrom G S (R[0]'h0len) (R[i]'hi) :=
    isPathFrom_slice hR hi0 hi
  -- the path `a`-`a₀`-`S`-`s`
  have haS : a ∉ S := fun h => haR (hSsub a h)
  have hadjS : ∀ y ∈ S, (G.Adj a y ↔ y = (R[0]'h0len)) := by
    intro y hy
    obtain ⟨k, hk, -, rfl⟩ := hSmem y hy
    rw [hadj k hk]
    constructor
    · rintro rfl; rfl
    · intro h
      by_contra hk0
      exact path_ne_of_ne_index hR hk h0len hk0 h
  set P : List V := a :: S with hPdef
  have hPfrom : IsPathFrom G P a (R[i]'hi) :=
    isPathFrom_cons_of_unique_adj hSfrom haS hadjS
  have hPlen : pathLength P = i + 1 := by
    rw [hPdef, pathLength_cons, hSlen]
    omega
  -- every vertex of `P` lies outside `Q`
  have hanQ : a ∉ Q := fun h => G.irrefl (haQ a h)
  have hPQ : ∀ w ∈ P, w ∉ Q := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hanQ
    · exact hRQ w (hSsub w hw)
  -- the `Q`-complete vertices of `P` are exactly its two ends
  have hPcomplete : ∀ w ∈ P, VertexComplete G w Q → w = a ∨ w = (R[i]'hi) := by
    intro w hw hwQ
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl rfl
    · obtain ⟨k, hk, hki, rfl⟩ := hSmem w hw
      refine Or.inr ?_
      rcases lt_or_eq_of_le hki with hlt | rfl
      · exact absurd hwQ (hmin k hk hlt)
      · rfl
  have hnoedge : ¬ ∃ u ∈ P, ∃ v ∈ P, EdgeComplete G Q u v := by
    rintro ⟨u, hu, v, hv, hadjuv, huQ, hvQ⟩
    have hai : ¬ G.Adj a (R[i]'hi) := by
      rw [hadj i hi]
      omega
    rcases hPcomplete u hu huQ with rfl | rfl <;> rcases hPcomplete v hv hvQ with rfl | rfl
    · exact G.irrefl hadjuv
    · exact hai hadjuv
    · exact hai hadjuv.symm
    · exact G.irrefl hadjuv
  by_contra hodd
  have hoddP : Odd (pathLength P) := by
    rw [hPlen]
    rcases Nat.even_or_odd i with he | ho
    · exact Even.add_one he
    · exact absurd ho hodd
  obtain ⟨w, hwint, hbw⟩ :=
    exists_interior_adj_of_vertexComplete G hG Q hQ P a (R[i]'hi) hPfrom hPQ hoddP haQ
        hcomp
      hnoedge b hbQ
  rw [mem_interior_iff_of_pathFrom hPfrom] at hwint
  obtain ⟨hwP, hwa, hws⟩ := hwint
  rcases List.mem_cons.mp hwP with rfl | hwS
  · exact hwa rfl
  · obtain ⟨k, hk, hki, rfl⟩ := hSmem w hwS
    have hklt : k < i := by
      rcases lt_or_eq_of_le hki with h | rfl
      · exact h
      · exact absurd rfl hws
    exact hbanti k hk hklt hbw

/-- The same as `odd_prefix_of_first_complete` read from the other end. If `i` is the last index
where `R` has a `Q`-complete vertex, `a` is `Q`-complete and sees only the last vertex of `R`, and
`b` is `Q`-complete with no neighbour after index `i`, then `R.length - 1 - i` is odd. -/
theorem odd_suffix_of_last_complete [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (Q : Set V)
    (hQ : AnticonnectedSet G Q)
    (R : List V) (hR : IsPathList G R)
    (i : ℕ) (hi : i < R.length) (hilast : i < R.length - 1)
    (hcomp : VertexComplete G (R[i]'hi) Q)
    (hmax : ∀ (k : ℕ) (hk : k < R.length), i < k → ¬ VertexComplete G (R[k]'hk) Q)
    (hRQ : ∀ w ∈ R, w ∉ Q)
    (a : V) (haR : a ∉ R) (haQ : VertexComplete G a Q)
    (hadj : ∀ (k : ℕ) (hk : k < R.length), (G.Adj a (R[k]'hk) ↔ k = R.length - 1))
    (b : V) (hbQ : VertexComplete G b Q)
    (hbanti : ∀ (k : ℕ) (hk : k < R.length), i < k → ¬ G.Adj b (R[k]'hk)) :
    Odd (R.length - 1 - i) := by
  have := Fintype.ofFinite V
  classical
  have hrevlen : R.reverse.length = R.length := List.length_reverse
  have hrev : ∀ (k : ℕ) (hk : k < R.reverse.length),
      (R.reverse[k]'hk) = R[R.length - 1 - k]'(by rw [hrevlen] at hk; omega) :=
    fun k hk => List.getElem_reverse hk
  have hi' : R.length - 1 - i < R.reverse.length := by rw [hrevlen]; omega
  refine odd_prefix_of_first_complete G hG Q hQ R.reverse
    (isPathList_reverse hR) (R.length - 1 - i) hi' (by omega) ?_ ?_ ?_ a ?_ haQ ?_
    b hbQ ?_
  · rw [hrev _ hi']
    have : R.length - 1 - (R.length - 1 - i) = i := by omega
    simpa [this] using hcomp
  · intro k hk hklt
    rw [hrev k hk]
    exact hmax _ _ (by rw [hrevlen] at hk; omega)
  · intro w hw
    exact hRQ w (List.mem_reverse.mp hw)
  · exact fun h => haR (List.mem_reverse.mp h)
  · intro k hk
    rw [hrev k hk, hadj _ (by rw [hrevlen] at hk; omega)]
    rw [hrevlen] at hk
    omega
  · intro k hk hklt
    rw [hrev k hk]
    exact hbanti _ _ (by rw [hrevlen] at hk; omega)

end PaperLib.PerfectGraph
