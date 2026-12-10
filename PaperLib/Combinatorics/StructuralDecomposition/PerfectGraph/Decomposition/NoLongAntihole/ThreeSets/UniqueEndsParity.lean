/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleArc
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Paths between two complete vertices

Let `G` be in `F₁₁`, and let `X, Y` be disjoint, nonempty, anticonnected sets that are complete to
each other. This file shows that a path whose first vertex is its only `X`-complete vertex and whose
last vertex is its only `Y`-complete vertex has an even number of vertices. If the number were odd,
the result on even paths with complete ends would make the path have length two, and give two
antipaths with interiors in `X` and in `Y`. These antipaths close into an antihole of length more
than four, which is impossible in `F₁₁`. The file also shows that deleting the last vertex of a path
leaves a path.

## Main results

* `exists_isPathFrom_dropLast`: deleting the last vertex of a path
* `even_length_of_unique_ends`: the parity of the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-- Deleting the last vertex of a path `R` from `a` to `b` with at least two vertices leaves a path
`D` from `a` to the second-to-last vertex of `R`. The path `D` has one vertex fewer, and its
vertices are exactly the entries of `R` at positions up to `R.length - 2`. -/
theorem exists_isPathFrom_dropLast {K : SimpleGraph V} {R : List V} {a b : V}
    (hR : IsPathFrom K R a b) (h2 : 2 ≤ R.length) :
    ∃ D : List V, IsPathFrom K D a (R[R.length - 2]'(by omega)) ∧
      D.length = R.length - 1 ∧
      (∀ y, y ∈ D ↔ ∃ (k : ℕ) (hk : k < R.length), k ≤ R.length - 2 ∧ R[k]'hk = y) := by
  have hpos : 0 < R.length := by omega
  have hm : R.length - 2 < R.length := by omega
  have hR0 : R[0]'hpos = a := getElem_zero_of_head? hR.2.1 hpos
  rcases (show R.length = 2 ∨ 3 ≤ R.length by omega) with h2' | h3
  · -- a two-vertex path truncates to the singleton `[a]`
    have hae : R[R.length - 2]'hm = a := by rw [← hR0]; exact gidx R (by omega) hm hpos
    refine ⟨[a], ⟨isPathList_singleton K a, rfl, ?_⟩, by rw [List.length_singleton]; omega, ?_⟩
    · simp [hae]
    · intro y
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, hpos, by omega, hR0⟩
      · rintro ⟨k, hk, hkm, hky⟩
        rw [← hky, ← hR0]
        exact gidx R (by omega) hk hpos
  · have h0m : 0 < R.length - 2 := by omega
    refine ⟨(R.drop 0).take (R.length - 2 - 0 + 1), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact isPathList_slice hR.1 h0m hm
    · rw [head?_slice R (le_of_lt h0m) hm]
      exact congrArg some hR0
    · exact getLast?_slice R (le_of_lt h0m) hm
    · rw [length_slice R (le_of_lt h0m) hm]; omega
    · intro y
      rw [mem_slice_iff R (le_of_lt h0m) hm]
      constructor
      · rintro ⟨k, hk, -, hkm, hky⟩; exact ⟨k, hk, hkm, hky⟩
      · rintro ⟨k, hk, hkm, hky⟩; exact ⟨k, hk, Nat.zero_le _, hkm, hky⟩

/-- Gluing an antipath `Q` from `c` to `pₙ` (interior in `X`) with `R` minus its last vertex `c`
(from `p₁` to `c`, interior in `Y`) produces an antihole of length at least five, contradicting
`InF11`. -/
private theorem false_of_two_antipaths_on_three_path {G : SimpleGraph V} (hG : InF11 G)
    {X Y : Set V} (hXY : Disjoint X Y) (hcompl : G.IsCompleteBetween X Y)
    {p₁ c pₙ : V} (hne : p₁ ≠ pₙ) (hne₁c : p₁ ≠ c) (hnadj : ¬ G.Adj p₁ pₙ)
    (hp₁X : VertexComplete G p₁ X) (hpnY : VertexComplete G pₙ Y)
    (hp₁notX : p₁ ∉ X) (hpnnotY : pₙ ∉ Y) (hcnotY : c ∉ Y)
    {Q R : List V} (hQ' : IsPathFrom Gᶜ Q c pₙ) (hR' : IsPathFrom Gᶜ R p₁ c)
    (hQ3 : 3 ≤ Q.length) (hR3 : 3 ≤ R.length)
    (hQint : ∀ w ∈ interior Q, w ∈ X) (hRint : ∀ w ∈ interior R, w ∈ Y) : False := by
  have hQnd : Q.Nodup := path_nodup hQ'.isPathList
  have hRnd : R.Nodup := path_nodup hR'.isPathList
  have hQpos : 0 < Q.length := by omega
  have hRpos : 0 < R.length := by omega
  have hQ0 : Q[0]'hQpos = c := getElem_zero_of_head? hQ'.head?_eq hQpos
  have hQl : Q[Q.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hQ'.getLast?_eq hQpos
  have hR0 : R[0]'hRpos = p₁ := getElem_zero_of_head? hR'.head?_eq hRpos
  have hRl : R[R.length - 1]'(by omega) = c := getElem_last_of_getLast? hR'.getLast?_eq hRpos
  obtain ⟨D, hD, hDlen, hDmem⟩ := exists_isPathFrom_dropLast hR' (by omega)
  have hmlt : R.length - 2 < R.length := by omega
  have hQdec : ∀ x ∈ Q, x = c ∨ x = pₙ ∨ x ∈ X := fun x hx => by
    obtain ⟨a, ha, hax⟩ := List.getElem_of_mem hx
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact Or.inl (by rw [← hax]; exact hQ0)
    · by_cases haL : a + 1 = Q.length
      · exact Or.inr (Or.inl (by
          rw [← hax, gidx Q (show a = Q.length - 1 by omega) ha (by omega)]; exact hQl))
      · exact Or.inr (Or.inr (by
          rw [← hax]; exact hQint _ (getElem_mem_interior hQ'.isPathList ha ha0 (by omega))))
  have hDdec : ∀ y ∈ D, y = p₁ ∨ y ∈ Y := fun y hy => by
    obtain ⟨k, hk, hkm, hky⟩ := (hDmem y).mp hy
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl (by rw [← hky]; exact hR0)
    · exact Or.inr (by
        rw [← hky]; exact hRint _ (getElem_mem_interior hR'.isPathList hk hk0 (by omega)))
  have hdisj : ∀ x ∈ Q, x ∉ D := fun x hx hxD => by
    rcases hQdec x hx with rfl | rfl | hxX
    · rcases hDdec x hxD with hy | hy
      · exact hne₁c hy.symm
      · exact hcnotY hy
    · rcases hDdec x hxD with hy | hy
      · exact hne hy.symm
      · exact hpnnotY hy
    · rcases hDdec x hxD with rfl | hy
      · exact hp₁notX hxX
      · exact (Set.disjoint_left.mp hXY hxX) hy
  have hcross : ∀ x ∈ Q, ∀ y ∈ D,
      (Gᶜ.Adj x y ↔ (x = pₙ ∧ y = p₁) ∨ (x = c ∧ y = R[R.length - 2]'hmlt)) := by
    intro x hx y hy
    obtain ⟨k, hk, hkm, rfl⟩ := (hDmem y).mp hy
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    have eQn : (Q[a]'ha = pₙ) ↔ a = Q.length - 1 := by rw [← hQl]; exact hQnd.getElem_inj_iff
    have eQc : (Q[a]'ha = c) ↔ a = 0 := by rw [← hQ0]; exact hQnd.getElem_inj_iff
    have eR1 : (R[k]'hk = p₁) ↔ k = 0 := by rw [← hR0]; exact hRnd.getElem_inj_iff
    have eRm : (R[k]'hk = R[R.length - 2]'hmlt) ↔ k = R.length - 2 := hRnd.getElem_inj_iff
    rw [eQn, eQc, eR1, eRm]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [hQ0, ← hRl, path_adj_iff hR'.isPathList (by omega) hk]; omega
    · by_cases haL : a + 1 = Q.length
      · rw [gidx Q (show a = Q.length - 1 by omega) ha (by omega), hQl]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hR0]
          refine iff_of_true ?_ (Or.inl ⟨by omega, rfl⟩)
          rw [SimpleGraph.compl_adj]
          exact ⟨fun h => hne h.symm, fun h => hnadj h.symm⟩
        · refine iff_of_false ?_ (by omega)
          rw [SimpleGraph.compl_adj]; push Not; intro _
          exact hpnY _ (hRint _ (getElem_mem_interior hR'.isPathList hk hk0 (by omega)))
      · have hxX : (Q[a]'ha) ∈ X := hQint _ (getElem_mem_interior hQ'.isPathList ha ha0 (by omega))
        refine iff_of_false ?_ (by omega)
        rw [SimpleGraph.compl_adj]; push Not; intro _
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hR0]; exact (hp₁X _ hxX).symm
        · exact hcompl hxX (hRint _ (getElem_mem_interior hR'.isPathList hk hk0 (by omega)))
  have hhole : IsHoleList Gᶜ (Q ++ D) := glue_hole hQ' hD hdisj hcross (by omega)
  have h4 := antihole_length_of_inF11 hG (Q ++ D) hhole
  simp only [holeLength, List.length_append] at h4
  omega

/-- Let `G` be in `F₁₁`, and let `X, Y` be disjoint, nonempty, anticonnected and complete to each
other. If a path `p` has distinct ends `p₁` and `pₙ`, where `p₁` is its only `X`-complete vertex and
`pₙ` is its only `Y`-complete vertex, then `p` has an even number of vertices. -/
theorem even_length_of_unique_ends [Finite V]
    (G : SimpleGraph V) (hG : InF11 G) (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ) (hne : p₁ ≠ pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ)) :
    Even p.length := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  rw [Nat.not_even_iff_odd] at hcon
  have hpos : 0 < p.length := path_length_pos hp
  have h0 : p[0]'hpos = p₁ := getElem_zero_of_head? hhead hpos
  have hlst : p[p.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hlast hpos
  have hlen2 : 2 ≤ p.length := by
    by_contra hc
    exact hne (by rw [← h0, ← hlst]; exact gidx p (by omega) hpos (by omega))
  have heven : Even (pathLength p) := by
    rw [pathLength.eq_1]; obtain ⟨m, hm⟩ := hcon; exact ⟨m, by omega⟩
  have hposL : 0 < pathLength p := by rw [pathLength.eq_1]; omega
  obtain ⟨-, c, hpc, Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, -⟩ :=
    length_two_and_antipaths_of_even_path G (inF5_of_inF11 hG) X Y hXY
      hXa hYa hcompl p p₁ pₙ hp heven hposL hhead hlast hXuniq hYuniq
  subst hpc
  have hadj1 : G.Adj p₁ c := by
    simpa using (path_adj_iff hp (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
  have hadj2 : G.Adj c pₙ := by
    simpa using (path_adj_iff hp (i := 1) (j := 2) (by simp) (by simp)).mpr (Or.inl rfl)
  have hnadj : ¬ G.Adj p₁ pₙ := fun h => by
    have := (path_adj_iff hp (i := 0) (j := 2) (by simp) (by simp)).mp (by simpa using h)
    omega
  have hne₁c : p₁ ≠ c := hadj1.ne
  have hnecn : c ≠ pₙ := hadj2.ne
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ (by simp)).mpr rfl
  have hpnY : VertexComplete G pₙ Y := (hYuniq pₙ (by simp)).mpr rfl
  have hp₁notX : p₁ ∉ X := fun h => G.irrefl (hp₁X p₁ h)
  have hpnnotY : pₙ ∉ Y := fun h => G.irrefl (hpnY pₙ h)
  have hcnotY : c ∉ Y := fun h =>
    hne₁c ((hXuniq c (by simp)).mp (fun x hx => (hcompl hx h).symm)).symm
  have hQ3 : 3 ≤ Q.length := three_le_length_of_not_adj hQ hnecn
    (by rw [SimpleGraph.compl_adj]; push Not; intro _; exact hadj2)
  have hR3 : 3 ≤ R.length := three_le_length_of_not_adj hR hne₁c
    (by rw [SimpleGraph.compl_adj]; push Not; intro _; exact hadj1)
  exact false_of_two_antipaths_on_three_path hG hXY hcompl hne hne₁c hnadj
    hp₁X hpnY hp₁notX hpnnotY hcnotY hQ hR hQ3 hR3 hQint hRint

end PaperLib.PerfectGraph
