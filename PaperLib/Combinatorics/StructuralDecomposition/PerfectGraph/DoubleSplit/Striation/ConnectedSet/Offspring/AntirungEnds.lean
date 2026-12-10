/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# The ends of an antirung see different ends of the path

Let `F` be a set off a striation of a Berge graph with no neighbours on the strips. Let `t, t' ∈ F`,
where `t'` is adjacent to every vertex of the middle set of the antistrip `Tⱼ`. This file shows that
`t` cannot be adjacent to both ends of an antirung `Q` of `Tⱼ` while `t'` is adjacent to neither. If
`Q` has length at least three, then in the complement `t'` is adjacent to both ends of `Q` and to
none of its interior, so it closes `Q` into an odd hole of the complement. If `Q` has length one,
take a rung `P` of any strip. Its ends see the two ends of `Q` in some order, and `t` has no
neighbour on `P`, so `t`, `Q` and `P` form an odd hole of length `|P| + 4`.

## Main results

* `false_of_antirung_ends_adj_same_path_end`: both ends of an antirung cannot see the same vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A rung of the strip `S` runs from a vertex of its first end set to a vertex of its last end set.
-/
theorem exists_ends_of_isSRung {G : SimpleGraph V} (Sx : Set V × Set V × Set V) (p : List V)
    (hp : IsSRung G Sx p) : ∃ a b : V, IsPathFrom G p a b ∧ a ∈ Sx.1 ∧ b ∈ Sx.2.2 := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨a, b, hpath, ha, hb, -, -, -⟩ := hp
  exact ⟨a, b, hpath, ha, hb⟩

omit [Fintype V] [DecidableEq V] in
/-- The interior of a rung of the strip `S` lies in the middle set of `S`. -/
theorem mem_middle_of_mem_interior_sRung {G : SimpleGraph V} (Sx : Set V × Set V × Set V) (p :
    List V)
    (hp : IsSRung G Sx p) : ∀ v ∈ interior p, v ∈ Sx.2.1 := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨a, b, -, -, -, -, -, hint⟩ := hp
  exact hint

omit [DecidableEq V] [Fintype V] in
/-- A vertex `t` adjacent to both ends of a length-one antirung `Q` and anticomplete to every strip
closes an odd hole with a rung of any strip. -/
private theorem false_of_length_one_antirung_same_end [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (j : Fin n) {Q : List V} {x y t : V}
    (hQ : IsSRung Gxᶜ (T j) Q) (hQxy : IsPathFrom Gxᶜ Q x y)
    (hlen1 : pathLength Q = 1) (htF : t ∈ F) (htx : Gx.Adj t x) (hty : Gx.Adj t y) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hstrips, -, -, -, hdisjST, hoddS, -, hm2, -, -, -, hparall, -⟩ := hL
  have hQmemV : ∀ v ∈ Q, v ∈ stripVertices (T j) := fun v hv =>
    mem_stripVertices_of_mem_srung hQ hv
  have hQmemL : ∀ v ∈ Q, v ∈ striationVertices S T := fun v hv =>
    stripVertices_T_subset S T j (hQmemV v hv)
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQxy.1
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := IsStrip.exists_sRung (hstrips i₀)
  obtain ⟨a, b, hpab, haA, hbB⟩ := exists_ends_of_isSRung (S i₀) p hp
  have hab : a ≠ b := fun h =>
    Set.disjoint_left.mp (strip_ends_disjoint (hstrips i₀)) haA (h ▸ hbB)
  obtain ⟨z, hzQ, z', hz'Q, ⟨hazAdj, hzOnly⟩, hbz'Adj, hz'Only⟩ :=
    exists_rung_end_private_neighbours_on_antirung (hparall i₀ j) hp hpab hQ
  have hzz' : z ≠ z' := by
    rintro rfl
    exact absurd hbz'Adj (hzOnly b (isPathFrom_ends_mem hpab).2 (Ne.symm hab))
  have hQtwo : ∀ v ∈ Q, v = x ∨ v = y := by
    intro v hv
    by_contra hc; rw [not_or] at hc
    have hvi : v ∈ interior Q := (mem_interior_iff_of_pathFrom hQxy).mpr ⟨hv, hc.1, hc.2⟩
    have : (interior Q).length = 0 := by rw [length_interior]; omega
    rw [List.length_eq_zero_iff.mp this] at hvi
    exact absurd hvi (by simp)
  have hxy : ¬ Gx.Adj x y :=
    ((SimpleGraph.compl_adj Gx x y).mp (isPathFrom_ends_adj_of_length_one hQxy hlen1)).2
  have hzz'nadj : ¬ Gx.Adj z z' := by
    rcases hQtwo z hzQ with hz | hz <;> rcases hQtwo z' hz'Q with hz2 | hz2
    · exact absurd (hz.trans hz2.symm) hzz'
    · subst hz; subst hz2; exact hxy
    · subst hz; subst hz2; exact fun hc => hxy hc.symm
    · exact absurd (hz.trans hz2.symm) hzz'
  have htz : Gx.Adj t z := by rcases hQtwo z hzQ with rfl | rfl; exacts [htx, hty]
  have htz' : Gx.Adj t z' := by rcases hQtwo z' hz'Q with rfl | rfl; exacts [htx, hty]
  have htp : ∀ v ∈ p, ¬ Gx.Adj t v := fun v hv =>
    hnoS i₀ htF (mem_stripVertices_of_isSRung hp hv)
  have hpT : ∀ v ∈ p, v ∉ stripVertices (T j) := fun v hv hvT =>
    Set.disjoint_left.mp (hdisjST i₀ j) (mem_stripVertices_of_isSRung hp hv) hvT
  have htne : ∀ v ∈ Q, t ≠ v := fun v hv h => hFsub htF (h ▸ hQmemL v hv)
  have htz'ne : t ≠ z' := htne z' hz'Q
  have htzne : t ≠ z := htne z hzQ
  have hR : IsPathFrom Gx [z', t, z] z' z := by
    refine ⟨isPathList_of_two_edges ?_ htz'.symm htz (fun h => hzz'nadj h.symm), rfl, rfl⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, and_true]
    exact ⟨⟨Ne.symm htz'ne, Ne.symm hzz'⟩, htzne, not_false⟩
  have hdisj : ∀ u ∈ p, u ∉ [z', t, z] := by
    intro u hu hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hpT u hu (hQmemV _ hz'Q)
    · exact hFsub htF (stripVertices_S_subset S T i₀ (mem_stripVertices_of_isSRung hp hu))
    · exact hpT u hu (hQmemV _ hzQ)
  have hcross : ∀ u ∈ p, ∀ w ∈ [z', t, z],
      (Gx.Adj u w ↔ (u = b ∧ w = z') ∨ (u = a ∧ w = z)) := by
    intro u hu w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨fun hadj => by
          by_cases hub : u = b
          · exact Or.inl ⟨hub, rfl⟩
          · exact absurd hadj (hz'Only u hu hub),
        fun h => h.elim (fun ⟨hub, _⟩ => hub ▸ hbz'Adj) (fun ⟨_, h⟩ => absurd h.symm hzz')⟩
    · exact ⟨fun hadj => absurd hadj.symm (htp u hu),
        fun h => h.elim (fun ⟨_, h⟩ => absurd h htz'ne) (fun ⟨_, h⟩ => absurd h htzne)⟩
    · exact ⟨fun hadj => by
          by_cases hua : u = a
          · exact Or.inr ⟨hua, rfl⟩
          · exact absurd hadj (hzOnly u hu hua),
        fun h => h.elim (fun ⟨_, h⟩ => absurd h.symm (Ne.symm hzz')) (fun ⟨hua, _⟩ => hua ▸ hazAdj)⟩
  have hhole : IsHoleList Gx (p ++ [z', t, z]) := by
    refine glue_hole hpab hR hdisj hcross ?_
    have := path_length_pos hpab.1
    simp only [List.length_cons, List.length_nil]; omega
  have hpodd : Odd (pathLength p) := hoddS i₀ p hp
  have hplen : p.length = pathLength p + 1 := length_eq_pathLength_add_one hpab.1
  have heven := hG.even_of_isHoleList hhole
  rw [holeLength, List.length_append] at heven
  simp only [List.length_cons, List.length_nil] at heven
  rw [Nat.even_iff] at heven; rw [Nat.odd_iff] at hpodd; omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a striation, and let `F` lie off it with no neighbours on the strips. Let
`Q` be an antirung of `Tⱼ` from `x` to `y`, and let `t, t' ∈ F`, where `t'` is adjacent to every
vertex of the middle set of `Tⱼ`. If `t` is adjacent to `x` and `y` and `t'` is adjacent to neither,
then we get a contradiction. -/
theorem false_of_antirung_ends_adj_same_path_end [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (j : Fin n) {Q : List V} {x y t t' : V}
    (hQ : IsSRung Gxᶜ (T j) Q) (hQxy : IsPathFrom Gxᶜ Q x y)
    (htF : t ∈ F) (ht'F : t' ∈ F)
    (htx : Gx.Adj t x) (hty : Gx.Adj t y)
    (ht'x : ¬ Gx.Adj t' x) (ht'y : ¬ Gx.Adj t' y)
    (ht'z : ∀ z ∈ (T j).2.1, Gx.Adj t' z) : False := by
  have := Fintype.ofFinite V
  classical
  by_cases hlen1 : pathLength Q = 1
  · exact false_of_length_one_antirung_same_end hG hL hFsub hnoS j hQ hQxy hlen1 htF htx hty
  · obtain ⟨-, -, -, -, -, -, hoddT, -⟩ := hL
    have hQodd : Odd (pathLength Q) := hoddT j Q hQ
    have hQ2 : 2 ≤ pathLength Q := by obtain ⟨k, hk⟩ := hQodd; omega
    have hQmemL : ∀ v ∈ Q, v ∈ striationVertices S T := fun v hv =>
      stripVertices_T_subset S T j (mem_stripVertices_of_mem_srung hQ hv)
    have ht'Q : t' ∉ Q := fun h => hFsub ht'F (hQmemL t' h)
    have ht'ne : ∀ v ∈ Q, t' ≠ v := fun v hv h => ht'Q (h ▸ hv)
    have hadjx : Gxᶜ.Adj t' x :=
      (SimpleGraph.compl_adj Gx t' x).mpr ⟨ht'ne x (isPathFrom_ends_mem hQxy).1, ht'x⟩
    have hadjy : Gxᶜ.Adj t' y :=
      (SimpleGraph.compl_adj Gx t' y).mpr ⟨ht'ne y (isPathFrom_ends_mem hQxy).2, ht'y⟩
    have hintno : ∀ v ∈ interior Q, ¬ Gxᶜ.Adj t' v := fun v hv hadj =>
      ((SimpleGraph.compl_adj Gx t' v).mp hadj).2
        (ht'z v (mem_middle_of_mem_interior_sRung (T j) Q hQ v hv))
    have heven := hG.even_of_isHoleList_compl
      (isHoleList_of_path_add_vertex hQxy hQ2 hadjx hadjy ht'Q hintno)
    rw [holeLength] at heven; simp only [List.length_cons] at heven
    rw [Nat.even_iff] at heven; rw [Nat.odd_iff] at hQodd
    have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQxy.1
    omega

end PaperLib.PerfectGraph
