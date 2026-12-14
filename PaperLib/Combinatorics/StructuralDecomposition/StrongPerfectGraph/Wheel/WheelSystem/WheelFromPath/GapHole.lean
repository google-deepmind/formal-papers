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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# A hole through a gap

Let `x` be a vertex adjacent to both ends of a path but to neither of two consecutive vertices `pᵢ,
pᵢ₊₁`. Take the last neighbour of `x` before the gap and the first after it. Then `x` and the
stretch between them form a hole of length at least six that contains `pᵢ₋₁, …, pᵢ₊₂`.

## Main results

* `exists_long_hole_through_gap`: the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, let `p` be a path, and let `x ∉ p` be adjacent to both ends of `p`. If `1 ≤ i`
and `i + 2 < |p|` and `x` is adjacent to neither `pᵢ` nor `pᵢ₊₁`, then there is a hole of length at
least six through `x`, with its other vertices on `p`, that contains `pᵢ₋₁`, `pᵢ`, `pᵢ₊₁` and
`pᵢ₊₂`. Its length is not five, since `G` is Berge. -/
theorem exists_long_hole_through_gap {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} (hp : IsPathList G p) {i : ℕ}
    (hi : 1 ≤ i) (hin : i + 2 < p.length) {x : V} (hxp : x ∉ p)
    (hxfirst : G.Adj x p[0]) (hxlast : G.Adj x p[p.length - 1])
    (hxi : ¬ G.Adj x p[i]) (hxi1 : ¬ G.Adj x p[i + 1]) :
    ∃ C : List V, IsHoleList G C ∧ 6 ≤ holeLength C ∧ x ∈ C ∧
      (∀ v ∈ C, v = x ∨ v ∈ p) ∧
      (∀ k (hk : k < p.length), i - 1 ≤ k → k ≤ i + 2 → p[k] ∈ C) := by
  classical
  let pred : ℕ → Prop := fun k => ∃ hk : k < p.length, G.Adj x p[k]
  let a := Nat.findGreatest pred (i - 1)
  have ha : a ≤ i - 1 := Nat.findGreatest_le (i - 1)
  obtain ⟨hap, hxa⟩ : pred a := Nat.findGreatest_spec (m := 0)
    (n := i - 1) (Nat.zero_le _) ⟨by omega, hxfirst⟩
  have hex : ∃ k, i + 2 ≤ k ∧ pred k :=
    ⟨p.length - 1, by omega, by omega, hxlast⟩
  let b := Nat.find hex
  obtain ⟨hb, hbp, hxb⟩ : i + 2 ≤ b ∧ pred b := Nat.find_spec hex
  have hab : a < b := by omega
  have hxmid : ∀ k (hk : k < p.length), a < k → k < b → ¬ G.Adj x p[k] := by
    intro k hk hak hkb hadj
    by_cases hki : k ≤ i - 1
    · exact Nat.findGreatest_is_greatest (P := pred) (n := i - 1) hak hki ⟨hk, hadj⟩
    by_cases he : k = i
    · subst k
      exact hxi hadj
    by_cases he : k = i + 1
    · subst k
      exact hxi1 hadj
    exact Nat.find_min hex hkb ⟨by omega, hk, hadj⟩
  let q := (p.drop a).take (b - a + 1)
  have hq : IsPathFrom G q p[a] p[b] := isPathFrom_slice hp hab hbp
  have hqlen : q.length = b - a + 1 := length_slice p hab.le hbp
  have hqsub : ∀ v ∈ q, v ∈ p := by
    intro v hv
    exact List.drop_subset _ _ (List.take_subset _ _ hv)
  have hhole : IsHoleList G (x :: q) := isHoleList_of_path_add_vertex hq
    (by simp only [pathLength, hqlen]; omega) hxa hxb (fun hx => hxp (hqsub x hx)) (by
      intro v hv
      obtain ⟨k, hk, hak, hkb, rfl⟩ := (mem_interior_slice_iff hp hab hbp).mp hv
      exact hxmid k hk hak hkb)
  have heven := hG.even_of_isHoleList hhole
  have hlen6 : 6 ≤ holeLength (x :: q) := by
    simp only [holeLength, List.length_cons, hqlen, Nat.even_iff] at heven ⊢
    omega
  refine ⟨x :: q, hhole, hlen6, List.mem_cons_self, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · exact Or.inl he
    · exact Or.inr (hqsub v hv)
  · intro k hk hklo hkhi
    apply List.mem_cons_of_mem
    exact (mem_slice_iff p hab.le hbp).mpr ⟨k, hk, by omega, by omega, rfl⟩

end PaperLib.PerfectGraph
