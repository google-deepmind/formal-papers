/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import Mathlib.Tactic.TypeStar

/-!
# Adding a path to a hyperprism

Suppose the rungs of a hyperprism are divided into three rows, and a path that leaves the hyperprism
is put into one of the rows. If the other two rows are not empty, and the only edges between paths
of different rows join their first and their last vertices, then the three rows form a hyperprism
with more vertices. So this is not possible for a maximal hyperprism.

## Main results

* `IsMaximalHyperprism.false_of_path`: no path can be added to a maximal hyperprism in this way

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S : Fin 3 → Set V} {A B : Set V}

/-- Let a rung of the strip `S i` with first vertex `x` belong to row `row i x`, and let the path
`q` from `s` to `t`, which is not contained in the hyperprism, belong to row `r`. Suppose that the
only edges between these paths, when they are in different rows, join their first and their last
vertices, and that every row has a path. Then the hyperprism is not maximal. -/
theorem IsMaximalHyperprism.false_of_path (h : IsMaximalHyperprism G S A B)
    {row : Fin 3 → V → Fin 3} {r : Fin 3} {q : List V} {s t : V} (hq : IsPathFrom G q s t)
    (hst : s ≠ t) (hout : ∃ z ∈ q, ∀ i, z ∉ S i)
    (hrow : ∀ k ≠ r, ∃ i p x y, IsRung G (S i) A B p x y ∧ row i x = k)
    (hsplit : ∀ ⦃i p x y p' x' y'⦄, IsRung G (S i) A B p x y → IsRung G (S i) A B p' x' y' →
      row i x ≠ row i x' → JoinedAtEnds G p x y p' x' y')
    (hnew : ∀ ⦃i p x y⦄, IsRung G (S i) A B p x y → row i x ≠ r → JoinedAtEnds G q s t p x y) :
    False := by
  let Q : Fin 3 → List V → V → V → Prop := fun k p x y =>
    (∃ i, IsRung G (S i) A B p x y ∧ row i x = k) ∨ (k = r ∧ p = q ∧ x = s ∧ y = t)
  have hrung : ∀ {i p x y}, IsRung G (S i) A B p x y → Q (row i x) p x y := fun hp =>
    Or.inl ⟨_, hp, rfl⟩
  have hqr : Q r q s t := Or.inr ⟨rfl, rfl, rfl, rfl⟩
  have hH : IsHyperprism G (fun k => {v | ∃ p x y, Q k p x y ∧ v ∈ p}) {x | ∃ k p y, Q k p x y}
      {y | ∃ k p x, Q k p x y} := by
    refine .of_paths (fun k => ?_) ?_ ?_ ?_
    · by_cases hk : k = r
      · exact hk ▸ ⟨q, s, t, hqr⟩
      · obtain ⟨i, p, x, y, hp, rfl⟩ := hrow k hk
        exact ⟨p, x, y, hrung hp⟩
    · rintro k p x y (⟨i, hp, -⟩ | ⟨-, rfl, rfl, rfl⟩)
      exacts [⟨hp.isPathFrom, h.ne hp⟩, ⟨hq, hst⟩]
    · rintro k l p x y p' x' y' hkl (⟨i, hp, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
        (⟨j, hp', rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · by_cases hij : i = j
        · subst hij
          exact hsplit hp hp' hkl
        · exact h.joinedAtEnds hij hp hp'
      · exact (hnew hp hkl).symm
      · exact hnew hp' hkl.symm
      · exact absurd rfl hkl
    · obtain ⟨i, p, x, y, hp, he⟩ := h.exists_even_rung
      exact ⟨_, p, x, y, hrung hp, he⟩
  obtain ⟨z, hz, hzS⟩ := hout
  refine (h.ncard_le hH).not_gt (Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _))
  · refine Set.iUnion_subset fun i v hv => ?_
    obtain ⟨p, x, y, hp, hvp⟩ := h.exists_rung hv
    exact Set.mem_iUnion.mpr ⟨_, p, x, y, hrung hp, hvp⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub (Set.mem_iUnion.mpr ⟨r, q, s, t, hqr, hz⟩))
    exact hzS i hi

end PaperLib.PerfectGraph
