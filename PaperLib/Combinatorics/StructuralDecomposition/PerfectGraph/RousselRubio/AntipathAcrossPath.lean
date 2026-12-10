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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.LeapAntipaths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.LeapLeftPattern
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.LeapRightPattern
import Mathlib.Tactic.TypeStar

/-!
# An antipath across a path

Let `p₁-⋯-p_m` be an induced path in a Berge graph and let `p_s-q₁-⋯-q_n-p_{s+1}` be an antipath
with `n ≥ 2` odd, where each `qᵢ` has neighbours on both sides of the edge `p_s p_{s+1}`. Then the
nonedges between `q` and five consecutive vertices of the path around `p_s` are exactly three named
pairs.

## Main results

* `antipath_across_path_nonedges`: the nonedges between the antipath and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 3.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `p₁-⋯-p_m` be an induced path in a Berge graph, let `2 ≤ s ≤ m - 2`, and let
`p_s-q₁-⋯-q_n-p_{s+1}` be an antipath with `n ≥ 2` odd. Assume each `qᵢ` has a neighbour in `{p₁, …,
p_{s-1}}` and one in `{p_{s+2}, …, p_m}`. Then either `s ≥ 3` and the only nonedges between
`{p_{s-2}, …, p_{s+2}}` and `{q₁, …, q_n}` are `p_{s-1}q_n`, `p_s q₁` and `p_{s+1}q_n`, or `s ≤ m -
3` and the only nonedges between `{p_{s-1}, …, p_{s+3}}` and `{q₁, …, q_n}` are `p_s q₁`,
`p_{s+1}q_n` and `p_{s+2}q₁`. This is statement 3.2 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem antipath_across_path_nonedges [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (m n s : ℕ)
    (p q : List V)
    (hp : IsPathList G p) (hpm : p.length = m)
    (hs1 : 2 ≤ s) (hs2 : s ≤ m - 2)
    (hqn : q.length = n) (hn2 : 2 ≤ n) (hnodd : Odd n)
    (hQ : IsAntipathFrom G (p[s - 1] :: (q ++ [p[s]])) p[s - 1] p[s])
    (hqleft : ∀ x ∈ q, ∃ y ∈ p.take (s - 1), G.Adj x y)
    (hqright : ∀ x ∈ q, ∃ y ∈ p.drop (s + 1), G.Adj x y) :
    (3 ≤ s ∧ ∀ x ∈ (p.drop (s - 3)).take 5, ∀ y ∈ q,
        (¬ G.Adj x y ↔
          (x = p[s - 2] ∧ y = q[n - 1]) ∨ (x = p[s - 1] ∧ y = q[0]) ∨
            (x = p[s] ∧ y = q[n - 1]))) ∨
    (s ≤ m - 3 ∧ ∀ x ∈ (p.drop (s - 2)).take 5, ∀ y ∈ q,
        (¬ G.Adj x y ↔
          (x = p[s - 1] ∧ y = q[0]) ∨ (x = p[s] ∧ y = q[n - 1]) ∨
            (x = p[s + 1] ∧ y = q[0]))) := by
  have := Fintype.ofFinite V
  classical
  rcases leap_antipath_cases
    G hG m n s p q hp hpm hs1 hs2 hqn hn2 hnodd hQ hqleft hqright with hleft | hright
  · obtain ⟨u, hu, v, hv, huv, hpath⟩ := hleft
    exact Or.inl (leap_left_nonedges
      G hG m n s p q hp hpm hs1 hs2 hqn hn2 hnodd hQ hqleft hqright
        u hu v hv huv hpath)
  · obtain ⟨w, hw, x, hx, hwx, hpath⟩ := hright
    exact Or.inr (leap_right_nonedges
      G hG m n s p q hp hpm hs1 hs2 hqn hn2 hnodd hQ hqleft hqright
        w hw x hx hwx hpath)

end PaperLib.PerfectGraph
