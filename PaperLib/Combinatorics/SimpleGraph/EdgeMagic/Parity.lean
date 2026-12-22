module

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parity Obstruction for Super Edge-Magic Graphs

Even-degree $2 \pmod 4$ parity obstruction for super edge-magic labelings of finite simple graphs
(Figueroa-Centeno, Ichishima, and Muntaner-Batle, 2001), together with concrete Eulerian
non-super-edge-magic witnesses $K_5$ and $C_6$.

## Main declarations

- `SimpleGraph.not_isSuperEdgeMagic_of_forall_even_ncard_of_mod_four`: parity obstruction in
  terms of `(G.neighborSet v).ncard` and `G.edgeSet.ncard` (without `[DecidableRel G.Adj]`).
- `SimpleGraph.not_isSuperEdgeMagic_of_forall_even_degree_of_mod_four`: parity obstruction in
  terms of `G.degree v` and `#G.edgeFinset`.
- `SimpleGraph.not_isSuperEdgeMagic_completeGraph_five`: concrete witness $K_5$ ($10 \equiv 2
  \pmod 4$ edges, every vertex of degree $4$).
- `SimpleGraph.not_isSuperEdgeMagic_cycleGraph_six`: concrete witness $C_6$ ($6 \equiv 2 \pmod 4$
  edges, every vertex of degree $2$).

## References

* Rikio Ichishima, Francesc A. Muntaner-Batle, *On the super edge-magicness of graphs with a
  specific degree sequence*, arXiv:2308.10661 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

private lemma two_mul_sum_Icc_eq (n m : ℕ) :
    2 * ∑ i ∈ Finset.Icc (n + 1) (n + m), i = m * (2 * n + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (n + 1) (n + (m + 1)) =
        insert (n + m + 1) (Finset.Icc (n + 1) (n + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + m + 1 ∉ Finset.Icc (n + 1) (n + m) := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    ring

/-- **Figueroa-Centeno--Ichishima--Muntaner-Batle (2001) parity obstruction**: a finite simple
graph whose vertices all have even degree `(G.neighborSet v).ncard` and whose edge count
`G.edgeSet.ncard` is congruent to `2` modulo `4` is not super edge-magic. -/
theorem not_isSuperEdgeMagic_of_forall_even_ncard_of_mod_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (heven : ∀ v : V, Even (G.neighborSet v).ncard)
    (hmod : G.edgeSet.ncard % 4 = 2) :
    ¬ G.IsSuperEdgeMagic := by
  rw [isSuperEdgeMagic_iff]
  rintro ⟨f, k, hf⟩
  have hval := hf.ncard_edgeSet_mul_valence_eq
  set n := Fintype.card V
  set m := G.edgeSet.ncard
  set S := ∑ i ∈ Finset.Icc (n + 1) (n + m), i
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
  have hdvd_deg : 2 ∣ ∑ v : V, (G.neighborSet v).ncard * f (.inl v) := by
    refine Finset.dvd_sum fun v _ ↦ ?_
    obtain ⟨d, hd⟩ := heven v
    exact ⟨d * f (.inl v), by rw [hd]; ring⟩
  have hdvd_lhs : 2 ∣ m * k := ⟨(2 * q + 1) * k, by rw [hq]; ring⟩
  obtain ⟨a, ha⟩ := hdvd_lhs
  obtain ⟨b, hb⟩ := hdvd_deg
  have hdvd_S : 2 ∣ S := ⟨a - b, by omega⟩
  obtain ⟨t, ht⟩ := hdvd_S
  have hGauss : 2 * S = m * (2 * n + m + 1) := two_mul_sum_Icc_eq n m
  rw [ht, hq] at hGauss
  have hprod : (4 * q + 2) * (2 * n + (4 * q + 2) + 1) =
      2 * (2 * (2 * q * n + 4 * q * q + 3 * q + n + 2 * q + 1) + 1) := by ring
  omega

/-- Degree/finset variant of the even-degree $2 \pmod 4$ parity obstruction. -/
theorem not_isSuperEdgeMagic_of_forall_even_degree_of_mod_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v))
    (hmod : #G.edgeFinset % 4 = 2) :
    ¬ G.IsSuperEdgeMagic := by
  refine G.not_isSuperEdgeMagic_of_forall_even_ncard_of_mod_four (fun v ↦ ?_) ?_
  · rw [G.ncard_neighborSet v]
    exact heven v
  · rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact hmod

/-- The complete graph $K_5$ has every vertex of degree `4` and `10 ≡ 2 (mod 4)` edges, hence is
not super edge-magic. -/
theorem not_isSuperEdgeMagic_completeGraph_five :
    ¬ (completeGraph (Fin 5)).IsSuperEdgeMagic := by
  refine (completeGraph (Fin 5)).not_isSuperEdgeMagic_of_forall_even_degree_of_mod_four
    (fun v ↦ ?_) ?_
  · have hdeg : (completeGraph (Fin 5)).degree v = 4 := by
      fin_cases v <;> decide
    rw [hdeg]
    exact ⟨2, rfl⟩
  · have hedge : #(completeGraph (Fin 5)).edgeFinset = 10 := by
      change #(⊤ : SimpleGraph (Fin 5)).edgeFinset = 10
      rw [card_edgeFinset_top_eq_card_choose_two]
      decide
    rw [hedge]

/-- The $6$-cycle $C_6$ has every vertex of degree `2` and `6 ≡ 2 (mod 4)` edges, hence is not
super edge-magic. -/
theorem not_isSuperEdgeMagic_cycleGraph_six :
    ¬ (cycleGraph 6).IsSuperEdgeMagic := by
  refine (cycleGraph 6).not_isSuperEdgeMagic_of_forall_even_degree_of_mod_four ?_ ?_
  · intro v
    rw [cycleGraph_degree_three_le (n := 3)]
    exact ⟨1, rfl⟩
  · have hdeg := (cycleGraph 6).sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 6, (cycleGraph 6).degree v = 12 := by
      have hconst : ∀ v : Fin 6, (cycleGraph 6).degree v = 2 :=
        fun _ ↦ cycleGraph_degree_three_le (n := 3)
      simp [hconst]
    omega

end SimpleGraph
