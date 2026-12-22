module

public import PaperLib.Combinatorics.SimpleGraph.PerfectMatchingHamiltonian.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Perfect
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Prism Graphs and the Perfect-Matching-Hamiltonian Property

This module defines the $n$-prism graph `PaperLib.SimpleGraph.prismGraph n` as the box product
`cycleGraph n □ (⊤ : SimpleGraph Bool)` on `Fin n × Bool` (where `(i, false)` represents the
outer vertex $u_i$ and `(i, true)` represents the inner vertex $v_i$) and classifies when
`prismGraph n` has the Perfect-Matching-Hamiltonian property (`PaperLib.SimpleGraph.IsPMH`).

## Main definitions

- `PaperLib.SimpleGraph.prismGraph`: the $n$-prism graph `cycleGraph n □ (⊤ : SimpleGraph Bool)`.
- `PaperLib.SimpleGraph.prismSpokeOneFactor`: the canonical spoke $1$-factor `(i, b) ↦ (i, !b)`.
- `PaperLib.SimpleGraph.prismBadOneFactor`: the alternating spoke/parallel-edge $1$-factor on
  `prismGraph n` (`3 ≤ n`).

## Main results

- Structural API for `prismGraph`: `PaperLib.SimpleGraph.prismGraph_def`,
  `PaperLib.SimpleGraph.prismGraph_adj`, `PaperLib.SimpleGraph.instDecidableRelPrismGraphAdj`,
  `PaperLib.SimpleGraph.prismGraph_adj_spoke`,
  `PaperLib.SimpleGraph.prismGraph_adj_outer_add_one`,
  `PaperLib.SimpleGraph.prismGraph_adj_inner_add_one`, `PaperLib.SimpleGraph.card_prismGraph`,
  `PaperLib.SimpleGraph.connected_prismGraph`, and
  `PaperLib.SimpleGraph.isRegularOfDegree_prismGraph`.
- One-factor witnesses: `PaperLib.SimpleGraph.prismSpokeOneFactor_apply`,
  `PaperLib.SimpleGraph.isOneFactor_prismSpokeOneFactor`, and
  `PaperLib.SimpleGraph.isOneFactor_prismBadOneFactor`.
- Classification of PMH prism graphs:
  - `PaperLib.SimpleGraph.not_isPMH_prismGraph_one`: `prismGraph 1` is not PMH.
  - `PaperLib.SimpleGraph.isPMH_prismGraph_two`: `prismGraph 2` ($C_4$) is PMH.
  - `PaperLib.SimpleGraph.isPMH_prismGraph_four`: `prismGraph 4` (the cube graph $Q_3$) is PMH.
  - `PaperLib.SimpleGraph.not_isPMH_prismGraph_of_odd`: odd prisms (`3 ≤ n`, `Odd n`) are not PMH.
  - `PaperLib.SimpleGraph.not_isPMH_prismGraph_of_even_six_le`: even prisms with `6 ≤ n` are not
    PMH.
  - `PaperLib.SimpleGraph.isPMH_prismGraph_iff_eq_four`: for `3 ≤ n`, `prismGraph n` is PMH iff
    `n = 4`.
  - `PaperLib.SimpleGraph.isPMH_prismGraph_iff_eq_two_or_four`: for `1 ≤ n`, `prismGraph n` is PMH
    iff `n = 2` or `n = 4`.

## References

- D. A. Holton and J. Sheehan, *The Petersen Graph*, Cambridge University Press, 1993, DOI
  `10.1017/cbo9780511662058`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Vol. 244, Springer,
  London, 2008, DOI `10.1007/978-1-84628-970-5`.
- A. Alahmadi, R. E. L. Aldred, A. Alkenani, R. Hijazi, P. Solé, and C. Thomassen, *Extending a
  perfect matching to a Hamiltonian cycle*, Discrete Math. Theor. Comput. Sci. **17** (2015), DOI
  `10.46298/dmtcs.2105`.
- J. Fink, *Perfect matchings extend to Hamilton cycles in hypercubes*, J. Combin. Theory Ser. B
  **97** (2007), 1074–1076, DOI `10.1016/j.jctb.2007.02.007`.
- Z. Yang, *On F-Hamiltonian graphs*, Discrete Math. **196** (1999), 281–286, DOI
  `10.1016/s0012-365x(98)00216-7`.
* Francesco Colangelo, Federico Romaniello, *The Perfect Matching Hamiltonian property in Prism
  and Crossed Prism graphs*, arXiv:2411.09724 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PrismGraph

/-- The $n$-prism graph `prismGraph n`, defined as the box product
`cycleGraph n □ (⊤ : SimpleGraph Bool)` on `Fin n × Bool`, where `(i, false)` is the outer
vertex $u_i$ and `(i, true)` is the inner vertex $v_i$. -/
@[expose] def prismGraph (n : ℕ) : SimpleGraph (Fin n × Bool) :=
  cycleGraph n □ (⊤ : SimpleGraph Bool)

/-- Definitional expansion of `PaperLib.SimpleGraph.prismGraph`. -/
theorem prismGraph_def (n : ℕ) :
    prismGraph n = cycleGraph n □ (⊤ : SimpleGraph Bool) :=
  rfl

/-- Logical characterization of adjacency in `PaperLib.SimpleGraph.prismGraph`. -/
@[simp, grind =]
theorem prismGraph_adj {n : ℕ} {x y : Fin n × Bool} :
    (prismGraph n).Adj x y ↔
      (cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1 := by
  rw [prismGraph_def, boxProd_adj, top_adj]

instance instDecidableRelPrismGraphAdj (n : ℕ) : DecidableRel (prismGraph n).Adj :=
  fun x y ↦ decidable_of_iff
    ((cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1)
    prismGraph_adj.symm

/-- Every spoke `(i, false) — (i, true)` is an edge of `prismGraph n`. -/
theorem prismGraph_adj_spoke {n : ℕ} (i : Fin n) :
    (prismGraph n).Adj (i, false) (i, true) := by
  simp

/-- For `3 ≤ n`, consecutive outer vertices `(i, false)` and `(i + 1, false)` are adjacent in
`prismGraph n`. -/
theorem prismGraph_adj_outer_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (prismGraph n).Adj (i, false) (i + 1, false) := by
  simp [TauCeti.cycleGraph_adj_add_one hn i]

/-- For `3 ≤ n`, consecutive inner vertices `(i, true)` and `(i + 1, true)` are adjacent in
`prismGraph n`. -/
theorem prismGraph_adj_inner_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (prismGraph n).Adj (i, true) (i + 1, true) := by
  simp [TauCeti.cycleGraph_adj_add_one hn i]

/-- The vertex set of `prismGraph n` has cardinality `2 * n`. -/
theorem card_prismGraph (n : ℕ) : Fintype.card (Fin n × Bool) = 2 * n := by
  simp [mul_comm]

/-- For `1 ≤ n`, `prismGraph n` is connected. -/
theorem connected_prismGraph {n : ℕ} (hn : 1 ≤ n) : (prismGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [prismGraph_def, connected_boxProd]
  exact ⟨connected_cycleGraph_add_one, connected_top⟩

/-- For `3 ≤ n`, `prismGraph n` is $3$-regular. -/
theorem isRegularOfDegree_prismGraph {n : ℕ} (hn : 3 ≤ n) :
    (prismGraph n).IsRegularOfDegree 3 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro x
  let inst := _root_.SimpleGraph.boxProdFintypeNeighborSet
    (G := cycleGraph (m + 3)) (H := (⊤ : SimpleGraph Bool)) x
  rw [← card_neighborSet_eq_degree]
  have hcard :
      Fintype.card ((prismGraph (m + 3)).neighborSet x) =
        @Fintype.card ((cycleGraph (m + 3) □ (⊤ : SimpleGraph Bool)).neighborSet x) inst :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcard, @card_neighborSet_eq_degree _ _ x inst, degree_boxProd, cycleGraph_degree_three_le]
  have htop : (⊤ : SimpleGraph Bool).degree x.2 = 1 := by
    rw [← card_neighborSet_eq_degree,
      Fintype.card_congr (Equiv.refl ((⊤ : SimpleGraph Bool).neighborSet x.2))]
    cases x.2 <;> decide
  omega

/-- The spoke $1$-factor of `prismGraph n`, pairing each outer vertex `(i, false)` with its
corresponding inner vertex `(i, true)`. -/
@[expose] def prismSpokeOneFactor (n : ℕ) : Fin n × Bool → Fin n × Bool :=
  fun x ↦ (x.1, !x.2)

/-- Evaluation of `PaperLib.SimpleGraph.prismSpokeOneFactor`. -/
theorem prismSpokeOneFactor_apply (n : ℕ) (x : Fin n × Bool) :
    prismSpokeOneFactor n x = (x.1, !x.2) :=
  rfl

/-- `prismSpokeOneFactor n` is a $1$-factor of `prismGraph n` for every `n : ℕ`. -/
theorem isOneFactor_prismSpokeOneFactor (n : ℕ) :
    (prismGraph n).IsOneFactor (prismSpokeOneFactor n) := by
  refine ⟨fun ⟨i, b⟩ ↦ ?_, fun ⟨i, b⟩ ↦ ?_⟩
  · cases b <;> rfl
  · cases b <;> simp [prismSpokeOneFactor]

end PrismGraph

section SmallPrisms

private lemma prismGraph_adj_cases {n : ℕ} [NeZero n] {i : Fin n} {b : Bool} {y : Fin n × Bool}
    (h : (prismGraph n).Adj (i, b) y) :
    y = (i - 1, b) ∨ y = (i + 1, b) ∨ y = (i, !b) := by
  rw [prismGraph_adj] at h
  rcases y with ⟨j, c⟩
  rcases h with ⟨hij, rfl⟩ | ⟨hbc, rfl⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | hji
    · exact Or.inr (Or.inl rfl)
    · have hj : j = i - 1 := eq_sub_of_add_eq hji.symm
      rw [hj]
      exact Or.inl rfl
  · cases b <;> cases c <;> simp_all

/-- The $1$-prism `prismGraph 1` ($K_2$) is not PMH. -/
theorem not_isPMH_prismGraph_one : ¬ IsPMH (prismGraph 1) := by
  intro h
  have h4 := h.four_le_card
  rw [card_prismGraph] at h4
  omega

private def prism2ToFin4 : Fin 2 × Bool → Fin 4
  | (0, false) => 0
  | (1, false) => 1
  | (1, true) => 2
  | (0, true) => 3

private def fin4ToPrism2 : Fin 4 → Fin 2 × Bool
  | 0 => (0, false)
  | 1 => (1, false)
  | 2 => (1, true)
  | 3 => (0, true)

private def prismGraphTwoIsoCycleFour : prismGraph 2 ≃g cycleGraph 4 where
  toFun := prism2ToFin4
  invFun := fin4ToPrism2
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- The $2$-prism `prismGraph 2` ($C_4$) is PMH. -/
theorem isPMH_prismGraph_two : IsPMH (prismGraph 2) :=
  (Iso.isPMH_iff prismGraphTwoIsoCycleFour).mpr isPMH_cycleGraph_four

private def q3MatchSpoke01 : Fin 4 × Bool → Fin 4 × Bool
  | (0, b) => (0, !b)
  | (1, b) => (1, !b)
  | (2, b) => (3, b)
  | (3, b) => (2, b)

private def q3MatchSpoke12 : Fin 4 × Bool → Fin 4 × Bool
  | (0, b) => (3, b)
  | (1, b) => (1, !b)
  | (2, b) => (2, !b)
  | (3, b) => (0, b)

private def q3MatchSpoke23 : Fin 4 × Bool → Fin 4 × Bool
  | (0, b) => (1, b)
  | (1, b) => (0, b)
  | (2, b) => (2, !b)
  | (3, b) => (3, !b)

private def q3MatchSpoke30 : Fin 4 × Bool → Fin 4 × Bool
  | (0, b) => (0, !b)
  | (1, b) => (2, b)
  | (2, b) => (1, b)
  | (3, b) => (3, !b)

private def q3MatchEven : Fin 4 × Bool → Fin 4 × Bool
  | (0, b) => (1, b)
  | (1, b) => (0, b)
  | (2, b) => (3, b)
  | (3, b) => (2, b)

private def q3MatchTwistA : Fin 4 × Bool → Fin 4 × Bool
  | (0, false) => (1, false)
  | (1, false) => (0, false)
  | (2, false) => (3, false)
  | (3, false) => (2, false)
  | (0, true) => (3, true)
  | (1, true) => (2, true)
  | (2, true) => (1, true)
  | (3, true) => (0, true)

private def q3MatchTwistB : Fin 4 × Bool → Fin 4 × Bool
  | (0, false) => (3, false)
  | (1, false) => (2, false)
  | (2, false) => (1, false)
  | (3, false) => (0, false)
  | (0, true) => (1, true)
  | (1, true) => (0, true)
  | (2, true) => (3, true)
  | (3, true) => (2, true)

private def q3MatchOdd : Fin 4 × Bool → Fin 4 × Bool
  | (0, b) => (3, b)
  | (1, b) => (2, b)
  | (2, b) => (1, b)
  | (3, b) => (0, b)

private lemma isOneFactor_prism4_of_decide (μ : Fin 4 × Bool → Fin 4 × Bool)
    (hinv : ∀ x : Fin 4 × Bool, μ (μ x) = x)
    (hadj : ∀ x : Fin 4 × Bool,
      ((μ x).1 - x.1 = 1 ∨ x.1 - (μ x).1 = 1) ∧ x.2 = (μ x).2 ∨
        x.2 ≠ (μ x).2 ∧ x.1 = (μ x).1) :
    (prismGraph 4).IsOneFactor μ := by
  refine ⟨hinv, fun x ↦ ?_⟩
  rw [prismGraph_adj, cycleGraph_adj]
  rcases hadj x with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨Or.symm h1, h2⟩
  · exact Or.inr h

private lemma prism4_fun_eq (f g : Fin 4 × Bool → Fin 4 × Bool)
    (h0f : f (0, false) = g (0, false)) (h1f : f (1, false) = g (1, false))
    (h2f : f (2, false) = g (2, false)) (h3f : f (3, false) = g (3, false))
    (h0t : f (0, true) = g (0, true)) (h1t : f (1, true) = g (1, true))
    (h2t : f (2, true) = g (2, true)) (h3t : f (3, true) = g (3, true)) : f = g := by
  funext ⟨i, b⟩
  fin_cases i <;> cases b <;> assumption

private lemma ne_of_map_eq {α : Type*} {f : α → α}
    (hf : Function.Involutive f) {x y z : α} (hy : f y = z) (hzx : z ≠ x) : f x ≠ y :=
  fun h ↦ hzx (hy.symm.trans (h ▸ hf x))

private lemma eq_of_or3_ne_12 {α : Type*} {y u v w : α}
    (h : y = u ∨ y = v ∨ y = w) (hnu : y ≠ u) (hnv : y ≠ v) : y = w := by
  rcases h with rfl | rfl | rfl
  · exact absurd rfl hnu
  · exact absurd rfl hnv
  · rfl

private lemma eq_of_or3_ne_13 {α : Type*} {y u v w : α}
    (h : y = u ∨ y = v ∨ y = w) (hnu : y ≠ u) (hnw : y ≠ w) : y = v := by
  rcases h with rfl | rfl | rfl
  · exact absurd rfl hnu
  · rfl
  · exact absurd rfl hnw

private lemma eq_of_or3_ne_23 {α : Type*} {y u v w : α}
    (h : y = u ∨ y = v ∨ y = w) (hnv : y ≠ v) (hnw : y ≠ w) : y = u := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact absurd rfl hnv
  · exact absurd rfl hnw

private lemma or_of_or3_ne_1 {α : Type*} {y u v w : α}
    (h : y = u ∨ y = v ∨ y = w) (hnu : y ≠ u) : y = v ∨ y = w := by
  rcases h with rfl | rfl | rfl
  · exact absurd rfl hnu
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma or_of_or3_ne_3 {α : Type*} {y u v w : α}
    (h : y = u ∨ y = v ∨ y = w) (hnw : y ≠ w) : y = u ∨ y = v := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hnw

private lemma prism4_adj_0f {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (0, false) y) :
    y = (3, false) ∨ y = (1, false) ∨ y = (0, true) := by revert h; revert y; decide

private lemma prism4_adj_1f {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (1, false) y) :
    y = (0, false) ∨ y = (2, false) ∨ y = (1, true) := by revert h; revert y; decide

private lemma prism4_adj_2f {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (2, false) y) :
    y = (1, false) ∨ y = (3, false) ∨ y = (2, true) := by revert h; revert y; decide

private lemma prism4_adj_3f {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (3, false) y) :
    y = (2, false) ∨ y = (0, false) ∨ y = (3, true) := by revert h; revert y; decide

private lemma prism4_adj_0t {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (0, true) y) :
    y = (3, true) ∨ y = (1, true) ∨ y = (0, false) := by revert h; revert y; decide

private lemma prism4_adj_1t {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (1, true) y) :
    y = (0, true) ∨ y = (2, true) ∨ y = (1, false) := by revert h; revert y; decide

private lemma prism4_adj_2t {y : Fin 4 × Bool} (h : (prismGraph 4).Adj (2, true) y) :
    y = (1, true) ∨ y = (3, true) ∨ y = (2, false) := by revert h; revert y; decide

private lemma eq_of_isOneFactor_prism4 {μ : Fin 4 × Bool → Fin 4 × Bool}
    (hμ : (prismGraph 4).IsOneFactor μ) :
    μ = prismSpokeOneFactor 4 ∨ μ = q3MatchSpoke01 ∨ μ = q3MatchSpoke12 ∨
      μ = q3MatchSpoke23 ∨ μ = q3MatchSpoke30 ∨ μ = q3MatchEven ∨
      μ = q3MatchTwistA ∨ μ = q3MatchTwistB ∨ μ = q3MatchOdd := by
  have sym : ∀ {x y : Fin 4 × Bool}, μ x = y → μ y = x := fun h ↦ h ▸ hμ.apply_apply _
  rcases prism4_adj_0f (hμ.adj (0, false)) with h0f | h0f | h0f
  · have h3f := sym h0f
    rcases or_of_or3_ne_1 (prism4_adj_1f (hμ.adj (1, false)))
        (ne_of_map_eq hμ.involutive h0f (by decide)) with h1f | h1f
    · have h2f := sym h1f
      rcases or_of_or3_ne_3 (prism4_adj_0t (hμ.adj (0, true)))
          (ne_of_map_eq hμ.involutive h0f (by decide)) with h0t | h0t
      · have h3t := sym h0t
        have h1t : μ (1, true) = (2, true) :=
          eq_of_or3_ne_13 (prism4_adj_1t (hμ.adj (1, true)))
            (ne_of_map_eq hμ.involutive h0t (by decide))
            (ne_of_map_eq hμ.involutive h1f (by decide))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t (sym h1t) h3t))))))))
      · have h1t := sym h0t
        have h2t : μ (2, true) = (3, true) :=
          eq_of_or3_ne_13 (prism4_adj_2t (hμ.adj (2, true)))
            (ne_of_map_eq hμ.involutive h1t (by decide))
            (ne_of_map_eq hμ.involutive h2f (by decide))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t h2t (sym h2t)))))))))
    · have h1t := sym h1f
      have h2f : μ (2, false) = (2, true) :=
        eq_of_or3_ne_12 (prism4_adj_2f (hμ.adj (2, false)))
          (ne_of_map_eq hμ.involutive h1f (by decide))
          (ne_of_map_eq hμ.involutive h3f (by decide))
      have h2t := sym h2f
      have h0t : μ (0, true) = (3, true) :=
        eq_of_or3_ne_23 (prism4_adj_0t (hμ.adj (0, true)))
          (ne_of_map_eq hμ.involutive h1t (by decide))
          (ne_of_map_eq hμ.involutive h0f (by decide))
      exact Or.inr (Or.inr (Or.inl
        (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t h2t (sym h0t))))
  · have h1f := sym h0f
    rcases or_of_or3_ne_1 (prism4_adj_2f (hμ.adj (2, false)))
        (ne_of_map_eq hμ.involutive h1f (by decide)) with h2f | h2f
    · have h3f := sym h2f
      rcases or_of_or3_ne_3 (prism4_adj_0t (hμ.adj (0, true)))
          (ne_of_map_eq hμ.involutive h0f (by decide)) with h0t | h0t
      · have h3t := sym h0t
        have h1t : μ (1, true) = (2, true) :=
          eq_of_or3_ne_13 (prism4_adj_1t (hμ.adj (1, true)))
            (ne_of_map_eq hμ.involutive h0t (by decide))
            (ne_of_map_eq hμ.involutive h1f (by decide))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t (sym h1t) h3t)))))))
      · have h1t := sym h0t
        have h2t : μ (2, true) = (3, true) :=
          eq_of_or3_ne_13 (prism4_adj_2t (hμ.adj (2, true)))
            (ne_of_map_eq hμ.involutive h1t (by decide))
            (ne_of_map_eq hμ.involutive h2f (by decide))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t h2t (sym h2t)))))))
    · have h2t := sym h2f
      have h3f : μ (3, false) = (3, true) :=
        eq_of_or3_ne_12 (prism4_adj_3f (hμ.adj (3, false)))
          (ne_of_map_eq hμ.involutive h2f (by decide))
          (ne_of_map_eq hμ.involutive h0f (by decide))
      have h3t := sym h3f
      have h0t : μ (0, true) = (1, true) :=
        eq_of_or3_ne_13 (prism4_adj_0t (hμ.adj (0, true)))
          (ne_of_map_eq hμ.involutive h3t (by decide))
          (ne_of_map_eq hμ.involutive h0f (by decide))
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (prism4_fun_eq _ _ h0f h1f h2f h3f h0t (sym h0t) h2t h3t))))
  · have h0t := sym h0f
    rcases or_of_or3_ne_1 (prism4_adj_1f (hμ.adj (1, false)))
        (ne_of_map_eq hμ.involutive h0f (by decide)) with h1f | h1f
    · have h2f := sym h1f
      have h3f : μ (3, false) = (3, true) :=
        eq_of_or3_ne_12 (prism4_adj_3f (hμ.adj (3, false)))
          (ne_of_map_eq hμ.involutive h2f (by decide))
          (ne_of_map_eq hμ.involutive h0f (by decide))
      have h3t := sym h3f
      have h1t : μ (1, true) = (2, true) :=
        eq_of_or3_ne_13 (prism4_adj_1t (hμ.adj (1, true)))
          (ne_of_map_eq hμ.involutive h0t (by decide))
          (ne_of_map_eq hμ.involutive h1f (by decide))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t (sym h1t) h3t)))))
    · have h1t := sym h1f
      rcases or_of_or3_ne_1 (prism4_adj_2f (hμ.adj (2, false)))
          (ne_of_map_eq hμ.involutive h1f (by decide)) with h2f | h2f
      · have h3f := sym h2f
        have h2t : μ (2, true) = (3, true) :=
          eq_of_or3_ne_13 (prism4_adj_2t (hμ.adj (2, true)))
            (ne_of_map_eq hμ.involutive h1t (by decide))
            (ne_of_map_eq hμ.involutive h2f (by decide))
        exact Or.inr (Or.inl
          (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t h2t (sym h2t)))
      · have h2t := sym h2f
        have h3f : μ (3, false) = (3, true) :=
          eq_of_or3_ne_12 (prism4_adj_3f (hμ.adj (3, false)))
            (ne_of_map_eq hμ.involutive h2f (by decide))
            (ne_of_map_eq hμ.involutive h0f (by decide))
        exact Or.inl
          (prism4_fun_eq _ _ h0f h1f h2f h3f h0t h1t h2t (sym h3f))

private lemma cube_pair_ok {μ₁ μ₂ : Fin 4 × Bool → Fin 4 × Bool}
    (hμ₁ : (prismGraph 4).IsOneFactor μ₁) (hμ₂ : (prismGraph 4).IsOneFactor μ₂)
    (hdisj : ∀ v : Fin 4 × Bool, μ₁ v ≠ μ₂ v)
    (horb : ∀ k < 4, 0 < k → (μ₂ ∘ μ₁)^[k] (0, false) ≠ (0, false)) :
    ∃ (μ₂' : Fin 4 × Bool → Fin 4 × Bool) (hμ₂' : (prismGraph 4).IsOneFactor μ₂'),
      (∀ v, μ₁ v ≠ μ₂' v) ∧ (hμ₁.toSimpleGraph ⊔ hμ₂'.toSimpleGraph).IsHamiltonian :=
  ⟨μ₂, hμ₂, hdisj,
    PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_of_iterate_ne hμ₁ hμ₂
      (card_prismGraph 4) (by decide) (0, false) fun k hk0 hk4 ↦ horb k hk4 hk0⟩

/-- The $4$-prism `prismGraph 4` (the cube graph $Q_3$) is PMH. -/
theorem isPMH_prismGraph_four : IsPMH (prismGraph 4) := by
  have h0 : (prismGraph 4).IsOneFactor (prismSpokeOneFactor 4) := isOneFactor_prismSpokeOneFactor 4
  have h1 : (prismGraph 4).IsOneFactor q3MatchSpoke01 :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h2 : (prismGraph 4).IsOneFactor q3MatchSpoke12 :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h3 : (prismGraph 4).IsOneFactor q3MatchSpoke23 :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h4 : (prismGraph 4).IsOneFactor q3MatchSpoke30 :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h5 : (prismGraph 4).IsOneFactor q3MatchEven :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h6 : (prismGraph 4).IsOneFactor q3MatchTwistA :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h7 : (prismGraph 4).IsOneFactor q3MatchTwistB :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  have h8 : (prismGraph 4).IsOneFactor q3MatchOdd :=
    isOneFactor_prism4_of_decide _ (by decide) (by decide)
  rw [isPMH_iff]
  refine ⟨⟨prismSpokeOneFactor 4, h0⟩, fun μ hμ ↦ ?_⟩
  rcases eq_of_isOneFactor_prism4 hμ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cube_pair_ok h0 h6 (by decide) (by decide)
  · exact cube_pair_ok h1 h8 (by decide) (by decide)
  · exact cube_pair_ok h2 h5 (by decide) (by decide)
  · exact cube_pair_ok h3 h8 (by decide) (by decide)
  · exact cube_pair_ok h4 h5 (by decide) (by decide)
  · exact cube_pair_ok h5 h2 (by decide) (by decide)
  · exact cube_pair_ok h6 h0 (by decide) (by decide)
  · exact cube_pair_ok h7 h0 (by decide) (by decide)
  · exact cube_pair_ok h8 h1 (by decide) (by decide)

end SmallPrisms

section OddAndEvenPrisms

/-- Every odd prism graph `prismGraph n` (`3 ≤ n`, `Odd n`) is not PMH. -/
theorem not_isPMH_prismGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ IsPMH (prismGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro hpmh
  obtain ⟨μ₂, hμ₂, hdisj, -⟩ := hpmh.2 (isOneFactor_prismSpokeOneFactor (m + 3))
  have houter : ∀ i : Fin (m + 3),
      (cycleGraph (m + 3)).Adj i (μ₂ (i, false)).1 ∧ (μ₂ (i, false)).2 = false := by
    intro i
    have hadj := hμ₂.adj (i, false)
    rw [prismGraph_adj] at hadj
    rcases hadj with ⟨hcyc, hbool⟩ | ⟨hbool, hi⟩
    · exact ⟨hcyc, hbool.symm⟩
    · exfalso
      apply hdisj (i, false)
      have h2 : (μ₂ (i, false)).2 = true := by
        cases hb : (μ₂ (i, false)).2
        · rw [hb] at hbool
          change false ≠ false at hbool
          exact absurd rfl hbool
        · rfl
      exact Prod.ext hi (by simp [h2, prismSpokeOneFactor])
  let ν : Fin (m + 3) → Fin (m + 3) := fun i ↦ (μ₂ (i, false)).1
  have hν : (cycleGraph (m + 3)).IsOneFactor ν := by
    refine ⟨fun i ↦ ?_, fun i ↦ (houter i).1⟩
    have hpair : (ν i, false) = μ₂ (i, false) := Prod.ext rfl (houter i).2.symm
    change (μ₂ (ν i, false)).1 = i
    rw [hpair, hμ₂.apply_apply]
  have heven : Even (m + 3) := by simpa using even_card_of_isOneFactor hν
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- An explicit $1$-factor of `prismGraph n` (`3 ≤ n`) taking the spokes at `0` and `1` and
alternating pairs of parallel edges with single spokes around the cycle; it fails to extend to a
Hamiltonian cycle whenever `n` is even and `6 ≤ n`. -/
@[expose] def prismBadOneFactor (n : ℕ) : Fin n × Bool → Fin n × Bool
  | (i, b) =>
    if i.val < 2 then (i, !b)
    else if i.val % 3 = 1 then (i, !b)
    else if i.val % 3 = 2 then
      if hlt : i.val + 1 < n then (⟨i.val + 1, hlt⟩, b) else (i, !b)
    else (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, b)

private lemma fin_add_one_mk {n k : ℕ} [NeZero n] (hk : k + 1 < n) :
    (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
  ext
  change (k + 1 % n) % n = k + 1
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hk]

/-- `prismBadOneFactor n` is a $1$-factor of `prismGraph n` for every `3 ≤ n`. -/
theorem isOneFactor_prismBadOneFactor {n : ℕ} (hn : 3 ≤ n) :
    (prismGraph n).IsOneFactor (prismBadOneFactor n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun ⟨i, b⟩ ↦ ?_, fun ⟨i, b⟩ ↦ ?_⟩
  · by_cases h0 : i.val < 2
    · simp [prismBadOneFactor, h0]
    · by_cases h1 : i.val % 3 = 1
      · simp [prismBadOneFactor, h0, h1]
      · by_cases h2 : i.val % 3 = 2
        · by_cases hlt : i.val + 1 < n
          · have h0' : ¬ (i.val + 1 < 2) := by omega
            have h1' : (i.val + 1) % 3 ≠ 1 := by omega
            have h2' : (i.val + 1) % 3 ≠ 2 := by omega
            simp [prismBadOneFactor, h0, h2, hlt, h0', h1', h2']
          · simp [prismBadOneFactor, h0, h2, hlt]
        · have h0' : ¬ (i.val - 1 < 2) := by omega
          have h2' : (i.val - 1) % 3 = 2 := by omega
          have hlt' : i.val - 1 + 1 < n := by omega
          simp only [prismBadOneFactor, h0, h1, h2, h0', h2', hlt', ↓reduceIte]
          ext
          · simp; omega
          · rfl
  · by_cases h0 : i.val < 2
    · simp [prismBadOneFactor, h0]
    · by_cases h1 : i.val % 3 = 1
      · simp [prismBadOneFactor, h0, h1]
      · by_cases h2 : i.val % 3 = 2
        · by_cases hlt : i.val + 1 < n
          · have hi_eq : (⟨i.val + 1, hlt⟩ : Fin n) = i + 1 := (fin_add_one_mk hlt).symm
            have hval_eq : prismBadOneFactor n (i, b) = (i + 1, b) := by
              simp [prismBadOneFactor, h0, h2, hlt, hi_eq]
            rw [hval_eq, prismGraph_adj]
            exact Or.inl ⟨TauCeti.cycleGraph_adj_add_one hn i, rfl⟩
          · simp [prismBadOneFactor, h0, h2, hlt]
        · simp only [prismBadOneFactor, h0, h1, h2, ↓reduceIte]
          let j : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          have hj_add : j + 1 = i := by
            have hlt' : i.val - 1 + 1 < n := by omega
            ext
            change ((i.val - 1) + 1 % n) % n = i.val
            rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt']
            omega
          rw [prismGraph_adj]
          refine Or.inl ⟨?_, rfl⟩
          conv_lhs => rw [← hj_add]
          exact (TauCeti.cycleGraph_adj_add_one hn j).symm

private lemma not_adj_of_two_adj {V : Type*} [Finite V] {C : SimpleGraph V}
    (hdeg : ∀ v, (C.neighborSet v).ncard = 2)
    {x y z w : V} (hxy : C.Adj x y) (hxz : C.Adj x z)
    (hyz : y ≠ z) (hwy : w ≠ y) (hwz : w ≠ z) : ¬ C.Adj x w := by
  intro hxw
  have hsub : ({y, z} : Set V) ⊆ C.neighborSet x := fun u hu ↦ by
    rcases hu with rfl | rfl <;> assumption
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hdeg x, Set.ncard_pair hyz]) (Set.toFinite _)
  have hw_mem : w ∈ ({y, z} : Set V) := heq ▸ hxw
  rcases hw_mem with rfl | rfl
  · exact hwy rfl
  · exact hwz rfl

private lemma adj_or_adj_of_adj_prism {n : ℕ}
    {C : SimpleGraph (Fin n × Bool)}
    (hle : C ≤ prismGraph n) (hdeg : ∀ v, (C.neighborSet v).ncard = 2)
    {i : Fin n} {b : Bool} {y z w : Fin n × Bool}
    (hperm : ∀ u, (prismGraph n).Adj (i, b) u → u = y ∨ u = z ∨ u = w)
    (hxy : C.Adj (i, b) y) : C.Adj (i, b) z ∨ C.Adj (i, b) w := by
  have hne : (C.neighborSet (i, b) \ {y}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hxy, hdeg]
    omega
  obtain ⟨u, hu_adj, hu_ne⟩ := hne
  rcases hperm u (hle hu_adj) with rfl | rfl | rfl
  · exact absurd rfl hu_ne
  · exact Or.inl hu_adj
  · exact Or.inr hu_adj

private lemma false_of_prism_two_paths {n : ℕ}
    {C : SimpleGraph (Fin n × Bool)} [C.LocallyFinite]
    (hconn : C.Connected) (hreg : C.IsRegularOfDegree 2)
    {i₀ i₁ : Fin n} (hi_ne : i₀ ≠ i₁)
    (p₁ : C.Walk (i₀, false) (i₁, false)) (p₂ : C.Walk (i₁, true) (i₀, true))
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hsupp₁ : ∀ v ∈ p₁.support, v.2 = false)
    (hsupp₂ : ∀ v ∈ p₂.support, v.2 = true)
    (e_end : C.Adj (i₁, false) (i₁, true))
    (e_start : C.Adj (i₀, true) (i₀, false))
    (hlen_lt : p₁.length + p₂.length + 2 < 2 * n) : False := by
  let r : C.Walk (i₀, false) (i₀, true) := p₁.append (Walk.cons e_end p₂)
  have hr : r.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.nodup_append']
    refine ⟨hp₁.support_nodup, hp₂.support_nodup, List.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    have h1 := hsupp₁ v hv₁
    have h2 := hsupp₂ v hv₂
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hnot_mem : s((i₀, true), (i₀, false)) ∉ r.edges := by
    intro hmem
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hmem₁ | hmem_mid | hmem₂
    · exact Bool.noConfusion
        (hsupp₁ (i₀, true) (p₁.snd_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem₁)))
    · rw [Sym2.eq_iff] at hmem_mid
      rcases hmem_mid with ⟨h, _⟩ | ⟨h, _⟩
      · exact Bool.noConfusion (Prod.ext_iff.mp h).2
      · exact hi_ne (Prod.ext_iff.mp h).1
    · exact Bool.noConfusion
        (hsupp₂ (i₀, false) (p₂.snd_mem_support_of_mem_edges hmem₂))
  let q : C.Walk (i₀, true) (i₀, true) := Walk.cons e_start r
  have hq : q.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_cons, Walk.support_cons, List.tail_cons]
    exact ⟨⟨hr.isTrail, hnot_mem⟩, (show Walk.cons e_start r ≠ Walk.nil from by simp),
      hr.support_nodup⟩
  have hcard_eq := Walk.IsCycle.length_eq_card_of_isRegularOfDegree_two hconn hreg hq
  have hlen : q.length = p₁.length + p₂.length + 2 := by
    simp only [q, r, Walk.length_cons, Walk.length_append]
    omega
  rw [card_prismGraph] at hcard_eq
  omega

private lemma isPath_cons_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : (Walk.cons h Walk.nil).IsPath :=
  (Walk.isPath_def _).mpr (by simp [h.ne])

private lemma fin_val_ofNat_of_lt {n k : ℕ} [NeZero n] (hkn : k < n) :
    (OfNat.ofNat k : Fin n).val = k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  exact Nat.mod_eq_of_lt hkn

private lemma prismBadOneFactor_zero {n : ℕ} [NeZero n] (b : Bool) :
    prismBadOneFactor n (0, b) = (0, !b) := by
  simp [prismBadOneFactor]

private lemma prismBadOneFactor_one {n : ℕ} [NeZero n] (hn : 6 ≤ n) (b : Bool) :
    prismBadOneFactor n (1, b) = (1, !b) := by
  have h1 : (1 : Fin n).val = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  simp only [prismBadOneFactor, h1]
  rfl

private lemma prismBadOneFactor_two {n : ℕ} [NeZero n] (hn : 6 ≤ n) (b : Bool) :
    prismBadOneFactor n (2, b) = (3, b) := by
  have h2val : (2 : Fin n).val = 2 := fin_val_ofNat_of_lt (by omega : 2 < n)
  have h3val : (3 : Fin n).val = 3 := fin_val_ofNat_of_lt (by omega : 3 < n)
  simp only [prismBadOneFactor, h2val]
  split_ifs <;> try omega
  refine Prod.ext (Fin.ext ?_) rfl
  rw [h3val]

private lemma val_neg_of_val_eq {n k : ℕ} [NeZero n] (x : Fin n) (hx : x.val = k) (hk0 : 0 < k) :
    (-x).val = n - k := by
  have hne : x ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hx, Fin.val_zero] at hv
    omega
  rw [Fin.val_neg, hx]
  split_ifs with h
  · exact absurd h hne
  · rfl

private lemma fin_ne_of_val_ne {n a b : ℕ} {x y : Fin n}
    (hx : x.val = a) (hy : y.val = b) (hab : a ≠ b) : x ≠ y := fun h ↦
  hab (hx.symm.trans ((congrArg Fin.val h).trans hy))

private lemma prismBadOneFactor_neg_one_spoke {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (hmod : n % 6 = 0 ∨ n % 6 = 2) :
    prismBadOneFactor n (-1, false) = (-1, true) := by
  have h1 : (1 : Fin n).val = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hval : (-1 : Fin n).val = n - 1 := val_neg_of_val_eq 1 h1 (by omega)
  have h0 : ¬ ((-1 : Fin n).val < 2) := by omega
  rcases hmod with hm | hm
  · have h2 : (-1 : Fin n).val % 3 = 2 := by omega
    have hlt : ¬ ((-1 : Fin n).val + 1 < n) := by omega
    simp [prismBadOneFactor, h0, h2, hlt]
  · have h1' : (-1 : Fin n).val % 3 = 1 := by omega
    simp [prismBadOneFactor, h0, h1']

private lemma prismBadOneFactor_neg_one_mod4 {n : ℕ} [NeZero n] (hn : 10 ≤ n)
    (hmod : n % 6 = 4) (b : Bool) :
    prismBadOneFactor n (-1, b) = (-2, b) := by
  have h1 : (1 : Fin n).val = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hv1 : (-1 : Fin n).val = n - 1 := val_neg_of_val_eq 1 h1 (by omega)
  have hv2 : (-2 : Fin n).val = n - 2 :=
    val_neg_of_val_eq 2 (fin_val_ofNat_of_lt (by omega : 2 < n)) (by omega)
  have h0 : ¬ ((-1 : Fin n).val < 2) := by omega
  have h1' : (-1 : Fin n).val % 3 ≠ 1 := by omega
  have h2 : (-1 : Fin n).val % 3 ≠ 2 := by omega
  simp only [prismBadOneFactor, h0, h1', h2, ↓reduceIte]
  refine Prod.ext (Fin.ext ?_) rfl
  simp [hv1, hv2]
  omega

private lemma prismBadOneFactor_neg_three_mod4 {n : ℕ} [NeZero n] (hn : 10 ≤ n)
    (hmod : n % 6 = 4) :
    prismBadOneFactor n (-3, false) = (-3, true) := by
  have hv3 : (-3 : Fin n).val = n - 3 :=
    val_neg_of_val_eq 3 (fin_val_ofNat_of_lt (by omega : 3 < n)) (by omega)
  have h0 : ¬ ((-3 : Fin n).val < 2) := by omega
  have h1 : (-3 : Fin n).val % 3 = 1 := by omega
  simp [prismBadOneFactor, h0, h1]

private lemma not_adj_zero_one_of_bad {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {C : SimpleGraph (Fin n × Bool)} [C.LocallyFinite]
    (hconn : C.Connected) (hreg : C.IsRegularOfDegree 2)
    (hle : C ≤ prismGraph n)
    (hμ_adj : ∀ v, C.Adj v (prismBadOneFactor n v))
    (b : Bool) : ¬ C.Adj (0, b) (1, b) := by
  have hdeg : ∀ v, (C.neighborSet v).ncard = 2 := fun v ↦
    (C.ncard_neighborSet v).trans (hreg v)
  intro h01
  have hv1 : (1 : Fin n).val = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hv2 : (2 : Fin n).val = 2 := fin_val_ofNat_of_lt (by omega : 2 < n)
  have hv3 : (3 : Fin n).val = 3 := fin_val_ofNat_of_lt (by omega : 3 < n)
  have h0ne1 : (0 : Fin n) ≠ 1 := fin_ne_of_val_ne (Fin.val_zero n) hv1 (by omega)
  have h2ne0 : (2 : Fin n) ≠ 0 := fin_ne_of_val_ne hv2 (Fin.val_zero n) (by omega)
  have h1ne3 : (1 : Fin n) ≠ 3 := fin_ne_of_val_ne hv1 hv3 (by omega)
  have h2_sub : (2 : Fin n) - 1 = 1 := sub_eq_iff_eq_add.mpr
    (Fin.ext (by rw [Fin.val_add, hv1, hv2, Nat.mod_eq_of_lt (by omega)]))
  have h2_add : (2 : Fin n) + 1 = 3 :=
    Fin.ext (by rw [Fin.val_add, hv1, hv2, hv3, Nat.mod_eq_of_lt (by omega)])
  have h1_add : (1 : Fin n) + 1 = 2 :=
    Fin.ext (by rw [Fin.val_add, hv1, hv2, Nat.mod_eq_of_lt (by omega)])
  have h1s : C.Adj (1, b) (1, !b) := by
    simpa [prismBadOneFactor_one hn b] using hμ_adj (1, b)
  have hn12 : ¬ C.Adj (1, b) (2, b) :=
    not_adj_of_two_adj hdeg h01.symm h1s (by simp [h0ne1]) (by simp [h2ne0]) (by simp)
  have h23 : C.Adj (2, b) (3, b) := by
    simpa [prismBadOneFactor_two hn b] using hμ_adj (2, b)
  have hperm2b : ∀ u, (prismGraph n).Adj (2, b) u →
      u = (3, b) ∨ u = (1, b) ∨ u = (2, !b) := fun u hu ↦ by
    rcases prismGraph_adj_cases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl (by rw [h2_sub]))
    · exact Or.inl (by rw [h2_add])
    · exact Or.inr (Or.inr rfl)
  have h2s : C.Adj (2, b) (2, !b) :=
    (adj_or_adj_of_adj_prism hle hdeg hperm2b h23).resolve_left (fun h ↦ hn12 h.symm)
  have h23' : C.Adj (2, !b) (3, !b) := by
    simpa [prismBadOneFactor_two hn (!b)] using hμ_adj (2, !b)
  have hn21' : ¬ C.Adj (2, !b) (1, !b) :=
    not_adj_of_two_adj hdeg h2s.symm h23' (by simp) (by simp) (by simp [h1ne3])
  have h1s' : C.Adj (1, !b) (1, b) := by
    simpa [prismBadOneFactor_one hn (!b)] using hμ_adj (1, !b)
  have hperm1b : ∀ u, (prismGraph n).Adj (1, !b) u →
      u = (1, b) ∨ u = (2, !b) ∨ u = (0, !b) := fun u hu ↦ by
    rcases prismGraph_adj_cases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by rw [sub_self]))
    · exact Or.inr (Or.inl (by rw [h1_add]))
    · exact Or.inl (by rw [Bool.not_not])
  have h10' : C.Adj (1, !b) (0, !b) :=
    (adj_or_adj_of_adj_prism hle hdeg hperm1b h1s').resolve_left (fun h ↦ hn21' h.symm)
  have h0s : C.Adj (0, b) (0, !b) := by
    simpa [prismBadOneFactor_zero b] using hμ_adj (0, b)
  cases b
  · exact false_of_prism_two_paths hconn hreg h0ne1
      (Walk.cons h01 Walk.nil) (Walk.cons h10' Walk.nil)
      (isPath_cons_nil h01) (isPath_cons_nil h10')
      (by simp) (by simp) h1s h0s.symm (by simp; omega)
  · exact false_of_prism_two_paths hconn hreg h0ne1.symm
      (Walk.cons h10' Walk.nil) (Walk.cons h01 Walk.nil)
      (isPath_cons_nil h10') (isPath_cons_nil h01)
      (by simp) (by simp) h0s.symm h1s (by simp; omega)

/-- Every even prism graph `prismGraph n` with `6 ≤ n` is not PMH. -/
theorem not_isPMH_prismGraph_of_even_six_le {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    ¬ IsPMH (prismGraph n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  intro hpmh
  have hμ := isOneFactor_prismBadOneFactor (by omega : 3 ≤ n)
  obtain ⟨a, p, hp, hle_sub⟩ := (isPMH_iff_forall_exists_isHamiltonianCycle.mp hpmh).2 hμ
  let C : SimpleGraph (Fin n × Bool) := p.toSubgraph.spanningCoe
  have hC_le : C ≤ prismGraph n := p.toSubgraph.spanningCoe_le
  have hC_conn : C.Connected :=
    (hp.transfer (H := C) fun _ he ↦ p.mem_edges_toSubgraph.mpr he).connected
  have hC_deg : ∀ v, (C.neighborSet v).ncard = 2 := fun v ↦ by
    change (p.toSubgraph.neighborSet v).ncard = 2
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  have hC_reg : C.IsRegularOfDegree 2 := fun v ↦
    (C.ncard_neighborSet v).symm.trans (hC_deg v)
  have hμ_adj : ∀ v, C.Adj v (prismBadOneFactor n v) := fun v ↦
    hle_sub ((hμ.toSimpleGraph_adj v (prismBadOneFactor n v)).mpr rfl)
  have h0s : C.Adj (0, false) (0, true) := by
    simpa [prismBadOneFactor_zero false] using hμ_adj (0, false)
  have hperm0f : ∀ u, (prismGraph n).Adj (0, false) u →
      u = (0, true) ∨ u = (1, false) ∨ u = (-1, false) := fun u hu ↦ by
    rcases prismGraph_adj_cases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by rw [zero_sub]))
    · exact Or.inr (Or.inl (by rw [zero_add]))
    · exact Or.inl rfl
  have hperm0t : ∀ u, (prismGraph n).Adj (0, true) u →
      u = (0, false) ∨ u = (1, true) ∨ u = (-1, true) := fun u hu ↦ by
    rcases prismGraph_adj_cases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by rw [zero_sub]))
    · exact Or.inr (Or.inl (by rw [zero_add]))
    · exact Or.inl rfl
  have h0neg1f : C.Adj (0, false) (-1, false) :=
    (adj_or_adj_of_adj_prism hC_le hC_deg hperm0f h0s).resolve_left
      (not_adj_zero_one_of_bad hn hC_conn hC_reg hC_le hμ_adj false)
  have h0neg1t : C.Adj (0, true) (-1, true) :=
    (adj_or_adj_of_adj_prism hC_le hC_deg hperm0t h0s.symm).resolve_left
      (not_adj_zero_one_of_bad hn hC_conn hC_reg hC_le hμ_adj true)
  obtain ⟨k, rfl⟩ := heven
  have h1val : (1 : Fin (k + k)).val = 1 :=
    (Fin.val_one' (k + k)).trans (Nat.mod_eq_of_lt (by omega))
  have hv1 : (-1 : Fin (k + k)).val = k + k - 1 := val_neg_of_val_eq 1 h1val (by omega)
  have h0ne1 : (0 : Fin (k + k)) ≠ -1 := fin_ne_of_val_ne (Fin.val_zero (k + k)) hv1 (by omega)
  have hmod6 : (k + k) % 6 = 0 ∨ (k + k) % 6 = 2 ∨ (k + k) % 6 = 4 := by omega
  rcases hmod6 with hm0 | hm2 | hm4
  · have hneg1s : C.Adj (-1, false) (-1, true) := by
      simpa [prismBadOneFactor_neg_one_spoke hn (Or.inl hm0)] using hμ_adj (-1, false)
    exact false_of_prism_two_paths hC_conn hC_reg h0ne1
      (Walk.cons h0neg1f Walk.nil) (Walk.cons h0neg1t.symm Walk.nil)
      (isPath_cons_nil h0neg1f) (isPath_cons_nil h0neg1t.symm)
      (by simp) (by simp) hneg1s h0s.symm (by simp; omega)
  · have hneg1s : C.Adj (-1, false) (-1, true) := by
      simpa [prismBadOneFactor_neg_one_spoke hn (Or.inr hm2)] using hμ_adj (-1, false)
    exact false_of_prism_two_paths hC_conn hC_reg h0ne1
      (Walk.cons h0neg1f Walk.nil) (Walk.cons h0neg1t.symm Walk.nil)
      (isPath_cons_nil h0neg1f) (isPath_cons_nil h0neg1t.symm)
      (by simp) (by simp) hneg1s h0s.symm (by simp; omega)
  · have hn10 : 10 ≤ k + k := by omega
    have h2val : (2 : Fin (k + k)).val = 2 := fin_val_ofNat_of_lt (by omega : 2 < k + k)
    have h3val : (3 : Fin (k + k)).val = 3 := fin_val_ofNat_of_lt (by omega : 3 < k + k)
    have hv2 : (-2 : Fin (k + k)).val = k + k - 2 := val_neg_of_val_eq 2 h2val (by omega)
    have hv3 : (-3 : Fin (k + k)).val = k + k - 3 := val_neg_of_val_eq 3 h3val (by omega)
    have h1_add : (1 : Fin (k + k)) + 1 = 2 :=
      Fin.ext (by rw [Fin.val_add, h1val, h2val, Nat.mod_eq_of_lt (by omega)])
    have h2_add : (2 : Fin (k + k)) + 1 = 3 :=
      Fin.ext (by rw [Fin.val_add, h2val, h1val, h3val, Nat.mod_eq_of_lt (by omega)])
    have hneg2_add : (-2 : Fin (k + k)) + 1 = -1 := by
      rw [← h1_add, neg_add, add_assoc, neg_add_cancel, add_zero]
    have hneg2_sub : (-2 : Fin (k + k)) - 1 = -3 := by
      rw [sub_eq_add_neg, ← neg_add, h2_add]
    have h0ne2 : (0 : Fin (k + k)) ≠ -2 :=
      fin_ne_of_val_ne (Fin.val_zero (k + k)) hv2 (by omega)
    have h0ne3 : (0 : Fin (k + k)) ≠ -3 :=
      fin_ne_of_val_ne (Fin.val_zero (k + k)) hv3 (by omega)
    have h1ne2 : (-1 : Fin (k + k)) ≠ -2 := fin_ne_of_val_ne hv1 hv2 (by omega)
    have h1ne3 : (-1 : Fin (k + k)) ≠ -3 := fin_ne_of_val_ne hv1 hv3 (by omega)
    have h2ne3 : (-2 : Fin (k + k)) ≠ -3 := fin_ne_of_val_ne hv2 hv3 (by omega)
    have hneg12f : C.Adj (-1, false) (-2, false) := by
      simpa [prismBadOneFactor_neg_one_mod4 hn10 hm4 false] using hμ_adj (-1, false)
    have hneg12t : C.Adj (-1, true) (-2, true) := by
      simpa [prismBadOneFactor_neg_one_mod4 hn10 hm4 true] using hμ_adj (-1, true)
    have hperm2f : ∀ u, (prismGraph (k + k)).Adj (-2, false) u →
        u = (-1, false) ∨ u = (-3, false) ∨ u = (-2, true) := fun u hu ↦ by
      rcases prismGraph_adj_cases hu with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by rw [hneg2_sub]))
      · exact Or.inl (by rw [hneg2_add])
      · exact Or.inr (Or.inr rfl)
    rcases adj_or_adj_of_adj_prism hC_le hC_deg hperm2f hneg12f.symm with hneg23f | hneg2s
    · have hn2s : ¬ C.Adj (-2, false) (-2, true) :=
        not_adj_of_two_adj hC_deg hneg12f.symm hneg23f
          (by simp [h1ne3]) (by simp) (by simp)
      have hperm2t : ∀ u, (prismGraph (k + k)).Adj (-2, true) u →
          u = (-1, true) ∨ u = (-2, false) ∨ u = (-3, true) := fun u hu ↦ by
        rcases prismGraph_adj_cases hu with rfl | rfl | rfl
        · exact Or.inr (Or.inr (by rw [hneg2_sub]))
        · exact Or.inl (by rw [hneg2_add])
        · exact Or.inr (Or.inl rfl)
      have hneg23t : C.Adj (-2, true) (-3, true) :=
        (adj_or_adj_of_adj_prism hC_le hC_deg hperm2t hneg12t.symm).resolve_left
          (fun h ↦ hn2s h.symm)
      have hneg3s : C.Adj (-3, false) (-3, true) := by
        simpa [prismBadOneFactor_neg_three_mod4 hn10 hm4] using hμ_adj (-3, false)
      exact false_of_prism_two_paths hC_conn hC_reg h0ne3
        (Walk.cons h0neg1f (Walk.cons hneg12f (Walk.cons hneg23f Walk.nil)))
        (Walk.cons hneg23t.symm (Walk.cons hneg12t.symm (Walk.cons h0neg1t.symm Walk.nil)))
        ((Walk.isPath_def _).mpr (by simp [h0ne1, h0ne2, h0ne3, h1ne2, h1ne3, h2ne3]))
        ((Walk.isPath_def _).mpr
          (by simp [h0ne1.symm, h0ne2.symm, h0ne3.symm, h1ne2.symm, h1ne3.symm, h2ne3.symm]))
        (by simp) (by simp) hneg3s h0s.symm (by simp; omega)
    · exact false_of_prism_two_paths hC_conn hC_reg h0ne2
        (Walk.cons h0neg1f (Walk.cons hneg12f Walk.nil))
        (Walk.cons hneg12t.symm (Walk.cons h0neg1t.symm Walk.nil))
        ((Walk.isPath_def _).mpr (by simp [h0ne1, h0ne2, h1ne2]))
        ((Walk.isPath_def _).mpr (by simp [h0ne1.symm, h0ne2.symm, h1ne2.symm]))
        (by simp) (by simp) hneg2s h0s.symm (by simp; omega)

/-- For `3 ≤ n`, the $n$-prism `prismGraph n` is PMH if and only if `n = 4`. -/
theorem isPMH_prismGraph_iff_eq_four {n : ℕ} (hn : 3 ≤ n) :
    IsPMH (prismGraph n) ↔ n = 4 := by
  refine ⟨fun hpmh ↦ ?_, ?_⟩
  · by_contra hne
    rcases Nat.even_or_odd n with heven | hodd
    · have h6 : 6 ≤ n := by
        obtain ⟨k, rfl⟩ := heven
        omega
      exact not_isPMH_prismGraph_of_even_six_le heven h6 hpmh
    · exact not_isPMH_prismGraph_of_odd hn hodd hpmh
  · rintro rfl
    exact isPMH_prismGraph_four

/-- For `1 ≤ n`, the $n$-prism `prismGraph n` is PMH if and only if `n = 2` or `n = 4`. -/
theorem isPMH_prismGraph_iff_eq_two_or_four {n : ℕ} (hn : 1 ≤ n) :
    IsPMH (prismGraph n) ↔ n = 2 ∨ n = 4 := by
  refine ⟨fun hpmh ↦ ?_, ?_⟩
  · by_cases hn3 : 3 ≤ n
    · exact Or.inr ((isPMH_prismGraph_iff_eq_four hn3).mp hpmh)
    · have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl
      · exact absurd hpmh not_isPMH_prismGraph_one
      · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact isPMH_prismGraph_two
    · exact isPMH_prismGraph_four

end OddAndEvenPrisms

end PaperLib.SimpleGraph
