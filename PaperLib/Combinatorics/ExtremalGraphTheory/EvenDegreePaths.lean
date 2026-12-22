module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EqualDegreePaths

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Even-Order Extremal Graphs Without Equal-Degree Paths

This module proves that for every `n ≥ 1` and `ℓ : ℕ`, the unbalanced complete bipartite graph
`completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))` has `2 * n` vertices, `n ^ 2 - 1` edges, and
contains no simple path of odd length `2 * ℓ + 1` joining two distinct vertices of equal degree.
It also states the corresponding even-order extremal conjecture at a fixed odd parameter `ℓ` and
uniformly for all `ℓ ≥ 3`, together with universe-polymorphic characterizations over arbitrary
finite vertex types.

## Main declarations

* `SimpleGraph.isEqualDegreePathFree_completeBipartite_even`: for `n ≥ 1`,
  `completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))` has `2 * n` vertices, `n ^ 2 - 1` edges, and
  satisfies `IsEqualDegreePathFree _ (2 * ℓ + 1)` for all `ℓ : ℕ`.
* `SimpleGraph.EvenEqualDegreePathConjectureAt`,
  `SimpleGraph.evenEqualDegreePathConjectureAt_def`,
  `SimpleGraph.evenEqualDegreePathConjectureAt_iff_forall_finite`: even-order extremal conjecture
  for paths of length `2 * ℓ + 1` with equal-degree endpoints.
* `SimpleGraph.EvenEqualDegreePathConjecture`,
  `SimpleGraph.evenEqualDegreePathConjecture_def`: uniform even-order extremal conjecture across
  all `ℓ ≥ 3`.

## References

* K. Chen and J. Ma, *A problem of Erdős and Hajnal on paths with equal-degree endpoints*,
  J. Combin. Theory Ser. B **179** (2026), 1–18.
* Xiamiao Zhao, Yichen Wang, Mei Lu, *A generalization of Erdős-Hajnal problem on paths with
  equal-degree endpoints*, arXiv:2605.03825 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Even-order extremal witness `K_{n-1,n+1}` -/

section EvenCompleteBipartiteWitness

/-- For every `n ≥ 1` and `ℓ : ℕ`, the complete bipartite graph
`completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))` has `2 * n` vertices, `n ^ 2 - 1` edges, and
no simple path of odd length `2 * ℓ + 1` joining two distinct vertices of equal degree. -/
theorem isEqualDegreePathFree_completeBipartite_even (n ℓ : ℕ) (hn : 1 ≤ n)
    [Fintype (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).edgeSet]
    [DecidableRel (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).Adj] :
    Fintype.card (Fin (n - 1) ⊕ Fin (n + 1)) = 2 * n ∧
      #(completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).edgeFinset = n ^ 2 - 1 ∧
      (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).IsEqualDegreePathFree (2 * ℓ + 1) := by
  have hcard : Fintype.card (Fin (n - 1) ⊕ Fin (n + 1)) = 2 * n := by
    simp
    omega
  have hdegL : ∀ i : Fin (n - 1),
      (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).degree (Sum.inl i) = n + 1 := fun i ↦ by
    have hnbr : (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v
      rcases v with a | b <;> simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hdegR : ∀ j : Fin (n + 1),
      (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).degree (Sum.inr j) = n - 1 := fun j ↦ by
    have hnbr : (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext v
      rcases v with a | b <;> simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hedges : #(completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).edgeFinset = n ^ 2 - 1 := by
    have hsum :=
      (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    simp_rw [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      at hsum
    rcases n with _ | m
    · omega
    · have hid : (m + 1 - 1) * (m + 1 + 1) + (m + 1 + 1) * (m + 1 - 1) =
          2 * ((m + 1) ^ 2 - 1) := by
        have h1 : m + 1 - 1 = m := by omega
        have h2 : (m + 1) ^ 2 - 1 = m ^ 2 + 2 * m := by
          have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          omega
        rw [h1, h2]
        ring
      exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (by convert hsum.symm.trans hid)
  refine ⟨hcard, hedges, ?_⟩
  have hparity : ∀ {u v : Fin (n - 1) ⊕ Fin (n + 1)}
      (p : (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).Walk u v),
      (u.isLeft = v.isLeft → Even p.length) ∧
      (u.isLeft ≠ v.isLeft → Odd p.length) := by
    intro u v p
    induction p with
    | nil =>
      exact ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h⟩
    | @cons a b c hab q ih =>
      have hab' : a.isLeft ≠ b.isLeft := by
        rcases a with x | x <;> rcases b with y | y <;> simp_all
      rcases ih with ⟨ih_eq, ih_ne⟩
      constructor
      · intro hac
        have hbc : b.isLeft ≠ c.isLeft := fun h ↦ hab' (hac.trans h.symm)
        rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd]
        exact ih_ne hbc
      · intro hac
        have hbc : b.isLeft = c.isLeft := by
          rcases a with x | x <;> rcases b with y | y <;> rcases c with z | z <;> simp_all
        rw [SimpleGraph.Walk.length_cons, Nat.odd_add_one]
        exact Nat.not_odd_iff_even.mpr (ih_eq hbc)
  rw [isEqualDegreePathFree_def]
  intro u v _ hdeg p _ hp
  have hsame : u.isLeft = v.isLeft := by
    rcases u with x | x <;> rcases v with y | y
    · rfl
    · have h1 := hdegL x
      have h2 := hdegR y
      omega
    · have h1 := hdegL y
      have h2 := hdegR x
      omega
    · rfl
  have hev : Even p.length := (hparity p).1 hsame
  rw [hp] at hev
  exact (Nat.not_even_iff_odd.mpr ⟨ℓ, rfl⟩) hev

end EvenCompleteBipartiteWitness

/-! ### 2. Even-order equal-degree path conjecture -/

section EvenEqualDegreeConjecture

/-- **Even-Order Equal-Degree Path Conjecture at `ℓ`**: for sufficiently large `n`, every
`(2n)`-vertex simple graph with at least `n ^ 2 - 1` edges and no simple path of length `2ℓ + 1`
joining two distinct vertices of equal degree has `n ^ 2 - 1` edges and is isomorphic to
`completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))`. -/
def EvenEqualDegreePathConjectureAt (ℓ : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
    n₀ ≤ n → 1 ≤ n → n ^ 2 - 1 ≤ #G.edgeFinset → G.IsEqualDegreePathFree (2 * ℓ + 1) →
      #G.edgeFinset = n ^ 2 - 1 ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1)))

/-- Definitional expansion of `SimpleGraph.EvenEqualDegreePathConjectureAt`. -/
theorem evenEqualDegreePathConjectureAt_def (ℓ : ℕ) :
    EvenEqualDegreePathConjectureAt ℓ ↔
      ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
        n₀ ≤ n → 1 ≤ n → n ^ 2 - 1 ≤ #G.edgeFinset → G.IsEqualDegreePathFree (2 * ℓ + 1) →
          #G.edgeFinset = n ^ 2 - 1 ∧
            Nonempty (G ≃g completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.EvenEqualDegreePathConjectureAt` over
arbitrary finite vertex types `V : Type u`. -/
theorem evenEqualDegreePathConjectureAt_iff_forall_finite.{u} (ℓ : ℕ) :
    EvenEqualDegreePathConjectureAt ℓ ↔
      ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
        n₀ ≤ n → 1 ≤ n → Fintype.card V = 2 * n → n ^ 2 - 1 ≤ #G.edgeFinset →
        G.IsEqualDegreePathFree (2 * ℓ + 1) →
          #G.edgeFinset = n ^ 2 - 1 ∧
            Nonempty (G ≃g completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))) := by
  classical
  refine exists_congr fun n₀ ↦
    ⟨fun h V _ G _ n hn hn1 hV hE hfree ↦ ?_, fun h n G _ hn hn1 hE hfree ↦ ?_⟩
  · let e : V ≃ Fin (2 * n) := Fintype.equivFinOfCardEq hV
    let G' : SimpleGraph (Fin (2 * n)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hE' : n ^ 2 - 1 ≤ #G'.edgeFinset := by
      rw [← iso.card_edgeFinset_eq]
      exact hE
    have hfree' : G'.IsEqualDegreePathFree (2 * ℓ + 1) :=
      (Iso.isEqualDegreePathFree_iff iso (2 * ℓ + 1)).mp hfree
    obtain ⟨hedges', ⟨iso'⟩⟩ := h n G' hn hn1 hE' hfree'
    exact ⟨by rw [iso.card_edgeFinset_eq, hedges'], ⟨iso.trans iso'⟩⟩
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hcard : Fintype.card (ULift.{u} (Fin (2 * n))) = 2 * n := by simp
    have hE' : n ^ 2 - 1 ≤ #(G.comap Equiv.ulift.{u}).edgeFinset := by
      rw [iso.card_edgeFinset_eq]
      exact hE
    have hfree' : (G.comap Equiv.ulift.{u}).IsEqualDegreePathFree (2 * ℓ + 1) :=
      (Iso.isEqualDegreePathFree_iff iso (2 * ℓ + 1)).mpr hfree
    obtain ⟨hedges', ⟨iso'⟩⟩ := h (G.comap Equiv.ulift.{u}) n hn hn1 hcard hE' hfree'
    exact ⟨by rw [← iso.card_edgeFinset_eq, hedges'], ⟨iso.symm.trans iso'⟩⟩

/-- **Full Even-Order Equal-Degree Path Conjecture**: for every `ℓ ≥ 3`,
`SimpleGraph.EvenEqualDegreePathConjectureAt ℓ` holds. -/
def EvenEqualDegreePathConjecture : Prop :=
  ∀ ℓ : ℕ, 3 ≤ ℓ → EvenEqualDegreePathConjectureAt ℓ

/-- Definitional expansion of `SimpleGraph.EvenEqualDegreePathConjecture`. -/
theorem evenEqualDegreePathConjecture_def :
    EvenEqualDegreePathConjecture ↔
      ∀ ℓ : ℕ, 3 ≤ ℓ → EvenEqualDegreePathConjectureAt ℓ :=
  Iff.rfl

end EvenEqualDegreeConjecture

end SimpleGraph
