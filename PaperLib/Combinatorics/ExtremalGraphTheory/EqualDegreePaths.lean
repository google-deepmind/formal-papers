module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Graphs Without Equal-Degree Paths and Related Extremal Conjectures

This module introduces the extremal graph predicate `SimpleGraph.IsEqualDegreePathFree` forbidding
simple paths of a fixed length `k` whose endpoints are distinct vertices of equal degree, proves
its isomorphism invariance, records the canonical extremal graph
`completeBipartiteGraph (Fin n) (Fin (n + 1))` avoiding all odd equal-degree paths, and states the
associated open conjectures in extremal graph theory.

## Main declarations

* `SimpleGraph.IsEqualDegreePathFree`, `SimpleGraph.isEqualDegreePathFree_def`,
  `SimpleGraph.isEqualDegreePathFree_iff`: graphs with no simple path of length `k` joining two
  distinct vertices of the same degree.
* `SimpleGraph.Iso.isEqualDegreePathFree_iff`: graph isomorphism invariance of
  `SimpleGraph.IsEqualDegreePathFree`.
* `SimpleGraph.isEqualDegreePathFree_completeBipartite`:
  `completeBipartiteGraph (Fin n) (Fin (n + 1))` has `2 * n + 1` vertices, `n ^ 2 + n` edges, and
  satisfies `IsEqualDegreePathFree _ (2 * ℓ + 1)` for all `n, ℓ : ℕ`.
* `SimpleGraph.ChenMaEqualDegreePathConjectureAt`,
  `SimpleGraph.chenMaEqualDegreePathConjectureAt_def`,
  `SimpleGraph.chenMaEqualDegreePathConjectureAt_iff_forall_finite`,
  `SimpleGraph.ChenMaEqualDegreePathConjecture`,
  `SimpleGraph.chenMaEqualDegreePathConjecture_def`: the Chen–Ma equal-degree path conjecture
  (2026) at a fixed odd parameter `ℓ` and uniformly across all `ℓ ≥ 2`.
* `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem`,
  `SimpleGraph.erdosHajnalEqualDegreePathThreeProblem_def`,
  `SimpleGraph.erdosHajnalEqualDegreePathThreeProblem_iff_forall_finite`,
  `SimpleGraph.erdosHajnalEqualDegreePathThreeProblem_at_one_witness`: the Erdős–Hajnal 1991
  problem (`n ≥ 2`) on paths of length three with equal-degree endpoints, together with the
  `n = 1` witness `completeGraph (Fin 3)`.

## References

* P. Erdős, *Problems and results in combinatorial analysis and combinatorial number theory*, in
  Graph Theory, Combinatorics, and Applications **1** (1991), 397–406 (Problem #816).
* K. Chen and J. Ma, *A problem of Erdős and Hajnal on paths with equal-degree endpoints*,
  J. Combin. Theory Ser. B **179** (2026), 1–18.
* Xiamiao Zhao, Yichen Wang, Mei Lu, *A generalization of Erdős-Hajnal problem on paths with
  equal-degree endpoints*, arXiv:2605.03825 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Equal-degree path-freeness and isomorphism invariance -/

section EqualDegreePathFree

variable {V W : Type*}

/-- A finite simple graph `G` satisfies `IsEqualDegreePathFree G k` if it contains no simple path
of length `k` joining two distinct vertices of equal degree. -/
def IsEqualDegreePathFree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → G.degree u = G.degree v →
    ∀ (p : G.Walk u v), p.IsPath → p.length ≠ k

/-- Definitional characterization of `SimpleGraph.IsEqualDegreePathFree`. -/
theorem isEqualDegreePathFree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    G.IsEqualDegreePathFree k ↔
      ∀ ⦃u v : V⦄, u ≠ v → G.degree u = G.degree v →
        ∀ (p : G.Walk u v), p.IsPath → p.length ≠ k :=
  Iff.rfl

/-- Negated-existential characterization of `SimpleGraph.IsEqualDegreePathFree`. -/
@[simp]
theorem isEqualDegreePathFree_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    G.IsEqualDegreePathFree k ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), u ≠ v ∧ G.degree u = G.degree v ∧
        p.IsPath ∧ p.length = k := by
  simp only [IsEqualDegreePathFree, not_exists, not_and]
  exact ⟨fun h u v p huv hdeg hp hlen ↦ h huv hdeg p hp hlen,
    fun h u v huv hdeg p hp hlen ↦ h u v p huv hdeg hp hlen⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsEqualDegreePathFree`. -/
theorem Iso.isEqualDegreePathFree_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    G.IsEqualDegreePathFree k ↔ H.IsEqualDegreePathFree k := by
  constructor
  · intro hG u' v' huv' hdeg' p' hp' hlen'
    let u : V := e.symm u'
    let v : V := e.symm v'
    have huv : u ≠ v := e.symm.injective.ne huv'
    have hdeg : G.degree u = G.degree v := by
      have h1 : H.degree u' = G.degree u := by
        simp [u]
      have h2 : H.degree v' = G.degree v := by
        simp [v]
      exact h1.symm.trans (hdeg'.trans h2)
    let p : G.Walk u v := p'.map e.symm.toHom
    have hp : p.IsPath := hp'.map e.symm.injective
    have hlen : p.length = k := (Walk.length_map _ _).trans hlen'
    exact hG huv hdeg p hp hlen
  · intro hH u v huv hdeg p hp hlen
    have huv' : e u ≠ e v := e.injective.ne huv
    have hdeg' : H.degree (e u) = H.degree (e v) := by
      rw [e.degree_eq u, e.degree_eq v, hdeg]
    let p' : H.Walk (e u) (e v) := p.map e.toHom
    have hp' : p'.IsPath := hp.map e.injective
    have hlen' : p'.length = k := (Walk.length_map _ _).trans hlen
    exact hH huv' hdeg' p' hp' hlen'

end EqualDegreePathFree

/-! ### 2. Extremal witness `K_{n,n+1}` -/

section CompleteBipartiteWitness

/-- The complete bipartite graph `completeBipartiteGraph (Fin n) (Fin (n + 1))` has `2 * n + 1`
vertices, `n ^ 2 + n` edges, and no simple path of odd length `2 * ℓ + 1` joining two distinct
vertices of equal degree. -/
theorem isEqualDegreePathFree_completeBipartite (n ℓ : ℕ)
    [Fintype (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeSet]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj] :
    Fintype.card (Fin n ⊕ Fin (n + 1)) = 2 * n + 1 ∧
      #(completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset = n ^ 2 + n ∧
      (completeBipartiteGraph (Fin n) (Fin (n + 1))).IsEqualDegreePathFree (2 * ℓ + 1) := by
  have hcard : Fintype.card (Fin n ⊕ Fin (n + 1)) = 2 * n + 1 := by
    simp
    ring
  have hdegL : ∀ i : Fin n,
      (completeBipartiteGraph (Fin n) (Fin (n + 1))).degree (Sum.inl i) = n + 1 := fun i ↦ by
    have hnbr : (completeBipartiteGraph (Fin n) (Fin (n + 1))).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v
      rcases v with a | b <;> simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hdegR : ∀ j : Fin (n + 1),
      (completeBipartiteGraph (Fin n) (Fin (n + 1))).degree (Sum.inr j) = n := fun j ↦ by
    have hnbr : (completeBipartiteGraph (Fin n) (Fin (n + 1))).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext v
      rcases v with a | b <;> simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hedges : #(completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset = n ^ 2 + n := by
    have hsum := (completeBipartiteGraph (Fin n) (Fin (n + 1))).sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    simp_rw [hdegL, hdegR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      at hsum
    have hid : n * (n + 1) + (n + 1) * n = 2 * (n ^ 2 + n) := by ring
    convert Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (hsum.symm.trans hid)
  refine ⟨hcard, hedges, ?_⟩
  have hparity : ∀ {u v : Fin n ⊕ Fin (n + 1)}
      (p : (completeBipartiteGraph (Fin n) (Fin (n + 1))).Walk u v),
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

end CompleteBipartiteWitness

/-! ### 3. Open conjectures and the Erdős–Hajnal 1991 problem -/

section OpenConjectures

/-- **Chen–Ma Equal-Degree Path Conjecture at `ℓ`** (Chen–Ma 2026): for sufficiently large `n`,
every `(2n + 1)`-vertex simple graph with no simple path of length `2ℓ + 1` between two distinct
equal-degree vertices has at most `n ^ 2 + n` edges. -/
def ChenMaEqualDegreePathConjectureAt (ℓ : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) [DecidableRel G.Adj],
    n₀ ≤ n → G.IsEqualDegreePathFree (2 * ℓ + 1) → #G.edgeFinset ≤ n ^ 2 + n

/-- Definitional expansion of `SimpleGraph.ChenMaEqualDegreePathConjectureAt`. -/
theorem chenMaEqualDegreePathConjectureAt_def (ℓ : ℕ) :
    ChenMaEqualDegreePathConjectureAt ℓ ↔
      ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (2 * n + 1))) [DecidableRel G.Adj],
        n₀ ≤ n → G.IsEqualDegreePathFree (2 * ℓ + 1) → #G.edgeFinset ≤ n ^ 2 + n :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.ChenMaEqualDegreePathConjectureAt` over
arbitrary finite vertex types `V : Type u`. -/
theorem chenMaEqualDegreePathConjectureAt_iff_forall_finite.{u} (ℓ : ℕ) :
    ChenMaEqualDegreePathConjectureAt ℓ ↔
      ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
        n₀ ≤ n → Fintype.card V = 2 * n + 1 → G.IsEqualDegreePathFree (2 * ℓ + 1) →
          #G.edgeFinset ≤ n ^ 2 + n := by
  classical
  refine exists_congr fun n₀ ↦ ⟨fun h V _ G _ n hn hV hfree ↦ ?_, fun h n G _ hn hfree ↦ ?_⟩
  · let e : V ≃ Fin (2 * n + 1) := Fintype.equivFinOfCardEq hV
    let G' : SimpleGraph (Fin (2 * n + 1)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hfree' : G'.IsEqualDegreePathFree (2 * ℓ + 1) :=
      (Iso.isEqualDegreePathFree_iff iso (2 * ℓ + 1)).mp hfree
    rw [iso.card_edgeFinset_eq]
    exact h n G' hn hfree'
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hfree' : (G.comap Equiv.ulift.{u}).IsEqualDegreePathFree (2 * ℓ + 1) :=
      (Iso.isEqualDegreePathFree_iff iso (2 * ℓ + 1)).mpr hfree
    have hcard : Fintype.card (ULift.{u} (Fin (2 * n + 1))) = 2 * n + 1 := by simp
    have hbound := h (G.comap Equiv.ulift.{u}) n hn hcard hfree'
    rwa [iso.card_edgeFinset_eq] at hbound

/-- **Full Chen–Ma Equal-Degree Path Conjecture** (Chen–Ma 2026): for every `ℓ ≥ 2`,
`SimpleGraph.ChenMaEqualDegreePathConjectureAt ℓ` holds. -/
def ChenMaEqualDegreePathConjecture : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ChenMaEqualDegreePathConjectureAt ℓ

/-- Definitional expansion of `SimpleGraph.ChenMaEqualDegreePathConjecture`. -/
theorem chenMaEqualDegreePathConjecture_def :
    ChenMaEqualDegreePathConjecture ↔
      ∀ ℓ : ℕ, 2 ≤ ℓ → ChenMaEqualDegreePathConjectureAt ℓ :=
  Iff.rfl

/-- **Erdős–Hajnal Equal-Degree Path-Three Problem** (Erdős–Hajnal 1991, Problem #816; resolved
affirmatively for `n ≥ 600` by Chen–Ma 2026): for every `n ≥ 2`, every `(2n + 1)`-vertex simple
graph with `n ^ 2 + n + 1` edges contains two distinct vertices of equal degree joined by a simple
path of length `3`. The lower bound `2 ≤ n` is sharp since `K₃` provides a witness at `n = 1`. -/
def ErdosHajnalEqualDegreePathThreeProblem : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin (2 * n + 1))) [DecidableRel G.Adj],
    2 ≤ n → #G.edgeFinset = n ^ 2 + n + 1 → ¬ G.IsEqualDegreePathFree 3

/-- Definitional expansion of `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem`. -/
theorem erdosHajnalEqualDegreePathThreeProblem_def :
    ErdosHajnalEqualDegreePathThreeProblem ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin (2 * n + 1))) [DecidableRel G.Adj],
        2 ≤ n → #G.edgeFinset = n ^ 2 + n + 1 → ¬ G.IsEqualDegreePathFree 3 :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem`
over arbitrary finite vertex types `V : Type u`. -/
theorem erdosHajnalEqualDegreePathThreeProblem_iff_forall_finite.{u} :
    ErdosHajnalEqualDegreePathThreeProblem ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ},
        2 ≤ n → Fintype.card V = 2 * n + 1 → #G.edgeFinset = n ^ 2 + n + 1 →
          ¬ G.IsEqualDegreePathFree 3 := by
  classical
  refine ⟨fun h V _ G _ n hn hV hE ↦ ?_, fun h n G _ hn hE ↦ ?_⟩
  · let e : V ≃ Fin (2 * n + 1) := Fintype.equivFinOfCardEq hV
    let G' : SimpleGraph (Fin (2 * n + 1)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hE' : #G'.edgeFinset = n ^ 2 + n + 1 := by rw [← iso.card_edgeFinset_eq, hE]
    have hnot := h G' hn hE'
    exact fun hfree ↦ hnot ((Iso.isEqualDegreePathFree_iff iso 3).mp hfree)
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hcard : Fintype.card (ULift.{u} (Fin (2 * n + 1))) = 2 * n + 1 := by simp
    have hE' : #(G.comap Equiv.ulift.{u}).edgeFinset = n ^ 2 + n + 1 := by
      rw [iso.card_edgeFinset_eq, hE]
    have hnot := h (G.comap Equiv.ulift.{u}) hn hcard hE'
    exact fun hfree ↦ hnot ((Iso.isEqualDegreePathFree_iff iso 3).mpr hfree)

/-- Sharpness witness for `n ≥ 2` in `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem`:
for `n = 1`, `completeGraph (Fin 3)` has `2 * 1 + 1 = 3` vertices, `1 ^ 2 + 1 + 1 = 3` edges, and
satisfies `IsEqualDegreePathFree _ 3`. -/
theorem erdosHajnalEqualDegreePathThreeProblem_at_one_witness :
    Fintype.card (Fin 3) = 2 * 1 + 1 ∧
      #(completeGraph (Fin 3)).edgeFinset = 1 ^ 2 + 1 + 1 ∧
      (completeGraph (Fin 3)).IsEqualDegreePathFree 3 := by
  refine ⟨rfl, ?_, ?_⟩
  · have hsum := (completeGraph (Fin 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2 := by
      intro v
      have hn : (completeGraph (Fin 3)).neighborFinset v = Finset.univ.erase v := by
        ext w
        simp [ne_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_erase_of_mem
        (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · rw [isEqualDegreePathFree_def]
    intro u v _ _ p hp hlen
    have hnodup := hp.support_nodup
    have hlen_supp : p.support.length = 4 := by simp [Walk.length_support, hlen]
    have hle := hnodup.length_le_card
    simp only [hlen_supp, Fintype.card_fin] at hle
    omega

end OpenConjectures

end SimpleGraph
