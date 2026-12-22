module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.DirectedHamiltonianReduction
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Undirected Hamiltonian Cycle: Karp Reduction and $\mathrm{NP}$-Completeness

This module defines the canonical undirected Hamiltonian Cycle decision language
`Computability.hamiltonianCycleLanguage` on `SimpleGraph.FinGraph`, proves membership in
`Computability.InNP SimpleGraph.encodeFinGraph`, constructs the classic 3-vertex-split
polynomial-time many-one Karp reduction `Computability.directedToUndirectedHamiltonian` from
`Computability.directedHamiltonianMinThreeLanguage`, and proves unconditionally under standard Lean
axioms that undirected Hamiltonian Cycle is $\mathrm{NP}$-complete.

## Mathematical overview

1. **Decision language and non-vacuity (`Computability.hamiltonianCycleLanguage`)**:
   A finite simple graph `I = ⟨n, G⟩ : SimpleGraph.FinGraph` belongs to
   `Computability.hamiltonianCycleLanguage` if and only if `3 ≤ n` and `G.IsHamiltonian`.
   Concrete yes- and no-instances are witnessed by `Computability.hcTriangleFinGraph` (`K₃`) and
   `Computability.emptyThreeFinGraph` (the edgeless graph on `Fin 3`).
2. **Membership in $\mathrm{NP}$ (`Computability.hamiltonianCycleLanguage_inNP`)**:
   Mapping `⟨n, G⟩ ↦ ⟨n, G.toDigraph⟩` preserves the row-major adjacency-matrix encoding bit-for-bit
   (`Digraph.encodeFinDigraph` coincides with `SimpleGraph.encodeFinGraph`) and preserves
   Hamiltonicity for `3 ≤ n` via `SimpleGraph.isHamiltonian_toDigraph_iff`, transferring
   `Computability.directedHamiltonianMinThreeLanguage_inNP` immediately to
   `Computability.hamiltonianCycleLanguage`.
3. **3-vertex-split Karp reduction and $\mathrm{NP}$-completeness**:
   For `I = ⟨n, D⟩ : Digraph.FinDigraph` with `3 ≤ n`,
   `Computability.directedToUndirectedHamiltonian` splits each vertex `v : Fin n` into a 3-vertex
   path `3*v — 3*v+1 — 3*v+2` (`in`, `mid`, `out`) and replaces each non-loop directed arc `u → v`
   with the undirected cross-edge `{3*u+2, 3*v}`; smaller instances map to
   `Computability.emptyThreeFinGraph`. Every degree-2 midpoint forces each triple to be traversed
   consecutively, and the bipartition of cross-edges between `out`- and `in`-vertices locks all
   triples into a single global orientation, yielding an exact Karp equivalence
   (`Computability.directedToUndirectedHamiltonian_mem_iff`). Composing with
   `Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree` establishes
   unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the
   $\mathrm{P} = \mathrm{NP}$ collapse criterion.

## Main declarations

- **Language & witnesses**: `Computability.hamiltonianCycleLanguage`,
  `Computability.hamiltonianCycleLanguage_def`,
  `Computability.mem_hamiltonianCycleLanguage_iff`,
  `Computability.hcTriangleFinGraph`, `Computability.emptyThreeFinGraph`,
  `Computability.hcTriangleFinGraph_mem_hamiltonianCycleLanguage`,
  `Computability.emptyThreeFinGraph_not_mem_hamiltonianCycleLanguage`,
  `Computability.exists_mem_and_not_mem_hamiltonianCycleLanguage`.
- **$\mathrm{NP}$ membership**: `Computability.hamiltonianCycleLanguage_inNP`.
- **3-vertex-split reduction**: `Computability.directedToUndirectedHamiltonian`,
  `Computability.directedToUndirectedHamiltonian_def`,
  `Computability.directedToUndirectedHamiltonian_mem_iff`,
  `Computability.computableInPolyTime_directedToUndirectedHamiltonian`,
  `Computability.polyTimeManyOneReducible_directedHamiltonianMinThree_hamiltonianCycle`,
  `Computability.polyTimeManyOneReducible_threeSAT_hamiltonianCycle`.
- **$\mathrm{NP}$-completeness & witnesses**:
  `Computability.hamiltonianCycleLanguage_isNPHard`,
  `Computability.hamiltonianCycleLanguage_isNPComplete`,
  `Computability.inP_hamiltonianCycleLanguage_iff_eq`,
  `Computability.directedToUndirectedHamiltonian_triangle_mem`,
  `Computability.directedToUndirectedHamiltonian_empty_not_mem`.

## References

* Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, Edward Lam, *A Numerically-safe
  Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition Problem*,
  arXiv:2607.15837 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Undirected Hamiltonian Cycle Decision Language and Witnesses -/

/-- Canonical undirected Hamiltonian Cycle decision language on `SimpleGraph.FinGraph`, requiring
at least `3` vertices (`3 ≤ I.1 ∧ I.2.IsHamiltonian`). -/
def hamiltonianCycleLanguage : Set SimpleGraph.FinGraph :=
  {I | 3 ≤ I.1 ∧ I.2.IsHamiltonian}

/-- Definitional unfolding of `Computability.hamiltonianCycleLanguage`. -/
lemma hamiltonianCycleLanguage_def :
    hamiltonianCycleLanguage = {I : SimpleGraph.FinGraph | 3 ≤ I.1 ∧ I.2.IsHamiltonian} := by
  rfl

@[simp, grind =]
lemma mem_hamiltonianCycleLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ hamiltonianCycleLanguage ↔ 3 ≤ I.1 ∧ I.2.IsHamiltonian := by
  rfl

/-- Concrete positive witness: the complete triangle graph `K₃` on `Fin 3`. -/
def hcTriangleFinGraph : SimpleGraph.FinGraph :=
  ⟨3, ⊤⟩

/-- Concrete negative witness: the edgeless graph `⊥` on `Fin 3`. -/
def emptyThreeFinGraph : SimpleGraph.FinGraph :=
  ⟨3, ⊥⟩

/-- `hcTriangleFinGraph` belongs to `hamiltonianCycleLanguage`. -/
theorem hcTriangleFinGraph_mem_hamiltonianCycleLanguage :
    hcTriangleFinGraph ∈ hamiltonianCycleLanguage := by
  refine ⟨le_rfl, ?_⟩
  change (⊤ : SimpleGraph (Fin 3)).IsHamiltonian
  rw [← SimpleGraph.isHamiltonian_toDigraph_iff (by decide : 3 ≤ Fintype.card (Fin 3))]
  refine (Digraph.isHamiltonian_iff_exists_equiv (by decide)).mpr ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
  rw [SimpleGraph.toDigraph_adj]
  fin_cases i <;> decide

/-- `emptyThreeFinGraph` does not belong to `hamiltonianCycleLanguage`. -/
theorem emptyThreeFinGraph_not_mem_hamiltonianCycleLanguage :
    emptyThreeFinGraph ∉ hamiltonianCycleLanguage := by
  rintro ⟨_, hham⟩
  have hdi : (⊥ : SimpleGraph (Fin 3)).toDigraph.IsHamiltonian :=
    (SimpleGraph.isHamiltonian_toDigraph_iff (by decide : 3 ≤ Fintype.card (Fin 3))).mpr hham
  have hbot : (⊥ : SimpleGraph (Fin 3)).toDigraph = (⊥ : Digraph (Fin 3)) := by
    ext x y
    simp
  rw [hbot] at hdi
  exact Digraph.not_isHamiltonian_bot hdi

/-- Non-vacuity: `hamiltonianCycleLanguage` contains explicit yes- and no-instances. -/
theorem exists_mem_and_not_mem_hamiltonianCycleLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ hamiltonianCycleLanguage ∧ I₂ ∉ hamiltonianCycleLanguage :=
  ⟨hcTriangleFinGraph, emptyThreeFinGraph,
    hcTriangleFinGraph_mem_hamiltonianCycleLanguage,
    emptyThreeFinGraph_not_mem_hamiltonianCycleLanguage⟩

/-! ### Section 2: Membership in $\mathrm{NP}$ via Bidirected Digraph Embedding -/

private def finGraphToDigraph (I : SimpleGraph.FinGraph) : Digraph.FinDigraph :=
  ⟨I.1, I.2.toDigraph⟩

private lemma encodeFinDigraph_finGraphToDigraph (I : SimpleGraph.FinGraph) :
    Digraph.encodeFinDigraph (finGraphToDigraph I) = SimpleGraph.encodeFinGraph I := by
  rw [Digraph.encodeFinDigraph_def, SimpleGraph.encodeFinGraph_def]
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

/-- Undirected Hamiltonian Cycle (`hamiltonianCycleLanguage`) belongs to
`InNP SimpleGraph.encodeFinGraph`. -/
theorem hamiltonianCycleLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph hamiltonianCycleLanguage := by
  have hcomp : ComputableInPolyTime SimpleGraph.encodeFinGraph Digraph.encodeFinDigraph
      finGraphToDigraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode
      encodeFinDigraph_finGraphToDigraph
  have hred : PolyTimeManyOneReducible SimpleGraph.encodeFinGraph Digraph.encodeFinDigraph
      hamiltonianCycleLanguage directedHamiltonianMinThreeLanguage :=
    polyTimeManyOneReducible_iff.mpr ⟨finGraphToDigraph, hcomp, fun I ↦ by
      simp only [mem_hamiltonianCycleLanguage_iff, mem_directedHamiltonianMinThreeLanguage_iff,
        finGraphToDigraph]
      exact and_congr_right fun h3 ↦
        (SimpleGraph.isHamiltonian_toDigraph_iff (by simpa using h3)).symm⟩
  exact directedHamiltonianMinThreeLanguage_inNP.of_manyOneReducible hred

/-! ### Section 3: 3-Vertex-Split Karp Reduction and Exact Correctness -/

private def splitGraph (I : Digraph.FinDigraph) : SimpleGraph (Fin (3 * I.1)) where
  Adj x y :=
    (x.val / 3 = y.val / 3 ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)) ∨
    (x.val / 3 ≠ y.val / 3 ∧
      ((x.val % 3 = 2 ∧ y.val % 3 = 0 ∧ I.2.Adj ⟨x.val / 3, by omega⟩ ⟨y.val / 3, by omega⟩) ∨
       (y.val % 3 = 2 ∧ x.val % 3 = 0 ∧ I.2.Adj ⟨y.val / 3, by omega⟩ ⟨x.val / 3, by omega⟩)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hq, h1 | h1⟩ | ⟨hne, ⟨hx, hy, ha⟩ | ⟨hy, hx, ha⟩⟩
    · exact Or.inl ⟨hq.symm, Or.inr h1⟩
    · exact Or.inl ⟨hq.symm, Or.inl h1⟩
    · exact Or.inr ⟨hne.symm, Or.inr ⟨hx, hy, ha⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨hy, hx, ha⟩⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h1⟩ | ⟨hne, _⟩ <;> omega⟩

/-- Classic 3-vertex-split Karp reduction from `directedHamiltonianMinThreeLanguage` to
`hamiltonianCycleLanguage`. For `3 ≤ I.1`, each vertex `v : Fin I.1` splits into the 3-vertex path
`3 * v — 3 * v + 1 — 3 * v + 2`, and each non-loop directed arc `u → v` becomes the undirected edge
`{3 * u + 2, 3 * v}`; instances with `I.1 < 3` map to `emptyThreeFinGraph`. -/
def directedToUndirectedHamiltonian (I : Digraph.FinDigraph) : SimpleGraph.FinGraph :=
  if 3 ≤ I.1 then
    ⟨3 * I.1,
      { Adj := fun x y ↦
          (x.val / 3 = y.val / 3 ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)) ∨
          (x.val / 3 ≠ y.val / 3 ∧
            ((x.val % 3 = 2 ∧ y.val % 3 = 0 ∧ I.2.Adj ⟨x.val / 3, by omega⟩ ⟨y.val / 3, by omega⟩) ∨
             (y.val % 3 = 2 ∧ x.val % 3 = 0 ∧ I.2.Adj ⟨y.val / 3, by omega⟩ ⟨x.val / 3, by omega⟩)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hq, h1 | h1⟩ | ⟨hne, ⟨hx, hy, ha⟩ | ⟨hy, hx, ha⟩⟩
          · exact Or.inl ⟨hq.symm, Or.inr h1⟩
          · exact Or.inl ⟨hq.symm, Or.inl h1⟩
          · exact Or.inr ⟨hne.symm, Or.inr ⟨hx, hy, ha⟩⟩
          · exact Or.inr ⟨hne.symm, Or.inl ⟨hy, hx, ha⟩⟩⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h1⟩ | ⟨hne, _⟩ <;> omega⟩ }⟩
  else
    emptyThreeFinGraph

/-- Definitional unfolding of `Computability.directedToUndirectedHamiltonian`. -/
lemma directedToUndirectedHamiltonian_def (I : Digraph.FinDigraph) :
    directedToUndirectedHamiltonian I =
      if 3 ≤ I.1 then
        ⟨3 * I.1,
          { Adj := fun x y ↦
              (x.val / 3 = y.val / 3 ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)) ∨
              (x.val / 3 ≠ y.val / 3 ∧
                ((x.val % 3 = 2 ∧ y.val % 3 = 0 ∧
                    I.2.Adj ⟨x.val / 3, by omega⟩ ⟨y.val / 3, by omega⟩) ∨
                 (y.val % 3 = 2 ∧ x.val % 3 = 0 ∧
                    I.2.Adj ⟨y.val / 3, by omega⟩ ⟨x.val / 3, by omega⟩)))
            symm := ⟨fun _ _ h ↦ by
              rcases h with ⟨hq, h1 | h1⟩ | ⟨hne, ⟨hx, hy, ha⟩ | ⟨hy, hx, ha⟩⟩
              · exact Or.inl ⟨hq.symm, Or.inr h1⟩
              · exact Or.inl ⟨hq.symm, Or.inl h1⟩
              · exact Or.inr ⟨hne.symm, Or.inr ⟨hx, hy, ha⟩⟩
              · exact Or.inr ⟨hne.symm, Or.inl ⟨hy, hx, ha⟩⟩⟩
            loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h1⟩ | ⟨_, _⟩ <;> omega⟩ }⟩
      else
        emptyThreeFinGraph := by
  rfl

private lemma directedToUndirectedHamiltonian_eq_split {I : Digraph.FinDigraph} (h3 : 3 ≤ I.1) :
    directedToUndirectedHamiltonian I = ⟨3 * I.1, splitGraph I⟩ := by
  rw [directedToUndirectedHamiltonian_def, ite_eq_left_iff.mpr fun h ↦ (h h3).elim]
  rfl

private lemma splitGraph_adj_of_mod_one {I : Digraph.FinDigraph} {x y : Fin (3 * I.1)}
    (hx : x.val % 3 = 1) (hadj : (splitGraph I).Adj x y) :
    y.val = 3 * (x.val / 3) ∨ y.val = 3 * (x.val / 3) + 2 := by
  rcases hadj with ⟨hq, h1 | h1⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, h0, _⟩⟩ <;> omega

private lemma splitGraph_adj_of_mod_two {I : Digraph.FinDigraph} {x y : Fin (3 * I.1)}
    (hx : x.val % 3 = 2) (hadj : (splitGraph I).Adj x y) :
    (y.val / 3 = x.val / 3 ∧ y.val % 3 = 1) ∨
    (y.val / 3 ≠ x.val / 3 ∧ y.val % 3 = 0 ∧
        I.2.Adj ⟨x.val / 3, by omega⟩ ⟨y.val / 3, by omega⟩) := by
  rcases hadj with ⟨hq, h1 | h1⟩ | ⟨hne, ⟨_, hy0, ha⟩ | ⟨_, hx0, _⟩⟩
  · omega
  · left; omega
  · right; exact ⟨hne.symm, hy0, ha⟩
  · omega

private lemma isHamiltonian_fin_iff {m : ℕ} (hm : 3 ≤ m) (G : SimpleGraph (Fin m)) :
    G.IsHamiltonian ↔
      ∃ e : Fin m ≃ Fin m,
        ∀ k : Fin m, G.Adj (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  rw [← SimpleGraph.isHamiltonian_toDigraph_iff (by rw [Fintype.card_fin]; exact hm),
    Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)]
  have htr : ∀ {r : ℕ} (hr : r = m),
      (∃ e : Fin r ≃ Fin m,
        ∀ k : Fin r,
          G.toDigraph.Adj (e k) (e ⟨(k.val + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)) ↔
      (∃ e : Fin m ≃ Fin m,
        ∀ k : Fin m, G.Adj (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
    rintro r rfl
    simp only [SimpleGraph.toDigraph_adj]
  exact htr (Fintype.card_fin m)

private lemma directedToUndirectedHamiltonian_complete (I : Digraph.FinDigraph)
    (h : I ∈ directedHamiltonianMinThreeLanguage) :
    directedToUndirectedHamiltonian I ∈ hamiltonianCycleLanguage := by
  rcases mem_directedHamiltonianMinThreeLanguage_iff.mp h with ⟨h3, hham⟩
  rw [directedToUndirectedHamiltonian_eq_split h3, mem_hamiltonianCycleLanguage_iff]
  dsimp only
  refine ⟨by omega, ?_⟩
  rw [isHamiltonian_fin_iff (by omega)]
  rw [Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)] at hham
  rcases hham with ⟨e0, he0⟩
  let e : Fin I.1 ≃ Fin I.1 := (finCongr (Fintype.card_fin I.1).symm).trans e0
  have he : ∀ i : Fin I.1,
      I.2.Adj (e i) (e ⟨(i.val + 1) % I.1, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hstep := he0 (finCongr (Fintype.card_fin I.1).symm i)
    have hmod :
        (((finCongr (Fintype.card_fin I.1).symm i).val + 1) % Fintype.card (Fin I.1)) =
        (i.val + 1) % I.1 := by
      simp [Fintype.card_fin]
    simpa [e, hmod] using hstep
  let F : Fin (3 * I.1) ≃ Fin (3 * I.1) :=
    { toFun := fun k ↦ ⟨3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3, by omega⟩
      invFun := fun k ↦ ⟨3 * (e.symm ⟨k.val / 3, by omega⟩).val + k.val % 3, by omega⟩
      left_inv := fun k ↦ by
        ext
        have hq : (3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3) / 3 =
            (e ⟨k.val / 3, by omega⟩).val := by
          omega
        have hr : (3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3) % 3 = k.val % 3 := by omega
        have hfin : (⟨(3 * (e ⟨k.val / 3, by omega⟩).val + k.val % 3) / 3, by omega⟩ : Fin I.1) =
            e ⟨k.val / 3, by omega⟩ := Fin.ext hq
        simp only [hfin, hr, Equiv.symm_apply_apply]
        omega
      right_inv := fun k ↦ by
        ext
        have hq :
            (3 * (e.symm ⟨k.val / 3, by omega⟩).val + k.val % 3) / 3 =
                (e.symm ⟨k.val / 3, by omega⟩).val :=
          by omega
        have hr : (3 * (e.symm ⟨k.val / 3, by omega⟩).val + k.val % 3) % 3 = k.val % 3 := by omega
        have hfin : (⟨(3 * (e.symm ⟨k.val / 3, by omega⟩).val +
            k.val % 3) / 3, by omega⟩ : Fin I.1) =
            e.symm ⟨k.val / 3, by omega⟩ := Fin.ext hq
        simp only [hfin, hr, Equiv.apply_symm_apply]
        omega }
  refine ⟨F, fun k ↦ ?_⟩
  let q : ℕ := k.val / 3
  let r : ℕ := k.val % 3
  have hq : q < I.1 := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · left
    have hlt : k.val + 1 < 3 * I.1 := by omega
    have hmod : (k.val + 1) % (3 * I.1) = k.val + 1 := Nat.mod_eq_of_lt hlt
    have hq' : (k.val + 1) / 3 = k.val / 3 := by omega
    have hfin : (⟨(k.val + 1) / 3, by omega⟩ : Fin I.1) = ⟨k.val / 3, hq⟩ := Fin.ext hq'
    simp only [F, Equiv.coe_fn_mk, hmod, hfin]
    refine ⟨by omega, Or.inl (by omega)⟩
  · left
    have hlt : k.val + 1 < 3 * I.1 := by omega
    have hmod : (k.val + 1) % (3 * I.1) = k.val + 1 := Nat.mod_eq_of_lt hlt
    have hq' : (k.val + 1) / 3 = k.val / 3 := by omega
    have hfin : (⟨(k.val + 1) / 3, by omega⟩ : Fin I.1) = ⟨k.val / 3, hq⟩ := Fin.ext hq'
    simp only [F, Equiv.coe_fn_mk, hmod, hfin]
    refine ⟨by omega, Or.inl (by omega)⟩
  · right
    have hnext_q : (k.val + 1) % (3 * I.1) / 3 = (q + 1) % I.1 := by
      by_cases hqn : q + 1 < I.1
      · have hlt : k.val + 1 < 3 * I.1 := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hqn]; omega
      · have hqeq : q + 1 = I.1 := by omega
        have hkeq : k.val + 1 = 3 * I.1 := by omega
        rw [hkeq, Nat.mod_self, hqeq, Nat.mod_self]
    have hnext_r : (k.val + 1) % (3 * I.1) % 3 = 0 := by
      by_cases hqn : q + 1 < I.1
      · have hlt : k.val + 1 < 3 * I.1 := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      · have hkeq : k.val + 1 = 3 * I.1 := by omega
        rw [hkeq, Nat.mod_self]
    have hq_ne : (q + 1) % I.1 ≠ q := by
      by_cases hqn : q + 1 < I.1
      · rw [Nat.mod_eq_of_lt hqn]; omega
      · have hqeq : q + 1 = I.1 := by omega
        rw [hqeq, Nat.mod_self]; omega
    have he_ne : e ⟨q, hq⟩ ≠ e ⟨(q + 1) % I.1, Nat.mod_lt _ (by omega)⟩ := fun heq ↦
      hq_ne (congrArg Fin.val (e.injective heq)).symm
    have hfx_q : (F k).val / 3 = (e ⟨q, hq⟩).val := by
      simp only [F, Equiv.coe_fn_mk]; dsimp only [q]; omega
    have hfx_r : (F k).val % 3 = 2 := by simp only [F, Equiv.coe_fn_mk]; omega
    have hfy_q : (F ⟨(k.val + 1) % (3 * I.1), Nat.mod_lt _ (by omega)⟩).val / 3 =
        (e ⟨(q + 1) % I.1, Nat.mod_lt _ (by omega)⟩).val := by
      have hmod_lt : (k.val + 1) % (3 * I.1) < 3 * I.1 := Nat.mod_lt _ (by omega)
      have hfin : (⟨(k.val + 1) % (3 * I.1) / 3, by omega⟩ : Fin I.1) =
          ⟨(q + 1) % I.1, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; exact hnext_q)
      simp only [F, Equiv.coe_fn_mk, hfin]; omega
    have hfy_r : (F ⟨(k.val + 1) % (3 * I.1), Nat.mod_lt _ (by omega)⟩).val % 3 = 0 := by
      simp only [F, Equiv.coe_fn_mk]; omega
    refine ⟨by rw [hfx_q, hfy_q]; exact fun heq ↦ he_ne (Fin.ext heq),
      Or.inl ⟨hfx_r, hfy_r, ?_⟩⟩
    have hu : (⟨(F k).val / 3, by omega⟩ : Fin I.1) = e ⟨q, hq⟩ := Fin.ext hfx_q
    have hv : (⟨(F ⟨(k.val +
        1) % (3 * I.1), Nat.mod_lt _ (by omega)⟩).val / 3, by omega⟩ : Fin I.1) =
        e ⟨(q + 1) % I.1, Nat.mod_lt _ (by omega)⟩ := Fin.ext hfy_q
    rw [hu, hv]
    exact he ⟨q, hq⟩

private lemma fin_one_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) : (1 : Fin m) + 1 = 2 := by
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)]

private lemma fin_two_add_one {m : ℕ} [NeZero m] (hm : 4 ≤ m) : (2 : Fin m) + 1 = 3 := by
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 2 < m), Nat.mod_eq_of_lt (by omega : 3 < m)]

private lemma fin_three_add_one {m : ℕ} [NeZero m] (hm : 5 ≤ m) : (3 : Fin m) + 1 = 4 := by
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 3 < m), Nat.mod_eq_of_lt (by omega : 4 < m)]

private lemma fin_add_two_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (k : Fin m) : k + 2 ≠ k := by
  intro h
  have h20 : (2 : Fin m) = 0 := by
    calc (2 : Fin m) = (k + 2) - k := by rw [add_sub_cancel_left]
      _ = k - k := by rw [h]
      _ = 0 := sub_self k
  have hval : (2 : Fin m).val = 0 := congrArg Fin.val h20
  simp [Nat.mod_eq_of_lt (by omega : 2 < m)] at hval

private lemma fin_sub_one_ne_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (k : Fin m) :
    k - 1 ≠ k + 1 := by
  intro h
  have h2 : (k - 1) + 2 = k - 1 := by
    calc (k - 1) + 2 = (k - 1) + (1 + 1) := by rw [fin_one_add_one hm]
      _ = (k - 1 + 1) + 1 := by rw [add_assoc]
      _ = k + 1 := by rw [sub_add_cancel]
      _ = k - 1 := h.symm
  exact fin_add_two_ne_self hm (k - 1) h2

private lemma splitGraph_cycle_step {I : Digraph.FinDigraph} (h3 : 3 ≤ I.1) [NeZero (3 * I.1)]
    {e : Fin (3 * I.1) ≃ Fin (3 * I.1)}
    (hadj : ∀ k : Fin (3 * I.1), (splitGraph I).Adj (e k) (e (k + 1)))
    {k : Fin (3 * I.1)} (hk1 : (e k).val % 3 = 1) (hk2 : (e (k + 1)).val % 3 = 2) :
    (e (k + 3)).val % 3 = 1 ∧ (e (k + 4)).val % 3 = 2 ∧
      I.2.Adj ⟨(e k).val / 3, by omega⟩ ⟨(e (k + 3)).val / 3, by omega⟩ := by
  have hm : 3 ≤ 3 * I.1 := by omega
  have h12 : (1 : Fin (3 * I.1)) + 1 = 2 := fin_one_add_one hm
  have h23 : (2 : Fin (3 * I.1)) + 1 = 3 := fin_two_add_one (by omega)
  have h34 : (3 : Fin (3 * I.1)) + 1 = 4 := fin_three_add_one (by omega)
  have hq1 : (e (k + 1)).val / 3 = (e k).val / 3 := by
    rcases splitGraph_adj_of_mod_one hk1 (hadj k) with h0 | h2 <;> omega
  have hstep2 := splitGraph_adj_of_mod_two hk2 (hadj (k + 1))
  have h11 : k + 1 + 1 = k + 2 := by rw [add_assoc, h12]
  have h2not1 : ¬ ((e (k + 1 + 1)).val / 3 = (e (k + 1)).val / 3 ∧
      (e (k + 1 + 1)).val % 3 = 1) := by
    rintro ⟨hq2, hr2⟩
    have heq : e (k + 2) = e k := by
      rw [h11] at hq2 hr2
      exact Fin.ext (by omega)
    exact fin_add_two_ne_self hm k (e.injective heq)
  rcases hstep2.resolve_left h2not1 with ⟨_, hr2, hadjD⟩
  rw [h11] at hr2 hadjD
  let v : ℕ := (e (k + 2)).val / 3
  have hv : v < I.1 := by omega
  let midV : Fin (3 * I.1) := ⟨3 * v + 1, by omega⟩
  let j : Fin (3 * I.1) := e.symm midV
  have hj : e j = midV := e.apply_symm_apply midV
  have hj_mod : (e j).val % 3 = 1 := by rw [hj]; dsimp [midV]; omega
  have hj_q : (e j).val / 3 = v := by rw [hj]; dsimp [midV]; omega
  have hadj_prev : (splitGraph I).Adj (e j) (e (j - 1)) := by
    have h := hadj (j - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  have hadj_next : (splitGraph I).Adj (e j) (e (j + 1)) := hadj j
  have hprev := splitGraph_adj_of_mod_one hj_mod hadj_prev
  have hnext := splitGraph_adj_of_mod_one hj_mod hadj_next
  rw [hj_q] at hprev hnext
  have hne : (e (j - 1)).val ≠ (e (j + 1)).val := fun hval ↦
    fin_sub_one_ne_add_one hm j (e.injective (Fin.ext hval))
  have hprev_eq_or : (e (j - 1)).val = 3 * v ∨ (e (j + 1)).val = 3 * v := by omega
  have hk2_val : (e (k + 2)).val = 3 * v := by omega
  have hj_eq : j = k + 3 := by
    rcases hprev_eq_or with hpl | hnr
    · have hj1 : j - 1 = k + 2 := e.injective (Fin.ext (hpl.trans hk2_val.symm))
      calc j = (j - 1) + 1 := (sub_add_cancel j 1).symm
        _ = (k + 2) + 1 := by rw [hj1]
        _ = k + 3 := by rw [add_assoc, h23]
    · exfalso
      have hj1 : j + 1 = k + 2 := e.injective (Fin.ext (hnr.trans hk2_val.symm))
      have hjk1 : j = k + 1 := by
        calc j = (j + 1) - 1 := (add_sub_cancel_right j 1).symm
          _ = (k + 2) - 1 := by rw [hj1]
          _ = (k + 1 + 1) - 1 := by rw [← h11]
          _ = k + 1 := add_sub_cancel_right (k + 1) 1
      rw [hjk1] at hj_mod
      omega
  have hk3_mod : (e (k + 3)).val % 3 = 1 := by rw [← hj_eq]; exact hj_mod
  have hk3_q : (e (k + 3)).val / 3 = v := by rw [← hj_eq]; exact hj_q
  have hk4_val : (e (k + 4)).val = 3 * v + 2 := by
    have h4 : j + 1 = k + 4 := by rw [hj_eq, add_assoc, h34]
    have hprev_v : (e (j - 1)).val = 3 * v := by
      have hjm : j - 1 = k + 2 := by
        rw [hj_eq, ← h23, ← add_assoc, add_sub_cancel_right]
      rw [hjm, hk2_val]
    rw [← h4]
    omega
  refine ⟨hk3_mod, by omega, ?_⟩
  have hu : (⟨(e k).val / 3, by omega⟩ : Fin I.1) = ⟨(e (k + 1)).val / 3, by omega⟩ :=
    Fin.ext hq1.symm
  have hw : (⟨(e (k + 3)).val / 3, by omega⟩ : Fin I.1) = ⟨(e (k + 2)).val / 3, by omega⟩ :=
    Fin.ext hk3_q
  rw [hu, hw]
  exact hadjD

private lemma directedToUndirectedHamiltonian_sound (I : Digraph.FinDigraph)
    (h : directedToUndirectedHamiltonian I ∈ hamiltonianCycleLanguage) :
    I ∈ directedHamiltonianMinThreeLanguage := by
  by_cases h3 : 3 ≤ I.1
  · rw [directedToUndirectedHamiltonian_eq_split h3, mem_hamiltonianCycleLanguage_iff] at h
    dsimp only at h
    rw [mem_directedHamiltonianMinThreeLanguage_iff]
    refine ⟨h3, ?_⟩
    have hham := (isHamiltonian_fin_iff (by omega) (splitGraph I)).mp h.2
    rcases hham with ⟨e0, he0⟩
    have : NeZero (3 * I.1) := ⟨by omega⟩
    have he0' : ∀ k : Fin (3 * I.1), (splitGraph I).Adj (e0 k) (e0 (k + 1)) := by
      intro k
      have hval : (k + 1 : Fin (3 * I.1)) =
          ⟨(k.val + 1) % (3 * I.1), Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 3 * I.1)]
      rw [hval]
      exact he0 k
    let k0 : Fin (3 * I.1) := e0.symm ⟨1, by omega⟩
    let e1 : Fin (3 * I.1) ≃ Fin (3 * I.1) := (Equiv.addLeft k0).trans e0
    have he1_0 : (e1 0).val = 1 := by
      change (e0 (k0 + 0)).val = 1
      rw [add_zero, e0.apply_symm_apply]
    have he1_adj : ∀ k : Fin (3 * I.1), (splitGraph I).Adj (e1 k) (e1 (k + 1)) := by
      intro k
      change (splitGraph I).Adj (e0 (k0 + k)) (e0 (k0 + (k + 1)))
      rw [← add_assoc]
      exact he0' (k0 + k)
    have h1_mod : (e1 0).val % 3 = 1 := by rw [he1_0]
    have hnext1 := splitGraph_adj_of_mod_one h1_mod (he1_adj 0)
    have hprev1 := splitGraph_adj_of_mod_one h1_mod (by
      have h := he1_adj (-1)
      rw [neg_add_cancel] at h
      exact h.symm)
    rw [he1_0, zero_add] at hnext1
    rw [he1_0] at hprev1
    have hne1 : (e1 1).val ≠ (e1 (-1)).val := fun hv ↦ by
      have heq : (1 : Fin (3 * I.1)) = -1 := e1.injective (Fin.ext hv)
      have h2 : (-1 : Fin (3 * I.1)) + 2 = -1 := by
        calc (-1 : Fin (3 * I.1)) + 2
            = (-1 : Fin (3 * I.1)) + (1 + 1) := by rw [fin_one_add_one (by omega)]
          _ = (-1 + 1) + 1 := by rw [add_assoc]
          _ = 1 := by rw [neg_add_cancel, zero_add]
          _ = -1 := heq
      exact fin_add_two_ne_self (by omega) (-1) h2
    have hex_oriented :
        ∃ e : Fin (3 * I.1) ≃ Fin (3 * I.1),
          (∀ k : Fin (3 * I.1), (splitGraph I).Adj (e k) (e (k + 1))) ∧
          (e 0).val % 3 = 1 ∧ (e 1).val % 3 = 2 := by
      rcases hnext1 with hn0 | hn2
      · refine ⟨(Equiv.neg (Fin (3 * I.1))).trans e1, fun k ↦ ?_, ?_, ?_⟩
        · change (splitGraph I).Adj (e1 (-k)) (e1 (-(k + 1)))
          have h := he1_adj (-(k + 1))
          have hadd : -(k + 1) + 1 = -k := by abel
          rw [hadd] at h
          exact h.symm
        · change (e1 (-0)).val % 3 = 1
          rw [neg_zero]; exact h1_mod
        · change (e1 (-1)).val % 3 = 2
          omega
      · exact ⟨e1, he1_adj, h1_mod, by omega⟩
    rcases hex_oriented with ⟨e, hadj, h0, h1⟩
    let idx : ℕ → Fin (3 * I.1) := fun m ↦ ⟨(3 * m) % (3 * I.1), Nat.mod_lt _ (by omega)⟩
    have hidx_zero : idx 0 = 0 := Fin.ext (by simp [idx])
    have hidx_succ : ∀ m : ℕ, idx (m + 1) = idx m + 3 := fun m ↦ by
      apply Fin.ext
      dsimp only [idx]
      rw [Fin.val_add]
      have h3m : (3 : Fin (3 * I.1)).val = 3 := by
        simp [Nat.mod_eq_of_lt (by omega : 3 < 3 * I.1)]
      rw [h3m, Nat.mod_add_mod, Nat.mul_add, Nat.mul_one]
    have h34 : (3 : Fin (3 * I.1)) + 1 = 4 := fin_three_add_one (by omega)
    let vert : Fin (3 * I.1) → Fin I.1 := fun k ↦ ⟨(e k).val / 3, by omega⟩
    have hind : ∀ m : ℕ,
        (e (idx m)).val % 3 = 1 ∧
        (e (idx m + 1)).val % 3 = 2 ∧
        I.2.Adj (vert (idx m)) (vert (idx (m + 1))) := by
      intro m
      induction m with
      | zero =>
        rw [hidx_succ 0, hidx_zero, zero_add]
        have hstep := splitGraph_cycle_step h3 hadj h0 (by simpa using h1)
        exact ⟨h0, h1, hstep.2.2⟩
      | succ m ih =>
        rcases ih with ⟨hm1, hm2, _⟩
        have hstep := splitGraph_cycle_step h3 hadj hm1 hm2
        have hcast1 : idx (m + 1) + 1 = idx m + 4 := by rw [hidx_succ m, add_assoc, h34]
        have hm1' : (e (idx (m + 1))).val % 3 = 1 := by rw [hidx_succ m]; exact hstep.1
        have hm2' : (e (idx (m + 1) + 1)).val % 3 = 2 := by rw [hcast1]; exact hstep.2.1
        have hstep' := splitGraph_cycle_step h3 hadj hm1' hm2'
        rw [hidx_succ (m + 1)]
        exact ⟨hm1', hm2', hstep'.2.2⟩
    let g : Fin I.1 → Fin I.1 := fun i ↦ vert ⟨3 * i.val, by omega⟩
    have hidx_lt : ∀ i : Fin I.1, idx i.val = ⟨3 * i.val, by omega⟩ := by
      intro i
      apply Fin.ext
      dsimp only [idx]
      exact Nat.mod_eq_of_lt (by omega)
    have hginj : Function.Injective g := by
      intro i j hij
      have hq : (e ⟨3 * i.val, by omega⟩).val / 3 = (e ⟨3 * j.val, by omega⟩).val / 3 :=
        congrArg Fin.val hij
      have hri : (e ⟨3 * i.val, by omega⟩).val % 3 = 1 := by
        rw [← hidx_lt i]; exact (hind i.val).1
      have hrj : (e ⟨3 * j.val, by omega⟩).val % 3 = 1 := by
        rw [← hidx_lt j]; exact (hind j.val).1
      have heq : e ⟨3 * i.val, by omega⟩ = e ⟨3 * j.val, by omega⟩ := Fin.ext (by omega)
      have hfin := congrArg Fin.val (e.injective heq)
      dsimp only at hfin
      exact Fin.ext (by omega)
    let gEquiv : Fin I.1 ≃ Fin I.1 :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    rw [Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)]
    refine ⟨(finCongr (Fintype.card_fin I.1)).trans gEquiv, fun i ↦ ?_⟩
    let i0 : Fin I.1 := finCongr (Fintype.card_fin I.1) i
    let i1 : Fin I.1 := ⟨(i0.val + 1) % I.1, Nat.mod_lt _ (by omega)⟩
    have hstep := (hind i0.val).2.2
    have hnext_idx : idx (i0.val + 1) = ⟨3 * i1.val, by omega⟩ := by
      apply Fin.ext
      dsimp only [idx, i1]
      by_cases hlt : i0.val + 1 < I.1
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      · have hi0 : i0.val + 1 = I.1 := by omega
        rw [hi0, Nat.mod_self, Nat.mod_self, mul_zero]
    rw [hidx_lt i0, hnext_idx] at hstep
    have harg1 : (finCongr (Fintype.card_fin I.1) i) = i0 := rfl
    have harg2 :
        finCongr (Fintype.card_fin I.1)
          ⟨(i.val + 1) % Fintype.card (Fin I.1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = i1 := by
      ext
      simp [i0, i1, Fintype.card_fin]
    change I.2.Adj (gEquiv (finCongr (Fintype.card_fin I.1) i))
      (gEquiv (finCongr (Fintype.card_fin I.1)
        ⟨(i.val + 1) % Fintype.card (Fin I.1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
    rw [harg1, harg2]
    exact hstep
  · exfalso
    rw [directedToUndirectedHamiltonian_def, ite_eq_right_iff.mpr fun hge ↦ (h3 hge).elim] at h
    exact emptyThreeFinGraph_not_mem_hamiltonianCycleLanguage h

/-- Exact Karp equivalence for `directedToUndirectedHamiltonian`: the 3-vertex-split graph is an
undirected Hamiltonian graph on at least `3` vertices if and only if the input digraph belongs to
`directedHamiltonianMinThreeLanguage`. -/
theorem directedToUndirectedHamiltonian_mem_iff (I : Digraph.FinDigraph) :
    directedToUndirectedHamiltonian I ∈ hamiltonianCycleLanguage ↔
      I ∈ directedHamiltonianMinThreeLanguage :=
  ⟨directedToUndirectedHamiltonian_sound I, directedToUndirectedHamiltonian_complete I⟩

/-! ### Section 4: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma flatMap_finRange_getElem (n : ℕ) (p : Fin n → Fin n → Bool) (i j : Fin n) :
    ((List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ p a b)[i.val * n + j.val]'(by
      simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
        List.sum_replicate, smul_eq_mul]
      nlinarith [i.isLt, j.isLt]) = p i j := by
  let f : Fin n → List Bool := fun a ↦ (List.finRange n).map fun b ↦ p a b
  have hlen : ∀ a, (f a).length = n := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * n + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * n + j.val - (f a).length = k * n + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange n) i.val (by simp)
  simpa [f] using hres

private lemma encodeFinGraph_getElem (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G)[i.val * G.1 + j.val]'(by
        rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.isLt, j.isLt]) =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  classical
  have hdef := SimpleGraph.encodeFinGraph_def G
  simp only [hdef]
  exact flatMap_finRange_getElem G.1 (fun a b ↦ decide (G.2.Adj a b)) i j

private lemma getD_encodeFinDigraph_of_lt (I : Digraph.FinDigraph) (i j : Fin I.1) :
    (Digraph.encodeFinDigraph I).getD (i.val * I.1 + j.val) false = true ↔ I.2.Adj i j := by
  classical
  have hlen : i.val * I.1 + j.val < (Digraph.encodeFinDigraph I).length := by
    rw [Digraph.length_encodeFinDigraph]; nlinarith [i.isLt, j.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hdef := Digraph.encodeFinDigraph_def I
  simp only [hdef]
  rw [flatMap_finRange_getElem I.1 (fun a b ↦ decide (I.2.Adj a b)) i j]
  simp

private lemma computableInPolyTime_finDigraph_card :
    ComputableInPolyTime Digraph.encodeFinDigraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length Digraph.encodeFinDigraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [Digraph.length_encodeFinDigraph, Nat.sqrt_eq]

private lemma computableInPolyTime_splitGraphCore :
    ComputableInPolyTime Digraph.encodeFinDigraph SimpleGraph.encodeFinGraph
      (fun I : Digraph.FinDigraph ↦ (⟨3 * I.1, splitGraph I⟩ : SimpleGraph.FinGraph)) := by
  let enc := encodeProdList Digraph.encodeFinDigraph unaryUnit
  have hD : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : Digraph.FinDigraph × ℕ ↦ Digraph.encodeFinDigraph q.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hk : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.2) := psnd
  have hn0 := computableInPolyTime_finDigraph_card
  have hN0 : ComputableInPolyTime Digraph.encodeFinDigraph unaryUnit (fun I ↦ 3 * I.1) :=
    pmul (pconst 3) hn0
  have hn : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.1.1) :=
    pfst.comp hn0
  have hN := pmul (pconst 3) hn
  have hx := pdiv hk hN
  have hy := pmod hk hN
  have hux := pdiv hx (pconst 3)
  have huy := pdiv hy (pconst 3)
  have hrx := pmod hx (pconst 3)
  have hry := pmod hy (pconst 3)
  have hsame := (peq hux huy).and
    ((peq (padd hx (pconst 1)) hy).or (peq (padd hy (pconst 1)) hx))
  have hcross1 := ((peq hrx (pconst 2)).and (peq hry (pconst 0))).and
    (pgetD hD (padd (pmul hux hn) huy))
  have hcross2 := ((peq hry (pconst 2)).and (peq hrx (pconst 0))).and
    (pgetD hD (padd (pmul huy hn) hux))
  have hentry := hsame.or ((peq hux huy).not.and (hcross1.or hcross2))
  refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun I ↦ ?_
  let G : SimpleGraph.FinGraph := ⟨3 * I.1, splitGraph I⟩
  refine List.ext_getElem
    (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range])
    fun k hk1 _ ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  have hpos : 0 < 3 * I.1 := by
    by_contra h0
    have h0' : 3 * I.1 = 0 := by omega
    simp only [h0', mul_zero] at hk1
    exact Nat.not_lt_zero k hk1
  let x : Fin (3 * I.1) := ⟨k / (3 * I.1), Nat.div_lt_of_lt_mul hk1⟩
  let y : Fin (3 * I.1) := ⟨k % (3 * I.1), Nat.mod_lt k hpos⟩
  have hmul : x.val * (3 * I.1) + y.val = k := by
    dsimp [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod k (3 * I.1)
  have hget := encodeFinGraph_getElem G x y
  simp only [G, hmul] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  have hux_lt : x.val / 3 < I.1 := by omega
  have huy_lt : y.val / 3 < I.1 := by omega
  have hbit1 := getD_encodeFinDigraph_of_lt I ⟨x.val / 3, hux_lt⟩ ⟨y.val / 3, huy_lt⟩
  have hbit2 := getD_encodeFinDigraph_of_lt I ⟨y.val / 3, huy_lt⟩ ⟨x.val / 3, hux_lt⟩
  dsimp only [x, y] at hbit1 hbit2
  change (splitGraph I).Adj x y ↔ _
  dsimp only [splitGraph, x, y]
  simp only [hbit1, hbit2, and_assoc]

/-- The 3-vertex-split Karp reduction `directedToUndirectedHamiltonian` is computable in polynomial
time from `Digraph.encodeFinDigraph` to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_directedToUndirectedHamiltonian :
    ComputableInPolyTime Digraph.encodeFinDigraph SimpleGraph.encodeFinGraph
      directedToUndirectedHamiltonian := by
  refine (ComputableInPolyTime.ite (ple (pconst 3) computableInPolyTime_finDigraph_card)
    computableInPolyTime_splitGraphCore
    (pconst (eb := SimpleGraph.encodeFinGraph) emptyThreeFinGraph)).of_eq fun I ↦ ?_
  by_cases h3 : 3 ≤ I.1
  · rw [directedToUndirectedHamiltonian_eq_split h3]
    simp [h3]
  · rw [directedToUndirectedHamiltonian_def]
    simp [h3]

/-- Polynomial-time many-one reduction from `directedHamiltonianMinThreeLanguage` to
`hamiltonianCycleLanguage`. -/
theorem polyTimeManyOneReducible_directedHamiltonianMinThree_hamiltonianCycle :
    PolyTimeManyOneReducible Digraph.encodeFinDigraph SimpleGraph.encodeFinGraph
      directedHamiltonianMinThreeLanguage hamiltonianCycleLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨directedToUndirectedHamiltonian, computableInPolyTime_directedToUndirectedHamiltonian,
      fun I ↦ (directedToUndirectedHamiltonian_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
`hamiltonianCycleLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_hamiltonianCycle :
    PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage hamiltonianCycleLanguage :=
  polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree.trans
    polyTimeManyOneReducible_directedHamiltonianMinThree_hamiltonianCycle

/-- Undirected Hamiltonian Cycle (`hamiltonianCycleLanguage`) is unconditionally
$\mathrm{NP}$-hard under `SimpleGraph.encodeFinGraph`. -/
theorem hamiltonianCycleLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph hamiltonianCycleLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_hamiltonianCycle

/-- Undirected Hamiltonian Cycle (`hamiltonianCycleLanguage`) is unconditionally
$\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem hamiltonianCycleLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph hamiltonianCycleLanguage :=
  IsNPComplete.of_threeSAT_reducible hamiltonianCycleLanguage_inNP
    polyTimeManyOneReducible_threeSAT_hamiltonianCycle

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `hamiltonianCycleLanguage`:
`hamiltonianCycleLanguage` belongs to `InP SimpleGraph.encodeFinGraph` if and only if
`InP SimpleGraph.encodeFinGraph` and `InNP SimpleGraph.encodeFinGraph` coincide. -/
theorem inP_hamiltonianCycleLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph hamiltonianCycleLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  hamiltonianCycleLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness:
`directedToUndirectedHamiltonian directedTriangleFinDigraph` belongs to
`hamiltonianCycleLanguage`. -/
theorem directedToUndirectedHamiltonian_triangle_mem :
    directedToUndirectedHamiltonian directedTriangleFinDigraph ∈ hamiltonianCycleLanguage :=
  (directedToUndirectedHamiltonian_mem_iff directedTriangleFinDigraph).mpr
    directedTriangleFinDigraph_mem_minThree

/-- Concrete negative reduction witness: `directedToUndirectedHamiltonian emptyThreeFinDigraph`
does not belong to `hamiltonianCycleLanguage`. -/
theorem directedToUndirectedHamiltonian_empty_not_mem :
    directedToUndirectedHamiltonian emptyThreeFinDigraph ∉ hamiltonianCycleLanguage :=
  fun h ↦ emptyThreeFinDigraph_not_mem_minThree
    ((directedToUndirectedHamiltonian_mem_iff emptyThreeFinDigraph).mp h)

end Computability
