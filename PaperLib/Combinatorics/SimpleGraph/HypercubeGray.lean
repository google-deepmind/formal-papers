/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Combinatorics.Words.GrayCode

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hypercube Gray Codes, Hamiltonian Laceability, and Punctured Hypercubes

This module connects binary Gray codes (`PaperLib.List.IsHammingStep`,
`PaperLib.List.IsGrayCode`, `PaperLib.List.IsCyclicGrayCode`, `PaperLib.List.brgc`) with
Hamiltonian paths, Hamiltonian cycles, Hamiltonian-laceability, and $1$-fault-tolerant
Hamiltonian-laceability on the binary hypercube graph `SimpleGraph.hypercubeGraph` ($Q_n$) and
its punctured subgraphs `(hypercubeGraph n).deleteVertex w` ($Q_n - w$):

1. **Word realization**: canonical bijection `PaperLib.SimpleGraph.hypercubeVertexEquivListBool`
   identifying `Fin n → Bool` with `{ω : List Bool // ω.length = n}`, transporting
   `hypercubeGraph n` adjacency directly to `PaperLib.List.IsHammingStep`.
2. **Chains and hypercube Hamiltonicity**: general walk construction
   `PaperLib.SimpleGraph.walkOfChain`, `PaperLib.SimpleGraph.isHamiltonian_walkOfChain`,
   `PaperLib.SimpleGraph.exists_walk_isHamiltonian_of_chain`,
   `PaperLib.SimpleGraph.hasHamiltonianPath_of_chain`, and
   `PaperLib.SimpleGraph.isHamiltonian_of_cyclic_chain`, yielding
   `PaperLib.SimpleGraph.hasHamiltonianPath_hypercubeGraph` for all `n : ℕ` and
   `PaperLib.SimpleGraph.isHamiltonian_hypercubeGraph` for `2 ≤ n` via `PaperLib.List.brgc`.
3. **Hamming-chain parity and exact BRGC indexing**: alternating bit-sum parity
   `PaperLib.SimpleGraph.neg_one_pow_bitSum_getElem_of_isChain` along arbitrary Hamming-step
   chains and the exact Gray-to-binary index formula `PaperLib.SimpleGraph.brgcIndex` locating
   every word `ω` in `PaperLib.List.brgc ω.length`.
4. **Hamiltonian-laceability and punctured hypercubes**: Hamiltonian-laceability of $Q_n$
   (`PaperLib.SimpleGraph.exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist`,
   `PaperLib.SimpleGraph.exists_isHamiltonian_walk_hypercubeGraph_iff`,
   `PaperLib.SimpleGraph.isHamiltonianLaceable_hypercubeGraph`), $1$-fault-tolerant
   Hamiltonian-laceability of $Q_n - w$
   (`PaperLib.SimpleGraph.exists_isHamiltonian_walk_deleteVertex_hypercubeGraph`,
   `PaperLib.SimpleGraph.exists_isHamiltonian_walk_deleteVertex_hypercubeGraph_iff`,
   `PaperLib.SimpleGraph.isHamiltonianLaceable_deleteVertex_hypercubeGraph`), and traceability
   `PaperLib.SimpleGraph.hasHamiltonianPath_deleteVertex_hypercubeGraph` for `1 ≤ n`.
5. **Boundary and sharpness witnesses**: sharp boundary lemmas at `n = 0, 1` and non-Hamiltonicity
   of $Q_n - w$ for `2 ≤ n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.hypercubeVertexEquivListBool`, `PaperLib.SimpleGraph.walkOfChain`,
  `PaperLib.SimpleGraph.brgcIndex`, `PaperLib.SimpleGraph.allFalse`,
  `PaperLib.SimpleGraph.allTrue`, `PaperLib.SimpleGraph.singleTrue`: word realization,
  adjacency-chain walks, exact BRGC indexing, and distinguished hypercube vertices.

## Main results

* `PaperLib.SimpleGraph.hypercubeGraph_adj_symm_iff_isHammingStep`,
  `PaperLib.SimpleGraph.hypercubeGraph_adj_iff_isHammingStep`: hypercube adjacency via
  `PaperLib.List.IsHammingStep`.
* `PaperLib.SimpleGraph.isHamiltonian_walkOfChain`,
  `PaperLib.SimpleGraph.exists_walk_isHamiltonian_of_chain`,
  `PaperLib.SimpleGraph.hasHamiltonianPath_of_chain`,
  `PaperLib.SimpleGraph.isHamiltonian_of_cyclic_chain`,
  `PaperLib.SimpleGraph.hasHamiltonianPath_hypercubeGraph`,
  `PaperLib.SimpleGraph.isHamiltonian_hypercubeGraph`,
  `PaperLib.SimpleGraph.isHamiltonian_hypercubeGraph_iff`: Hamiltonian paths and cycles on $Q_n$.
* `PaperLib.SimpleGraph.neg_one_pow_bitSum_getElem_of_isChain`,
  `PaperLib.SimpleGraph.neg_one_pow_bitSum_brgc_getElem`,
  `PaperLib.SimpleGraph.brgc_getElem_brgcIndex`,
  `PaperLib.SimpleGraph.brgc_getElem_eq_iff`,
  `PaperLib.SimpleGraph.even_brgcIndex_iff_even_bitSum`: Hamming-chain parity alternation and
  exact BRGC position and parity characterization.
* `PaperLib.SimpleGraph.exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist`,
  `PaperLib.SimpleGraph.exists_isHamiltonian_walk_hypercubeGraph_iff`,
  `PaperLib.SimpleGraph.isHamiltonianLaceable_hypercubeGraph`,
  `PaperLib.SimpleGraph.exists_isHamiltonian_walk_deleteVertex_hypercubeGraph`,
  `PaperLib.SimpleGraph.exists_isHamiltonian_walk_deleteVertex_hypercubeGraph_iff`,
  `PaperLib.SimpleGraph.isHamiltonianLaceable_deleteVertex_hypercubeGraph`,
  `PaperLib.SimpleGraph.hasHamiltonianPath_deleteVertex_hypercubeGraph`,
  `PaperLib.SimpleGraph.hasHamiltonianPath_deleteVertex_allFalse_hypercubeGraph`:
  Hamiltonian-laceability of $Q_n$ and $1$-fault-tolerant Hamiltonian-laceability of $Q_n - w$.
* `PaperLib.SimpleGraph.isHamiltonian_hypercubeGraph_zero`,
  `PaperLib.SimpleGraph.not_exists_isHamiltonianCycle_hypercubeGraph_zero`,
  `PaperLib.SimpleGraph.not_isHamiltonian_hypercubeGraph_one`,
  `PaperLib.SimpleGraph.not_hasHamiltonianPath_deleteVertex_allFalse_hypercubeGraph_zero`,
  `PaperLib.SimpleGraph.not_exists_isHamiltonian_walk_hypercubeGraph_same_one`,
  `PaperLib.SimpleGraph.not_isHamiltonian_deleteVertex_hypercubeGraph`: boundary and sharpness
  witnesses.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  doi:10.1201/b10959.
* C. D. Savage, *A Survey of Combinatorial Gray Codes*, SIAM Review 39 (1997), no. 4, 605–629,
  doi:10.1137/s0036144595295272.
* T. Dvořák, *Hamiltonian paths with prescribed edges in hypercubes*, Discrete Mathematics 306
  (2006), doi:10.1016/j.disc.2005.12.045.
* Kira Adaricheva, Heather Smith Blake, Chassidy Bozeman, Nancy E. Clarke, Ruth Haas, et al.,
  *Hamilton Paths in Dominating Graphs of Trees and Cycles*, arXiv:2112.04448 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open Finset Function _root_.SimpleGraph

/-! ### 1. Fixed-Length Binary Words and Hypercube Adjacency -/

section WordEquiv

/-- Canonical equivalence identifying bitstrings `Fin n → Bool` with binary lists of length
`n`. -/
@[expose] def hypercubeVertexEquivListBool (n : ℕ) :
    (Fin n → Bool) ≃ {ω : List Bool // ω.length = n} where
  toFun x := ⟨List.ofFn x, List.length_ofFn⟩
  invFun ω i := ω.val[i.val]'(Nat.lt_of_lt_of_eq i.isLt ω.property.symm)
  left_inv x := funext fun i ↦ by simp
  right_inv ω :=
    Subtype.ext (List.ext_getElem (List.length_ofFn.trans ω.property.symm) fun i hi₁ hi₂ ↦ by simp)

/-- Forward evaluation of `PaperLib.SimpleGraph.hypercubeVertexEquivListBool`. -/
theorem hypercubeVertexEquivListBool_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeVertexEquivListBool n x = ⟨List.ofFn x, List.length_ofFn⟩ := rfl

/-- Underlying binary list of `PaperLib.SimpleGraph.hypercubeVertexEquivListBool n x`. -/
@[simp, grind =]
theorem hypercubeVertexEquivListBool_apply_coe (n : ℕ) (x : Fin n → Bool) :
    (hypercubeVertexEquivListBool n x).val = List.ofFn x := rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.hypercubeVertexEquivListBool`. -/
@[simp, grind =]
theorem hypercubeVertexEquivListBool_symm_apply (n : ℕ)
    (ω : {ω : List Bool // ω.length = n}) (i : Fin n) :
    (hypercubeVertexEquivListBool n).symm ω i =
      ω.val[i.val]'(Nat.lt_of_lt_of_eq i.isLt ω.property.symm) := rfl

/-- Adjacency in `SimpleGraph.hypercubeGraph n` between inverse images of fixed-length binary
words is equivalent to `PaperLib.List.IsHammingStep`. -/
theorem hypercubeGraph_adj_symm_iff_isHammingStep {n : ℕ}
    {u v : {ω : List Bool // ω.length = n}} :
    (hypercubeGraph n).Adj ((hypercubeVertexEquivListBool n).symm u)
        ((hypercubeVertexEquivListBool n).symm v) ↔
      PaperLib.List.IsHammingStep u.val v.val := by
  rw [hypercubeGraph_adj, PaperLib.List.isHammingStep_iff_fin]
  have hlen : u.val.length = v.val.length := u.property.trans v.property.symm
  simp only [hlen, ↓reduceDIte]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_eq i.isLt u.property.symm⟩, hne, fun j hj ↦
      ?_⟩,
    fun ⟨i, hne, heq⟩ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_eq i.isLt u.property⟩, hne, fun j hj ↦ ?_⟩⟩
  · exact heq ⟨j.val, Nat.lt_of_lt_of_eq j.isLt u.property⟩
      (fun hfin ↦ hj (Fin.ext (congrArg Fin.val hfin : j.val = i.val)))
  · exact heq ⟨j.val, Nat.lt_of_lt_of_eq j.isLt u.property.symm⟩
      (fun hfin ↦ hj (Fin.ext (congrArg Fin.val hfin : j.val = i.val)))

/-- Adjacency in `SimpleGraph.hypercubeGraph n` is equivalent to `PaperLib.List.IsHammingStep`
on the corresponding binary lists under `PaperLib.SimpleGraph.hypercubeVertexEquivListBool`.
-/
theorem hypercubeGraph_adj_iff_isHammingStep {n : ℕ} {x y : Fin n → Bool} :
    (hypercubeGraph n).Adj x y ↔
      PaperLib.List.IsHammingStep (hypercubeVertexEquivListBool n x).val
        (hypercubeVertexEquivListBool n y).val := by
  simpa using hypercubeGraph_adj_symm_iff_isHammingStep
    (u := hypercubeVertexEquivListBool n x) (v := hypercubeVertexEquivListBool n y)

end WordEquiv

/-! ### 2. Adjacency Chains, Hamiltonian Paths, and Hypercube Hamiltonicity -/

section ChainToWalk

/-- Construct a walk in `G` from a nonempty list `L : List α` whose consecutive elements are
adjacent in `G`. -/
@[expose] def walkOfChain {α : Type*} {G : SimpleGraph α} :
    ∀ (L : List α) (hne : L ≠ []), L.IsChain G.Adj → G.Walk (L.head hne) (L.getLast hne)
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => .nil
  | a :: b :: t, hne, hchain =>
    (Walk.cons (List.isChain_cons_cons.mp hchain).1
      ((walkOfChain (b :: t) (List.cons_ne_nil b t)
        (List.isChain_cons_cons.mp hchain).2).copy List.head_cons rfl)).copy
      (List.head_cons (a := a) (l := b :: t) (h := hne)).symm
      (by simp only [List.getLast_cons_cons])

/-- The vertex support of `PaperLib.SimpleGraph.walkOfChain L hne hchain` equals `L`. -/
@[simp]
theorem support_walkOfChain {α : Type*} {G : SimpleGraph α} :
    ∀ (L : List α) (hne : L ≠ []) (hchain : L.IsChain G.Adj),
      (walkOfChain L hne hchain).support = L
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => rfl
  | a :: b :: t, hne, hchain => by
    have ih := support_walkOfChain (b :: t) (List.cons_ne_nil b t)
      (List.isChain_cons_cons.mp hchain).2
    have hex : ∃ (hhead : a = (a :: b :: t).head hne)
        (hlast : (b :: t).getLast (List.cons_ne_nil b t) = (a :: b :: t).getLast hne)
        (hb : (b :: t).head (List.cons_ne_nil b t) = b),
        walkOfChain (a :: b :: t) hne hchain =
          (Walk.cons (List.isChain_cons_cons.mp hchain).1
            ((walkOfChain (b :: t) (List.cons_ne_nil b t)
              (List.isChain_cons_cons.mp hchain).2).copy hb rfl)).copy hhead hlast :=
      ⟨_, _, _, rfl⟩
    obtain ⟨hhead, hlast, hb, heq⟩ := hex
    rw [heq, Walk.support_copy, Walk.support_cons, Walk.support_copy, ih]

/-- The length of `PaperLib.SimpleGraph.walkOfChain L hne hchain` equals `L.length - 1`. -/
@[simp]
theorem length_walkOfChain {α : Type*} {G : SimpleGraph α}
    (L : List α) (hne : L ≠ []) (hchain : L.IsChain G.Adj) :
    (walkOfChain L hne hchain).length = L.length - 1 := by
  have hsup := congrArg List.length (support_walkOfChain L hne hchain)
  rw [Walk.length_support] at hsup
  omega

/-- The `k`-th vertex of `PaperLib.SimpleGraph.walkOfChain L hne hchain` equals `L[k]` for
`k < L.length`. -/
theorem getVert_walkOfChain {α : Type*} {G : SimpleGraph α}
    (L : List α) (hne : L ≠ []) (hchain : L.IsChain G.Adj) {k : ℕ} (hk : k < L.length) :
    (walkOfChain L hne hchain).getVert k = L[k] := by
  have hle : k ≤ (walkOfChain L hne hchain).length := by
    rw [length_walkOfChain]; omega
  rw [Walk.getVert_eq_support_getElem _ hle]
  simp [support_walkOfChain]

/-- Any duplicate-free covering `G.Adj`-chain `L` yields a Hamiltonian walk
`walkOfChain L hne hchain`. -/
theorem isHamiltonian_walkOfChain {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {L : List α} (hne : L ≠ []) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj) (hcov : ∀ x : α, x ∈ L) :
    (walkOfChain L hne hchain).IsHamiltonian := by
  rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support, Walk.isPath_def, support_walkOfChain]
  exact ⟨hnodup, hcov⟩

/-- Any duplicate-free covering `G.Adj`-chain `L` yields a Hamiltonian walk from `L.head` to
`L.getLast`. -/
theorem exists_walk_isHamiltonian_of_chain {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {L : List α} (hne : L ≠ []) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj) (hcov : ∀ x : α, x ∈ L) :
    ∃ p : G.Walk (L.head hne) (L.getLast hne), p.IsHamiltonian :=
  ⟨walkOfChain L hne hchain, isHamiltonian_walkOfChain hne hnodup hchain hcov⟩

/-- Any duplicate-free covering `G.Adj`-chain `L` witnesses `G.HasHamiltonianPath`. -/
theorem hasHamiltonianPath_of_chain {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {L : List α} (hne : L ≠ []) (hnodup : L.Nodup) (hchain : L.IsChain G.Adj)
    (hcov : ∀ x : α, x ∈ L) : G.HasHamiltonianPath :=
  ⟨L.head hne, L.getLast hne, walkOfChain L hne hchain,
    isHamiltonian_walkOfChain hne hnodup hchain hcov⟩

/-- Any duplicate-free covering cyclic `G.Adj`-chain `L` of length at least `3` witnesses
`G.IsHamiltonian`. -/
theorem isHamiltonian_of_cyclic_chain {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {L : List α} (hne : L ≠ []) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj) (hcov : ∀ x : α, x ∈ L) (hlen : 3 ≤ L.length)
    (hlink : G.Adj (L.getLast hne) (L.head hne)) : G.IsHamiltonian := by
  let p := walkOfChain L hne hchain
  let c : G.Walk (L.getLast hne) (L.getLast hne) := Walk.cons hlink p
  have hc_tail : c.tail.IsPath := by
    have htail : c.tail = p.copy (by simp [c]) rfl := by simp [c]
    rw [htail, Walk.isPath_copy, Walk.isPath_def, support_walkOfChain]
    exact hnodup
  have hc_len : 3 ≤ c.length := by
    simp only [c, p, Walk.length_cons, length_walkOfChain]
    omega
  have hc_cyc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hc_tail, hc_len⟩
  have hc_ham : c.IsHamiltonianCycle := by
    refine ⟨hc_cyc, ?_⟩
    have htail : c.tail = p.copy (by simp [c]) rfl := by simp [c]
    rw [htail, Walk.isHamiltonian_copy]
    exact isHamiltonian_walkOfChain hne hnodup hchain hcov
  exact hc_ham.isHamiltonian

private def brgcVertices (n : ℕ) : List (Fin n → Bool) :=
  (PaperLib.List.brgc n).pmap (fun ω hω ↦ (hypercubeVertexEquivListBool n).symm ⟨ω, hω⟩)
    (fun _ hω ↦ PaperLib.List.length_mem_brgc hω)

private lemma brgcVertices_ne_nil (n : ℕ) : brgcVertices n ≠ [] := by
  simp [brgcVertices, PaperLib.List.brgc_ne_nil n]

private lemma length_brgcVertices (n : ℕ) : (brgcVertices n).length = 2 ^ n := by
  simp [brgcVertices, PaperLib.List.length_brgc n]

private lemma brgcVertices_nodup (n : ℕ) : (brgcVertices n).Nodup := by
  refine (PaperLib.List.brgc_nodup n).pmap fun a ha b hb heq ↦ ?_
  have hsub : (⟨a, ha⟩ : {ω : List Bool // ω.length = n}) = ⟨b, hb⟩ :=
    (hypercubeVertexEquivListBool n).symm.injective heq
  exact congrArg Subtype.val hsub

private lemma brgcVertices_isChain (n : ℕ) : (brgcVertices n).IsChain (hypercubeGraph n).Adj := by
  refine List.isChain_pmap_of_isChain (fun a b ha hb hstep ↦ ?_)
    (PaperLib.List.brgc_isGrayCode n).isChain _
  exact hypercubeGraph_adj_symm_iff_isHammingStep.mpr hstep

private lemma mem_brgcVertices (n : ℕ) (x : Fin n → Bool) : x ∈ brgcVertices n := by
  refine List.mem_pmap.mpr ⟨(hypercubeVertexEquivListBool n x).val,
    PaperLib.List.mem_brgc_iff.mpr (hypercubeVertexEquivListBool n x).property, ?_⟩
  have hsub : (⟨(hypercubeVertexEquivListBool n x).val,
      (hypercubeVertexEquivListBool n x).property⟩ :
      {ω : List Bool // ω.length = n}) = hypercubeVertexEquivListBool n x := Subtype.ext rfl
  rw [hsub, Equiv.symm_apply_apply]

/-- Every binary hypercube graph `SimpleGraph.hypercubeGraph n` has a Hamiltonian path, witnessed
by the binary reflected Gray code `PaperLib.List.brgc n`. -/
theorem hasHamiltonianPath_hypercubeGraph (n : ℕ) : (hypercubeGraph n).HasHamiltonianPath :=
  hasHamiltonianPath_of_chain (brgcVertices_ne_nil n) (brgcVertices_nodup n)
    (brgcVertices_isChain n) (mem_brgcVertices n)

/-- Every binary hypercube graph `SimpleGraph.hypercubeGraph n` of dimension `n ≥ 2` is
Hamiltonian, witnessed by the cyclic binary reflected Gray code `PaperLib.List.brgc n`. -/
theorem isHamiltonian_hypercubeGraph (n : ℕ) (hn : 2 ≤ n) : (hypercubeGraph n).IsHamiltonian := by
  refine isHamiltonian_of_cyclic_chain (brgcVertices_ne_nil n) (brgcVertices_nodup n)
    (brgcVertices_isChain n) (mem_brgcVertices n) ?_ ?_
  · rw [length_brgcVertices]
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  · have hcyc := PaperLib.List.brgc_isCyclicGrayCode n (by omega)
    have hhead : (brgcVertices n).head (brgcVertices_ne_nil n) =
        (hypercubeVertexEquivListBool n).symm
          ⟨(PaperLib.List.brgc n).head (PaperLib.List.brgc_ne_nil n),
            PaperLib.List.length_mem_brgc (List.head_mem (PaperLib.List.brgc_ne_nil n))⟩ := by
      simp [brgcVertices, List.head_pmap]
    have hlast : (brgcVertices n).getLast (brgcVertices_ne_nil n) =
        (hypercubeVertexEquivListBool n).symm
          ⟨(PaperLib.List.brgc n).getLast (PaperLib.List.brgc_ne_nil n),
            PaperLib.List.length_mem_brgc (List.getLast_mem (PaperLib.List.brgc_ne_nil n))⟩ := by
      simp [brgcVertices, List.getLast_pmap]
    rw [hlast, hhead, hypercubeGraph_adj_symm_iff_isHammingStep]
    exact (hcyc.head_getLast (List.head?_eq_some_head (PaperLib.List.brgc_ne_nil n))
      (List.getLast?_eq_some_getLast (PaperLib.List.brgc_ne_nil n))).symm

/-- Exact classification of Hamiltonian hypercube graphs: `SimpleGraph.hypercubeGraph n` is
Hamiltonian (in the `SimpleGraph.IsHamiltonian` sense) if and only if `n = 0` (the one-vertex
convention) or `2 ≤ n`. -/
theorem isHamiltonian_hypercubeGraph_iff (n : ℕ) :
    (hypercubeGraph n).IsHamiltonian ↔ n = 0 ∨ 2 ≤ n := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | h2
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ IsHamiltonian.of_card_eq_one ?_⟩
    simp
  · rw [show (1 = 0 ∨ 2 ≤ 1) ↔ False by decide, iff_false]
    exact not_isHamiltonian_of_card_eq_two (by simp)
  · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ isHamiltonian_hypercubeGraph n h2⟩

end ChainToWalk

/-! ### 3. Hamming-Chain Parity and Exact BRGC Indexing -/

section BrgcIndexAndParity

/-- Along any Hamming-step chain `L` of binary words, the `true`-count parity alternates at every
step: `(-1 : ℤ) ^ L[j].bitSum = (-1 : ℤ) ^ j * (-1 : ℤ) ^ L[0].bitSum`. -/
theorem neg_one_pow_bitSum_getElem_of_isChain {L : List (List Bool)}
    (hchain : L.IsChain PaperLib.List.IsHammingStep) {j : ℕ} (hj : j < L.length) :
    (-1 : ℤ) ^ L[j].bitSum = (-1 : ℤ) ^ j * (-1 : ℤ) ^ (L[0]'(by omega)).bitSum := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k < L.length := by omega
    have hstep : PaperLib.List.IsHammingStep L[k] L[k + 1] :=
      (List.isChain_iff_getElem.mp hchain) k hj
    have hadd := hstep.neg_one_pow_bitSum_add
    have ihk := ih hk
    rw [pow_succ']
    linarith

/-- At index `j < (PaperLib.List.brgc n).length`, the `j`-th codeword of the binary reflected Gray
code satisfies `(-1 : ℤ) ^ (PaperLib.List.brgc n)[j].bitSum = (-1 : ℤ) ^ j`. -/
theorem neg_one_pow_bitSum_brgc_getElem (n : ℕ) {j : ℕ}
    (hj : j < (PaperLib.List.brgc n).length) :
    (-1 : ℤ) ^ ((PaperLib.List.brgc n)[j]'hj).bitSum = (-1 : ℤ) ^ j := by
  have hpar := neg_one_pow_bitSum_getElem_of_isChain (PaperLib.List.brgc_isGrayCode n).isChain hj
  have h0_opt : (PaperLib.List.brgc n)[0]? = some (List.replicate n false) := by
    rw [← List.head?_eq_getElem?]
    exact PaperLib.List.brgc_head? n
  have h0_lt : 0 < (PaperLib.List.brgc n).length := by omega
  have h0_eq : (PaperLib.List.brgc n)[0]'h0_lt = List.replicate n false := by
    rw [List.getElem?_eq_getElem h0_lt] at h0_opt
    exact Option.some.inj h0_opt
  have h0_bit : ((PaperLib.List.brgc n)[0]'h0_lt).bitSum = 0 := by
    rw [h0_eq, List.bitSum_def, List.count_replicate]
    simp
  simpa [h0_bit] using hpar

private lemma neg_one_pow_eq_neg_one_pow_iff (a b : ℕ) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b ↔ (Even a ↔ Even b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · simp [ha, hb, ha.neg_one_pow, hb.neg_one_pow]
  · simp [ha, Nat.not_even_iff_odd.mpr hb, ha.neg_one_pow, hb.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr ha, hb, ha.neg_one_pow, hb.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr ha, Nat.not_even_iff_odd.mpr hb, ha.neg_one_pow, hb.neg_one_pow]

/-- The `j`-th codeword of `PaperLib.List.brgc n` has even Hamming weight if and only if `j` is
even. -/
theorem even_bitSum_brgc_getElem_iff (n : ℕ) {j : ℕ}
    (hj : j < (PaperLib.List.brgc n).length) :
    Even ((PaperLib.List.brgc n)[j]'hj).bitSum ↔ Even j :=
  (neg_one_pow_eq_neg_one_pow_iff _ j).mp (neg_one_pow_bitSum_brgc_getElem n hj)

/-- Exact index of a binary word `ω : List Bool` in `PaperLib.List.brgc ω.length` (the
Gray-to-binary decoding map): `[] ↦ 0`, `false :: ω ↦ brgcIndex ω`, and
`true :: ω ↦ 2 ^ (ω.length + 1) - 1 - brgcIndex ω`. -/
@[expose] def brgcIndex : List Bool → ℕ
  | [] => 0
  | false :: ω => brgcIndex ω
  | true :: ω => 2 ^ (ω.length + 1) - 1 - brgcIndex ω

/-- Base case of `PaperLib.SimpleGraph.brgcIndex` on the empty word `[]`. -/
@[simp] theorem brgcIndex_nil : brgcIndex [] = 0 := rfl

/-- Evaluation of `PaperLib.SimpleGraph.brgcIndex` on `false :: ω`. -/
@[simp] theorem brgcIndex_cons_false (ω : List Bool) : brgcIndex (false :: ω) = brgcIndex ω := rfl

/-- Evaluation of `PaperLib.SimpleGraph.brgcIndex` on `true :: ω`. -/
@[simp] theorem brgcIndex_cons_true (ω : List Bool) :
    brgcIndex (true :: ω) = 2 ^ (ω.length + 1) - 1 - brgcIndex ω := rfl

/-- For every binary word `ω : List Bool`, `brgcIndex ω < 2 ^ ω.length`. -/
theorem brgcIndex_lt_two_pow (ω : List Bool) : brgcIndex ω < 2 ^ ω.length := by
  induction ω with
  | nil => decide
  | cons b ω ih =>
    cases b with
    | false =>
      have hle : 2 ^ ω.length ≤ 2 ^ (ω.length + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      simpa only [brgcIndex_cons_false, List.length_cons] using lt_of_lt_of_le ih hle
    | true =>
      have hpos : 0 < 2 ^ (ω.length + 1) := pow_pos (by decide) _
      simpa only [brgcIndex_cons_true, List.length_cons] using
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.one_pos)

/-- Exact recovery theorem: indexing `PaperLib.List.brgc ω.length` at `brgcIndex ω` returns
`ω` for every binary word `ω : List Bool`. -/
theorem brgc_getElem_brgcIndex (ω : List Bool) :
    (PaperLib.List.brgc ω.length)[brgcIndex ω]'(by
      rw [PaperLib.List.length_brgc]; exact brgcIndex_lt_two_pow ω) = ω := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    cases b with
    | false =>
      have hlt : brgcIndex ω < ((PaperLib.List.brgc ω.length).map (false :: ·)).length := by
        rw [List.length_map, PaperLib.List.length_brgc]
        exact brgcIndex_lt_two_pow ω
      simp only [List.length_cons, PaperLib.List.brgc_succ, brgcIndex_cons_false]
      rw [List.getElem_append_left hlt, List.getElem_map, ih]
    | true =>
      have hih : brgcIndex ω < 2 ^ ω.length := brgcIndex_lt_two_pow ω
      have hpow : 2 ^ (ω.length + 1) = 2 ^ ω.length + 2 ^ ω.length := by
        rw [pow_succ, mul_two]
      have hge : ((PaperLib.List.brgc ω.length).map (false :: ·)).length ≤
          2 ^ (ω.length + 1) - 1 - brgcIndex ω := by
        rw [List.length_map, PaperLib.List.length_brgc]
        omega
      simp only [List.length_cons, PaperLib.List.brgc_succ, brgcIndex_cons_true]
      rw [List.getElem_append_right hge, List.getElem_map]
      simp only [List.length_map, PaperLib.List.length_brgc]
      rw [List.getElem_reverse]
      have hidx : (PaperLib.List.brgc ω.length).length - 1 -
          (2 ^ (ω.length + 1) - 1 - brgcIndex ω - 2 ^ ω.length) = brgcIndex ω := by
        rw [PaperLib.List.length_brgc]
        omega
      simp_rw [hidx]
      rw [ih]

/-- Exact uniqueness characterization: for `ω.length = n` and `j < (PaperLib.List.brgc n).length`,
`(PaperLib.List.brgc n)[j] = ω` if and only if `j = brgcIndex ω`. -/
theorem brgc_getElem_eq_iff {n : ℕ} {ω : List Bool} (hω : ω.length = n) {j : ℕ}
    (hj : j < (PaperLib.List.brgc n).length) :
    (PaperLib.List.brgc n)[j]'hj = ω ↔ j = brgcIndex ω := by
  subst hω
  constructor
  · intro heq
    have hidx := brgc_getElem_brgcIndex ω
    have hlt : brgcIndex ω < (PaperLib.List.brgc ω.length).length := by
      rw [PaperLib.List.length_brgc]
      exact brgcIndex_lt_two_pow ω
    exact ((PaperLib.List.brgc_nodup ω.length).getElem_inj_iff (hi := hj) (hj := hlt)).mp
      (heq.trans hidx.symm)
  · rintro rfl
    exact brgc_getElem_brgcIndex ω

/-- The BRGC index of a binary word `ω` is even if and only if its bit sum `ω.bitSum` is
even. -/
theorem even_brgcIndex_iff_even_bitSum (ω : List Bool) :
    Even (brgcIndex ω) ↔ Even ω.bitSum := by
  have hlt : brgcIndex ω < (PaperLib.List.brgc ω.length).length := by
    rw [PaperLib.List.length_brgc]
    exact brgcIndex_lt_two_pow ω
  have hpar := even_bitSum_brgc_getElem_iff ω.length hlt
  rw [brgc_getElem_brgcIndex ω] at hpar
  exact hpar.symm

/-- The all-`false` word `List.replicate n false` lies at index `0` in `PaperLib.List.brgc n`. -/
@[simp]
theorem brgcIndex_replicate_false (n : ℕ) : brgcIndex (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

end BrgcIndexAndParity

/-! ### 4. Hamiltonian-Laceability of $Q_n$ and Punctured Hypercubes $Q_n - w$ -/

section HypercubeLaceability

/-- The all-`false` vertex `0^n` of `SimpleGraph.hypercubeGraph n`. -/
@[expose] def allFalse (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional expansion of `PaperLib.SimpleGraph.allFalse`. -/
theorem allFalse_def (n : ℕ) : allFalse n = fun _ ↦ false := rfl

/-- Coordinate evaluation of `PaperLib.SimpleGraph.allFalse`. -/
@[simp, grind =]
theorem allFalse_apply (n : ℕ) (i : Fin n) : allFalse n i = false := rfl

/-- The all-`true` vertex `1^n` of `SimpleGraph.hypercubeGraph n`. -/
@[expose] def allTrue (n : ℕ) : Fin n → Bool := fun _ ↦ true

/-- Definitional expansion of `PaperLib.SimpleGraph.allTrue`. -/
theorem allTrue_def (n : ℕ) : allTrue n = fun _ ↦ true := rfl

/-- Coordinate evaluation of `PaperLib.SimpleGraph.allTrue`. -/
@[simp, grind =]
theorem allTrue_apply (n : ℕ) (i : Fin n) : allTrue n i = true := rfl

/-- The standard basis bitstring of weight `1` with `true` solely at coordinate `i`. -/
@[expose] def singleTrue {n : ℕ} (i : Fin n) : Fin n → Bool := fun j ↦ decide (j = i)

/-- Definitional expansion of `PaperLib.SimpleGraph.singleTrue`. -/
theorem singleTrue_def {n : ℕ} (i : Fin n) : singleTrue i = fun j ↦ decide (j = i) := rfl

/-- Coordinate evaluation of `PaperLib.SimpleGraph.singleTrue`. -/
@[simp, grind =]
theorem singleTrue_apply {n : ℕ} (i j : Fin n) : singleTrue i j = decide (j = i) := rfl

/-- Every `singleTrue i` differs from `allFalse n`. -/
theorem singleTrue_ne_allFalse {n : ℕ} (i : Fin n) : singleTrue i ≠ allFalse n := by
  intro h
  have := congrFun h i
  simp at this

/-- For `0 < n`, `allTrue n` differs from `allFalse n`. -/
theorem allTrue_ne_allFalse {n : ℕ} (hn : 0 < n) : allTrue n ≠ allFalse n := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp at this

/-- Every basis bitstring `singleTrue i` is adjacent to `allFalse n` in `hypercubeGraph n`. -/
theorem adj_hypercubeGraph_allFalse_singleTrue {n : ℕ} (i : Fin n) :
    (hypercubeGraph n).Adj (allFalse n) (singleTrue i) := by
  refine ⟨i, by simp, fun j hj ↦ ?_⟩
  simp [hj]

private lemma neg_one_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℤ) ^ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

private lemma neg_one_pow_hammingDist_bool {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (-1 : ℤ) ^ hammingDist x y =
      ∏ i : ι, (-1 : ℤ) ^ (if x i ≠ y i then 1 else 0) := by
  rw [hammingDist, Finset.card_filter, neg_one_pow_sum]

private lemma neg_one_pow_hammingDist_trans {ι : Type*} [Fintype ι] (x y z : ι → Bool) :
    (-1 : ℤ) ^ hammingDist x z =
      (-1 : ℤ) ^ hammingDist x y * (-1 : ℤ) ^ hammingDist y z := by
  rw [neg_one_pow_hammingDist_bool, neg_one_pow_hammingDist_bool,
    neg_one_pow_hammingDist_bool, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> cases z i <;> decide

private lemma odd_hammingDist_of_odd_of_even {ι : Type*} [Fintype ι] {x y z : ι → Bool}
    (hxy : Odd (hammingDist x y)) (hyz : Even (hammingDist y z)) : Odd (hammingDist x z) := by
  have hmul := neg_one_pow_hammingDist_trans x y z
  rw [hxy.neg_one_pow, hyz.neg_one_pow, mul_one] at hmul
  rcases Nat.even_or_odd (hammingDist x z) with he | ho
  · rw [he.neg_one_pow] at hmul; omega
  · exact ho

private lemma odd_hammingDist_of_even_of_odd {ι : Type*} [Fintype ι] {x y z : ι → Bool}
    (hxy : Even (hammingDist x y)) (hyz : Odd (hammingDist y z)) : Odd (hammingDist x z) := by
  have hmul := neg_one_pow_hammingDist_trans x y z
  rw [hxy.neg_one_pow, hyz.neg_one_pow, one_mul] at hmul
  rcases Nat.even_or_odd (hammingDist x z) with he | ho
  · rw [he.neg_one_pow] at hmul; omega
  · exact ho

private lemma even_hammingDist_of_odd_of_odd {ι : Type*} [Fintype ι] {x y z : ι → Bool}
    (hxy : Odd (hammingDist x y)) (hyz : Odd (hammingDist y z)) : Even (hammingDist x z) := by
  have hmul := neg_one_pow_hammingDist_trans x y z
  rw [hxy.neg_one_pow, hyz.neg_one_pow] at hmul
  rcases Nat.even_or_odd (hammingDist x z) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hmul; omega

private lemma neg_one_pow_hammingDist_walk {n : ℕ} {u v : Fin n → Bool}
    (p : (hypercubeGraph n).Walk u v) :
    (-1 : ℤ) ^ hammingDist u v = (-1 : ℤ) ^ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have h1 : hammingDist x y = 1 := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hxy
    rw [Walk.length_cons, pow_succ', neg_one_pow_hammingDist_trans x y z, h1, pow_one, ih]

private lemma odd_hammingDist_iff_not_odd_of_adj {n : ℕ} {w x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y) :
    Odd (hammingDist w x) ↔ ¬ Odd (hammingDist w y) := by
  have h1 : hammingDist x y = 1 := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hxy
  have hmul := neg_one_pow_hammingDist_trans w x y
  rw [h1, pow_one] at hmul
  rcases Nat.even_or_odd (hammingDist w x) with hx | hx <;>
    rcases Nat.even_or_odd (hammingDist w y) with hy | hy
  · simp [hx.neg_one_pow, hy.neg_one_pow] at hmul
  · simp [Nat.not_even_iff_odd.mpr hy, hx]
  · simp [hx, hy]
  · simp [hx.neg_one_pow, hy.neg_one_pow] at hmul

private lemma ne_of_odd_hammingDist {ι : Type*} [Fintype ι] {x y : ι → Bool}
    (h : Odd (hammingDist x y)) : x ≠ y := by
  rintro rfl
  simp at h

private lemma hammingDist_snoc {n : ℕ} (x y : Fin (n + 1) → Bool) :
    hammingDist x y =
      hammingDist (Fin.init x) (Fin.init y) +
        if x (Fin.last n) ≠ y (Fin.last n) then 1 else 0 := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_castSucc, hammingDist, Finset.card_filter]
  rfl

private lemma adj_hypercubeGraph_snoc_left {n : ℕ} {x y : Fin n → Bool}
    (h : (hypercubeGraph n).Adj x y) (b : Bool) :
    (hypercubeGraph (n + 1)).Adj (Fin.snoc x b) (Fin.snoc y b) := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one] at h ⊢
  rw [hammingDist_snoc]
  simp only [Fin.init_snoc, Fin.snoc_last, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  exact h

private lemma adj_hypercubeGraph_snoc_last {n : ℕ} (x : Fin n → Bool) {b₁ b₂ : Bool}
    (hb : b₁ ≠ b₂) :
    (hypercubeGraph (n + 1)).Adj (Fin.snoc x b₁) (Fin.snoc x b₂) := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_snoc]
  simp [hb]

private def hypercubeGraphPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hypercubeGraph n ≃g hypercubeGraph n :=
  hammingGraphCongr σ (Equiv.refl Bool)

private lemma hypercubeGraphPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → Bool) (i : Fin n) :
    hypercubeGraphPerm σ x i = x (σ.symm i) := rfl

private lemma hammingDist_hypercubeGraphPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x y : Fin n → Bool) :
    hammingDist (hypercubeGraphPerm σ x) (hypercubeGraphPerm σ y) = hammingDist x y := by
  simp only [hammingDist, hypercubeGraphPerm_apply]
  refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro j hj
    refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply j⟩
    simpa using (Finset.mem_filter.mp hj).2

private lemma isHamiltonian_walk_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) : (p.map e.toHom).IsHamiltonian := by
  rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support] at hp ⊢
  refine ⟨hp.1.map e.injective, fun w ↦ ?_⟩
  rw [Walk.support_map, List.mem_map]
  exact ⟨e.symm w, hp.2 _, e.apply_symm_apply w⟩

private lemma isHamiltonian_walk_reverse {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) :
    p.reverse.IsHamiltonian := by
  rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support] at hp ⊢
  refine ⟨hp.1.reverse, fun x ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse]
  exact hp.2 x

private lemma subsingleton_deleteVertex_one (w : Fin 1 → Bool) :
    Subsingleton {x : Fin 1 → Bool // x ≠ w} :=
  ⟨fun a b ↦ Subtype.ext <| funext fun i ↦ by
    fin_cases i
    have hval : ∀ x : {x : Fin 1 → Bool // x ≠ w}, x.val 0 = !w 0 := fun x ↦ by
      cases hw0 : w 0 <;> cases hx0 : x.val 0 <;> first | rfl |
        exact absurd (funext fun j ↦ by fin_cases j; exact hx0.trans hw0.symm) x.property
    exact (hval a).trans (hval b).symm⟩

private lemma fintypeCard_deleteVertex {n : ℕ} (w : Fin n → Bool) :
    Fintype.card {x : Fin n → Bool // x ≠ w} = 2 ^ n - 1 := by
  have he : {x : Fin n → Bool // x ≠ w} ≃
      ↑(Finset.univ.erase w : Finset (Fin n → Bool)) :=
    { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Hamiltonian-laceability of $Q_n$** (Havel 1984, Simmons 1978): for any `n : ℕ` and any two
vertices `u v : Fin n → Bool` at odd Hamming distance (opposite parity), there exists a
Hamiltonian walk in `SimpleGraph.hypercubeGraph n` from `u` to `v`. -/
theorem exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist :
    ∀ {n : ℕ} {u v : Fin n → Bool}, Odd (hammingDist u v) →
      ∃ p : (hypercubeGraph n).Walk u v, p.IsHamiltonian
  | 0, u, v, hodd => by
    have h0 : hammingDist u v = 0 := by simp [hammingDist]
    rw [h0] at hodd
    exact absurd hodd (by decide)
  | 1, u, v, hodd => by
    have hle : hammingDist u v ≤ 1 := by
      simpa using hammingDist_le_card_fintype (x := u) (y := v)
    have h1 : hammingDist u v = 1 := by
      interval_cases hd : hammingDist u v <;> first | rfl | exact absurd hodd (by decide)
    have hadj : (hypercubeGraph 1).Adj u v := hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h1
    have hne : u ≠ v := hadj.ne
    refine ⟨Walk.cons hadj .nil, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support, Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false]
    refine ⟨by simp [hne], fun w ↦ ?_⟩
    have hw0 : w 0 = u 0 ∨ w 0 = v 0 := by
      have h0 : u 0 ≠ v 0 := fun heq ↦ hne (funext fun i ↦ by fin_cases i; exact heq)
      cases hu0 : u 0 <;> cases hv0 : v 0 <;> cases hw0' : w 0 <;> simp_all
    rcases hw0 with h | h
    · left; exact funext fun i ↦ by fin_cases i; exact h
    · right; exact funext fun i ↦ by fin_cases i; exact h
  | n + 2, u, v, hodd => by
    have huv : u ≠ v := ne_of_odd_hammingDist hodd
    have hex : ∃ i : Fin (n + 2), u i ≠ v i := by
      by_contra h
      push Not at h
      exact huv (funext h)
    obtain ⟨i, hi⟩ := hex
    let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap i (Fin.last (n + 1))
    let φ := hypercubeGraphPerm σ
    let u₀ : Fin (n + 2) → Bool := φ u
    let v₀ : Fin (n + 2) → Bool := φ v
    have hlast : u₀ (Fin.last (n + 1)) ≠ v₀ (Fin.last (n + 1)) := by
      dsimp only [u₀, v₀, φ]
      rw [hypercubeGraphPerm_apply, hypercubeGraphPerm_apply]
      simpa [σ] using hi
    have hodd₀ : Odd (hammingDist u₀ v₀) := by
      dsimp only [u₀, v₀, φ]
      rwa [hammingDist_hypercubeGraphPerm]
    let u' : Fin (n + 1) → Bool := Fin.init u₀
    let v' : Fin (n + 1) → Bool := Fin.init v₀
    have hev' : Even (hammingDist u' v') := by
      have hsplit := hammingDist_snoc u₀ v₀
      simp only [ne_eq, hlast, not_false_eq_true, ↓reduceIte] at hsplit
      change hammingDist u₀ v₀ = hammingDist u' v' + 1 at hsplit
      rw [hsplit] at hodd₀
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd₀)
    let x' : Fin (n + 1) → Bool := Function.update u' 0 (!u' 0)
    have hux : hammingDist u' x' = 1 := by
      rw [← hypercubeGraph_adj_iff_hammingDist_eq_one]
      exact adj_hypercubeGraph_update u' 0 (by cases u' 0 <;> decide)
    have hodd_ux : Odd (hammingDist u' x') := by rw [hux]; exact odd_one
    have hodd_xv : Odd (hammingDist x' v') :=
      odd_hammingDist_of_odd_of_even (by rwa [hammingDist_comm]) hev'
    obtain ⟨p₀, hp₀⟩ := exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist hodd_ux
    obtain ⟨p₁, hp₁⟩ := exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist hodd_xv
    let b₀ : Bool := u₀ (Fin.last (n + 1))
    let b₁ : Bool := v₀ (Fin.last (n + 1))
    let hom₀ : hypercubeGraph (n + 1) →g hypercubeGraph (n + 2) :=
      ⟨fun y ↦ Fin.snoc y b₀, fun h ↦ adj_hypercubeGraph_snoc_left h b₀⟩
    let hom₁ : hypercubeGraph (n + 1) →g hypercubeGraph (n + 2) :=
      ⟨fun y ↦ Fin.snoc y b₁, fun h ↦ adj_hypercubeGraph_snoc_left h b₁⟩
    let q₀ : (hypercubeGraph (n + 2)).Walk (Fin.snoc u' b₀) (Fin.snoc x' b₀) := p₀.map hom₀
    let q₁ : (hypercubeGraph (n + 2)).Walk (Fin.snoc x' b₁) (Fin.snoc v' b₁) := p₁.map hom₁
    have hbridge : (hypercubeGraph (n + 2)).Adj (Fin.snoc x' b₀) (Fin.snoc x' b₁) :=
      adj_hypercubeGraph_snoc_last x' hlast
    let q' := q₀.append (Walk.cons hbridge q₁)
    have hq'_ham : q'.IsHamiltonian := by
      rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
      have hsup₀ : q₀.support = p₀.support.map hom₀ := Walk.support_map hom₀ p₀
      have hsup₁ : q₁.support = p₁.support.map hom₁ := Walk.support_map hom₁ p₁
      have hom₀_apply (y) : hom₀ y = Fin.snoc y b₀ := rfl
      have hom₁_apply (y) : hom₁ y = Fin.snoc y b₁ := rfl
      have hinj₀ : Function.Injective hom₀ := fun a b h ↦ by
        have hi := congrArg Fin.init h
        rw [hom₀_apply, hom₀_apply, Fin.init_snoc, Fin.init_snoc] at hi
        exact hi
      have hinj₁ : Function.Injective hom₁ := fun a b h ↦ by
        have hi := congrArg Fin.init h
        rw [hom₁_apply, hom₁_apply, Fin.init_snoc, Fin.init_snoc] at hi
        exact hi
      have hnd₀ : q₀.support.Nodup := by rw [hsup₀]; exact hp₀.isPath.support_nodup.map hinj₀
      have hnd₁ : q₁.support.Nodup := by rw [hsup₁]; exact hp₁.isPath.support_nodup.map hinj₁
      have hdisj : q₀.support.Disjoint q₁.support := by
        intro z hz₀ hz₁
        rw [hsup₀, List.mem_map] at hz₀
        rw [hsup₁, List.mem_map] at hz₁
        obtain ⟨a, _, ha⟩ := hz₀
        obtain ⟨b, _, hb⟩ := hz₁
        have hlast_eq := congrArg (· (Fin.last (n + 1))) (ha.trans hb.symm)
        rw [hom₀_apply, hom₁_apply, Fin.snoc_last, Fin.snoc_last] at hlast_eq
        exact hlast hlast_eq
      have hpath : q'.IsPath := by
        rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
        exact List.nodup_append.mpr ⟨hnd₀, hnd₁, fun _ ha _ hb heq ↦ hdisj ha (heq ▸ hb)⟩
      refine ⟨hpath, fun z ↦ ?_⟩
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append]
      have hz_eq : Fin.snoc (Fin.init z) (z (Fin.last (n + 1))) = z := Fin.snoc_init_self z
      have hz_last : z (Fin.last (n + 1)) = b₀ ∨ z (Fin.last (n + 1)) = b₁ := by
        cases hzb : z (Fin.last (n + 1)) <;> cases hb0 : b₀ <;> cases hb1 : b₁ <;>
          simp_all [b₀, b₁]
      rcases hz_last with hzb | hzb
      · left; rw [hsup₀, List.mem_map]
        exact ⟨Fin.init z, hp₀.mem_support _, by
          change Fin.snoc (Fin.init z) b₀ = z; rw [← hzb, hz_eq]⟩
      · right; rw [hsup₁, List.mem_map]
        exact ⟨Fin.init z, hp₁.mem_support _, by
          change Fin.snoc (Fin.init z) b₁ = z; rw [← hzb, hz_eq]⟩
    have hu₀_eq : Fin.snoc u' b₀ = u₀ := Fin.snoc_init_self u₀
    have hv₀_eq : Fin.snoc v' b₁ = v₀ := Fin.snoc_init_self v₀
    let q := q'.copy hu₀_eq hv₀_eq
    have hq_ham : q.IsHamiltonian := Walk.isHamiltonian_copy.mpr hq'_ham
    let r := (q.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)
    exact ⟨r, Walk.isHamiltonian_copy.mpr (isHamiltonian_walk_map_iso φ.symm hq_ham)⟩

/-- Exact endpoint characterization of Hamiltonian walks in $Q_n$ for `1 ≤ n`: a Hamiltonian walk
from `u` to `v` exists in `SimpleGraph.hypercubeGraph n` if and only if
`Odd (hammingDist u v)`. -/
theorem exists_isHamiltonian_walk_hypercubeGraph_iff {n : ℕ} (hn : 1 ≤ n)
    (u v : Fin n → Bool) :
    (∃ p : (hypercubeGraph n).Walk u v, p.IsHamiltonian) ↔ Odd (hammingDist u v) := by
  refine ⟨?_, exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist⟩
  rintro ⟨p, hp⟩
  have hlen : p.length = 2 ^ n - 1 := by
    have hsup := hp.length_support
    rw [Walk.length_support, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsup
    omega
  have hodd_len : Odd p.length := by
    rw [hlen]
    have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    obtain ⟨m, hm⟩ : Even (2 ^ n) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [pow_succ']
      exact even_two_mul _
    exact ⟨m - 1, by omega⟩
  have hpar := neg_one_pow_hammingDist_walk p
  rw [hodd_len.neg_one_pow] at hpar
  rcases Nat.even_or_odd (hammingDist u v) with he | ho
  · rw [he.neg_one_pow] at hpar; omega
  · exact ho

private lemma isFullBipartition_parity {n : ℕ} (w : Fin n → Bool) :
    (hypercubeGraph n).IsFullBipartition
      {x : Fin n → Bool | Even (hammingDist w x)}
      {x : Fin n → Bool | Odd (hammingDist w x)} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ Nat.not_even_iff_odd.mpr hx₂ hx₁
  · rintro x y hadj
    rcases Nat.even_or_odd (hammingDist w x) with hx | hx
    · refine Or.inl ⟨hx, ?_⟩
      by_contra hny
      have hox := (odd_hammingDist_iff_not_odd_of_adj (w := w) hadj).mpr hny
      exact Nat.not_even_iff_odd.mpr hox hx
    · refine Or.inr ⟨hx, ?_⟩
      exact Nat.not_odd_iff_even.mp
        ((odd_hammingDist_iff_not_odd_of_adj (w := w) hadj).mp hx)
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Nat.even_or_odd (hammingDist w x)

private lemma ncard_parity_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    ({x : Fin n → Bool | Even (hammingDist w x)}).ncard = 2 ^ (n - 1) ∧
      ({x : Fin n → Bool | Odd (hammingDist w x)}).ncard = 2 ^ (n - 1) := by
  let V₁ : Set (Fin n → Bool) := {x | Even (hammingDist w x)}
  let V₂ : Set (Fin n → Bool) := {x | Odd (hammingDist w x)}
  let i₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hf_inv : Function.Involutive f := fun x ↦ by
    ext j; by_cases hj : j = i₀ <;> simp [f, hj]
  have hf_adj : ∀ x, (hypercubeGraph n).Adj x (f x) := fun x ↦
    adj_hypercubeGraph_update x i₀ (by cases x i₀ <;> decide)
  have hf_map₁ : ∀ x ∈ V₁, f x ∈ V₂ := fun x hx ↦ by
    have hxe : Even (hammingDist w x) := hx
    by_contra hnf
    exact Nat.not_even_iff_odd.mpr
      ((odd_hammingDist_iff_not_odd_of_adj (w := w) (hf_adj x)).mpr hnf) hxe
  have hf_map₂ : ∀ x ∈ V₂, f x ∈ V₁ := fun x hx ↦
    Nat.not_odd_iff_even.mp
      ((odd_hammingDist_iff_not_odd_of_adj (w := w) (hf_adj x)).mp hx)
  have hcard_eq : V₁.ncard = V₂.ncard := Set.ncard_congr (fun x _ ↦ f x)
    (fun _ hx ↦ hf_map₁ _ hx) (fun _ _ _ _ hxy ↦ hf_inv.injective hxy)
    (fun y hy ↦ ⟨f y, hf_map₂ y hy, hf_inv y⟩)
  have hdisj : Disjoint V₁ V₂ :=
    Set.disjoint_left.mpr fun x hx hy ↦ Nat.not_even_iff_odd.mpr hy hx
  have huniv : V₁ ∪ V₂ = Set.univ := by
    ext x
    simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Nat.even_or_odd _
  have hsum : V₁.ncard + V₂.ncard = 2 ^ n := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite V₁) (Set.toFinite V₂), huniv,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ, mul_two]
  change V₁.ncard = 2 ^ (n - 1) ∧ V₂.ncard = 2 ^ (n - 1)
  omega

/-- Every binary hypercube graph `SimpleGraph.hypercubeGraph n` is Hamiltonian-laceable in the
sense of `SimpleGraph.IsHamiltonianLaceable`. -/
theorem isHamiltonianLaceable_hypercubeGraph (n : ℕ) :
    (hypercubeGraph n).IsHamiltonianLaceable := by
  rcases n with _ | n
  · refine ⟨Set.univ, ∅, inferInstance, ⟨⟨Set.disjoint_left.mpr (by simp), ?_⟩,
      Set.union_empty _⟩, by simp, fun s t _ _ hst _ ↦ absurd (Subsingleton.elim _ _) (hst 0 0)⟩
    intro x y hadj
    exact absurd (Subsingleton.elim x y) ((hypercubeGraph 0).ne_of_adj hadj)
  · let w₀ : Fin (n + 1) → Bool := allFalse (n + 1)
    let V₁ : Set (Fin (n + 1) → Bool) := {x | Even (hammingDist w₀ x)}
    let V₂ : Set (Fin (n + 1) → Bool) := {x | Odd (hammingDist w₀ x)}
    have hBip := isFullBipartition_parity w₀
    obtain ⟨hc₁, hc₂⟩ := ncard_parity_eq (Nat.succ_pos n) w₀
    refine ⟨V₁, V₂, inferInstance, hBip, by rw [hc₁, hc₂]; simp, ?_⟩
    intro s t _ _ hst hbal
    have hne : s 0 ≠ t 0 := hst 0 0
    have hrange_s : Set.range s = {s 0} := by ext x; simp [Fin.exists_fin_one, eq_comm]
    have hrange_t : Set.range t = {t 0} := by ext x; simp [Fin.exists_fin_one, eq_comm]
    have hnc_eq : ({s 0, t 0} ∩ V₁).ncard = ({s 0, t 0} ∩ V₂).ncard := by
      have hpair : ({s 0} ∪ {t 0} : Set (Fin (n + 1) → Bool)) = {s 0, t 0} := by
        ext x; simp [Set.mem_insert_iff, or_comm]
      have hbal' := hbal.2
      rw [hrange_s, hrange_t, hpair, hc₁, hc₂] at hbal'
      omega
    have hodd_st : Odd (hammingDist (s 0) (t 0)) := by
      rcases hBip.mem_or_mem (s 0) with hs₁ | hs₂ <;>
        rcases hBip.mem_or_mem (t 0) with ht₁ | ht₂
      · have hs₂ : s 0 ∉ V₂ := fun h ↦ Set.disjoint_left.mp hBip.disjoint hs₁ h
        have ht₂ : t 0 ∉ V₂ := fun h ↦ Set.disjoint_left.mp hBip.disjoint ht₁ h
        have h1 : ({s 0, t 0} ∩ V₁) = {s 0, t 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        have h2 : ({s 0, t 0} ∩ V₂) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [h1, h2, Set.ncard_empty, Set.ncard_pair hne] at hnc_eq; omega
      · exact odd_hammingDist_of_even_of_odd (by rwa [hammingDist_comm]) ht₂
      · exact odd_hammingDist_of_odd_of_even (by rwa [hammingDist_comm]) ht₁
      · have hs₁ : s 0 ∉ V₁ := fun h ↦ Set.disjoint_left.mp hBip.disjoint h hs₂
        have ht₁ : t 0 ∉ V₁ := fun h ↦ Set.disjoint_left.mp hBip.disjoint h ht₂
        have h1 : ({s 0, t 0} ∩ V₁) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        have h2 : ({s 0, t 0} ∩ V₂) = {s 0, t 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [h1, h2, Set.ncard_empty, Set.ncard_pair hne] at hnc_eq; omega
    obtain ⟨p, hp⟩ := exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist hodd_st
    have hs0 : ∀ i : Fin 1, s i = s 0 := fun i ↦ by rw [Fin.eq_zero i]
    have ht0 : ∀ i : Fin 1, t i = t 0 := fun i ↦ by rw [Fin.eq_zero i]
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _, hst,
      fun i ↦ p.copy (hs0 i).symm (ht0 i).symm, fun i ↦ by simpa [Walk.isPath_copy] using hp.isPath,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun v ↦ ⟨0, by simp [hp.mem_support v]⟩⟩

private lemma odd_hammingDist_fin_two (w y : Fin 2 → Bool) (hy : Odd (hammingDist w y)) :
    y = (fun i : Fin 2 ↦ if i = 0 then !w 0 else w 1) ∨
      y = (fun i : Fin 2 ↦ if i = 0 then w 0 else !w 1) := by
  by_cases h0 : y 0 = w 0 <;> by_cases h1 : y 1 = w 1
  · have hd : hammingDist w y = 0 := by
      simp [hammingDist, Finset.card_filter, Fin.sum_univ_two, h0, h1]
    rw [hd] at hy
    exact absurd hy (by decide)
  · right
    funext i; fin_cases i
    · exact h0
    · exact Bool.eq_not_iff.mpr h1
  · left
    funext i; fin_cases i
    · exact Bool.eq_not_iff.mpr h0
    · exact h1
  · have hd : hammingDist w y = 2 := by
      simp [hammingDist, Finset.card_filter, Fin.sum_univ_two, Ne.symm h0, Ne.symm h1]
    rw [hd] at hy
    exact absurd hy (by decide)

/-- **1-fault-tolerant Hamiltonian-laceability of $Q_n - w$**: for every `n ≥ 2`, any deleted
vertex `w : Fin n → Bool`, and any two distinct vertices `u v : {x : Fin n → Bool // x ≠ w}` of
opposite parity to `w` (`Odd (hammingDist w u.1)` and `Odd (hammingDist w v.1)`), the punctured
hypercube `(hypercubeGraph n).deleteVertex w` admits a Hamiltonian walk from `u` to `v`. -/
theorem exists_isHamiltonian_walk_deleteVertex_hypercubeGraph :
    ∀ {n : ℕ}, 2 ≤ n → ∀ (w : Fin n → Bool) {u v : {x : Fin n → Bool // x ≠ w}},
      u ≠ v → Odd (hammingDist w u.val) → Odd (hammingDist w v.val) →
      ∃ p : ((hypercubeGraph n).deleteVertex w).Walk u v, p.IsHamiltonian
  | 0, hn, _, _, _, _, _, _ => by omega
  | 1, hn, _, _, _, _, _, _ => by omega
  | 2, _, w, ⟨u, huw⟩, ⟨v, hvw⟩, huv, hu, hv => by
    let z : Fin 2 → Bool := fun j ↦ !w j
    have hzw : z ≠ w := fun h ↦ by
      have h0 := congrFun h 0
      cases hw0 : w 0 <;> simp [z, hw0] at h0
    have hdu : hammingDist w u = 1 := by
      have hle : hammingDist w u ≤ 2 := by simpa using hammingDist_le_card_fintype (x := w) (y := u)
      interval_cases hd : hammingDist w u <;> first | rfl | exact absurd hu (by decide)
    have hdv : hammingDist w v = 1 := by
      have hle : hammingDist w v ≤ 2 := by simpa using hammingDist_le_card_fintype (x := w) (y := v)
      interval_cases hd : hammingDist w v <;> first | rfl | exact absurd hv (by decide)
    have huz_dist : hammingDist u z = 1 := by
      have hsum : hammingDist w u + hammingDist u z = 2 := by
        simp only [hammingDist, Finset.card_filter, Fin.sum_univ_two, z]
        cases w 0 <;> cases w 1 <;> cases u 0 <;> cases u 1 <;> decide
      omega
    have hvz_dist : hammingDist z v = 1 := by
      have hsum : hammingDist w v + hammingDist z v = 2 := by
        simp only [hammingDist, Finset.card_filter, Fin.sum_univ_two, z]
        cases w 0 <;> cases w 1 <;> cases v 0 <;> cases v 1 <;> decide
      omega
    have huz : ((hypercubeGraph 2).deleteVertex w).Adj ⟨u, huw⟩ ⟨z, hzw⟩ :=
      hypercubeGraph_adj_iff_hammingDist_eq_one.mpr huz_dist
    have hzv : ((hypercubeGraph 2).deleteVertex w).Adj ⟨z, hzw⟩ ⟨v, hvw⟩ :=
      hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hvz_dist
    let p : ((hypercubeGraph 2).deleteVertex w).Walk ⟨u, huw⟩ ⟨v, hvw⟩ :=
      Walk.cons huz (Walk.cons hzv .nil)
    refine ⟨p, ?_⟩
    rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support, Walk.isPath_def]
    have hzu : z ≠ u := fun h ↦ by subst h; simp at huz_dist
    have hzv_ne : z ≠ v := fun h ↦ by subst h; simp at hvz_dist
    have huv_val : u ≠ v := fun h ↦ huv (Subtype.ext h)
    refine ⟨?_, ?_⟩
    · simp [p, Subtype.ext_iff, huv_val, hzu.symm, hzv_ne]
    · rintro ⟨x, hxw⟩
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, Subtype.mk.injEq,
        List.not_mem_nil, or_false]
      by_cases hxz : x = z
      · exact Or.inr (Or.inl hxz)
      · have hx_odd : Odd (hammingDist w x) := by
          by_cases h0 : x 0 = w 0 <;> by_cases h1 : x 1 = w 1
          · exfalso; exact hxw (funext fun i ↦ by fin_cases i <;> assumption)
          · have hwx : hammingDist w x = 1 := by
              simp [hammingDist, Finset.card_filter, Fin.sum_univ_two, h0, Ne.symm h1]
            rw [hwx]; exact odd_one
          · have hwx : hammingDist w x = 1 := by
              simp [hammingDist, Finset.card_filter, Fin.sum_univ_two, Ne.symm h0, h1]
            rw [hwx]; exact odd_one
          · exfalso; exact hxz (funext fun i ↦ by
              fin_cases i
              · exact Bool.eq_not_iff.mpr h0
              · exact Bool.eq_not_iff.mpr h1)
        rcases odd_hammingDist_fin_two w u hu with rfl | rfl <;>
          rcases odd_hammingDist_fin_two w v hv with rfl | rfl <;>
          first
          | exact absurd rfl huv_val
          | (rcases odd_hammingDist_fin_two w x hx_odd with rfl | rfl <;> simp)
  | n + 3, _, w, ⟨u, huw⟩, ⟨v, hvw⟩, huv, hu, hv => by
    have huv_val : u ≠ v := fun h ↦ huv (Subtype.ext h)
    have hex : ∃ i : Fin (n + 3), u i ≠ v i := by
      by_contra h
      push Not at h
      exact huv_val (funext h)
    obtain ⟨i, hi⟩ := hex
    let σ : Equiv.Perm (Fin (n + 3)) := Equiv.swap i (Fin.last (n + 2))
    let φ := hypercubeGraphPerm σ
    let w₀ : Fin (n + 3) → Bool := φ w
    let u₀ : Fin (n + 3) → Bool := φ u
    let v₀ : Fin (n + 3) → Bool := φ v
    have hlast : u₀ (Fin.last (n + 2)) ≠ v₀ (Fin.last (n + 2)) := by
      dsimp only [u₀, v₀, φ]
      rw [hypercubeGraphPerm_apply, hypercubeGraphPerm_apply]
      simpa [σ] using hi
    have hu₀ : Odd (hammingDist w₀ u₀) := by
      dsimp only [w₀, u₀, φ]
      rwa [hammingDist_hypercubeGraphPerm]
    have hv₀ : Odd (hammingDist w₀ v₀) := by
      dsimp only [w₀, v₀, φ]
      rwa [hammingDist_hypercubeGraphPerm]
    have hu₀w : u₀ ≠ w₀ := fun h ↦ huw (φ.injective h)
    have hv₀w : v₀ ≠ w₀ := fun h ↦ hvw (φ.injective h)
    have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ huv_val (φ.injective h)
    have step_ordered :
        ∀ (a b : Fin (n + 3) → Bool) (haw : a ≠ w₀) (hbw : b ≠ w₀),
          a ≠ b → Odd (hammingDist w₀ a) → Odd (hammingDist w₀ b) →
          a (Fin.last (n + 2)) = w₀ (Fin.last (n + 2)) →
          b (Fin.last (n + 2)) ≠ w₀ (Fin.last (n + 2)) →
          ∃ p : ((hypercubeGraph (n + 3)).deleteVertex w₀).Walk ⟨a, haw⟩ ⟨b, hbw⟩,
            p.IsHamiltonian := by
      intro a b haw hbw hab ha hb ha_eq hb_ne
      let w' : Fin (n + 2) → Bool := Fin.init w₀
      let a' : Fin (n + 2) → Bool := Fin.init a
      let b' : Fin (n + 2) → Bool := Fin.init b
      have ha'_odd : Odd (hammingDist w' a') := by
        have hs := hammingDist_snoc w₀ a
        simp only [ha_eq, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hs
        change hammingDist w₀ a = hammingDist w' a' at hs
        rwa [← hs]
      have ha'w' : a' ≠ w' := (ne_of_odd_hammingDist ha'_odd).symm
      have hb'_even : Even (hammingDist w' b') := by
        have hs := hammingDist_snoc w₀ b
        simp only [ne_eq, hb_ne.symm, not_false_eq_true, ↓reduceIte] at hs
        change hammingDist w₀ b = hammingDist w' b' + 1 at hs
        rw [hs] at hb
        exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hb)
      let c' : Fin (n + 2) → Bool :=
        fun j : Fin (n + 2) ↦ if j.val < 2 then !a' j else a' j
      have hc'a'_dist : hammingDist a' c' = 2 := by
        have hsub : Finset.univ.filter (fun j : Fin (n + 2) ↦ a' j ≠ c' j) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, c']
          constructor
          · intro hne
            by_cases hj2 : j.val < 2
            · rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
              · exact Or.inl (Fin.ext hj0)
              · exact Or.inr (Fin.ext hj1)
            · simp [hj2] at hne
          · rintro (rfl | rfl) <;> simp
        rw [hammingDist, hsub, Finset.card_pair (by simp)]
      have hc'a'_ne : a' ≠ c' := fun h ↦ by rw [h, hammingDist_self] at hc'a'_dist; omega
      have hc'_odd_w : Odd (hammingDist w' c') :=
        odd_hammingDist_of_odd_of_even ha'_odd (by rw [hc'a'_dist]; exact even_two)
      have hc'w' : c' ≠ w' := (ne_of_odd_hammingDist hc'_odd_w).symm
      have hc'_odd_b : Odd (hammingDist c' b') :=
        odd_hammingDist_of_odd_of_even (by rwa [hammingDist_comm]) hb'_even
      obtain ⟨p₀, hp₀⟩ := exists_isHamiltonian_walk_deleteVertex_hypercubeGraph
        (by omega : 2 ≤ n + 2) w' (u := ⟨a', ha'w'⟩) (v := ⟨c', hc'w'⟩)
        (fun h ↦ hc'a'_ne (congrArg Subtype.val h)) ha'_odd hc'_odd_w
      obtain ⟨p₁, hp₁⟩ := exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist hc'_odd_b
      let bit0 : Bool := w₀ (Fin.last (n + 2))
      let bit1 : Bool := !bit0
      have hbit_ne : bit0 ≠ bit1 := by cases h : bit0 <;> simp [bit1, h]
      have hsub_ne₀ : ∀ x : {y : Fin (n + 2) → Bool // y ≠ w'}, Fin.snoc x.val bit0 ≠ w₀ := by
        rintro ⟨x, hxw⟩ heq
        exact hxw (by simpa [w'] using congrArg Fin.init heq)
      have hsub_ne₁ : ∀ y : Fin (n + 2) → Bool, Fin.snoc y bit1 ≠ w₀ := by
        intro y heq
        have h0 := congrArg (· (Fin.last (n + 2))) heq
        simp only [Fin.snoc_last] at h0
        exact hbit_ne h0.symm
      let hom₀ : ((hypercubeGraph (n + 2)).deleteVertex w') →g
          ((hypercubeGraph (n + 3)).deleteVertex w₀) :=
        ⟨fun x ↦ ⟨Fin.snoc x.val bit0, hsub_ne₀ x⟩,
          fun h ↦ adj_hypercubeGraph_snoc_left h bit0⟩
      let hom₁ : (hypercubeGraph (n + 2)) →g ((hypercubeGraph (n + 3)).deleteVertex w₀) :=
        ⟨fun y ↦ ⟨Fin.snoc y bit1, hsub_ne₁ y⟩,
          fun h ↦ adj_hypercubeGraph_snoc_left h bit1⟩
      let q₀ : ((hypercubeGraph (n + 3)).deleteVertex w₀).Walk
          ⟨Fin.snoc a' bit0, hsub_ne₀ ⟨a', ha'w'⟩⟩
          ⟨Fin.snoc c' bit0, hsub_ne₀ ⟨c', hc'w'⟩⟩ := p₀.map hom₀
      let q₁ : ((hypercubeGraph (n + 3)).deleteVertex w₀).Walk
          ⟨Fin.snoc c' bit1, hsub_ne₁ c'⟩
          ⟨Fin.snoc b' bit1, hsub_ne₁ b'⟩ := p₁.map hom₁
      have hbridge : ((hypercubeGraph (n + 3)).deleteVertex w₀).Adj
          ⟨Fin.snoc c' bit0, hsub_ne₀ ⟨c', hc'w'⟩⟩
          ⟨Fin.snoc c' bit1, hsub_ne₁ c'⟩ :=
        adj_hypercubeGraph_snoc_last c' hbit_ne
      let q' := q₀.append (Walk.cons hbridge q₁)
      have hq'_ham : q'.IsHamiltonian := by
        rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
        have hsup₀ : q₀.support = p₀.support.map hom₀ := Walk.support_map hom₀ p₀
        have hsup₁ : q₁.support = p₁.support.map hom₁ := Walk.support_map hom₁ p₁
        have hom₀_apply (x) : (hom₀ x).val = Fin.snoc x.val bit0 := rfl
        have hom₁_apply (y) : (hom₁ y).val = Fin.snoc y bit1 := rfl
        have hinj₀ : Function.Injective hom₀ := by
          rintro ⟨x₁, _⟩ ⟨x₂, _⟩ h
          have hi := congrArg (fun z : {z : Fin (n + 3) → Bool // z ≠ w₀} ↦ Fin.init z.val) h
          rw [hom₀_apply, hom₀_apply, Fin.init_snoc, Fin.init_snoc] at hi
          exact Subtype.ext hi
        have hinj₁ : Function.Injective hom₁ := by
          intro y₁ y₂ h
          have hi := congrArg (fun z : {z : Fin (n + 3) → Bool // z ≠ w₀} ↦ Fin.init z.val) h
          rw [hom₁_apply, hom₁_apply, Fin.init_snoc, Fin.init_snoc] at hi
          exact hi
        have hnd₀ : q₀.support.Nodup := by rw [hsup₀]; exact hp₀.isPath.support_nodup.map hinj₀
        have hnd₁ : q₁.support.Nodup := by rw [hsup₁]; exact hp₁.isPath.support_nodup.map hinj₁
        have hdisj : q₀.support.Disjoint q₁.support := by
          intro z hz₀ hz₁
          rw [hsup₀, List.mem_map] at hz₀
          rw [hsup₁, List.mem_map] at hz₁
          obtain ⟨x, _, hx⟩ := hz₀
          obtain ⟨y, _, hy⟩ := hz₁
          have hlast_eq := congrArg (fun s : {v : Fin (n + 3) → Bool // v ≠ w₀} ↦
            s.val (Fin.last (n + 2))) (hx.trans hy.symm)
          rw [hom₀_apply, hom₁_apply, Fin.snoc_last, Fin.snoc_last] at hlast_eq
          exact hbit_ne hlast_eq
        have hpath : q'.IsPath := by
          rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
          exact List.nodup_append.mpr ⟨hnd₀, hnd₁, fun _ ha _ hb heq ↦ hdisj ha (heq ▸ hb)⟩
        refine ⟨hpath, ?_⟩
        rintro ⟨z, hzw⟩
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append]
        have hz_eq : Fin.snoc (Fin.init z) (z (Fin.last (n + 2))) = z := Fin.snoc_init_self z
        by_cases hzb : z (Fin.last (n + 2)) = bit0
        · left
          have hzw' : Fin.init z ≠ w' := by
            intro heq; apply hzw; rw [← hz_eq, hzb]
            change Fin.snoc (Fin.init z) (w₀ (Fin.last (n + 2))) = w₀
            rw [heq]; exact Fin.snoc_init_self w₀
          rw [hsup₀, List.mem_map]
          refine ⟨⟨Fin.init z, hzw'⟩, hp₀.mem_support _, Subtype.ext ?_⟩
          change Fin.snoc (Fin.init z) bit0 = z; rw [← hzb, hz_eq]
        · right
          have hzb₁ : z (Fin.last (n + 2)) = bit1 := by
            cases h1 : z (Fin.last (n + 2)) <;> cases h2 : bit0 <;> simp_all [bit1]
          rw [hsup₁, List.mem_map]
          refine ⟨Fin.init z, hp₁.mem_support _, Subtype.ext ?_⟩
          change Fin.snoc (Fin.init z) bit1 = z; rw [← hzb₁, hz_eq]
      have ha_snoc : (⟨Fin.snoc a' bit0, hsub_ne₀ ⟨a', ha'w'⟩⟩ :
          {z : Fin (n + 3) → Bool // z ≠ w₀}) = ⟨a, haw⟩ := by
        apply Subtype.ext; change Fin.snoc a' bit0 = a; dsimp only [bit0]
        rw [← ha_eq]; exact Fin.snoc_init_self a
      have hb_snoc : (⟨Fin.snoc b' bit1, hsub_ne₁ b'⟩ :
          {z : Fin (n + 3) → Bool // z ≠ w₀}) = ⟨b, hbw⟩ := by
        apply Subtype.ext; change Fin.snoc b' bit1 = b
        have hbb : b (Fin.last (n + 2)) = bit1 := by
          cases h1 : b (Fin.last (n + 2)) <;> cases h2 : bit0 <;> simp_all [bit0, bit1]
        rw [← hbb]; exact Fin.snoc_init_self b
      exact ⟨q'.copy ha_snoc hb_snoc, Walk.isHamiltonian_copy.mpr hq'_ham⟩
    have hcases :
        (u₀ (Fin.last (n + 2)) = w₀ (Fin.last (n + 2)) ∧
          v₀ (Fin.last (n + 2)) ≠ w₀ (Fin.last (n + 2))) ∨
        (v₀ (Fin.last (n + 2)) = w₀ (Fin.last (n + 2)) ∧
          u₀ (Fin.last (n + 2)) ≠ w₀ (Fin.last (n + 2))) := by
      cases hu' : u₀ (Fin.last (n + 2)) <;> cases hv' : v₀ (Fin.last (n + 2)) <;>
        cases hw' : w₀ (Fin.last (n + 2)) <;> simp_all
    let ψ := φ.deleteVertex w
    have hψ_u : ψ.symm ⟨u₀, hu₀w⟩ = ⟨u, huw⟩ := Subtype.ext (φ.symm_apply_apply u)
    have hψ_v : ψ.symm ⟨v₀, hv₀w⟩ = ⟨v, hvw⟩ := Subtype.ext (φ.symm_apply_apply v)
    rcases hcases with ⟨hu_eq, hv_ne⟩ | ⟨hv_eq, hu_ne⟩
    · obtain ⟨q, hq⟩ := step_ordered u₀ v₀ hu₀w hv₀w hu₀v₀ hu₀ hv₀ hu_eq hv_ne
      exact ⟨(q.map ψ.symm.toHom).copy hψ_u hψ_v,
        Walk.isHamiltonian_copy.mpr (isHamiltonian_walk_map_iso ψ.symm hq)⟩
    · obtain ⟨q, hq⟩ := step_ordered v₀ u₀ hv₀w hu₀w hu₀v₀.symm hv₀ hu₀ hv_eq hu_ne
      exact ⟨((q.reverse).map ψ.symm.toHom).copy hψ_u hψ_v,
        Walk.isHamiltonian_copy.mpr
          (isHamiltonian_walk_map_iso ψ.symm (isHamiltonian_walk_reverse hq))⟩

private lemma isFullBipartition_deleteVertex_parity {n : ℕ} (w : Fin n → Bool) :
    ((hypercubeGraph n).deleteVertex w).IsFullBipartition
      {x : {v : Fin n → Bool // v ≠ w} | Even (hammingDist w x.val)}
      {x : {v : Fin n → Bool // v ≠ w} | Odd (hammingDist w x.val)} :=
  (isFullBipartition_parity w).induce {v : Fin n → Bool | v ≠ w}

private lemma ncard_deleteVertex_parity {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    ({x : {v : Fin n → Bool // v ≠ w} | Even (hammingDist w x.val)}).ncard = 2 ^ (n - 1) - 1 ∧
      ({x : {v : Fin n → Bool // v ≠ w} | Odd (hammingDist w x.val)}).ncard = 2 ^ (n - 1) := by
  obtain ⟨hc₁, hc₂⟩ := ncard_parity_eq hn w
  let S₁ : Set (Fin n → Bool) := {v | Even (hammingDist w v)}
  let S₂ : Set (Fin n → Bool) := {v | Odd (hammingDist w v)}
  let T₁ : Set {v : Fin n → Bool // v ≠ w} := {x | Even (hammingDist w x.val)}
  let T₂ : Set {v : Fin n → Bool // v ≠ w} := {x | Odd (hammingDist w x.val)}
  change S₁.ncard = 2 ^ (n - 1) at hc₁
  change S₂.ncard = 2 ^ (n - 1) at hc₂
  have hbij₁ : Set.ncard T₁ = (S₁ \ {w}).ncard := by
    refine Set.ncard_congr (fun x _ ↦ x.val) (fun x hx ↦ ⟨hx, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy.2⟩, hy.1, rfl⟩)
  have hw₁ : w ∈ S₁ := by simp [S₁]
  have hdiff : (S₁ \ {w}).ncard + 1 = S₁.ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hw₁)
      (Set.toFinite S₁)
    simpa using h
  have hbij₂ : Set.ncard T₂ = S₂.ncard := by
    refine Set.ncard_congr (fun x _ ↦ x.val) (fun x hx ↦ hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (ne_of_odd_hammingDist hy).symm⟩, hy, rfl⟩)
  change T₁.ncard = 2 ^ (n - 1) - 1 ∧ T₂.ncard = 2 ^ (n - 1)
  omega

/-- Exact endpoint characterization of Hamiltonian walks in the punctured hypercube
`(hypercubeGraph n).deleteVertex w` for `n ≥ 2`: a Hamiltonian walk between `u` and `v` exists if
and only if `u ≠ v` and both `u` and `v` have odd Hamming distance from `w`. -/
theorem exists_isHamiltonian_walk_deleteVertex_hypercubeGraph_iff {n : ℕ} (hn : 2 ≤ n)
    (w : Fin n → Bool) (u v : {x : Fin n → Bool // x ≠ w}) :
    (∃ p : ((hypercubeGraph n).deleteVertex w).Walk u v, p.IsHamiltonian) ↔
      u ≠ v ∧ Odd (hammingDist w u.val) ∧ Odd (hammingDist w v.val) := by
  refine ⟨?_, fun ⟨huv, hu, hv⟩ ↦
    exists_isHamiltonian_walk_deleteVertex_hypercubeGraph hn w huv hu hv⟩
  rintro ⟨p, hp⟩
  have hlen : p.length = 2 ^ n - 2 := by
    have hsup := hp.length_support
    rw [Walk.length_support, fintypeCard_deleteVertex] at hsup
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have huv : u ≠ v := by
    intro heq; subst heq
    have h0 : p.length = 0 := by
      cases p with
      | nil => rfl
      | cons _ p' =>
        exfalso
        exact (List.nodup_cons.mp (by simpa [Walk.support_cons] using hp.isPath.support_nodup)).1
          (Walk.end_mem_support p')
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  let V₁ : Set {x : Fin n → Bool // x ≠ w} := {x | Even (hammingDist w x.val)}
  let V₂ : Set {x : Fin n → Bool // x ≠ w} := {x | Odd (hammingDist w x.val)}
  have hBip := isFullBipartition_deleteVertex_parity w
  obtain ⟨hc₁, hc₂⟩ := ncard_deleteVertex_parity (by omega : 1 ≤ n) w
  have hbal := hBip.support_ncard_inter_sub_eq hp.isPath
  have hset_sup : {x : {v : Fin n → Bool // v ≠ w} | x ∈ p.support} = Set.univ := by
    ext x; simp [hp.mem_support x]
  let k : ℕ := 2 ^ (n - 1)
  have hk : 1 ≤ k := Nat.one_le_pow _ 2 (by decide)
  have hbal' : ((k - 1 : ℕ) : ℤ) - (k : ℤ) =
      (({u} ∩ V₁).ncard : ℤ) + (({v} ∩ V₁).ncard : ℤ) - 1 := by
    change ({x : {v : Fin n → Bool // v ≠ w} | Even (hammingDist w x.val)}).ncard = k - 1 at hc₁
    change ({x : {v : Fin n → Bool // v ≠ w} | Odd (hammingDist w x.val)}).ncard = k at hc₂
    rw [← hc₁, ← hc₂]
    simpa [hset_sup] using hbal
  rw [Nat.cast_sub hk] at hbal'
  have hu_not : u ∉ V₁ := fun hu₁ ↦ by
    have hu_card : ({u} ∩ V₁).ncard = 1 := by
      rw [Set.singleton_inter_of_mem hu₁, Set.ncard_singleton]
    omega
  have hv_not : v ∉ V₁ := fun hv₁ ↦ by
    have hv_card : ({v} ∩ V₁).ncard = 1 := by
      rw [Set.singleton_inter_of_mem hv₁, Set.ncard_singleton]
    omega
  exact ⟨huv, Nat.not_even_iff_odd.mp hu_not, Nat.not_even_iff_odd.mp hv_not⟩

/-- Every $1$-vertex-deleted hypercube `(hypercubeGraph n).deleteVertex w` is Hamiltonian-laceable
in the sense of `SimpleGraph.IsHamiltonianLaceable`. -/
theorem isHamiltonianLaceable_deleteVertex_hypercubeGraph (n : ℕ) (w : Fin n → Bool) :
    ((hypercubeGraph n).deleteVertex w).IsHamiltonianLaceable := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | hn2
  · have hn0 : n = 0 := by omega
    subst hn0
    have hempty : IsEmpty {x : Fin 0 → Bool // x ≠ w} :=
        ⟨fun x ↦ x.property (Subsingleton.elim _ _)⟩
    refine ⟨∅, ∅, inferInstance, ⟨⟨Set.disjoint_left.mpr (by simp), fun x ↦
      (hempty.false x).elim⟩, by ext x; exact (hempty.false x).elim⟩, by simp,
      fun s _ _ _ _ _ ↦ (hempty.false (s 0)).elim⟩
  · have _ : Subsingleton {x : Fin 1 → Bool // x ≠ w} := subsingleton_deleteVertex_one w
    refine ⟨Set.univ, ∅, inferInstance, ⟨⟨Set.disjoint_left.mpr (by simp), fun x y hadj ↦
      absurd (Subsingleton.elim x y) (((hypercubeGraph 1).deleteVertex w).ne_of_adj hadj)⟩,
      Set.union_empty _⟩, ?_, fun s t _ _ hst _ ↦ absurd (Subsingleton.elim (s 0) (t 0)) (hst 0 0)⟩
    have hu : (fun _ : Fin 1 ↦ !w 0) ≠ w := fun h ↦ by
      have h0 := congrFun h 0; cases hw0 : w 0 <;> simp [hw0] at h0
    have _ : Nonempty {x : Fin 1 → Bool // x ≠ w} := ⟨⟨fun _ ↦ !w 0, hu⟩⟩
    simp [Set.ncard_univ]
  · let V₁ : Set {x : Fin n → Bool // x ≠ w} := {x | Even (hammingDist w x.val)}
    let V₂ : Set {x : Fin n → Bool // x ≠ w} := {x | Odd (hammingDist w x.val)}
    have hBip := isFullBipartition_deleteVertex_parity w
    obtain ⟨hc₁, hc₂⟩ := ncard_deleteVertex_parity (by omega : 1 ≤ n) w
    have h2pow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by decide)
    have hdiff : (V₁.ncard : ℤ) - (V₂.ncard : ℤ) = -1 := by
      rw [hc₁, hc₂, Nat.cast_sub h2pow_pos]; omega
    refine ⟨V₁, V₂, inferInstance, hBip, by rw [hdiff]; decide, ?_⟩
    intro s t _ _ hst hbal
    have hne : s 0 ≠ t 0 := hst 0 0
    have hrange_s : Set.range s = {s 0} := by ext x; simp [Fin.exists_fin_one, eq_comm]
    have hrange_t : Set.range t = {t 0} := by ext x; simp [Fin.exists_fin_one, eq_comm]
    have hpair : ({s 0} ∪ {t 0} : Set {x : Fin n → Bool // x ≠ w}) = {s 0, t 0} := by
      ext x; simp [Set.mem_insert_iff, or_comm]
    have hbal' := hbal.2
    rw [hrange_s, hrange_t, hpair, hdiff] at hbal'
    have hle2 : ({s 0, t 0} ∩ V₂).ncard ≤ 2 :=
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (Set.ncard_pair hne).le
    have h_empty : {s 0, t 0} ∩ V₁ = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have hs_not : s 0 ∉ V₁ := fun hs₁ ↦ by
      have : s 0 ∈ {s 0, t 0} ∩ V₁ := ⟨Or.inl rfl, hs₁⟩; rw [h_empty] at this; exact this
    have ht_not : t 0 ∉ V₁ := fun ht₁ ↦ by
      have : t 0 ∈ {s 0, t 0} ∩ V₁ := ⟨Or.inr rfl, ht₁⟩; rw [h_empty] at this; exact this
    obtain ⟨p, hp⟩ := exists_isHamiltonian_walk_deleteVertex_hypercubeGraph hn2 w hne
      (Nat.not_even_iff_odd.mp hs_not) (Nat.not_even_iff_odd.mp ht_not)
    have hs0 : ∀ i : Fin 1, s i = s 0 := fun i ↦ by rw [Fin.eq_zero i]
    have ht0 : ∀ i : Fin 1, t i = t 0 := fun i ↦ by rw [Fin.eq_zero i]
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _, hst,
      fun i ↦ p.copy (hs0 i).symm (ht0 i).symm, fun i ↦ by simpa [Walk.isPath_copy] using hp.isPath,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun v ↦ ⟨0, by simp [hp.mem_support v]⟩⟩

/-- Deleting any vertex `w` from `SimpleGraph.hypercubeGraph n` leaves a graph with a Hamiltonian
path whenever `1 ≤ n`. -/
theorem hasHamiltonianPath_deleteVertex_hypercubeGraph (n : ℕ) (hn : 1 ≤ n)
    (w : Fin n → Bool) :
    ((hypercubeGraph n).deleteVertex w).HasHamiltonianPath := by
  by_cases hn2 : 2 ≤ n
  · let u : Fin n → Bool := Function.update w ⟨0, by omega⟩ (!w ⟨0, by omega⟩)
    let v : Fin n → Bool := Function.update w ⟨1, by omega⟩ (!w ⟨1, by omega⟩)
    have hdu : hammingDist w u = 1 := by
      rw [← hypercubeGraph_adj_iff_hammingDist_eq_one]
      exact adj_hypercubeGraph_update w ⟨0, by omega⟩ (by cases w ⟨0, by omega⟩ <;> decide)
    have hdv : hammingDist w v = 1 := by
      rw [← hypercubeGraph_adj_iff_hammingDist_eq_one]
      exact adj_hypercubeGraph_update w ⟨1, by omega⟩ (by cases w ⟨1, by omega⟩ <;> decide)
    have huv : u ≠ v := fun h ↦ by
      have h0 := congrFun h ⟨0, by omega⟩
      cases w ⟨0, by omega⟩ <;> simp [u, v, Fin.ext_iff] at h0
    have huw : u ≠ w := fun h ↦ by rw [h, hammingDist_self] at hdu; omega
    have hvw : v ≠ w := fun h ↦ by rw [h, hammingDist_self] at hdv; omega
    obtain ⟨p, hp⟩ := exists_isHamiltonian_walk_deleteVertex_hypercubeGraph hn2 w
      (u := ⟨u, huw⟩) (v := ⟨v, hvw⟩) (fun h ↦ huv (congrArg Subtype.val h))
      (by rw [hdu]; exact odd_one) (by rw [hdv]; exact odd_one)
    exact ⟨⟨u, huw⟩, ⟨v, hvw⟩, p, hp⟩
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    let u : Fin 1 → Bool := fun _ ↦ !w 0
    have huw : u ≠ w := fun h ↦ by
      have h0 := congrFun h 0; cases hw0 : w 0 <;> simp [u, hw0] at h0
    have _ : Subsingleton {x : Fin 1 → Bool // x ≠ w} := subsingleton_deleteVertex_one w
    exact ⟨⟨u, huw⟩, ⟨u, huw⟩, .nil, Walk.IsHamiltonian.of_subsingleton⟩

/-- Deleting the all-`false` vertex `allFalse n` from `SimpleGraph.hypercubeGraph n` leaves a graph
with a Hamiltonian path whenever `1 ≤ n`. -/
theorem hasHamiltonianPath_deleteVertex_allFalse_hypercubeGraph (n : ℕ) (hn : 1 ≤ n) :
    ((hypercubeGraph n).deleteVertex (allFalse n)).HasHamiltonianPath :=
  hasHamiltonianPath_deleteVertex_hypercubeGraph n hn (allFalse n)

end HypercubeLaceability

/-! ### 5. Boundary and Sharpness Witnesses -/

section Witnesses

/-- One-vertex convention witness: `SimpleGraph.hypercubeGraph 0` satisfies
`SimpleGraph.IsHamiltonian` vacuously because `Fintype.card (Fin 0 → Bool) = 1`. -/
theorem isHamiltonian_hypercubeGraph_zero : (hypercubeGraph 0).IsHamiltonian :=
  (isHamiltonian_hypercubeGraph_iff 0).mpr (Or.inl rfl)

/-- Negative cycle witness at `n = 0`: `SimpleGraph.hypercubeGraph 0` has no Hamiltonian cycle. -/
theorem not_exists_isHamiltonianCycle_hypercubeGraph_zero :
    ¬ ∃ (a : Fin 0 → Bool) (p : (hypercubeGraph 0).Walk a a), p.IsHamiltonianCycle := by
  rintro ⟨a, p, hp⟩
  have h3 := hp.isCycle.three_le_length
  have hlen := hp.length_eq
  have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
  omega

/-- Sharpness witness for `isHamiltonian_hypercubeGraph`: `SimpleGraph.hypercubeGraph 1`
($Q_1 \cong K_2$) is not Hamiltonian. -/
theorem not_isHamiltonian_hypercubeGraph_one : ¬ (hypercubeGraph 1).IsHamiltonian := by
  rw [isHamiltonian_hypercubeGraph_iff]
  omega

/-- Sharpness witness for `hasHamiltonianPath_deleteVertex_allFalse_hypercubeGraph`: deleting
`allFalse 0` from `SimpleGraph.hypercubeGraph 0` leaves an empty graph with no Hamiltonian path.
-/
theorem not_hasHamiltonianPath_deleteVertex_allFalse_hypercubeGraph_zero :
    ¬ ((hypercubeGraph 0).deleteVertex (allFalse 0)).HasHamiltonianPath := by
  rintro ⟨u, _, _, _⟩
  exact u.property (funext fun i ↦ i.elim0)

/-- Parity sharpness witness for `exists_isHamiltonian_walk_hypercubeGraph_of_odd_hammingDist`:
in `Q_1`, there is no Hamiltonian walk from `allFalse 1` to `allFalse 1`. -/
theorem not_exists_isHamiltonian_walk_hypercubeGraph_same_one :
    ¬ ∃ p : (hypercubeGraph 1).Walk (allFalse 1) (allFalse 1), p.IsHamiltonian := by
  rw [exists_isHamiltonian_walk_hypercubeGraph_iff (by decide)]
  simp

/-- Sharpness witness for punctured hypercubes: for every `n ≥ 2` and every `w : Fin n → Bool`,
`(hypercubeGraph n).deleteVertex w` is not Hamiltonian (it has odd order `2 ^ n - 1 ≥ 3`, while
every closed walk in `Q_n` has even length). -/
theorem not_isHamiltonian_deleteVertex_hypercubeGraph {n : ℕ} (hn : 2 ≤ n)
    (w : Fin n → Bool) : ¬ ((hypercubeGraph n).deleteVertex w).IsHamiltonian := by
  intro hham
  have hcard := fintypeCard_deleteVertex w
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hne_one : Fintype.card {x : Fin n → Bool // x ≠ w} ≠ 1 := by rw [hcard]; omega
  obtain ⟨a, c, hc⟩ := hham hne_one
  have hlen : c.length = 2 ^ n - 1 := by rw [hc.length_eq, hcard]
  let c' : (hypercubeGraph n).Walk a.val a.val := c.map ⟨Subtype.val, fun h ↦ h⟩
  have hc'_len : c'.length = 2 ^ n - 1 := by rw [Walk.length_map, hlen]
  have hpar := neg_one_pow_hammingDist_walk c'
  rw [hammingDist_self, pow_zero, hc'_len] at hpar
  obtain ⟨m, hm⟩ : Even (2 ^ n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ']
    exact even_two_mul _
  have hodd : Odd (2 ^ n - 1) := ⟨m - 1, by omega⟩
  rw [hodd.neg_one_pow] at hpar
  omega

end Witnesses

end PaperLib.SimpleGraph
