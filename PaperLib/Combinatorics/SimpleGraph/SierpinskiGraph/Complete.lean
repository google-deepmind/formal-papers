/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Classical Sierpiński Graphs, Block Decompositions, Degrees, and Hamiltonicity

Structural theory of classical Sierpiński graphs $S_p^n = S_{K_p}^n$, formalized as
`((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)` on word carriers `Fin n → Fin p`, building on the
generalized Sierpiński graph `SimpleGraph.sierpinskiGraph` from
`PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph`.

## Main declarations

- **Adjacency, base levels, symmetries, and extreme vertices**:
  `SimpleGraph.sierpinskiGraph_top_adj`, `SimpleGraph.sierpinskiGraph_top_one_eq_top`,
  `SimpleGraph.sierpinskiGraphOneIsoTop`, `SimpleGraph.sierpinskiGraphOneIsoFinTop`,
  `SimpleGraph.sierpinskiGraphPermIso`, `SimpleGraph.sierpinskiExtreme`,
  `SimpleGraph.sierpinskiExtremeSet`, `SimpleGraph.sierpinskiExtreme_injective`,
  `SimpleGraph.ncard_sierpinskiExtremeSet`, `SimpleGraph.notMem_sierpinskiExtremeSet_update`,
  `SimpleGraph.exists_notMem_sierpinskiExtremeSet`, `SimpleGraph.adj_sierpinskiExtreme_one_iff`,
  `SimpleGraph.not_adj_sierpinskiExtreme_of_two_le`.
- **Prefix-suffix block decomposition and `Fin.cons` recursion**:
  `SimpleGraph.sierpinskiPrefix`, `SimpleGraph.sierpinskiSuffix`, `SimpleGraph.sierpinskiJoin`,
  `SimpleGraph.sierpinskiSplitEquiv`, `SimpleGraph.sierpinskiBlock`,
  `SimpleGraph.sierpinskiBlock_eq_range_sierpinskiJoin`, `SimpleGraph.ncard_sierpinskiBlock`,
  `SimpleGraph.disjoint_sierpinskiBlock_of_ne`, `SimpleGraph.pairwiseDisjoint_sierpinskiBlock`,
  `SimpleGraph.iUnion_sierpinskiBlock_eq_univ`,
  `SimpleGraph.sierpinskiGraph_top_adj_sierpinskiJoin_iff`, `SimpleGraph.sierpinskiBlockIso`,
  `SimpleGraph.cons_sierpinskiExtreme`, `SimpleGraph.sierpinskiConsAdj_iff`.
- **Inter-block connecting edges and exact vertex degrees**:
  `SimpleGraph.sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne`,
  `SimpleGraph.mem_sierpinskiBlock_of_adj_sierpinskiExtreme`,
  `SimpleGraph.mem_sierpinskiBlock_of_adj_sierpinskiJoin_sierpinskiExtreme_of_eq`,
  `SimpleGraph.existsUnique_notMem_sierpinskiBlock_and_adj_sierpinskiJoin_sierpinskiExtreme`,
  `SimpleGraph.ncard_neighborSet_sierpinskiExtreme`, `SimpleGraph.degree_sierpinskiExtreme`,
  `SimpleGraph.ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet`,
  `SimpleGraph.degree_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet`,
  `SimpleGraph.neighborSet_sierpinskiGraph_top_nonempty`,
  `SimpleGraph.two_le_ncard_neighborSet_sierpinskiGraph_top`,
  `SimpleGraph.two_le_degree_sierpinskiGraph_top`.
- **Hamiltonian paths, connectivity, and Hamiltonicity**:
  `SimpleGraph.exists_isHamiltonian_walk_sierpinskiExtreme`,
  `SimpleGraph.connected_sierpinskiGraph_top`, `SimpleGraph.isHamiltonian_sierpinskiGraph_top`,
  `SimpleGraph.not_isHamiltonian_sierpinskiGraph_top_two`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Tanja Dravec, Daniel P. Johnston, Sandi Klavžar, *Domination game and total domination game
  played on Sierpiński graphs*, arXiv:2608.21225 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Set

/-! ### 1. Adjacency, base levels, symmetries, and extreme vertices -/

section Defs

/-- Adjacency characterization for the classical Sierpiński graph
`((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)`. -/
theorem sierpinskiGraph_top_adj {p n : ℕ} {u v : Fin n → Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v ↔
      ∃ h : Fin n, (∀ t : Fin n, t < h → u t = v t) ∧ u h ≠ v h ∧
        (∀ t : Fin n, h < t → u t = v h ∧ v t = u h) := by
  simp [sierpinskiGraph_adj_iff]

/-- At length `1`, `((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1)` is the complete graph `⊤`. -/
theorem sierpinskiGraph_top_one_eq_top (p : ℕ) :
    (⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1 = ⊤ := by
  ext u v
  simp only [sierpinskiGraph_top_adj, top_adj, ne_eq]
  refine ⟨fun ⟨_, _, hne, _⟩ huv ↦ hne (congr_fun huv _), fun huv ↦ ?_⟩
  refine ⟨0, fun t ht ↦ (Fin.not_lt_zero t ht).elim, fun h0 ↦ huv ?_, fun t ht ↦ ?_⟩
  · ext t; rw [Subsingleton.elim t 0, h0]
  · exact absurd ht (by omega)

/-- Graph isomorphism between `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1` and `⊤` on
`Fin 1 → Fin p`. -/
def sierpinskiGraphOneIsoTop (p : ℕ) :
    (⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1 ≃g (⊤ : SimpleGraph (Fin 1 → Fin p)) where
  toEquiv := Equiv.refl (Fin 1 → Fin p)
  map_rel_iff' := by simp [sierpinskiGraph_top_one_eq_top]

@[simp, grind =] theorem sierpinskiGraphOneIsoTop_apply (p : ℕ) (u : Fin 1 → Fin p) :
    sierpinskiGraphOneIsoTop p u = u := by rfl

@[simp, grind =] theorem sierpinskiGraphOneIsoTop_symm_apply (p : ℕ) (u : Fin 1 → Fin p) :
    (sierpinskiGraphOneIsoTop p).symm u = u := by rfl

/-- Graph isomorphism between `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1` and `⊤` on `Fin p`. -/
def sierpinskiGraphOneIsoFinTop (p : ℕ) :
    (⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1 ≃g (⊤ : SimpleGraph (Fin p)) :=
  (⊤ : SimpleGraph (Fin p)).sierpinskiGraphOneIso

@[simp, grind =] theorem sierpinskiGraphOneIsoFinTop_apply (p : ℕ) (u : Fin 1 → Fin p) :
    sierpinskiGraphOneIsoFinTop p u = u 0 := by rfl

@[simp, grind =] theorem sierpinskiGraphOneIsoFinTop_symm_apply (p : ℕ) (i : Fin p) (t : Fin 1) :
    (sierpinskiGraphOneIsoFinTop p).symm i t = i := by rfl

/-- Every permutation `σ` of the alphabet `Fin p` induces a graph automorphism of
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` by pointwise composition `σ ∘ u`. -/
def sierpinskiGraphPermIso {p : ℕ} (σ : Equiv.Perm (Fin p)) (n : ℕ) :
    (⊤ : SimpleGraph (Fin p)).sierpinskiGraph n ≃g
      (⊤ : SimpleGraph (Fin p)).sierpinskiGraph n where
  toFun u := σ ∘ u
  invFun u := σ.symm ∘ u
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  map_rel_iff' := by simp [Function.comp_apply, σ.injective.eq_iff]

@[simp, grind =] theorem sierpinskiGraphPermIso_apply {p : ℕ} (σ : Equiv.Perm (Fin p)) (n : ℕ)
    (u : Fin n → Fin p) : sierpinskiGraphPermIso σ n u = σ ∘ u := by rfl

@[simp, grind =] theorem sierpinskiGraphPermIso_symm {p : ℕ} (σ : Equiv.Perm (Fin p)) (n : ℕ) :
    (sierpinskiGraphPermIso σ n).symm = sierpinskiGraphPermIso σ.symm n := by rfl

/-- The `i`-th extreme vertex $i^n$ of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`, given by
`fun _ ↦ i`. -/
def sierpinskiExtreme (p n : ℕ) (i : Fin p) : Fin n → Fin p := fun _ ↦ i

/-- Definitional expansion of `SimpleGraph.sierpinskiExtreme`. -/
theorem sierpinskiExtreme_def (p n : ℕ) (i : Fin p) :
    sierpinskiExtreme p n i = fun _ ↦ i := by rfl

@[simp, grind =] theorem sierpinskiExtreme_apply (p n : ℕ) (i : Fin p) (t : Fin n) :
    sierpinskiExtreme p n i t = i := by rfl

/-- Coordinatewise alphabet permutation sends the `i`-th extreme vertex to the `(σ i)`-th extreme
vertex. -/
theorem sierpinskiGraphPermIso_sierpinskiExtreme {p : ℕ} (σ : Equiv.Perm (Fin p)) (n : ℕ)
    (i : Fin p) :
    sierpinskiGraphPermIso σ n (sierpinskiExtreme p n i) = sierpinskiExtreme p n (σ i) := by rfl

/-- The set $\mathrm{Ex}(S_p^n)$ of extreme vertices of
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
def sierpinskiExtremeSet (p n : ℕ) : Set (Fin n → Fin p) := Set.range (sierpinskiExtreme p n)

/-- Definitional expansion of `SimpleGraph.sierpinskiExtremeSet`. -/
theorem sierpinskiExtremeSet_def (p n : ℕ) :
    sierpinskiExtremeSet p n = Set.range (sierpinskiExtreme p n) := by rfl

@[simp, grind =] theorem mem_sierpinskiExtremeSet {p n : ℕ} {u : Fin n → Fin p} :
    u ∈ sierpinskiExtremeSet p n ↔ ∃ i : Fin p, sierpinskiExtreme p n i = u := Iff.rfl

/-- Every extreme vertex `SimpleGraph.sierpinskiExtreme p n i` lies in
`SimpleGraph.sierpinskiExtremeSet p n`. -/
theorem sierpinskiExtreme_mem_sierpinskiExtremeSet (p n : ℕ) (i : Fin p) :
    sierpinskiExtreme p n i ∈ sierpinskiExtremeSet p n := ⟨i, rfl⟩

/-- For `1 ≤ n`, the extreme-vertex map `SimpleGraph.sierpinskiExtreme p n` is injective. -/
theorem sierpinskiExtreme_injective {p n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (sierpinskiExtreme p n) := fun _ _ hij ↦ congr_fun hij ⟨0, hn⟩

/-- For `1 ≤ n`, `SimpleGraph.sierpinskiExtremeSet p n` has exact cardinality `p`. -/
theorem ncard_sierpinskiExtremeSet {p n : ℕ} (hn : 1 ≤ n) :
    (sierpinskiExtremeSet p n).ncard = p := by
  rw [sierpinskiExtremeSet_def, Set.ncard_range_of_injective (sierpinskiExtreme_injective hn),
    Nat.card_fin]

/-- Updating coordinate `0` of an extreme vertex `i^n` (`2 ≤ n`) to `j ≠ i` yields a non-extreme
word. -/
theorem notMem_sierpinskiExtremeSet_update {p n : ℕ} (hn : 2 ≤ n) {i j : Fin p} (hij : i ≠ j) :
    Function.update (sierpinskiExtreme p n i) ⟨0, by omega⟩ j ∉ sierpinskiExtremeSet p n := by
  rintro ⟨k, hk⟩
  have h0 : k = j := by simpa using congr_fun hk ⟨0, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have h1 : k = i := by simpa [Function.update_of_ne hne] using congr_fun hk ⟨1, by omega⟩
  exact hij (h1.symm.trans h0)

/-- For `2 ≤ p` and `2 ≤ n`, there exists a vertex outside `SimpleGraph.sierpinskiExtremeSet p n`.
-/
theorem exists_notMem_sierpinskiExtremeSet {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) :
    ∃ u : Fin n → Fin p, u ∉ sierpinskiExtremeSet p n :=
  ⟨Function.update (sierpinskiExtreme p n ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩,
    notMem_sierpinskiExtremeSet_update hn (by simp)⟩

/-- At length `1`, two extreme vertices are adjacent if and only if their symbols differ. -/
theorem adj_sierpinskiExtreme_one_iff {p : ℕ} {i j : Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 1).Adj
        (sierpinskiExtreme p 1 i) (sierpinskiExtreme p 1 j) ↔ i ≠ j := by
  rw [← (sierpinskiGraphOneIsoFinTop p).map_rel_iff]; simp

/-- For `2 ≤ n`, no two extreme vertices are adjacent in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem not_adj_sierpinskiExtreme_of_two_le {p n : ℕ} (hn : 2 ≤ n) (i j : Fin p) :
    ¬ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj
        (sierpinskiExtreme p n i) (sierpinskiExtreme p n j) := by
  rw [sierpinskiGraph_top_adj]
  rintro ⟨h, hlt, hne, hgt⟩
  simp only [sierpinskiExtreme_apply, ne_eq] at hlt hne hgt
  by_cases hh : h.val = 0
  · exact hne (hgt ⟨1, by omega⟩ (by simp [Fin.lt_def, hh])).1
  · exact hne (hlt ⟨0, by omega⟩ (by simp only [Fin.lt_def]; omega))

end Defs

/-! ### 2. Prefix-suffix block decomposition and `Fin.cons` recursion -/

section Blocks

/-- Prefix of length `n - k` of a word `u : Fin n → Fin p` for `hk : k ≤ n`. -/
def sierpinskiPrefix {p n k : ℕ} (hk : k ≤ n) (u : Fin n → Fin p) : Fin (n - k) → Fin p :=
  fun j ↦ u ⟨j.val, by omega⟩

/-- Definitional expansion of `SimpleGraph.sierpinskiPrefix`. -/
theorem sierpinskiPrefix_def {p n k : ℕ} (hk : k ≤ n) (u : Fin n → Fin p) :
    sierpinskiPrefix hk u = fun j ↦ u ⟨j.val, by omega⟩ := by rfl

@[simp, grind =] theorem sierpinskiPrefix_apply {p n k : ℕ} (hk : k ≤ n) (u : Fin n → Fin p)
    (j : Fin (n - k)) : sierpinskiPrefix hk u j = u ⟨j.val, by omega⟩ := by rfl

/-- Suffix of length `k` of a word `u : Fin n → Fin p` for `hk : k ≤ n`. -/
def sierpinskiSuffix {p n k : ℕ} (hk : k ≤ n) (u : Fin n → Fin p) : Fin k → Fin p :=
  fun j ↦ u ⟨n - k + j.val, by omega⟩

/-- Definitional expansion of `SimpleGraph.sierpinskiSuffix`. -/
theorem sierpinskiSuffix_def {p n k : ℕ} (hk : k ≤ n) (u : Fin n → Fin p) :
    sierpinskiSuffix hk u = fun j ↦ u ⟨n - k + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem sierpinskiSuffix_apply {p n k : ℕ} (hk : k ≤ n) (u : Fin n → Fin p)
    (j : Fin k) : sierpinskiSuffix hk u j = u ⟨n - k + j.val, by omega⟩ := by rfl

/-- Concatenation of a prefix `s : Fin (n - k) → Fin p` and a suffix `t : Fin k → Fin p` into a
word `Fin n → Fin p` for `hk : k ≤ n`. -/
def sierpinskiJoin {p n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p) (t : Fin k → Fin p) :
    Fin n → Fin p :=
  fun j ↦ if hj : j.val < n - k then s ⟨j.val, hj⟩ else t ⟨j.val - (n - k), by omega⟩

/-- Definitional expansion of `SimpleGraph.sierpinskiJoin`. -/
theorem sierpinskiJoin_def {p n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p)
    (t : Fin k → Fin p) : sierpinskiJoin hk s t =
      fun j ↦ if hj : j.val < n - k then s ⟨j.val, hj⟩ else t ⟨j.val - (n - k), by omega⟩ := by rfl

/-- Coordinatewise evaluation of `SimpleGraph.sierpinskiJoin`. -/
theorem sierpinskiJoin_apply {p n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p)
    (t : Fin k → Fin p) (j : Fin n) : sierpinskiJoin hk s t j =
      if hj : j.val < n - k then s ⟨j.val, hj⟩ else t ⟨j.val - (n - k), by omega⟩ := by rfl

/-- Prefix-coordinate evaluation of `SimpleGraph.sierpinskiJoin`. -/
theorem sierpinskiJoin_apply_lt {p n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p)
    (t : Fin k → Fin p) {j : Fin n} (hj : j.val < n - k) :
    sierpinskiJoin hk s t j = s ⟨j.val, hj⟩ := by simp [sierpinskiJoin_apply, hj]

/-- Suffix-coordinate evaluation of `SimpleGraph.sierpinskiJoin`. -/
theorem sierpinskiJoin_apply_ge {p n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p)
    (t : Fin k → Fin p) {j : Fin n} (hj : n - k ≤ j.val) :
    sierpinskiJoin hk s t j = t ⟨j.val - (n - k), by omega⟩ := by
  have hnot : ¬ j.val < n - k := Nat.not_lt.mpr hj; simp [sierpinskiJoin_apply, hnot]

@[simp, grind =] theorem sierpinskiPrefix_sierpinskiJoin {p n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) (t : Fin k → Fin p) :
    sierpinskiPrefix hk (sierpinskiJoin hk s t) = s := by ext j; simp [sierpinskiJoin_apply, j.isLt]

@[simp, grind =] theorem sierpinskiSuffix_sierpinskiJoin {p n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) (t : Fin k → Fin p) :
    sierpinskiSuffix hk (sierpinskiJoin hk s t) = t := by
  ext j; have hge : ¬ n - k + j.val < n - k := by omega
  simp [sierpinskiJoin_apply, hge]

@[simp, grind =] theorem sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix {p n k : ℕ} (hk : k ≤ n)
    (u : Fin n → Fin p) :
    sierpinskiJoin hk (sierpinskiPrefix hk u) (sierpinskiSuffix hk u) = u := by
  funext j
  by_cases hj : j.val < n - k
  · simp [sierpinskiJoin_apply, hj]
  · simp only [sierpinskiJoin_apply, hj, ↓reduceDIte, sierpinskiSuffix_apply]
    congr 1; apply Fin.ext; dsimp; omega

@[simp] theorem sierpinskiPrefix_sierpinskiExtreme {p n k : ℕ} (hk : k ≤ n) (i : Fin p) :
    sierpinskiPrefix hk (sierpinskiExtreme p n i) = sierpinskiExtreme p (n - k) i := by rfl

@[simp] theorem sierpinskiSuffix_sierpinskiExtreme {p n k : ℕ} (hk : k ≤ n) (i : Fin p) :
    sierpinskiSuffix hk (sierpinskiExtreme p n i) = sierpinskiExtreme p k i := by rfl

@[simp] theorem sierpinskiJoin_sierpinskiExtreme {p n k : ℕ} (hk : k ≤ n) (i : Fin p) :
    sierpinskiJoin hk (sierpinskiExtreme p (n - k) i) (sierpinskiExtreme p k i) =
      sierpinskiExtreme p n i := by
  ext j; by_cases hj : j.val < n - k <;> simp [sierpinskiJoin_apply, hj]

/-- For fixed prefix `s`, `SimpleGraph.sierpinskiJoin hk s` is injective in the suffix `t`. -/
theorem sierpinskiJoin_injective_right {p n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p) :
    Function.Injective (sierpinskiJoin hk s) :=
  fun _ _ h ↦ by simpa using congr_arg (sierpinskiSuffix hk) h

/-- Equivalence splitting a word `u : Fin n → Fin p` into its prefix of length `n - k` and suffix
of length `k` for `hk : k ≤ n`. -/
def sierpinskiSplitEquiv (p : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (Fin n → Fin p) ≃ (Fin (n - k) → Fin p) × (Fin k → Fin p) where
  toFun u := (sierpinskiPrefix hk u, sierpinskiSuffix hk u)
  invFun st := sierpinskiJoin hk st.1 st.2
  left_inv u := sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk u
  right_inv st := Prod.ext (sierpinskiPrefix_sierpinskiJoin hk st.1 st.2)
    (sierpinskiSuffix_sierpinskiJoin hk st.1 st.2)

@[simp, grind =] theorem sierpinskiSplitEquiv_apply (p : ℕ) {n k : ℕ} (hk : k ≤ n)
    (u : Fin n → Fin p) :
    sierpinskiSplitEquiv p hk u = (sierpinskiPrefix hk u, sierpinskiSuffix hk u) := by rfl

@[simp, grind =] theorem sierpinskiSplitEquiv_symm_apply (p : ℕ) {n k : ℕ} (hk : k ≤ n)
    (st : (Fin (n - k) → Fin p) × (Fin k → Fin p)) :
    (sierpinskiSplitEquiv p hk).symm st = sierpinskiJoin hk st.1 st.2 := by rfl

/-- The block vertex set $\underline{s} S_p^k \subseteq V(S_p^n)$ of words with fixed prefix `s`. -/
def sierpinskiBlock (p : ℕ) {n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p) :
    Set (Fin n → Fin p) := {u | sierpinskiPrefix hk u = s}

/-- Definitional expansion of `SimpleGraph.sierpinskiBlock`. -/
theorem sierpinskiBlock_def (p : ℕ) {n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p) :
    sierpinskiBlock p hk s = {u | sierpinskiPrefix hk u = s} := by rfl

@[simp, grind =] theorem mem_sierpinskiBlock {p n k : ℕ} {hk : k ≤ n} {s : Fin (n - k) → Fin p}
    {u : Fin n → Fin p} : u ∈ sierpinskiBlock p hk s ↔ sierpinskiPrefix hk u = s := Iff.rfl

/-- Joining prefix `s` with any suffix `t` produces a vertex of
`SimpleGraph.sierpinskiBlock p hk s`. -/
theorem sierpinskiJoin_mem_sierpinskiBlock {p n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) (t : Fin k → Fin p) :
    sierpinskiJoin hk s t ∈ sierpinskiBlock p hk s := sierpinskiPrefix_sierpinskiJoin hk s t

/-- Each block `SimpleGraph.sierpinskiBlock p hk s` equals `Set.range (sierpinskiJoin hk s)`. -/
theorem sierpinskiBlock_eq_range_sierpinskiJoin (p : ℕ) {n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) : sierpinskiBlock p hk s = Set.range (sierpinskiJoin hk s) := by
  ext u; simp only [mem_sierpinskiBlock, Set.mem_range]
  refine ⟨fun hu ↦ ⟨sierpinskiSuffix hk u, ?_⟩,
    fun ⟨t, ht⟩ ↦ ht ▸ sierpinskiPrefix_sierpinskiJoin hk s t⟩
  rw [← hu, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]

/-- Each block `SimpleGraph.sierpinskiBlock p hk s` has exact cardinality `p ^ k`. -/
theorem ncard_sierpinskiBlock (p : ℕ) {n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p) :
    (sierpinskiBlock p hk s).ncard = p ^ k := by
  rw [sierpinskiBlock_eq_range_sierpinskiJoin,
    Set.ncard_range_of_injective (sierpinskiJoin_injective_right hk s),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Distinct prefixes yield disjoint Sierpiński blocks. -/
theorem disjoint_sierpinskiBlock_of_ne {p n k : ℕ} (hk : k ≤ n)
    {s s' : Fin (n - k) → Fin p} (hne : s ≠ s') :
    Disjoint (sierpinskiBlock p hk s) (sierpinskiBlock p hk s') :=
  Set.disjoint_left.mpr fun _ hu hu' ↦ hne (hu.symm.trans hu')

/-- The family of Sierpiński blocks `SimpleGraph.sierpinskiBlock p hk` is pairwise disjoint. -/
theorem pairwiseDisjoint_sierpinskiBlock (p : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (Set.univ : Set (Fin (n - k) → Fin p)).PairwiseDisjoint (sierpinskiBlock p hk) :=
  fun _ _ _ _ hne ↦ disjoint_sierpinskiBlock_of_ne hk hne

/-- The Sierpiński blocks `SimpleGraph.sierpinskiBlock p hk s` partition `Fin n → Fin p`. -/
theorem iUnion_sierpinskiBlock_eq_univ (p : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (⋃ s : Fin (n - k) → Fin p, sierpinskiBlock p hk s) = Set.univ := by ext; simp

/-- Two words sharing the same prefix `s : Fin (n - k) → Fin p` are adjacent in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` if and only if their suffixes are adjacent in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph k`. -/
@[grind =] theorem sierpinskiGraph_top_adj_sierpinskiJoin_iff {p n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) {t₁ t₂ : Fin k → Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj
        (sierpinskiJoin hk s t₁) (sierpinskiJoin hk s t₂) ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph k).Adj t₁ t₂ := by
  simp only [sierpinskiGraph_top_adj]; constructor
  · rintro ⟨h, hlt, hne, hgt⟩
    have hge : n - k ≤ h.val := by
      by_contra hlt'; push Not at hlt'; exact hne (by simp [sierpinskiJoin_apply_lt hk _ _ hlt'])
    let h' : Fin k := ⟨h.val - (n - k), by omega⟩
    have hh1 : sierpinskiJoin hk s t₁ h = t₁ h' := sierpinskiJoin_apply_ge hk s t₁ hge
    have hh2 : sierpinskiJoin hk s t₂ h = t₂ h' := sierpinskiJoin_apply_ge hk s t₂ hge
    have hsuf : ∀ (t : Fin k → Fin p) (j : Fin k),
        sierpinskiJoin hk s t ⟨n - k + j.val, by omega⟩ = t j :=
      fun t j ↦ congr_fun (sierpinskiSuffix_sierpinskiJoin hk s t) j
    refine ⟨h', fun j hj ↦ ?_, by simpa [hh1, hh2] using hne, fun j hj ↦ ?_⟩
    · simpa [hsuf] using hlt ⟨n - k +
        j.val, by omega⟩ (by simp only [Fin.lt_def, h'] at hj ⊢; omega)
    · simpa [hsuf, hh1, hh2] using
        hgt ⟨n - k + j.val, by omega⟩ (by simp only [Fin.lt_def, h'] at hj ⊢; omega)
  · rintro ⟨h', hlt, hne, hgt⟩
    let h : Fin n := ⟨n - k + h'.val, by omega⟩
    have hh1 : sierpinskiJoin hk s t₁ h = t₁ h' :=
      congr_fun (sierpinskiSuffix_sierpinskiJoin hk s t₁) h'
    have hh2 : sierpinskiJoin hk s t₂ h = t₂ h' :=
      congr_fun (sierpinskiSuffix_sierpinskiJoin hk s t₂) h'
    refine ⟨h, fun j hj ↦ ?_, by simpa [hh1, hh2] using hne, fun j hj ↦ ?_⟩
    · by_cases hjk : j.val < n - k
      · simp [sierpinskiJoin_apply_lt hk _ _ hjk]
      · have hjge : n - k ≤ j.val := Nat.le_of_not_lt hjk
        rw [sierpinskiJoin_apply_ge hk s t₁ hjge, sierpinskiJoin_apply_ge hk s t₂ hjge]
        exact hlt _ (by simp only [Fin.lt_def, h] at hj ⊢; omega)
    · have hjge : n - k ≤ j.val := by simp only [Fin.lt_def, h] at hj; omega
      rw [sierpinskiJoin_apply_ge hk s t₁ hjge, sierpinskiJoin_apply_ge hk s t₂ hjge, hh1, hh2]
      exact hgt _ (by simp only [Fin.lt_def, h] at hj ⊢; omega)

/-- Canonical induced-subgraph isomorphism $\underline{s} S_p^k \simeq_g S_p^k$ between the block
induced by `SimpleGraph.sierpinskiBlock p hk s` and `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph k`.
-/
def sierpinskiBlockIso (p : ℕ) {n k : ℕ} (hk : k ≤ n) (s : Fin (n - k) → Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).induce (sierpinskiBlock p hk s) ≃g
      (⊤ : SimpleGraph (Fin p)).sierpinskiGraph k where
  toFun u := sierpinskiSuffix hk u.val
  invFun t := ⟨sierpinskiJoin hk s t, sierpinskiJoin_mem_sierpinskiBlock hk s t⟩
  left_inv u := Subtype.ext <|
    (congr_arg (fun x ↦ sierpinskiJoin hk x (sierpinskiSuffix hk u.val)) u.property.symm).trans
      (sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk u.val)
  right_inv t := sierpinskiSuffix_sierpinskiJoin hk s t
  map_rel_iff' {u v} := by
    have hu : sierpinskiJoin hk s (sierpinskiSuffix hk u.val) = u.val :=
      (congr_arg (fun x ↦ sierpinskiJoin hk x (sierpinskiSuffix hk u.val)) u.property.symm).trans
        (sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk u.val)
    have hv : sierpinskiJoin hk s (sierpinskiSuffix hk v.val) = v.val :=
      (congr_arg (fun x ↦ sierpinskiJoin hk x (sierpinskiSuffix hk v.val)) v.property.symm).trans
        (sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk v.val)
    change ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph k).Adj
        (sierpinskiSuffix hk u.val) (sierpinskiSuffix hk v.val) ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u.val v.val
    rw [← sierpinskiGraph_top_adj_sierpinskiJoin_iff hk s, hu, hv]

@[simp, grind =] theorem sierpinskiBlockIso_apply (p : ℕ) {n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) (u : sierpinskiBlock p hk s) :
    sierpinskiBlockIso p hk s u = sierpinskiSuffix hk u.val := by rfl

@[simp, grind =] theorem sierpinskiBlockIso_symm_coe (p : ℕ) {n k : ℕ} (hk : k ≤ n)
    (s : Fin (n - k) → Fin p) (t : Fin k → Fin p) :
    ((sierpinskiBlockIso p hk s).symm t : Fin n → Fin p) = sierpinskiJoin hk s t := by rfl

@[simp] theorem cons_sierpinskiExtreme (p n : ℕ) (i : Fin p) :
    Fin.cons i (sierpinskiExtreme p n i) = sierpinskiExtreme p (n + 1) i := by
  ext t; refine Fin.cases ?_ ?_ t <;> simp

/-- Recursive adjacency characterization of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph (n + 1)`
under `Fin.cons`: `Fin.cons i u` and `Fin.cons j v` are adjacent if and only if either `i = j` and
`u, v` are adjacent in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`, or `i ≠ j` with `u = j^n`
and `v = i^n`. -/
@[grind =] theorem sierpinskiConsAdj_iff {p n : ℕ} {i j : Fin p} {u v : Fin n → Fin p} :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (n + 1)).Adj (Fin.cons i u) (Fin.cons j v) ↔
      (i = j ∧ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v) ∨
        (i ≠ j ∧ u = sierpinskiExtreme p n j ∧ v = sierpinskiExtreme p n i) := by
  simpa [sierpinskiExtreme_def, Function.const_def] using
    sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin p)) n i j u v

end Blocks

/-! ### 3. Inter-block connecting edges and vertex degrees -/

section InterBlockAndDegrees

/-- Any edge of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` between vertices lying in distinct
`k`-blocks (`s ≠ s'`) has extreme `k`-suffixes at both endpoints. -/
theorem sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne {p n k : ℕ} {hk : k ≤ n}
    {s s' : Fin (n - k) → Fin p} (hs : s ≠ s') {u v : Fin n → Fin p}
    (hu : u ∈ sierpinskiBlock p hk s) (hv : v ∈ sierpinskiBlock p hk s')
    (hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v) :
    sierpinskiSuffix hk u ∈ sierpinskiExtremeSet p k ∧
      sierpinskiSuffix hk v ∈ sierpinskiExtremeSet p k := by
  obtain ⟨h, hlt, _, hgt⟩ := sierpinskiGraph_top_adj.mp hadj
  have hlt_nk : h.val < n - k := by
    by_contra hge; push Not at hge; apply hs; rw [← hu, ← hv]; funext j
    exact hlt ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)
  refine ⟨⟨v h, funext fun j ↦ ?_⟩, ⟨u h, funext fun j ↦ ?_⟩⟩
  · exact ((hgt ⟨n - k + j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)).1).symm
  · exact ((hgt ⟨n - k + j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)).2).symm

/-- For `1 ≤ k` and `hk : k ≤ n`, every neighbor of the global extreme vertex
`SimpleGraph.sierpinskiExtreme p n i` lies inside its own `k`-block
`SimpleGraph.sierpinskiBlock p hk (sierpinskiExtreme p (n - k) i)`. -/
theorem mem_sierpinskiBlock_of_adj_sierpinskiExtreme {p n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (i : Fin p) {v : Fin n → Fin p}
    (hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj (sierpinskiExtreme p n i) v) :
    v ∈ sierpinskiBlock p hk (sierpinskiExtreme p (n - k) i) := by
  obtain ⟨h, hlt, hne, hgt⟩ := sierpinskiGraph_top_adj.mp hadj
  have hge : n - k ≤ h.val := by
    by_contra hlt_nk; push Not at hlt_nk
    have hiv : i = v h := by
      simpa using (hgt ⟨n - k, by omega⟩ (by simp only [Fin.lt_def]; omega)).1
    exact hne (by simpa using hiv)
  rw [mem_sierpinskiBlock]; funext j
  simpa using (hlt ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)).symm

/-- Joined-prefix form of `SimpleGraph.mem_sierpinskiBlock_of_adj_sierpinskiExtreme`: if
`s = sierpinskiExtreme p (n - k) i` (`1 ≤ k`), every neighbor of
`sierpinskiJoin hk s (sierpinskiExtreme p k i)` lies inside `sierpinskiBlock p hk s`. -/
theorem mem_sierpinskiBlock_of_adj_sierpinskiJoin_sierpinskiExtreme_of_eq {p n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) {s : Fin (n - k) → Fin p} {i : Fin p}
    (hs : s = sierpinskiExtreme p (n - k) i) {v : Fin n → Fin p}
    (hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj
      (sierpinskiJoin hk s (sierpinskiExtreme p k i)) v) :
    v ∈ sierpinskiBlock p hk s := by
  subst hs; rw [sierpinskiJoin_sierpinskiExtreme] at hadj
  exact mem_sierpinskiBlock_of_adj_sierpinskiExtreme hk1 hk i hadj

/-- For `1 ≤ k`, `hk : k ≤ n`, and a non-extreme prefix `s ≠ sierpinskiExtreme p (n - k) i`, the
block-extreme vertex `sierpinskiJoin hk s (sierpinskiExtreme p k i)` has a unique neighbor outside
`sierpinskiBlock p hk s` in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem existsUnique_notMem_sierpinskiBlock_and_adj_sierpinskiJoin_sierpinskiExtreme {p n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) {s : Fin (n - k) → Fin p} {i : Fin p}
    (hs : s ≠ sierpinskiExtreme p (n - k) i) :
    ∃! v : Fin n → Fin p,
      v ∉ sierpinskiBlock p hk s ∧
        ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj
          (sierpinskiJoin hk s (sierpinskiExtreme p k i)) v := by
  let u := sierpinskiJoin hk s (sierpinskiExtreme p k i)
  let S : Finset (Fin (n - k)) := Finset.univ.filter fun j ↦ s j ≠ i
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let h₀ : Fin (n - k) := S.max' hS
  have hs_h₀ : s h₀ ≠ i := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hs_gt : ∀ j : Fin (n - k), h₀ < j → s j = i := fun j hj ↦ by
    by_contra hne
    exact not_le_of_gt hj (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
  let hn₀ : Fin n := ⟨h₀.val, by omega⟩
  let v : Fin n → Fin p := fun t ↦
    if ht : t < hn₀ then s ⟨t.val, by simp only [Fin.lt_def, hn₀] at ht; omega⟩
    else if t = hn₀ then i else s h₀
  have hu_hn₀ : u hn₀ = s h₀ := sierpinskiJoin_apply_lt hk s _ h₀.isLt
  have hv_hn₀ : v hn₀ = i := by simp [v]
  have hv_notMem : v ∉ sierpinskiBlock p hk s := by
    intro hv_eq
    have hval : v hn₀ = s h₀ := by simpa [hn₀] using congr_fun hv_eq h₀
    exact hs_h₀ (hv_hn₀.symm.trans hval).symm
  have hadj_v : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v := by
    rw [sierpinskiGraph_top_adj]
    refine ⟨hn₀, fun t ht ↦ ?_, hu_hn₀.symm ▸ hv_hn₀.symm ▸ hs_h₀, fun t ht ↦ ?_⟩
    · have ht_nk : t.val < n - k := by simp only [Fin.lt_def, hn₀] at ht; omega
      simp [u, v, ht, sierpinskiJoin_apply_lt hk _ _ ht_nk]
    · have hvt : v t = s h₀ := by simp [v, not_lt_of_gt ht, ne_of_gt ht]
      refine ⟨?_, by rw [hvt, hu_hn₀]⟩
      rw [hv_hn₀]
      by_cases ht_nk : t.val < n - k
      · rw [show u t = s ⟨t.val, ht_nk⟩ from sierpinskiJoin_apply_lt hk s _ ht_nk]
        exact hs_gt ⟨t.val, ht_nk⟩ (by simp only [Fin.lt_def, hn₀] at ht ⊢; exact ht)
      · exact sierpinskiJoin_apply_ge hk s _ (Nat.le_of_not_lt ht_nk)
  refine ⟨v, ⟨hv_notMem, hadj_v⟩, ?_⟩
  rintro w ⟨hw_notMem, hadj_w⟩
  obtain ⟨h, hlt, hne, hgt⟩ := sierpinskiGraph_top_adj.mp hadj_w
  have hlt_nk : h.val < n - k := by
    by_contra hge; push Not at hge; apply hw_notMem; rw [mem_sierpinskiBlock]; funext j
    exact (hlt ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)).symm.trans
      (sierpinskiJoin_apply_lt hk s _ j.isLt)
  let h' : Fin (n - k) := ⟨h.val, hlt_nk⟩
  have hwh : w h = i := by
    have hut : u ⟨n - k, by omega⟩ = i :=
      sierpinskiJoin_apply_ge hk s (sierpinskiExtreme p k i) (by dsimp; omega)
    exact ((hgt ⟨n - k, by omega⟩ (by simp only [Fin.lt_def]; exact hlt_nk)).1).symm.trans hut
  have huh : u h = s h' := sierpinskiJoin_apply_lt hk s _ hlt_nk
  have hh'_le : h' ≤ h₀ :=
    Finset.le_max' S h' (Finset.mem_filter.mpr ⟨Finset.mem_univ h', by rwa [← huh, ← hwh]⟩)
  have hh'_eq : h' = h₀ := le_antisymm hh'_le <| by
    by_contra hlt₀; push Not at hlt₀
    have hn_lt : h < hn₀ := by simp only [Fin.lt_def, hn₀, h'] at hlt₀ ⊢; exact hlt₀
    exact hs_h₀ (hu_hn₀.symm.trans (((hgt hn₀ hn_lt).1).trans hwh))
  have hh_eq : h = hn₀ := Fin.ext (congr_arg (Fin.val : Fin (n - k) → ℕ) hh'_eq)
  subst hh_eq; funext t
  rcases lt_trichotomy t hn₀ with ht | rfl | ht
  · have ht_nk : t.val < n - k := by simp only [Fin.lt_def, hn₀] at ht; omega
    have hut : u t = s ⟨t.val, ht_nk⟩ := sierpinskiJoin_apply_lt hk s _ ht_nk
    have hwt : w t = u t := (hlt t ht).symm
    simp [v, ht, hwt, hut]
  · simp [v, hwh]
  · have hwt : w t = u hn₀ := (hgt t ht).2
    simp [v, not_lt_of_gt ht, ne_of_gt ht, hwt, hu_hn₀]

private lemma ncard_neighborSet_inter_sierpinskiBlock_one {p n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u ∩
        sierpinskiBlock p hn (sierpinskiPrefix hn u)).ncard = p - 1 := by
  let s := sierpinskiPrefix hn u
  let iso := (sierpinskiBlockIso p hn s).trans (sierpinskiGraphOneIsoFinTop p)
  let u₀ : sierpinskiBlock p hn s := ⟨u, rfl⟩
  have hset : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u ∩ sierpinskiBlock p hn s =
      Subtype.val '' (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).induce
        (sierpinskiBlock p hn s)).neighborSet u₀ := by
    ext v
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_image, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right, comap_adj, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have himg : (⊤ : SimpleGraph (Fin p)).neighborSet (iso u₀) =
      iso '' (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).induce
        (sierpinskiBlock p hn s)).neighborSet u₀ := by
    ext x; simp only [mem_neighborSet, Set.mem_image]
    refine ⟨fun hx ↦ ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ iso.map_rel_iff.mpr hy⟩
    exact (iso.map_rel_iff (a := u₀) (b := iso.symm x)).mp (by simpa using hx)
  have htop : ((⊤ : SimpleGraph (Fin p)).neighborSet (iso u₀)).ncard = p - 1 := by
    have heq : (⊤ : SimpleGraph (Fin p)).neighborSet (iso u₀) = Set.univ \ {iso u₀} := by ext; simp
    rw [heq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_fin, Set.ncard_singleton]
  rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective _ iso.injective, ← himg, htop]

/-- For `1 ≤ n`, every extreme vertex `SimpleGraph.sierpinskiExtreme p n i` has neighbor-set
cardinality `p - 1` in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem ncard_neighborSet_sierpinskiExtreme {p n : ℕ} (hn : 1 ≤ n) (i : Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet
      (sierpinskiExtreme p n i)).ncard = p - 1 := by
  have hsub : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet (sierpinskiExtreme p n i) ⊆
      sierpinskiBlock p hn (sierpinskiPrefix hn (sierpinskiExtreme p n i)) :=
    fun _ hv ↦ mem_sierpinskiBlock_of_adj_sierpinskiExtreme le_rfl hn i hv
  rw [← Set.inter_eq_left.mpr hsub]
  exact ncard_neighborSet_inter_sierpinskiBlock_one hn (sierpinskiExtreme p n i)

/-- For `1 ≤ n`, every extreme vertex `SimpleGraph.sierpinskiExtreme p n i` has degree `p - 1` in
`(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem degree_sierpinskiExtreme {p n : ℕ} (hn : 1 ≤ n) (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).degree (sierpinskiExtreme p n i) = p - 1 := by
  rw [← ncard_neighborSet, ncard_neighborSet_sierpinskiExtreme hn i]

/-- For `1 ≤ n`, every non-extreme vertex `u ∉ SimpleGraph.sierpinskiExtremeSet p n` has
neighbor-set cardinality `p` in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet {p n : ℕ}
    (hn : 1 ≤ n) {u : Fin n → Fin p} (hu : u ∉ sierpinskiExtremeSet p n) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u).ncard = p := by
  let s := sierpinskiPrefix hn u; let i : Fin p := sierpinskiSuffix hn u 0
  have hp : 1 ≤ p := Nat.one_le_of_lt i.isLt
  have hsuff : sierpinskiSuffix hn u = sierpinskiExtreme p 1 i :=
    funext fun j ↦ Subsingleton.elim j 0 ▸ rfl
  have hu_join : u = sierpinskiJoin hn s (sierpinskiExtreme p 1 i) := by
    simpa [s, hsuff] using (sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hn u).symm
  have hs_ne : s ≠ sierpinskiExtreme p (n - 1) i := fun hs_eq ↦
    hu ⟨i, by rw [hu_join, hs_eq, sierpinskiJoin_sierpinskiExtreme]⟩
  obtain ⟨v, ⟨hv_not, hv_adj⟩, hv_uniq⟩ :=
    existsUnique_notMem_sierpinskiBlock_and_adj_sierpinskiJoin_sierpinskiExtreme le_rfl hn hs_ne
  rw [← hu_join] at hv_adj hv_uniq
  have hdiff : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u \
      sierpinskiBlock p hn s = {v} := by
    ext w; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨hw1, hw2⟩ ↦ hv_uniq w ⟨hw2, hw1⟩, fun hw ↦ hw ▸ ⟨hv_adj, hv_not⟩⟩
  have hpart : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u =
      (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u ∩ sierpinskiBlock p hn s) ∪
        (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u \ sierpinskiBlock p hn s) :=
    (Set.inter_union_sdiff _ _).symm
  rw [hpart, Set.ncard_union_eq disjoint_inf_sdiff,
    ncard_neighborSet_inter_sierpinskiBlock_one hn u, hdiff, Set.ncard_singleton]; omega

/-- For `1 ≤ n`, every non-extreme vertex `u ∉ SimpleGraph.sierpinskiExtremeSet p n` has degree `p`
in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem degree_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet {p n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → Fin p} (hu : u ∉ sierpinskiExtremeSet p n) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).degree u = p := by
  rw [← ncard_neighborSet,
    ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hn hu]

/-- For `2 ≤ p` and `1 ≤ n`, every vertex of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` has at
least one neighbor. -/
theorem neighborSet_sierpinskiGraph_top_nonempty {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (u : Fin n → Fin p) :
    (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u).Nonempty := by
  rw [← Set.ncard_pos]; by_cases hu : u ∈ sierpinskiExtremeSet p n
  · obtain ⟨i, rfl⟩ := hu; rw [ncard_neighborSet_sierpinskiExtreme hn i]; omega
  · rw [ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hn hu]; omega

/-- For `3 ≤ p` and `1 ≤ n`, every vertex of `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` has at
least two neighbors. -/
theorem two_le_ncard_neighborSet_sierpinskiGraph_top {p n : ℕ} (hp : 3 ≤ p) (hn : 1 ≤ n)
    (u : Fin n → Fin p) :
    2 ≤ (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).neighborSet u).ncard := by
  by_cases hu : u ∈ sierpinskiExtremeSet p n
  · obtain ⟨i, rfl⟩ := hu; rw [ncard_neighborSet_sierpinskiExtreme hn i]; omega
  · rw [ncard_neighborSet_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet hn hu]; omega

/-- For `3 ≤ p` and `1 ≤ n`, `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` has minimum degree at
least `2`. -/
theorem two_le_degree_sierpinskiGraph_top {p n : ℕ} (hp : 3 ≤ p) (hn : 1 ≤ n)
    (u : Fin n → Fin p) : 2 ≤ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).degree u := by
  rw [← ncard_neighborSet]; exact two_le_ncard_neighborSet_sierpinskiGraph_top hp hn u

end InterBlockAndDegrees

/-! ### 4. Hamiltonian paths, connectivity, and Hamiltonicity -/

section Hamiltonian

private lemma exists_perm_first_last {p : ℕ} (hp : 2 ≤ p) {a b : Fin p} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin p), σ ⟨0, by omega⟩ = a ∧ σ ⟨p - 1, by omega⟩ = b := by
  classical
  let i₀ : Fin p := ⟨0, by omega⟩; let i₁ : Fin p := ⟨p - 1, by omega⟩
  let τ₁ : Equiv.Perm (Fin p) := Equiv.swap i₀ a; let b' : Fin p := τ₁.symm b
  refine ⟨(Equiv.swap i₁ b').trans τ₁, ?_, ?_⟩
  · have hi₀_ne_i₁ : i₀ ≠ i₁ := by simp only [i₀, i₁, ne_eq, Fin.ext_iff]; omega
    have hi₀_ne_b' : i₀ ≠ b' := fun h ↦ hab (by simpa [τ₁, b'] using congr_arg τ₁ h)
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi₀_ne_i₁ hi₀_ne_b']
    exact Equiv.swap_apply_left i₀ a
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]; exact τ₁.apply_symm_apply b

private lemma exists_isHamiltonian_walk_cons_chain {p m : ℕ} (hp : 2 ≤ p)
    (σ : Equiv.Perm (Fin p)) (s₀ e₁ : Fin p)
    (hs₀ : s₀ ≠ σ ⟨1, by omega⟩) (he₁ : σ ⟨p - 2, by omega⟩ ≠ e₁)
    (hrec : ∀ {x y : Fin p}, x ≠ y →
      ∃ w : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph m).Walk
        (sierpinskiExtreme p m x) (sierpinskiExtreme p m y), w.IsHamiltonian) :
    ∃ w : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Walk
      (Fin.cons (σ ⟨0, by omega⟩) (sierpinskiExtreme p m s₀))
      (Fin.cons (σ ⟨p - 1, by omega⟩) (sierpinskiExtreme p m e₁)), w.IsHamiltonian := by
  let startSuf : Fin p → Fin p := fun r ↦ if hr : r.val = 0 then s₀ else σ ⟨r.val - 1, by omega⟩
  let endSuf : Fin p → Fin p := fun r ↦ if hr : r.val + 1 < p then σ ⟨r.val + 1, hr⟩ else e₁
  have hne_suf : ∀ r : Fin p, startSuf r ≠ endSuf r := fun r ↦ by
    by_cases hr0 : r.val = 0
    · have hr1 : 0 + 1 < p := by omega
      simp only [startSuf, endSuf, hr0, hr1, ↓reduceDIte]; exact hs₀
    · by_cases hr1 : r.val + 1 < p
      · simp only [startSuf, endSuf, hr0, hr1, ↓reduceDIte, ne_eq, σ.injective.eq_iff, Fin.ext_iff]
        omega
      · simp only [startSuf, endSuf, hr0, hr1, ↓reduceDIte]; convert he₁ using 2; ext; dsimp; omega
  have hlift : ∀ r : Fin p, ∃ wr : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Walk
        (Fin.cons (σ r) (sierpinskiExtreme p m (startSuf r)))
        (Fin.cons (σ r) (sierpinskiExtreme p m (endSuf r))),
        wr.support.Nodup ∧ ∀ x : Fin (m + 1) → Fin p, x ∈ wr.support ↔ x 0 = σ r := by
    intro r; obtain ⟨w, hw⟩ := hrec (hne_suf r)
    let emb := (⊤ : SimpleGraph (Fin p)).sierpinskiPrefixEmb m (σ r)
    refine ⟨(w.map emb.toHom).copy
      (sierpinskiPrefixEmb_apply (⊤ : SimpleGraph (Fin p)) m (σ r) _)
      (sierpinskiPrefixEmb_apply (⊤ : SimpleGraph (Fin p)) m (σ r) _), ?_, fun x ↦ ?_⟩
    · rw [Walk.support_copy, Walk.support_map]
      exact hw.isPath.support_nodup.map emb.injective
    · rw [Walk.support_copy, Walk.support_map, List.mem_map]
      refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ rfl, fun hx0 ↦ ⟨Fin.tail x, hw.mem_support _, ?_⟩⟩
      change emb (Fin.tail x) = x
      rw [sierpinskiPrefixEmb_apply, ← hx0, Fin.cons_self_tail]
  have hchain : ∀ k : ℕ, (hk : k < p) →
      ∃ P : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Walk
        (Fin.cons (σ ⟨0, by omega⟩) (sierpinskiExtreme p m (startSuf ⟨0, by omega⟩)))
        (Fin.cons (σ ⟨k, hk⟩) (sierpinskiExtreme p m (endSuf ⟨k, hk⟩))),
        P.support.Nodup ∧ ∀ x : Fin (m + 1) → Fin p, x ∈ P.support ↔ (σ.symm (x 0)).val ≤ k := by
    intro k; induction k with
    | zero =>
      intro hk0; obtain ⟨w0, hw0_nodup, hw0_mem⟩ := hlift ⟨0, hk0⟩
      refine ⟨w0, hw0_nodup, fun x ↦ ?_⟩; rw [hw0_mem]
      exact ⟨fun hx ↦ by simp [hx], fun hx ↦ σ.symm_apply_eq.mp (by ext; dsimp; omega)⟩
    | succ k ih =>
      intro hk1; obtain ⟨Pk, hPk_nodup, hPk_mem⟩ := ih (by omega)
      obtain ⟨wk1, hwk1_nodup, hwk1_mem⟩ := hlift ⟨k + 1, hk1⟩
      have hend : endSuf ⟨k, by omega⟩ = σ ⟨k + 1, hk1⟩ := by simp [endSuf, hk1]
      have hstart : startSuf ⟨k + 1, hk1⟩ = σ ⟨k, by omega⟩ := by simp [startSuf]
      have hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
          (Fin.cons (σ ⟨k, by omega⟩) (sierpinskiExtreme p m (endSuf ⟨k, by omega⟩)))
          (Fin.cons (σ ⟨k + 1, hk1⟩) (sierpinskiExtreme p m (startSuf ⟨k + 1, hk1⟩))) := by
        rw [sierpinskiConsAdj_iff]; refine Or.inr ⟨?_, by rw [hend], by rw [hstart]⟩
        simp only [ne_eq, σ.injective.eq_iff, Fin.ext_iff]; omega
      let Pk1 := Pk.append (Walk.cons hadj wk1)
      have hsupp : Pk1.support = Pk.support ++ wk1.support := by simp [Pk1, Walk.support_append]
      refine ⟨Pk1, ?_, fun x ↦ ?_⟩
      · rw [hsupp, List.nodup_append]
        refine ⟨hPk_nodup, hwk1_nodup, fun x hx1 _ hx2 hxy ↦ ?_⟩
        subst hxy; rw [hPk_mem] at hx1; rw [hwk1_mem] at hx2
        have hval : (σ.symm (x 0)).val = k + 1 := by simp [hx2]
        omega
      · rw [hsupp, List.mem_append, hPk_mem, hwk1_mem]
        refine ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun hx ↦ by simp [hx]), fun hle ↦ ?_⟩
        rcases Nat.of_le_succ hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr (σ.symm_apply_eq.mp (Fin.ext heq))
  obtain ⟨P, hP_nodup, hP_mem⟩ := hchain (p - 1) (by omega)
  have hstart0 : startSuf ⟨0, by omega⟩ = s₀ := by simp [startSuf]
  have hend1 : endSuf ⟨p - 1, by omega⟩ = e₁ := by
    have hnot : ¬ (p - 1 + 1 < p) := (by omega); simp [endSuf, hnot]
  refine ⟨P.copy (by rw [hstart0]) (by rw [hend1]), ?_⟩
  rw [Walk.isHamiltonian_copy, Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
  refine ⟨Walk.IsPath.mk' hP_nodup, fun x ↦ ?_⟩
  rw [hP_mem]; have := (σ.symm (x 0)).isLt; omega

/-- Between any two distinct extreme vertices `a^n` and `b^n` (`a ≠ b`), there exists a Hamiltonian
walk in `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n`. -/
theorem exists_isHamiltonian_walk_sierpinskiExtreme {p n : ℕ} {a b : Fin p} (hab : a ≠ b) :
    ∃ w : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Walk
      (sierpinskiExtreme p n a) (sierpinskiExtreme p n b), w.IsHamiltonian := by
  have hp : 2 ≤ p := by have := a.isLt; have := b.isLt; have := Fin.val_ne_of_ne hab; omega
  induction n generalizing a b with
  | zero => exact ⟨Walk.nil.copy rfl (Subsingleton.elim _ _), Walk.IsHamiltonian.of_subsingleton⟩
  | succ m ih =>
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_first_last hp hab
    have hs₀ : a ≠ σ ⟨1, by omega⟩ := by
      rw [← hσ0]; simp only [ne_eq, σ.injective.eq_iff, Fin.ext_iff]; omega
    have he₁ : σ ⟨p - 2, by omega⟩ ≠ b := by
      rw [← hσ1]; simp only [ne_eq, σ.injective.eq_iff, Fin.ext_iff]; omega
    obtain ⟨w, hw⟩ := exists_isHamiltonian_walk_cons_chain hp σ a b hs₀ he₁ @ih
    exact ⟨w.copy (by rw [hσ0, cons_sierpinskiExtreme]) (by rw [hσ1, cons_sierpinskiExtreme]),
      hw.copy _ _⟩

/-- For `1 ≤ p`, every classical Sierpiński graph `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` is
connected. -/
theorem connected_sierpinskiGraph_top {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Connected := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact SimpleGraph.connected_top.sierpinskiGraph n

private lemma cons_isHamiltonianCycle_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) {u v : V} (p : G.Walk v u)
    (hp : p.IsHamiltonian) (hadj : G.Adj u v) :
    (Walk.cons hadj p).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail]
  refine ⟨(Walk.cons_isCycle_iff _ _).mpr ⟨hp.isPath, ?_⟩, by simpa using hp⟩
  have hlen : 2 ≤ p.length := by have := hp.length_eq; omega
  rcases p with _ | @⟨_, w, _, hvw, p₁⟩; · simp at hlen
  have hnodup := hp.isPath.support_nodup
  simp only [Walk.support_cons, List.nodup_cons] at hnodup
  obtain ⟨hv_notMem, hp₁_nodup⟩ := hnodup
  simp only [Walk.edges_cons, List.mem_cons, not_or]
  refine ⟨fun heq ↦ ?_,
    fun hmem ↦ hv_notMem (p₁.mem_support_of_mem_edges hmem (Sym2.mem_mk_right u v))⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact G.loopless.irrefl _ hvw
  · rcases p₁ with _ | ⟨_, p₂⟩; · simp at hlen
    simp only [Walk.support_cons, List.nodup_cons] at hp₁_nodup
    exact hp₁_nodup.1 p₂.end_mem_support

/-- For `3 ≤ p`, every classical Sierpiński graph `(⊤ : SimpleGraph (Fin p)).sierpinskiGraph n` is
Hamiltonian. -/
theorem isHamiltonian_sierpinskiGraph_top {p n : ℕ} (hp : 3 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).IsHamiltonian := by
  rcases n with _ | m; · exact IsHamiltonian.of_card_eq_one (by simp)
  let σ : Equiv.Perm (Fin p) := Equiv.refl (Fin p)
  let s₀ : Fin p := ⟨p - 1, by omega⟩; let e₁ : Fin p := ⟨0, by omega⟩
  have hs₀ : s₀ ≠ σ ⟨1, by omega⟩ := by
    simp only [s₀, σ, Equiv.refl_apply, ne_eq, Fin.ext_iff]; omega
  have he₁ : σ ⟨p - 2, by omega⟩ ≠ e₁ := by
    simp only [e₁, σ, Equiv.refl_apply, ne_eq, Fin.ext_iff]; omega
  obtain ⟨w, hw⟩ := exists_isHamiltonian_walk_cons_chain (by omega) σ s₀ e₁ hs₀ he₁
    (fun hab ↦ exists_isHamiltonian_walk_sierpinskiExtreme hab)
  have hadj : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph (m + 1)).Adj
      (Fin.cons (σ ⟨p - 1, by omega⟩) (sierpinskiExtreme p m e₁))
      (Fin.cons (σ ⟨0, by omega⟩) (sierpinskiExtreme p m s₀)) := by
    rw [sierpinskiConsAdj_iff]; refine Or.inr ⟨?_, rfl, rfl⟩
    simp only [σ, Equiv.refl_apply, ne_eq, Fin.ext_iff]; omega
  have hcard : 3 ≤ Fintype.card (Fin (m + 1) → Fin p) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact le_trans (by simpa using hp : 3 ≤ p ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  exact (cons_isHamiltonianCycle_of_isHamiltonian hcard w hw hadj).isHamiltonian

/-- Sharpness of `3 ≤ p` in `SimpleGraph.isHamiltonian_sierpinskiGraph_top`: for `1 ≤ n`,
`(⊤ : SimpleGraph (Fin 2)).sierpinskiGraph n` is not Hamiltonian. -/
theorem not_isHamiltonian_sierpinskiGraph_top_two {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((⊤ : SimpleGraph (Fin 2)).sierpinskiGraph n).IsHamiltonian := by
  intro hH
  have : Nontrivial (Fin n → Fin 2) := Fintype.one_lt_card_iff_nontrivial.mp <| by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn; omega
  let u := sierpinskiExtreme 2 n 0
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle u
  have hsub : ({c.snd, c.penultimate} : Set (Fin n → Fin 2)) ⊆
      ((⊤ : SimpleGraph (Fin 2)).sierpinskiGraph n).neighborSet u := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact c.adj_snd hc.not_nil
    · exact (Set.mem_singleton_iff.mp hx') ▸ (c.adj_penultimate hc.not_nil).symm
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hc.isCycle.snd_ne_penultimate, ncard_neighborSet_sierpinskiExtreme hn 0] at hle
  omega

end Hamiltonian

end SimpleGraph
