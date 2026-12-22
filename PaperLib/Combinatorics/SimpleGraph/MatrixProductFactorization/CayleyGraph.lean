module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cyclic Cayley Factorizations of Complete Graphs

This module develops, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the symmetric Cayley graph adjacency API, the cyclic Cayley matrix-product factorization of
complete graphs on `ZMod N` for `N ≡ 1 (mod 4)`, induced vertex-deletion error bounds for exact
witness pairs together with concrete deleted-witness neighborhood counts on `ZMod N`, the
Maghsoudi–Miraftab–Suda congruence necessity `|V| ≡ 1 (mod 4)` for exact adjacency matrix
factorizations of complete graphs, and the Kronecker backward-identity all-ones benchmark on
`Fin 2 × Fin (2 * m)`.

## Main definitions

- `PaperLib.SimpleGraph.completeCayleyGenRight`, `PaperLib.SimpleGraph.completeFactorLeft`,
  `PaperLib.SimpleGraph.completeFactorRight`: cyclic connection set and Cayley factor graphs on
  `ZMod N`.
- `PaperLib.Matrix.backwardIdentity`, `PaperLib.SimpleGraph.kroneckerOnesLeft`,
  `PaperLib.SimpleGraph.kroneckerOnesRight`: backward identity matrix `R_k` and Kronecker factor
  graphs on `Fin 2 × Fin (2 * m)`.

## Main results

- `PaperLib.SimpleGraph.mulCayley_adj_of_inv_eq_self`,
  `PaperLib.SimpleGraph.addCayley_adj_of_neg_eq_self`,
  `PaperLib.SimpleGraph.addCayley_adj_sub_of_neg_eq_self`: simplified adjacency characterizations
  for symmetric connection sets (`s⁻¹ = s` and `-s = s`).
- `PaperLib.SimpleGraph.neg_completeCayleyGenRight`,
  `PaperLib.SimpleGraph.zero_notMem_completeCayleyGenRight`,
  `PaperLib.SimpleGraph.one_notMem_completeCayleyGenRight`,
  `PaperLib.SimpleGraph.neg_one_notMem_completeCayleyGenRight`,
  `PaperLib.SimpleGraph.ncard_completeCayleyGenRight`,
  `PaperLib.SimpleGraph.degree_completeFactorLeft`,
  `PaperLib.SimpleGraph.degree_completeFactorRight`: symmetry, forbidden differences,
  connection-set cardinality, and regularity of the cyclic Cayley factors.
- `PaperLib.SimpleGraph.existsUnique_completeFactor_mid`,
  `PaperLib.SimpleGraph.not_completeFactor_witness_self`,
  `PaperLib.SimpleGraph.completeFactorLeft_adjMatrix_mul_completeFactorRight`: exact two-step
  witness uniqueness and matrix product `A(P_N) * A(Q_N) = A(K_N)` for `N % 4 = 1`.
- `PaperLib.SimpleGraph.card_induce_compl_witness_errors_le`,
  `PaperLib.SimpleGraph.card_completeFactor_induce_compl_adjMatrix_errors_le`,
  `PaperLib.SimpleGraph.card_completeFactorLeft_neighborFinset_zero_sdiff_singleton`,
  `PaperLib.SimpleGraph.card_completeFactorRight_neighborFinset_zero_sdiff_singleton`,
  `PaperLib.SimpleGraph.sum_completeFactor_sdiff_singleton_zero`,
  `PaperLib.SimpleGraph.card_completeFactorLeft_neighborFinset_zero_sdiff_pair`,
  `PaperLib.SimpleGraph.card_completeFactorLeft_neighborFinset_one_sdiff_pair`,
  `PaperLib.SimpleGraph.card_completeFactorRight_neighborFinset_zero_sdiff_pair`,
  `PaperLib.SimpleGraph.card_completeFactorRight_neighborFinset_one_sdiff_pair`,
  `PaperLib.SimpleGraph.sum_completeFactor_sdiff_pair_zero_one`,
  `PaperLib.SimpleGraph.card_completeFactorLeft_neighborFinset_zero_sdiff_triple`,
  `PaperLib.SimpleGraph.card_completeFactorLeft_neighborFinset_neg_one_sdiff_triple`,
  `PaperLib.SimpleGraph.card_completeFactorLeft_neighborFinset_one_sdiff_triple`,
  `PaperLib.SimpleGraph.card_completeFactorRight_neighborFinset_neg_one_sdiff_triple`,
  `PaperLib.SimpleGraph.card_completeFactorRight_neighborFinset_one_sdiff_triple`,
  `PaperLib.SimpleGraph.sum_completeFactor_sdiff_triple`,
  `PaperLib.SimpleGraph.sum_completeFactor_sdiff_triple_le`: general and cyclic-Cayley
  induced-deletion witness error bounds together with explicit `ZMod N` deleted-witness counts for
  `D = {0}`, `D = {0, 1}`, and `D = {-1, 0, 1}`.
- `PaperLib.SimpleGraph.card_mod_four_eq_one_of_adjMatrix_mul_eq_top`: necessity of
  `Fintype.card V % 4 = 1` whenever `H.adjMatrix ℤ * K.adjMatrix ℤ = (⊤).adjMatrix ℤ`.
- `PaperLib.SimpleGraph.adjMatrix_kroneckerOnesLeft`,
  `PaperLib.SimpleGraph.adjMatrix_kroneckerOnesRight`,
  `PaperLib.SimpleGraph.kroneckerOnesLeft_adjMatrix_mul_kroneckerOnesRight`: Kronecker factor
  identities `A(H_m) = J₂ ⊗ₖ R_{2m}`, `A(K_m) = R₂ ⊗ₖ J_{2m}`, and `A(H_m) * A(K_m) = J_{4m}`.

## References

- F. Maghsoudi, B. Miraftab, and S. Suda, *On matrix product factorization of graphs*, Journal of
  Algebraic Combinatorics (2024), `doi:10.1007/s10801-024-01377-0`.
- S. Akbari, Y.-Z. Fan, F.-T. Hu, B. Miraftab, and Y. Wang, *Spectral methods for matrix product
  factorization*, Linear Algebra and its Applications (2025), `doi:10.1016/j.laa.2025.01.005`.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9781107325708`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- E. Bannai, E. Bannai, T. Ito, and R. Tanaka, *Algebraic Combinatorics*, De Gruyter, 2021,
  `doi:10.1515/9783110630251`.
* Farzad Maghsoudi, Bobby Miraftab, Sho Suda, *On $\varepsilon$-Matrix Product Factorization of
  graphs*, arXiv:2607.27407 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Kronecker

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Matrix

/-! ### 1. Symmetric Cayley Graph Adjacency API -/

section SymmetricCayley

open scoped Pointwise in
/-- In a group, if the connection set `s` is closed under inversion (`s⁻¹ = s`), two vertices `u`
and `v` are adjacent in `SimpleGraph.mulCayley s` if and only if `u ≠ v` and `u⁻¹ * v ∈ s`. -/
@[to_additive /-- In an additive group, if the connection set `s` is symmetric (`-s = s`), two
vertices `u` and `v` are adjacent in `SimpleGraph.addCayley s` if and only if `u ≠ v` and
`-u + v ∈ s`. -/]
theorem mulCayley_adj_of_inv_eq_self {M : Type*} [Group M] {s : Set M} (hs : s⁻¹ = s)
    (u v : M) :
    (mulCayley s).Adj u v ↔ u ≠ v ∧ u⁻¹ * v ∈ s := by
  rw [mulCayley_adj]
  refine and_congr_right' (or_iff_left_iff_imp.mpr fun hv ↦ ?_)
  have hmem : u⁻¹ * v ∈ s⁻¹ := by
    rw [Set.mem_inv, mul_inv_rev, inv_inv]
    exact hv
  rwa [hs] at hmem

open scoped Pointwise in
/-- In an additive commutative group, if the connection set `s` is symmetric (`-s = s`), two
vertices `u` and `v` are adjacent in `SimpleGraph.addCayley s` if and only if `u ≠ v` and
`v - u ∈ s`. -/
theorem addCayley_adj_sub_of_neg_eq_self {M : Type*} [AddCommGroup M] {s : Set M} (hs : -s = s)
    (u v : M) :
    (addCayley s).Adj u v ↔ u ≠ v ∧ v - u ∈ s := by
  rw [addCayley_adj_of_neg_eq_self hs, neg_add_eq_sub]

end SymmetricCayley

/-! ### 2. Cyclic Cayley Factor Graphs on `ZMod N` -/

section CyclicCayley

/-- The right cyclic connection set `{4 * q + 2, 4 * q + 3 | q < N / 4}` in `ZMod N` used in the
exact Cayley matrix-product factorization of complete graphs of order `N ≡ 1 (mod 4)`. -/
@[expose] def completeCayleyGenRight (N : ℕ) : Set (ZMod N) :=
  {x : ZMod N | ∃ q < N / 4, x = (4 * q + 2 : ℕ) ∨ x = (4 * q + 3 : ℕ)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.completeCayleyGenRight`. -/
theorem completeCayleyGenRight_def (N : ℕ) :
    completeCayleyGenRight N =
      {x : ZMod N | ∃ q < N / 4, x = (4 * q + 2 : ℕ) ∨ x = (4 * q + 3 : ℕ)} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.completeCayleyGenRight`. -/
@[grind =]
theorem mem_completeCayleyGenRight {N : ℕ} {x : ZMod N} :
    x ∈ completeCayleyGenRight N ↔
      ∃ q < N / 4, x = (4 * q + 2 : ℕ) ∨ x = (4 * q + 3 : ℕ) :=
  Iff.rfl

/-- Decidable membership in `PaperLib.SimpleGraph.completeCayleyGenRight N`. -/
instance instDecidablePredMemCompleteCayleyGenRight (N : ℕ) :
    DecidablePred (· ∈ completeCayleyGenRight N) := fun x ↦
  decidable_of_iff (∃ q < N / 4, x = (4 * q + 2 : ℕ) ∨ x = (4 * q + 3 : ℕ))
    mem_completeCayleyGenRight.symm

/-- The left cyclic Cayley factor graph `addCayley {-1, 1}` on `ZMod N`. -/
@[expose] def completeFactorLeft (N : ℕ) : SimpleGraph (ZMod N) :=
  addCayley ({(-1 : ZMod N), (1 : ZMod N)} : Set (ZMod N))

/-- Definitional unfolding of `PaperLib.SimpleGraph.completeFactorLeft`. -/
theorem completeFactorLeft_def (N : ℕ) :
    completeFactorLeft N = addCayley ({(-1 : ZMod N), (1 : ZMod N)} : Set (ZMod N)) :=
  rfl

/-- Decidable adjacency for `PaperLib.SimpleGraph.completeFactorLeft N`. -/
instance instDecidableRelCompleteFactorLeftAdj (N : ℕ) :
    DecidableRel (completeFactorLeft N).Adj := by
  have hdec : DecidablePred (· ∈ ({(-1 : ZMod N), (1 : ZMod N)} : Set (ZMod N))) := fun x ↦
    decidable_of_iff (x = -1 ∨ x = 1) (by simp)
  exact inferInstanceAs
    (DecidableRel (addCayley ({(-1 : ZMod N), (1 : ZMod N)} : Set (ZMod N))).Adj)

/-- The right cyclic Cayley factor graph `addCayley (completeCayleyGenRight N)` on `ZMod N`. -/
@[expose] def completeFactorRight (N : ℕ) : SimpleGraph (ZMod N) :=
  addCayley (completeCayleyGenRight N)

/-- Definitional unfolding of `PaperLib.SimpleGraph.completeFactorRight`. -/
theorem completeFactorRight_def (N : ℕ) :
    completeFactorRight N = addCayley (completeCayleyGenRight N) :=
  rfl

/-- Decidable adjacency for `PaperLib.SimpleGraph.completeFactorRight N`. -/
instance instDecidableRelCompleteFactorRightAdj (N : ℕ) :
    DecidableRel (completeFactorRight N).Adj :=
  inferInstanceAs (DecidableRel (addCayley (completeCayleyGenRight N)).Adj)

open scoped Pointwise in
private lemma neg_pair_neg_one_one (N : ℕ) :
    -({(-1 : ZMod N), (1 : ZMod N)} : Set (ZMod N)) = {(-1 : ZMod N), (1 : ZMod N)} := by
  ext x
  simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
  exact or_comm

open scoped Pointwise in
/-- When `N % 4 = 1`, the right cyclic connection set `completeCayleyGenRight N` is symmetric
under negation. -/
theorem neg_completeCayleyGenRight {N : ℕ} (hN : N % 4 = 1) :
    -(completeCayleyGenRight N) = completeCayleyGenRight N := by
  have hneg_sub : ∀ x ∈ completeCayleyGenRight N, -x ∈ completeCayleyGenRight N := by
    rintro x ⟨q, hq, rfl | rfl⟩
    · refine ⟨N / 4 - 1 - q, by omega, Or.inr ?_⟩
      apply neg_eq_of_add_eq_zero_right
      have hsum : (4 * q + 2) + (4 * (N / 4 - 1 - q) + 3) = N := by omega
      have hcast := congrArg (Nat.cast (R := ZMod N)) hsum
      rw [Nat.cast_add, ZMod.natCast_self] at hcast
      exact hcast
    · refine ⟨N / 4 - 1 - q, by omega, Or.inl ?_⟩
      apply neg_eq_of_add_eq_zero_right
      have hsum : (4 * q + 3) + (4 * (N / 4 - 1 - q) + 2) = N := by omega
      have hcast := congrArg (Nat.cast (R := ZMod N)) hsum
      rw [Nat.cast_add, ZMod.natCast_self] at hcast
      exact hcast
  ext x
  rw [Set.mem_neg]
  exact ⟨fun h ↦ neg_neg x ▸ hneg_sub (-x) h, fun h ↦ neg_neg x ▸ (Set.mem_neg.mp
    (by simpa only [Set.mem_neg, neg_neg] using hneg_sub x h))⟩

private lemma zmod_val_natCast_of_lt {N a : ℕ} (ha : a < N) :
    (a : ZMod N).val = a := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ha

private lemma mem_completeCayleyGenRight_iff_val_mod_four {N : ℕ} (hN : N % 4 = 1)
    (x : ZMod N) :
    x ∈ completeCayleyGenRight N ↔ x.val % 4 = 2 ∨ x.val % 4 = 3 := by
  have : NeZero N := ⟨by omega⟩
  constructor
  · rintro ⟨q, hq, rfl | rfl⟩
    · rw [zmod_val_natCast_of_lt (by omega)]
      omega
    · rw [zmod_val_natCast_of_lt (by omega)]
      omega
  · intro hx
    have hlt : x.val < N := ZMod.val_lt x
    refine ⟨x.val / 4, by omega, ?_⟩
    rcases hx with h2 | h3
    · left
      have hval : 4 * (x.val / 4) + 2 = x.val := by omega
      rw [hval, ZMod.natCast_zmod_val]
    · right
      have hval : 4 * (x.val / 4) + 3 = x.val := by omega
      rw [hval, ZMod.natCast_zmod_val]

/-- Zero never belongs to `PaperLib.SimpleGraph.completeCayleyGenRight N`. -/
theorem zero_notMem_completeCayleyGenRight {N : ℕ} :
    (0 : ZMod N) ∉ completeCayleyGenRight N := by
  rintro ⟨q, hq, h | h⟩ <;>
    (have : NeZero N := ⟨by omega⟩; have hv := congrArg ZMod.val h
     rw [ZMod.val_zero, zmod_val_natCast_of_lt (by omega)] at hv; omega)

/-- One never belongs to `PaperLib.SimpleGraph.completeCayleyGenRight N`. -/
theorem one_notMem_completeCayleyGenRight {N : ℕ} :
    (1 : ZMod N) ∉ completeCayleyGenRight N := by
  rintro ⟨q, hq, h | h⟩ <;>
    (have : NeZero N := ⟨by omega⟩; have hv := congrArg ZMod.val h
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega),
       zmod_val_natCast_of_lt (by omega)] at hv; omega)

/-- When `N % 4 = 1`, `-1` does not belong to `PaperLib.SimpleGraph.completeCayleyGenRight N`. -/
theorem neg_one_notMem_completeCayleyGenRight {N : ℕ} (hN : N % 4 = 1) :
    (-1 : ZMod N) ∉ completeCayleyGenRight N := by
  open scoped Pointwise in
  intro h
  have h1 : (1 : ZMod N) ∈ -(completeCayleyGenRight N) := by simpa using h
  rw [neg_completeCayleyGenRight hN] at h1
  exact one_notMem_completeCayleyGenRight h1

private lemma zmod_natCast_ne_zero_of_lt {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    (k : ZMod N) ≠ 0 := by
  intro h
  have : NeZero N := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rw [zmod_val_natCast_of_lt hkN, ZMod.val_zero] at hv
  omega

private lemma completeFactorLeft_adj_iff {N : ℕ} (hN3 : 3 ≤ N) (u v : ZMod N) :
    (completeFactorLeft N).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  rw [completeFactorLeft_def, addCayley_adj_sub_of_neg_eq_self (neg_pair_neg_one_one N)]
  have h1 : (1 : ZMod N) ≠ 0 := by
    have h := zmod_natCast_ne_zero_of_lt (N := N) (k := 1) (by omega) (by omega)
    rwa [Nat.cast_one] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl)
    · refine ⟨fun heq ↦ h1 ?_, Or.inl (by ring)⟩
      linear_combination heq
    · refine ⟨fun heq ↦ h1 ?_, Or.inr (by ring)⟩
      linear_combination -heq

private lemma neighborFinset_completeFactorLeft {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) (w : ZMod N) :
    (completeFactorLeft N).neighborFinset w = {w - 1, w + 1} := by
  ext v
  simp [completeFactorLeft_adj_iff hN3]

private lemma completeFactorRight_adj_iff {N : ℕ} (hN : N % 4 = 1) (u v : ZMod N) :
    (completeFactorRight N).Adj u v ↔ v - u ∈ completeCayleyGenRight N := by
  rw [completeFactorRight_def, addCayley_adj_sub_of_neg_eq_self (neg_completeCayleyGenRight hN)]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rw [sub_self] at h
  exact zero_notMem_completeCayleyGenRight h

/-- For `3 ≤ N`, every vertex of `PaperLib.SimpleGraph.completeFactorLeft N` has degree `2`. -/
theorem degree_completeFactorLeft {N : ℕ} [NeZero N] (hN : 3 ≤ N) (w : ZMod N) :
    (completeFactorLeft N).degree w = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeFactorLeft hN, card_pair]
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination -h
  exact zmod_natCast_ne_zero_of_lt (by omega) hN h2

/-- When `N % 4 = 1`, every vertex of `PaperLib.SimpleGraph.completeFactorRight N` has degree
`(N - 1) / 2`. -/
theorem degree_completeFactorRight {N : ℕ} [NeZero N] (hN : N % 4 = 1) (w : ZMod N) :
    (completeFactorRight N).degree w = (N - 1) / 2 := by
  rw [← card_neighborFinset_eq_degree]
  let g : Fin (N / 4) × Bool → ZMod N := fun p ↦
    w + ((if p.2 then 4 * p.1.val + 3 else 4 * p.1.val + 2 : ℕ) : ZMod N)
  have hg_inj : Function.Injective g := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
    have hq₁ : q₁.val < N / 4 := q₁.isLt
    have hq₂ : q₂.val < N / 4 := q₂.isLt
    simp only [g] at heq
    have hsub :
        ((if b₁ then 4 * q₁.val + 3 else 4 * q₁.val + 2 : ℕ) : ZMod N) =
          ((if b₂ then 4 * q₂.val + 3 else 4 * q₂.val + 2 : ℕ) : ZMod N) :=
      add_left_cancel heq
    have hv := congrArg ZMod.val hsub
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv
    · rw [zmod_val_natCast_of_lt (by omega), zmod_val_natCast_of_lt (by omega)] at hv
      exact congrArg (·, false) (Fin.ext (by omega))
    · rw [zmod_val_natCast_of_lt (by omega), zmod_val_natCast_of_lt (by omega)] at hv
      omega
    · rw [zmod_val_natCast_of_lt (by omega), zmod_val_natCast_of_lt (by omega)] at hv
      omega
    · rw [zmod_val_natCast_of_lt (by omega), zmod_val_natCast_of_lt (by omega)] at hv
      exact congrArg (·, true) (Fin.ext (by omega))
  have heq_set :
      (completeFactorRight N).neighborFinset w = Finset.univ.map ⟨g, hg_inj⟩ := by
    ext v
    simp only [mem_neighborFinset, completeFactorRight_adj_iff hN, mem_completeCayleyGenRight,
      mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, Prod.exists, Bool.exists_bool, g]
    constructor
    · rintro ⟨q, hq, h2 | h3⟩
      · refine ⟨⟨q, hq⟩, Or.inl ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        linear_combination -h2
      · refine ⟨⟨q, hq⟩, Or.inr ?_⟩
        simp only [↓reduceIte]
        linear_combination -h3
    · rintro ⟨⟨q, hq⟩, rfl | rfl⟩
      · refine ⟨q, hq, Or.inl ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      · refine ⟨q, hq, Or.inr ?_⟩
        simp only [↓reduceIte]
        ring
  rw [heq_set, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- When `N % 4 = 1`, the right cyclic connection set
`PaperLib.SimpleGraph.completeCayleyGenRight N` has cardinality `(N - 1) / 2`. -/
theorem ncard_completeCayleyGenRight {N : ℕ} (hN : N % 4 = 1) :
    (completeCayleyGenRight N).ncard = (N - 1) / 2 := by
  have : NeZero N := ⟨by omega⟩
  have hset : ((completeFactorRight N).neighborFinset 0 : Set (ZMod N)) =
      completeCayleyGenRight N := by
    ext v
    simp [completeFactorRight_adj_iff hN]
  rw [← hset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
    degree_completeFactorRight hN 0]

/-- When `N % 4 = 1`, no vertex `u : ZMod N` admits a two-step walk to itself first along
`PaperLib.SimpleGraph.completeFactorLeft N` and then along
`PaperLib.SimpleGraph.completeFactorRight N`. -/
theorem not_completeFactor_witness_self {N : ℕ} (hN : N % 4 = 1) (u w : ZMod N) :
    ¬ ((completeFactorLeft N).Adj u w ∧ (completeFactorRight N).Adj w u) := by
  rintro ⟨hL, hR⟩
  rw [completeFactorLeft_def, addCayley_adj_sub_of_neg_eq_self (neg_pair_neg_one_one N),
    Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rw [completeFactorRight_adj_iff hN] at hR
  rcases hL.2 with h1 | h1
  · have huw : u - w = 1 := by linear_combination -h1
    rw [huw] at hR
    exact one_notMem_completeCayleyGenRight hR
  · have huw : u - w = -1 := by linear_combination -h1
    rw [huw] at hR
    exact neg_one_notMem_completeCayleyGenRight hN hR

/-- When `N % 4 = 1`, every ordered pair of distinct vertices `u ≠ v` in `ZMod N` has a unique
middle vertex `w : ZMod N` adjacent to `u` in `PaperLib.SimpleGraph.completeFactorLeft N` and to
`v` in `PaperLib.SimpleGraph.completeFactorRight N`. -/
theorem existsUnique_completeFactor_mid {N : ℕ} (hN : N % 4 = 1) {u v : ZMod N}
    (huv : u ≠ v) :
    ∃! w : ZMod N, (completeFactorLeft N).Adj u w ∧ (completeFactorRight N).Adj w v := by
  have : NeZero N := ⟨by omega⟩
  rcases (show N = 1 ∨ 5 ≤ N by omega) with rfl | hN5
  · exact False.elim (huv (Subsingleton.elim u v))
  have hN3 : 3 ≤ N := by omega
  set x : ZMod N := v - u
  have hx0 : x ≠ 0 := sub_ne_zero.mpr huv.symm
  have hx_pos : 1 ≤ x.val := by
    have h0 : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr hx0
    omega
  have hx_lt : x.val < N := ZMod.val_lt x
  have hsub1 : x - 1 ∈ completeCayleyGenRight N ↔ x.val % 4 = 3 ∨ x.val % 4 = 0 := by
    rw [mem_completeCayleyGenRight_iff_val_mod_four hN]
    have hcast : x - 1 = ((x.val - 1 : ℕ) : ZMod N) := by
      have hnat : x.val = (x.val - 1) + 1 := by omega
      have hdecomp := congrArg (Nat.cast (R := ZMod N)) hnat
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hdecomp
      linear_combination hdecomp
    rw [hcast, zmod_val_natCast_of_lt (by omega)]
    omega
  have hadd1 : x + 1 ∈ completeCayleyGenRight N ↔ x.val % 4 = 1 ∨ x.val % 4 = 2 := by
    rw [mem_completeCayleyGenRight_iff_val_mod_four hN]
    have hcast : x + 1 = ((x.val + 1 : ℕ) : ZMod N) := by
      nth_rw 1 [← ZMod.natCast_zmod_val x]
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    by_cases htop : x.val + 1 = N
    · rw [htop, ZMod.natCast_self, ZMod.val_zero]
      omega
    · rw [zmod_val_natCast_of_lt (by omega)]
      omega
  have hadj_iff : ∀ w : ZMod N,
      (completeFactorLeft N).Adj u w ∧ (completeFactorRight N).Adj w v ↔
        (w = u - 1 ∧ (x.val % 4 = 1 ∨ x.val % 4 = 2)) ∨
          (w = u + 1 ∧ (x.val % 4 = 3 ∨ x.val % 4 = 0)) := by
    intro w
    rw [completeFactorLeft_adj_iff hN3, completeFactorRight_adj_iff hN]
    constructor
    · rintro ⟨rfl | rfl, hR⟩
      · exact Or.inl ⟨rfl, hadd1.mp (by convert hR using 1; ring)⟩
      · exact Or.inr ⟨rfl, hsub1.mp (by convert hR using 1; ring)⟩
    · rintro (⟨rfl, hmod⟩ | ⟨rfl, hmod⟩)
      · exact ⟨Or.inl rfl, by convert hadd1.mpr hmod using 1; ring⟩
      · exact ⟨Or.inr rfl, by convert hsub1.mpr hmod using 1; ring⟩
  by_cases h12 : x.val % 4 = 1 ∨ x.val % 4 = 2
  · have hnot30 : ¬ (x.val % 4 = 3 ∨ x.val % 4 = 0) := by omega
    refine ⟨u - 1, (hadj_iff (u - 1)).mpr (Or.inl ⟨rfl, h12⟩), fun w hw ↦ ?_⟩
    exact ((hadj_iff w).mp hw).elim And.left fun ⟨_, h30⟩ ↦ (hnot30 h30).elim
  · have h30 : x.val % 4 = 3 ∨ x.val % 4 = 0 := by omega
    refine ⟨u + 1, (hadj_iff (u + 1)).mpr (Or.inr ⟨rfl, h30⟩), fun w hw ↦ ?_⟩
    exact ((hadj_iff w).mp hw).elim (fun ⟨_, h12'⟩ ↦ (h12 h12').elim) And.left

private lemma adjMatrix_mul_adjMatrix_apply {U : Type*} [Fintype U] [DecidableEq U]
    {P Q : SimpleGraph U} [DecidableRel P.Adj] [DecidableRel Q.Adj]
    {α : Type*} [NonAssocSemiring α] (u v : U) :
    (P.adjMatrix α * Q.adjMatrix α) u v =
      (#(P.neighborFinset u ∩ Q.neighborFinset v) : α) := by
  rw [adjMatrix_mul_apply]
  simp only [adjMatrix_apply]
  rw [← sum_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine congrArg (fun s ↦ ∑ _ ∈ s, (1 : α)) ?_
  ext w
  simp [Q.adj_comm]

/-- When `N % 4 = 1`, the adjacency matrices of `PaperLib.SimpleGraph.completeFactorLeft N` and
`PaperLib.SimpleGraph.completeFactorRight N` over any semiring `α` multiply to the adjacency
matrix of the complete graph on `ZMod N`. -/
theorem completeFactorLeft_adjMatrix_mul_completeFactorRight {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) {α : Type*} [Semiring α] :
    (completeFactorLeft N).adjMatrix α * (completeFactorRight N).adjMatrix α =
      (⊤ : SimpleGraph (ZMod N)).adjMatrix α := by
  ext u v
  rw [adjMatrix_mul_adjMatrix_apply]
  simp only [adjMatrix_apply, top_adj]
  by_cases huv : u = v
  · subst huv
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hemp : (completeFactorLeft N).neighborFinset u ∩
        (completeFactorRight N).neighborFinset u = ∅ := by
      ext w
      simp only [mem_inter, mem_neighborFinset, notMem_empty, iff_false]
      rw [(completeFactorRight N).adj_comm]
      exact not_completeFactor_witness_self hN u w
    rw [hemp, card_empty, Nat.cast_zero]
  · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
    obtain ⟨w, hw, huniq⟩ := existsUnique_completeFactor_mid hN huv
    have hsing : (completeFactorLeft N).neighborFinset u ∩
        (completeFactorRight N).neighborFinset v = {w} := by
      ext z
      simp only [mem_inter, mem_neighborFinset, mem_singleton]
      rw [(completeFactorRight N).adj_comm]
      exact ⟨fun hz ↦ huniq z hz, fun hzw ↦ hzw ▸ hw⟩
    rw [hsing, card_singleton, Nat.cast_one]

end CyclicCayley

/-! ### 3. Deleted-Witness Subset Bounds -/

section DeletedWitnessBounds

/-- Given simple graphs `P` and `Q` on a finite type `U` whose two-step walks witness every ordered
distinct pair uniquely and never witness diagonal pairs, deleting a vertex subset `D : Finset U`
from both `P` and `Q` produces induced subgraphs on `{x : U | x ∉ D}` whose common-neighbor counts
differ from the complete-graph adjacency matrix on at most
`∑ w ∈ D, #(P.neighborFinset w \ D) * #(Q.neighborFinset w \ D)` ordered pairs. -/
theorem card_induce_compl_witness_errors_le {U : Type*} [Fintype U] [DecidableEq U]
    {P Q : SimpleGraph U} [DecidableRel P.Adj] [DecidableRel Q.Adj]
    (huniq : ∀ u v : U, u ≠ v → ∃! w : U, P.Adj u w ∧ Q.Adj w v)
    (hdiag : ∀ u w : U, ¬ (P.Adj u w ∧ Q.Adj w u)) (D : Finset U) :
    #{p : {x : U | x ∉ D} × {x : U | x ∉ D} |
        #((P.induce {x : U | x ∉ D}).neighborFinset p.1 ∩
            (Q.induce {x : U | x ∉ D}).neighborFinset p.2) ≠
          (⊤ : SimpleGraph {x : U | x ∉ D}).adjMatrix ℕ p.1 p.2} ≤
      ∑ w ∈ D, #(P.neighborFinset w \ D) * #(Q.neighborFinset w \ D) := by
  let S : Set U := {x : U | x ∉ D}
  let emb : (S × S) ↪ (U × U) :=
    (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  set Eset : Finset (S × S) :=
    {p : S × S |
      #((P.induce S).neighborFinset p.1 ∩ (Q.induce S).neighborFinset p.2) ≠
        (⊤ : SimpleGraph S).adjMatrix ℕ p.1 p.2}
  have hsub : Eset.map emb ⊆
      D.biUnion fun w ↦ (P.neighborFinset w \ D) ×ˢ (Q.neighborFinset w \ D) := by
    intro q hq
    rcases mem_map.mp hq with ⟨⟨u, v⟩, hp, rfl⟩
    simp only [Eset, mem_filter, mem_univ, true_and, adjMatrix_apply, top_adj] at hp
    by_cases huv : u = v
    · subst huv
      exfalso
      apply hp
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      simp only [mem_inter, mem_neighborFinset, induce_adj] at hw
      exact hdiag u.val w.val ⟨hw.1, hw.2.symm⟩
    · have huv_val : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
      obtain ⟨w, hw, hw_uniq⟩ := huniq u.val v.val huv_val
      have hwD : w ∈ D := by
        by_contra hw_notD
        apply hp
        simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
        have hsing : (P.induce S).neighborFinset u ∩ (Q.induce S).neighborFinset v =
            {⟨w, hw_notD⟩} := by
          ext z
          simp only [mem_inter, mem_neighborFinset, induce_adj, mem_singleton]
          rw [Q.adj_comm]
          exact ⟨fun hz ↦ Subtype.ext (hw_uniq z.val hz), fun hzw ↦ hzw ▸ hw⟩
        rw [hsing, card_singleton]
      rw [mem_biUnion]
      refine ⟨w, hwD, mem_product.mpr ⟨?_, ?_⟩⟩
      · exact mem_sdiff.mpr ⟨(P.mem_neighborFinset w u.val).mpr hw.1.symm, u.property⟩
      · exact mem_sdiff.mpr ⟨(Q.mem_neighborFinset w v.val).mpr hw.2, v.property⟩
  calc
    #Eset = #(Eset.map emb) := (card_map emb).symm
    _ ≤ #(D.biUnion fun w ↦ (P.neighborFinset w \ D) ×ˢ (Q.neighborFinset w \ D)) :=
      card_le_card hsub
    _ ≤ ∑ w ∈ D, #((P.neighborFinset w \ D) ×ˢ (Q.neighborFinset w \ D)) := card_biUnion_le
    _ = ∑ w ∈ D, #(P.neighborFinset w \ D) * #(Q.neighborFinset w \ D) := by
      simp only [card_product]

/-- When `N % 4 = 1`, deleting any vertex subset `D : Finset (ZMod N)` from
`PaperLib.SimpleGraph.completeFactorLeft N` and `PaperLib.SimpleGraph.completeFactorRight N`
produces induced subgraphs on `{x : ZMod N // x ∉ D}` whose natural-number adjacency matrix
product differs from the complete-graph adjacency matrix on at most
`∑ w ∈ D, #((completeFactorLeft N).neighborFinset w \ D) *
  #((completeFactorRight N).neighborFinset w \ D)` ordered pairs. -/
theorem card_completeFactor_induce_compl_adjMatrix_errors_le {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) (D : Finset (ZMod N)) :
    #{p : {x : ZMod N // x ∉ D} × {x : ZMod N // x ∉ D} |
        (((completeFactorLeft N).induce {x : ZMod N | x ∉ D}).adjMatrix ℕ *
          ((completeFactorRight N).induce {x : ZMod N | x ∉ D}).adjMatrix ℕ) p.1 p.2 ≠
          (⊤ : SimpleGraph {x : ZMod N // x ∉ D}).adjMatrix ℕ p.1 p.2} ≤
      ∑ w ∈ D,
        #((completeFactorLeft N).neighborFinset w \ D) *
          #((completeFactorRight N).neighborFinset w \ D) := by
  simp_rw [adjMatrix_mul_adjMatrix_apply, Nat.cast_id]
  exact card_induce_compl_witness_errors_le
    (fun _ _ huv ↦ existsUnique_completeFactor_mid hN huv)
    (not_completeFactor_witness_self hN) D

/-- For `3 ≤ N`, deleting `D = {0}` from `PaperLib.SimpleGraph.completeFactorLeft N` leaves `2`
external neighbors at `0`. -/
theorem card_completeFactorLeft_neighborFinset_zero_sdiff_singleton {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) :
    #((completeFactorLeft N).neighborFinset 0 \ {0}) = 2 := by
  rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (notMem_neighborFinset_self _ 0),
    card_neighborFinset_eq_degree, degree_completeFactorLeft hN 0]

/-- For `N % 4 = 1`, deleting `D = {0}` from `PaperLib.SimpleGraph.completeFactorRight N` leaves
`(N - 1) / 2` external neighbors at `0`. -/
theorem card_completeFactorRight_neighborFinset_zero_sdiff_singleton {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) :
    #((completeFactorRight N).neighborFinset 0 \ {0}) = (N - 1) / 2 := by
  rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (notMem_neighborFinset_self _ 0),
    card_neighborFinset_eq_degree, degree_completeFactorRight hN 0]

/-- Deleting `D = {0}` from the cyclic Cayley factors on `ZMod N` (`N % 4 = 1`, `5 ≤ N`) yields a
deleted-witness product count equal to `N - 1`. -/
theorem sum_completeFactor_sdiff_singleton_zero {N : ℕ} [NeZero N] (hN : N % 4 = 1)
    (hN5 : 5 ≤ N) :
    ∑ w ∈ ({0} : Finset (ZMod N)),
        #((completeFactorLeft N).neighborFinset w \ {0}) *
          #((completeFactorRight N).neighborFinset w \ {0}) = N - 1 := by
  rw [sum_singleton, card_completeFactorLeft_neighborFinset_zero_sdiff_singleton (by omega),
    card_completeFactorRight_neighborFinset_zero_sdiff_singleton hN]
  omega

private lemma zmod_small_ne_zero {N : ℕ} (hN : 4 ≤ N) :
    (1 : ZMod N) ≠ 0 ∧ (2 : ZMod N) ≠ 0 ∧ (3 : ZMod N) ≠ 0 :=
  ⟨by simpa using zmod_natCast_ne_zero_of_lt (k := 1) (by omega) (by omega),
   by simpa using zmod_natCast_ne_zero_of_lt (k := 2) (by omega) (by omega),
   by simpa using zmod_natCast_ne_zero_of_lt (k := 3) (by omega) (by omega)⟩

private lemma pair_sdiff_eq_left {α : Type*} [DecidableEq α] {a b : α} {D : Finset α}
    (ha : a ∉ D) (hb : b ∈ D) : ({a, b} : Finset α) \ D = {a} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right fun h ↦ hnot (h ▸ hb),
    fun hx ↦ ⟨Or.inl hx, hx ▸ ha⟩⟩

private lemma pair_sdiff_eq_right {α : Type*} [DecidableEq α] {a b : α} {D : Finset α}
    (ha : a ∈ D) (hb : b ∉ D) : ({a, b} : Finset α) \ D = {b} := by
  rw [pair_comm]
  exact pair_sdiff_eq_left hb ha

/-- For `5 ≤ N`, deleting `D = {0, 1}` from `PaperLib.SimpleGraph.completeFactorLeft N` leaves `1`
external neighbor at `0`. -/
theorem card_completeFactorLeft_neighborFinset_zero_sdiff_pair {N : ℕ} [NeZero N]
    (hN5 : 5 ≤ N) :
    #((completeFactorLeft N).neighborFinset 0 \ {0, 1}) = 1 := by
  obtain ⟨h10, h20, -⟩ := zmod_small_ne_zero (N := N) (by omega)
  have hL0 : (completeFactorLeft N).neighborFinset 0 \ {0, 1} = {-1} := by
    rw [neighborFinset_completeFactorLeft (by omega), zero_sub, zero_add]
    refine pair_sdiff_eq_left ?_ (by simp)
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ h10 (neg_eq_zero.mp h), fun h ↦ h20 (by linear_combination -h)⟩
  rw [hL0, card_singleton]

/-- For `5 ≤ N`, deleting `D = {0, 1}` from `PaperLib.SimpleGraph.completeFactorLeft N` leaves `1`
external neighbor at `1`. -/
theorem card_completeFactorLeft_neighborFinset_one_sdiff_pair {N : ℕ} [NeZero N]
    (hN5 : 5 ≤ N) :
    #((completeFactorLeft N).neighborFinset 1 \ {0, 1}) = 1 := by
  obtain ⟨h10, h20, -⟩ := zmod_small_ne_zero (N := N) (by omega)
  have hL1 : (completeFactorLeft N).neighborFinset 1 \ {0, 1} = {2} := by
    rw [neighborFinset_completeFactorLeft (by omega), sub_self, show (1 : ZMod N) + 1 = 2 by ring]
    refine pair_sdiff_eq_right (by simp) ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h20, fun h ↦ h10 (by linear_combination h)⟩
  rw [hL1, card_singleton]

/-- For `N % 4 = 1`, deleting `D = {0, 1}` from `PaperLib.SimpleGraph.completeFactorRight N`
leaves `(N - 1) / 2` external neighbors at `0`. -/
theorem card_completeFactorRight_neighborFinset_zero_sdiff_pair {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) :
    #((completeFactorRight N).neighborFinset 0 \ {0, 1}) = (N - 1) / 2 := by
  have hR0 : (completeFactorRight N).neighborFinset 0 \ {0, 1} =
      (completeFactorRight N).neighborFinset 0 := by
    rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_insert_right, disjoint_singleton_right]
    refine ⟨notMem_neighborFinset_self _ 0, ?_⟩
    rw [mem_neighborFinset, completeFactorRight_adj_iff hN, sub_zero]
    exact one_notMem_completeCayleyGenRight
  rw [hR0, card_neighborFinset_eq_degree, degree_completeFactorRight hN 0]

/-- For `N % 4 = 1`, deleting `D = {0, 1}` from `PaperLib.SimpleGraph.completeFactorRight N`
leaves `(N - 1) / 2` external neighbors at `1`. -/
theorem card_completeFactorRight_neighborFinset_one_sdiff_pair {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) :
    #((completeFactorRight N).neighborFinset 1 \ {0, 1}) = (N - 1) / 2 := by
  have hR1 : (completeFactorRight N).neighborFinset 1 \ {0, 1} =
      (completeFactorRight N).neighborFinset 1 := by
    rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_insert_right, disjoint_singleton_right]
    refine ⟨?_, notMem_neighborFinset_self _ 1⟩
    rw [mem_neighborFinset, completeFactorRight_adj_iff hN, zero_sub]
    exact neg_one_notMem_completeCayleyGenRight hN
  rw [hR1, card_neighborFinset_eq_degree, degree_completeFactorRight hN 1]

/-- Deleting `D = {0, 1}` from the cyclic Cayley factors on `ZMod N` (`N % 4 = 1`, `5 ≤ N`) yields
a deleted-witness product count equal to `N - 1`. -/
theorem sum_completeFactor_sdiff_pair_zero_one {N : ℕ} [NeZero N] (hN : N % 4 = 1)
    (hN5 : 5 ≤ N) :
    ∑ w ∈ ({0, 1} : Finset (ZMod N)),
        #((completeFactorLeft N).neighborFinset w \ {0, 1}) *
          #((completeFactorRight N).neighborFinset w \ {0, 1}) = N - 1 := by
  obtain ⟨h10, -, -⟩ := zmod_small_ne_zero (N := N) (by omega)
  rw [sum_pair h10.symm,
    card_completeFactorLeft_neighborFinset_zero_sdiff_pair hN5,
    card_completeFactorLeft_neighborFinset_one_sdiff_pair hN5,
    card_completeFactorRight_neighborFinset_zero_sdiff_pair hN,
    card_completeFactorRight_neighborFinset_one_sdiff_pair hN,
    one_mul]
  omega

/-- Deleting `D = {-1, 0, 1}` from `PaperLib.SimpleGraph.completeFactorLeft N` leaves `0` external
neighbors at `0`. -/
theorem card_completeFactorLeft_neighborFinset_zero_sdiff_triple {N : ℕ} [NeZero N] :
    #((completeFactorLeft N).neighborFinset 0 \ {-1, 0, 1}) = 0 := by
  rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  intro x hx
  rw [mem_neighborFinset, completeFactorLeft_def,
    addCayley_adj_sub_of_neg_eq_self (neg_pair_neg_one_one N), sub_zero] at hx
  rcases hx.2 with rfl | rfl <;> simp

/-- For `5 ≤ N`, deleting `D = {-1, 0, 1}` from `PaperLib.SimpleGraph.completeFactorLeft N` leaves
`1` external neighbor at `-1`. -/
theorem card_completeFactorLeft_neighborFinset_neg_one_sdiff_triple {N : ℕ} [NeZero N]
    (hN5 : 5 ≤ N) :
    #((completeFactorLeft N).neighborFinset (-1) \ {-1, 0, 1}) = 1 := by
  obtain ⟨h10, h20, h30⟩ := zmod_small_ne_zero (N := N) (by omega)
  have hset : (completeFactorLeft N).neighborFinset (-1) \ {-1, 0, 1} = {-2} := by
    rw [neighborFinset_completeFactorLeft (by omega), show (-1 : ZMod N) - 1 = -2 by ring,
      neg_add_cancel]
    refine pair_sdiff_eq_left ?_ (by simp)
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ h10 (by linear_combination -h),
      fun h ↦ h20 (neg_eq_zero.mp h), fun h ↦ h30 (by linear_combination -h)⟩
  rw [hset, card_singleton]

/-- For `5 ≤ N`, deleting `D = {-1, 0, 1}` from `PaperLib.SimpleGraph.completeFactorLeft N` leaves
`1` external neighbor at `1`. -/
theorem card_completeFactorLeft_neighborFinset_one_sdiff_triple {N : ℕ} [NeZero N]
    (hN5 : 5 ≤ N) :
    #((completeFactorLeft N).neighborFinset 1 \ {-1, 0, 1}) = 1 := by
  obtain ⟨h10, h20, h30⟩ := zmod_small_ne_zero (N := N) (by omega)
  have hset : (completeFactorLeft N).neighborFinset 1 \ {-1, 0, 1} = {2} := by
    rw [neighborFinset_completeFactorLeft (by omega), sub_self, show (1 : ZMod N) + 1 = 2 by ring]
    refine pair_sdiff_eq_right (by simp) ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ h30 (by linear_combination h), h20, fun h ↦ h10 (by linear_combination h)⟩
  rw [hset, card_singleton]

/-- For `N % 4 = 1` and `5 ≤ N`, deleting `D = {-1, 0, 1}` from
`PaperLib.SimpleGraph.completeFactorRight N` leaves `(N - 3) / 2` external neighbors at `-1`. -/
theorem card_completeFactorRight_neighborFinset_neg_one_sdiff_triple {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) (hN5 : 5 ≤ N) :
    #((completeFactorRight N).neighborFinset (-1) \ {-1, 0, 1}) = (N - 3) / 2 := by
  have h0_notMem : (0 : ZMod N) ∉ (completeFactorRight N).neighborFinset (-1) := by
    rw [mem_neighborFinset, completeFactorRight_adj_iff hN, zero_sub, neg_neg]
    exact one_notMem_completeCayleyGenRight
  have h1_mem : (1 : ZMod N) ∈ (completeFactorRight N).neighborFinset (-1) := by
    rw [mem_neighborFinset, completeFactorRight_adj_iff hN, show (1 : ZMod N) - (-1) = 2 by ring]
    exact ⟨0, by omega, Or.inl (by norm_num)⟩
  have hset : (completeFactorRight N).neighborFinset (-1) \ {-1, 0, 1} =
      ((completeFactorRight N).neighborFinset (-1)).erase 1 := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
    exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨fun h ↦ hnot (Or.inr (Or.inr h)), hx⟩, fun ⟨hne1, hx⟩ ↦ ⟨hx, by
      rintro (rfl | rfl | h1); exacts [notMem_neighborFinset_self _ (-1) hx, h0_notMem hx,
        hne1 h1]⟩⟩
  rw [hset, card_erase_of_mem h1_mem, card_neighborFinset_eq_degree,
    degree_completeFactorRight hN (-1)]
  omega

/-- For `N % 4 = 1` and `5 ≤ N`, deleting `D = {-1, 0, 1}` from
`PaperLib.SimpleGraph.completeFactorRight N` leaves `(N - 3) / 2` external neighbors at `1`. -/
theorem card_completeFactorRight_neighborFinset_one_sdiff_triple {N : ℕ} [NeZero N]
    (hN : N % 4 = 1) (hN5 : 5 ≤ N) :
    #((completeFactorRight N).neighborFinset 1 \ {-1, 0, 1}) = (N - 3) / 2 := by
  have h0_notMem : (0 : ZMod N) ∉ (completeFactorRight N).neighborFinset 1 := by
    rw [mem_neighborFinset, completeFactorRight_adj_iff hN, zero_sub]
    exact neg_one_notMem_completeCayleyGenRight hN
  have hm1_mem : (-1 : ZMod N) ∈ (completeFactorRight N).neighborFinset 1 := by
    rw [mem_neighborFinset, (completeFactorRight N).adj_comm, completeFactorRight_adj_iff hN,
      show (1 : ZMod N) - (-1) = 2 by ring]
    exact ⟨0, by omega, Or.inl (by norm_num)⟩
  have hset : (completeFactorRight N).neighborFinset 1 \ {-1, 0, 1} =
      ((completeFactorRight N).neighborFinset 1).erase (-1) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
    exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨fun h ↦ hnot (Or.inl h), hx⟩, fun ⟨hnem1, hx⟩ ↦ ⟨hx, by
      rintro (hm1 | rfl | rfl); exacts [hnem1 hm1, h0_notMem hx,
        notMem_neighborFinset_self _ 1 hx]⟩⟩
  rw [hset, card_erase_of_mem hm1_mem, card_neighborFinset_eq_degree,
    degree_completeFactorRight hN 1]
  omega

/-- Deleting `D = {-1, 0, 1}` from the cyclic Cayley factors on `ZMod N` (`N % 4 = 1`, `5 ≤ N`)
yields a deleted-witness product count equal to `N - 3`. -/
theorem sum_completeFactor_sdiff_triple {N : ℕ} [NeZero N] (hN : N % 4 = 1)
    (hN5 : 5 ≤ N) :
    ∑ w ∈ ({-1, 0, 1} : Finset (ZMod N)),
        #((completeFactorLeft N).neighborFinset w \ {-1, 0, 1}) *
          #((completeFactorRight N).neighborFinset w \ {-1, 0, 1}) = N - 3 := by
  obtain ⟨h10, h20, -⟩ := zmod_small_ne_zero (N := N) (by omega)
  have hneg1_notMem : (-1 : ZMod N) ∉ ({0, 1} : Finset (ZMod N)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ h10 (neg_eq_zero.mp h), fun h ↦ h20 (by linear_combination -h)⟩
  rw [sum_insert hneg1_notMem, sum_pair h10.symm,
    card_completeFactorLeft_neighborFinset_neg_one_sdiff_triple hN5,
    card_completeFactorLeft_neighborFinset_zero_sdiff_triple,
    card_completeFactorLeft_neighborFinset_one_sdiff_triple hN5,
    card_completeFactorRight_neighborFinset_neg_one_sdiff_triple hN hN5,
    card_completeFactorRight_neighborFinset_one_sdiff_triple hN hN5,
    zero_mul, zero_add, one_mul]
  omega

/-- Deleting `D = {-1, 0, 1}` from the cyclic Cayley factors on `ZMod N` (`N % 4 = 1`, `5 ≤ N`)
yields a deleted-witness product count bounded above by `N - 3`. -/
theorem sum_completeFactor_sdiff_triple_le {N : ℕ} [NeZero N] (hN : N % 4 = 1)
    (hN5 : 5 ≤ N) :
    ∑ w ∈ ({-1, 0, 1} : Finset (ZMod N)),
        #((completeFactorLeft N).neighborFinset w \ {-1, 0, 1}) *
          #((completeFactorRight N).neighborFinset w \ {-1, 0, 1}) ≤ N - 3 :=
  le_of_eq (sum_completeFactor_sdiff_triple hN hN5)

end DeletedWitnessBounds

/-! ### 4. Maghsoudi–Miraftab–Suda Necessity Theorem -/

section Necessity

private lemma even_degree_right_of_adjMatrix_mul_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hHK : H.adjMatrix ℤ * K.adjMatrix ℤ = (⊤ : SimpleGraph V).adjMatrix ℤ) (v₀ : V) :
    Even (K.degree v₀) := by
  let J : Matrix V V ℤ := Matrix.of 1
  have hAB : H.adjMatrix ℤ * K.adjMatrix ℤ = J - 1 :=
    hHK.trans (adjMatrix_completeGraph_eq_of_one_sub_one ℤ V)
  have hway1 :
      (K.adjMatrix ℤ * (H.adjMatrix ℤ * K.adjMatrix ℤ)) v₀ v₀ = (K.degree v₀ : ℤ) := by
    rw [hAB, mul_sub, mul_one, Matrix.sub_apply, adjMatrix_mul_apply]
    simp [J]
  have hway2_sum :
      (K.adjMatrix ℤ * (H.adjMatrix ℤ * K.adjMatrix ℤ)) v₀ v₀ =
        ∑ u ∈ K.neighborFinset v₀, ∑ w ∈ K.neighborFinset v₀, H.adjMatrix ℤ u w := by
    rw [adjMatrix_mul_apply]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_adjMatrix_apply]
  let S := K.neighborFinset v₀
  let H' : SimpleGraph S := H.comap Subtype.val
  have hsub_sum :
      (∑ u ∈ S, ∑ w ∈ S, H.adjMatrix ℤ u w) = (2 * #H'.edgeFinset : ℤ) := by
    rw [← sum_coe_sort S]
    have hinner : ∀ u : S, (∑ w ∈ S, H.adjMatrix ℤ u.val w) = (H'.degree u : ℤ) := by
      intro u
      rw [← sum_coe_sort S]
      have hmat :
          (∑ w : S, H.adjMatrix ℤ u.val w.val) =
            (H'.adjMatrix ℤ * (Matrix.of 1 : Matrix S S ℤ)) u u := by
        rw [Matrix.mul_apply]
        refine sum_congr rfl fun w _ ↦ ?_
        simp [H']
      rw [hmat, adjMatrix_mul_apply]
      simp
    simp_rw [hinner]
    rw [← Nat.cast_sum, H'.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have heq_int : (K.degree v₀ : ℤ) = (2 * #H'.edgeFinset : ℤ) :=
    hway1.symm.trans (hway2_sum.trans hsub_sum)
  have heq_nat : K.degree v₀ = 2 * #H'.edgeFinset := by exact_mod_cast heq_int
  exact ⟨#H'.edgeFinset, heq_nat.trans (two_mul _)⟩

/-- If the integer adjacency matrices of two simple graphs `H` and `K` on a nonempty finite vertex
type `V` multiply to the adjacency matrix of the complete graph `⊤`, then
`Fintype.card V % 4 = 1`. -/
theorem card_mod_four_eq_one_of_adjMatrix_mul_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hHK : H.adjMatrix ℤ * K.adjMatrix ℤ = (⊤ : SimpleGraph V).adjMatrix ℤ) :
    Fintype.card V % 4 = 1 := by
  let J : Matrix V V ℤ := Matrix.of 1
  have hAB : H.adjMatrix ℤ * K.adjMatrix ℤ = J - 1 :=
    hHK.trans (adjMatrix_completeGraph_eq_of_one_sub_one ℤ V)
  have hKH : K.adjMatrix ℤ * H.adjMatrix ℤ = (⊤ : SimpleGraph V).adjMatrix ℤ := by
    have htr := congrArg Matrix.transpose hHK
    rwa [Matrix.transpose_mul, transpose_adjMatrix, transpose_adjMatrix, transpose_adjMatrix]
      at htr
  have hBA : K.adjMatrix ℤ * H.adjMatrix ℤ = J - 1 :=
    hKH.trans (adjMatrix_completeGraph_eq_of_one_sub_one ℤ V)
  have hJB : J * K.adjMatrix ℤ = K.adjMatrix ℤ * J := by
    have hassoc : (K.adjMatrix ℤ * H.adjMatrix ℤ) * K.adjMatrix ℤ =
        K.adjMatrix ℤ * (H.adjMatrix ℤ * K.adjMatrix ℤ) :=
      Matrix.mul_assoc _ _ _
    rw [hBA, hAB, sub_mul, one_mul, mul_sub, mul_one] at hassoc
    exact sub_left_inj.mp hassoc
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hK_reg : ∀ u : V, K.degree u = K.degree v₀ := by
    intro u
    have hentry := congrFun (congrFun hJB v₀) u
    rw [mul_adjMatrix_apply, adjMatrix_mul_apply] at hentry
    simp only [J, of_apply, Pi.one_apply, sum_const, nsmul_one,
      card_neighborFinset_eq_degree] at hentry
    exact Nat.cast_inj.mp hentry
  have hprod_int : ((H.degree v₀ * K.degree v₀ : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by
    have hrow := congrFun (congrFun (congrArg (· * J) hAB) v₀) v₀
    have hlhs : ((H.adjMatrix ℤ * K.adjMatrix ℤ) * J) v₀ v₀ =
        ((H.degree v₀ * K.degree v₀ : ℕ) : ℤ) := by
      rw [Matrix.mul_assoc, adjMatrix_mul_apply]
      have hconst :
          ∀ u ∈ H.neighborFinset v₀, (K.adjMatrix ℤ * J) u v₀ = (K.degree v₀ : ℤ) := by
        intro u _
        rw [adjMatrix_mul_apply]
        simp [J, hK_reg u]
      rw [sum_congr rfl hconst, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
        Nat.cast_mul]
    have hrhs : ((J - 1) * J) v₀ v₀ = (Fintype.card V : ℤ) - 1 := by
      rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
      simp [J]
    exact hlhs.symm.trans (hrow.trans hrhs)
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hprod_nat : H.degree v₀ * K.degree v₀ = Fintype.card V - 1 := by
    have : ((H.degree v₀ * K.degree v₀ : ℕ) : ℤ) = ((Fintype.card V - 1 : ℕ) : ℤ) := by
      rw [hprod_int, Nat.cast_sub hcard_pos, Nat.cast_one]
    exact Nat.cast_inj.mp this
  obtain ⟨a, ha⟩ := even_degree_right_of_adjMatrix_mul_eq_top hKH v₀
  obtain ⟨b, hb⟩ := even_degree_right_of_adjMatrix_mul_eq_top hHK v₀
  have hmul : (a + a) * (b + b) = 4 * (a * b) := by ring
  rw [ha, hb, hmul] at hprod_nat
  omega

end Necessity

end PaperLib.SimpleGraph

/-! ### 5. Kronecker All-Ones Benchmark -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- The `k × k` backward identity (exchange) matrix on `Fin k` with entries `1` on the
anti-diagonal `i = j.rev` and `0` elsewhere. -/
@[expose] def backwardIdentity (k : ℕ) (α : Type*) [Zero α] [One α] :
    Matrix (Fin k) (Fin k) α :=
  Matrix.of fun i j ↦ if i = j.rev then 1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.backwardIdentity`. -/
theorem backwardIdentity_def (k : ℕ) (α : Type*) [Zero α] [One α] :
    backwardIdentity k α = Matrix.of fun i j ↦ if i = j.rev then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.backwardIdentity`. -/
@[simp, grind =]
theorem backwardIdentity_apply {k : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin k) :
    backwardIdentity k α i j = if i = j.rev then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.backwardIdentity` in terms of coordinate sums. -/
theorem backwardIdentity_apply_eq_ite_add {k : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin k) :
    backwardIdentity k α i j = if (i : ℕ) + (j : ℕ) = k - 1 then 1 else 0 := by
  rw [backwardIdentity_apply]
  have hi : (i : ℕ) < k := i.isLt
  have hj : (j : ℕ) < k := j.isLt
  have heq : (i = j.rev) ↔ (i : ℕ) + (j : ℕ) = k - 1 := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  simp [heq]

/-- Every diagonal entry of an even-order backward identity matrix `backwardIdentity (2 * m) α` is
zero. -/
theorem backwardIdentity_even_diag {m : ℕ} {α : Type*} [Zero α] [One α] (i : Fin (2 * m)) :
    backwardIdentity (2 * m) α i i = 0 := by
  simp only [backwardIdentity_apply_eq_ite_add, ite_eq_right_iff]
  have hi : (i : ℕ) < 2 * m := i.isLt
  omega

end PaperLib.Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset _root_.Matrix

section KroneckerOnes

/-- The left Kronecker benchmark factor graph on `Fin 2 × Fin (2 * m)`, whose adjacency matrix is
`J₂ ⊗ₖ R_{2m}`, with `p` and `q` adjacent if and only if `p.2 = q.2.rev`. -/
@[expose] def kroneckerOnesLeft (m : ℕ) : SimpleGraph (Fin 2 × Fin (2 * m)) where
  Adj p q := p.2 = q.2.rev
  symm.symm _ _ h := Fin.rev_eq_iff.mp h.symm
  loopless.irrefl p h := by
    have _hlt : p.2.val < 2 * m := p.2.isLt
    have hval : p.2.val = (p.2.rev : ℕ) := congrArg Fin.val h
    rw [Fin.val_rev] at hval
    omega

/-- Definitional unfolding of `PaperLib.SimpleGraph.kroneckerOnesLeft`. -/
theorem kroneckerOnesLeft_def (m : ℕ) :
    (kroneckerOnesLeft m).Adj = fun p q ↦ p.2 = q.2.rev :=
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.kroneckerOnesLeft`. -/
@[simp, grind =]
theorem kroneckerOnesLeft_adj {m : ℕ} (p q : Fin 2 × Fin (2 * m)) :
    (kroneckerOnesLeft m).Adj p q ↔ p.2 = q.2.rev :=
  Iff.rfl

/-- Decidable adjacency for `PaperLib.SimpleGraph.kroneckerOnesLeft m`. -/
instance instDecidableRelKroneckerOnesLeftAdj (m : ℕ) :
    DecidableRel (kroneckerOnesLeft m).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.2 = q.2.rev))

/-- The right Kronecker benchmark factor graph on `Fin 2 × Fin (2 * m)`, whose adjacency matrix is
`R₂ ⊗ₖ J_{2m}`, with `p` and `q` adjacent if and only if `p.1 = q.1.rev`. -/
@[expose] def kroneckerOnesRight (m : ℕ) : SimpleGraph (Fin 2 × Fin (2 * m)) where
  Adj p q := p.1 = q.1.rev
  symm.symm _ _ h := Fin.rev_eq_iff.mp h.symm
  loopless.irrefl p h := by
    have _hlt : p.1.val < 2 := p.1.isLt
    have hval : p.1.val = (p.1.rev : ℕ) := congrArg Fin.val h
    rw [Fin.val_rev] at hval
    omega

/-- Definitional unfolding of `PaperLib.SimpleGraph.kroneckerOnesRight`. -/
theorem kroneckerOnesRight_def (m : ℕ) :
    (kroneckerOnesRight m).Adj = fun p q ↦ p.1 = q.1.rev :=
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.kroneckerOnesRight`. -/
@[simp, grind =]
theorem kroneckerOnesRight_adj {m : ℕ} (p q : Fin 2 × Fin (2 * m)) :
    (kroneckerOnesRight m).Adj p q ↔ p.1 = q.1.rev :=
  Iff.rfl

/-- Decidable adjacency for `PaperLib.SimpleGraph.kroneckerOnesRight m`. -/
instance instDecidableRelKroneckerOnesRightAdj (m : ℕ) :
    DecidableRel (kroneckerOnesRight m).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1.rev))

/-- Over any `MulZeroOneClass`, the adjacency matrix of
`PaperLib.SimpleGraph.kroneckerOnesLeft m` equals the Kronecker product `J₂ ⊗ₖ R_{2m}`. -/
theorem adjMatrix_kroneckerOnesLeft {m : ℕ} {α : Type*} [MulZeroOneClass α] :
    (kroneckerOnesLeft m).adjMatrix α =
      (Matrix.of 1 : Matrix (Fin 2) (Fin 2) α) ⊗ₖ
        PaperLib.Matrix.backwardIdentity (2 * m) α := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Over any `MulZeroOneClass`, the adjacency matrix of
`PaperLib.SimpleGraph.kroneckerOnesRight m` equals the Kronecker product `R₂ ⊗ₖ J_{2m}`. -/
theorem adjMatrix_kroneckerOnesRight {m : ℕ} {α : Type*} [MulZeroOneClass α] :
    (kroneckerOnesRight m).adjMatrix α =
      PaperLib.Matrix.backwardIdentity 2 α ⊗ₖ
        (Matrix.of 1 : Matrix (Fin (2 * m)) (Fin (2 * m)) α) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Over any non-associative semiring `α`, the adjacency matrices of
`PaperLib.SimpleGraph.kroneckerOnesLeft m` and `PaperLib.SimpleGraph.kroneckerOnesRight m`
multiply to the all-ones matrix `Matrix.of 1` on `Fin 2 × Fin (2 * m)`. -/
theorem kroneckerOnesLeft_adjMatrix_mul_kroneckerOnesRight {m : ℕ} {α : Type*}
    [NonAssocSemiring α] :
    (kroneckerOnesLeft m).adjMatrix α * (kroneckerOnesRight m).adjMatrix α =
      Matrix.of 1 := by
  ext p q
  rw [adjMatrix_mul_adjMatrix_apply]
  simp only [of_apply, Pi.one_apply]
  have hsing : (kroneckerOnesLeft m).neighborFinset p ∩
      (kroneckerOnesRight m).neighborFinset q = {(q.1.rev, p.2.rev)} := by
    ext ⟨i, j⟩
    simp only [mem_inter, mem_neighborFinset, kroneckerOnesLeft_adj, kroneckerOnesRight_adj,
      mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Fin.rev_eq_iff.mp h2.symm, Fin.rev_eq_iff.mp h1.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ (Fin.rev_rev _).symm, h1 ▸ (Fin.rev_rev _).symm⟩⟩
  rw [hsing, card_singleton, Nat.cast_one]

end KroneckerOnes

end PaperLib.SimpleGraph
