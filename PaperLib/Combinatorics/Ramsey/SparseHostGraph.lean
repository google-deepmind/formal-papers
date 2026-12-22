module
public import PaperLib.Combinatorics.Ramsey.SparseHostEvents

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card

/-!
# Sparse Partition-Universal Host Graphs in Erdős–Rényi Random Graphs

Sparse host graphs `F : SimpleGraph (Fin N)` for the Kohayakawa–Rödl–Schacht–Szemerédi (2011)
partition-universality theorem via `Finset.bernoulliWeight` and `SimpleGraph.edgeSampleGraph`,
establishing edge-count control, pair uniformity, tuple expansion, and regularity inheritance.

## Main declarations

- `SimpleGraph.HasDisjointTupleExpansion`, `SimpleGraph.hasDisjointTupleExpansion_def`,
  `SimpleGraph.hasDisjointTupleExpansion_iff`, `SimpleGraph.hasDisjointTupleExpansion_bot_fin4`,
  `SimpleGraph.not_hasDisjointTupleExpansion_top_fin4`.
- `SimpleGraph.HasOneSidedInheritanceAt`, `SimpleGraph.hasOneSidedInheritanceAt_def`,
  `SimpleGraph.hasOneSidedInheritanceAt_iff`, `SimpleGraph.hasOneSidedInheritanceAt_bot_fin4`,
  `SimpleGraph.not_hasOneSidedInheritanceAt_top_fin4`.
- `SimpleGraph.HasTwoSidedInheritanceAt`, `SimpleGraph.hasTwoSidedInheritanceAt_def`,
  `SimpleGraph.hasTwoSidedInheritanceAt_iff`, `SimpleGraph.hasTwoSidedInheritanceAt_bot_fin4`,
  `SimpleGraph.not_hasTwoSidedInheritanceAt_top_fin4`.
- `SimpleGraph.exists_sparse_partition_host`.
## References
* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*,
  arXiv:2604.16012 (2026) (CC BY 4.0). -/

@[expose] public section

open Finset

attribute [local instance] Classical.propDecidable

namespace SimpleGraph

/-! ### 1. Host Graph Predicates, Unfolding API, and `Fin 4` Separation Witnesses -/

section PredicatesAndWitnesses

/-- Disjoint-tuple common-neighborhood upper-expansion in `F : SimpleGraph (Fin N)`. -/
def HasDisjointTupleExpansion {N : ℕ} (F : SimpleGraph (Fin N))
    (Δ n : ℕ) (p : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ Δ → ∀ k_j : ℕ, 1 ≤ k_j →
    ∀ T : Fin k_j → Finset (Fin N),
      (Pairwise fun a b ↦ Disjoint (T a) (T b)) → (∀ a : Fin k_j, #(T a) = j) →
      ∀ U : Finset (Fin N), (∀ a : Fin k_j, Disjoint (T a) U) → #U ≤ n → #U ≤ Δ * k_j →
        (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, F.Adj w v) : ℝ) ≤
          4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j

/-- Definitional unfolding of `SimpleGraph.HasDisjointTupleExpansion`. -/
lemma hasDisjointTupleExpansion_def {N : ℕ} (F : SimpleGraph (Fin N)) (Δ n : ℕ) (p : ℝ) :
    F.HasDisjointTupleExpansion Δ n p =
      (∀ j : ℕ, 1 ≤ j → j ≤ Δ → ∀ k_j : ℕ, 1 ≤ k_j →
        ∀ T : Fin k_j → Finset (Fin N),
          (Pairwise fun a b ↦ Disjoint (T a) (T b)) → (∀ a : Fin k_j, #(T a) = j) →
          ∀ U : Finset (Fin N), (∀ a : Fin k_j, Disjoint (T a) U) → #U ≤ n → #U ≤ Δ * k_j →
            (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, F.Adj w v) : ℝ) ≤
              4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j) := rfl

/-- Equivalence characterization of `SimpleGraph.HasDisjointTupleExpansion`. -/
@[simp, grind =]
lemma hasDisjointTupleExpansion_iff {N : ℕ} {F : SimpleGraph (Fin N)} {Δ n : ℕ} {p : ℝ} :
    F.HasDisjointTupleExpansion Δ n p ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ Δ → ∀ k_j : ℕ, 1 ≤ k_j →
        ∀ T : Fin k_j → Finset (Fin N),
          (Pairwise fun a b ↦ Disjoint (T a) (T b)) → (∀ a : Fin k_j, #(T a) = j) →
          ∀ U : Finset (Fin N), (∀ a : Fin k_j, Disjoint (T a) U) → #U ≤ n → #U ≤ Δ * k_j →
            (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, F.Adj w v) : ℝ) ≤
              4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j := Iff.rfl

/-- One-sided sparse regularity inheritance in `F : SimpleGraph (Fin N)` across `G ≤ F`. -/
def HasOneSidedInheritanceAt {N : ℕ} (F : SimpleGraph (Fin N))
    (ε d₀ ε₁ d' β_z p : ℝ) (s_sub s_large : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G ≤ F →
    ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
      s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
      G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
      (#(Z.filter fun z ↦
          d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
          ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) B ∧
            d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) B)) : ℝ) ≤
        β_z * (#Z : ℝ)

/-- Definitional unfolding of `SimpleGraph.HasOneSidedInheritanceAt`. -/
lemma hasOneSidedInheritanceAt_def {N : ℕ} (F : SimpleGraph (Fin N))
    (ε d₀ ε₁ d' β_z p : ℝ) (s_sub s_large : ℕ) :
    F.HasOneSidedInheritanceAt ε d₀ ε₁ d' β_z p s_sub s_large =
      (∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G ≤ F →
        ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
          G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) B ∧
                d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) B)) : ℝ) ≤
            β_z * (#Z : ℝ)) := rfl

/-- Equivalence characterization of `SimpleGraph.HasOneSidedInheritanceAt`. -/
@[simp, grind =]
lemma hasOneSidedInheritanceAt_iff {N : ℕ} {F : SimpleGraph (Fin N)}
    {ε d₀ ε₁ d' β_z p : ℝ} {s_sub s_large : ℕ} :
    F.HasOneSidedInheritanceAt ε d₀ ε₁ d' β_z p s_sub s_large ↔
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G ≤ F →
        ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
          G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) B ∧
                d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) B)) : ℝ) ≤
            β_z * (#Z : ℝ) := Iff.rfl

/-- Two-sided sparse regularity inheritance in `F : SimpleGraph (Fin N)` across `G ≤ F`. -/
def HasTwoSidedInheritanceAt {N : ℕ} (F : SimpleGraph (Fin N))
    (ε d₀ ε₁ d' β_z p : ℝ) (s_large : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G ≤ F →
    ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
      s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
      G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
      (#(Z.filter fun z ↦
          d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
          d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
          ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
            d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))) : ℝ) ≤
        β_z * (#Z : ℝ)

/-- Definitional unfolding of `SimpleGraph.HasTwoSidedInheritanceAt`. -/
lemma hasTwoSidedInheritanceAt_def {N : ℕ} (F : SimpleGraph (Fin N))
    (ε d₀ ε₁ d' β_z p : ℝ) (s_large : ℕ) :
    F.HasTwoSidedInheritanceAt ε d₀ ε₁ d' β_z p s_large =
      (∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G ≤ F →
        ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
          G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
                d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))) : ℝ) ≤
            β_z * (#Z : ℝ)) := rfl

/-- Equivalence characterization of `SimpleGraph.HasTwoSidedInheritanceAt`. -/
@[simp, grind =]
lemma hasTwoSidedInheritanceAt_iff {N : ℕ} {F : SimpleGraph (Fin N)}
    {ε d₀ ε₁ d' β_z p : ℝ} {s_large : ℕ} :
    F.HasTwoSidedInheritanceAt ε d₀ ε₁ d' β_z p s_large ↔
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G ≤ F →
        ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
          G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
                d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))) : ℝ) ≤
            β_z * (#Z : ℝ) := Iff.rfl

private lemma witnessGraph_fin4_props :
    let G := edgeSampleGraph ({s(0, 2), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4)))
    G.IsSparseRegular (3 / 4) 1 {1, 2} {3} ∧ (1 / 2 : ℝ) ≤ G.sparseDensity 1 {1, 2} {3} ∧
      G.sparseDensity 1 {2} {3} = 0 := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · rw [isSparseRegular_iff]
    intro X' hX' Y' hY' hcX hcY
    have hXc : #X' = 2 := by
      have hle : #X' ≤ 2 := (card_le_card hX').trans (by decide)
      rw [show #({1, 2} : Finset (Fin 4)) = 2 by decide] at hcX
      push_cast at hcX
      have hgt : 1 < #X' := by exact_mod_cast (show (1 : ℝ) < (#X' : ℝ) by linarith)
      omega
    have hYc : #Y' = 1 := by
      have hle : #Y' ≤ 1 := (card_le_card hY').trans (by decide)
      rw [show #({3} : Finset (Fin 4)) = 1 by decide] at hcY
      push_cast at hcY
      have hgt : 0 < #Y' := by exact_mod_cast (show (0 : ℝ) < (#Y' : ℝ) by linarith)
      omega
    rw [eq_of_subset_of_card_le hX' (hXc ▸ by decide),
      eq_of_subset_of_card_le hY' (hYc ▸ by decide), sub_self, abs_zero]
    norm_num
  · norm_num [sparseDensity_one, edgeDensity_def, show G.interedges {1, 2} {3} = {(1, 3)} by decide,
      show #({1, 2} : Finset (Fin 4)) = 2 by decide, show #({3} : Finset (Fin 4)) = 1 by decide]
  · norm_num [sparseDensity_one, edgeDensity_def, show G.interedges {2} {3} = ∅ by decide]

/-- Positive witness on `Fin 4`: `⊥` satisfies `HasDisjointTupleExpansion 2 2 (1 / 32)`. -/
theorem hasDisjointTupleExpansion_bot_fin4 :
    Nontrivial (Fin 4) ∧ (⊥ : SimpleGraph (Fin 4)).HasDisjointTupleExpansion 2 2 (1 / 32) := by
  refine ⟨inferInstance, fun j hj1 _ k_j _ T _ hcard U _ _ _ ↦ ?_⟩
  refine le_trans (b := 0) (le_of_eq (Fintype.sum_eq_zero _ fun a ↦ ?_)) (by positivity)
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (hcard a ▸ hj1)
  rw [filter_congr_decidable, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun v _ hadj ↦ (bot_adj w₀ v).mp (hadj w₀ hw₀)

/-- Negative witness on `Fin 4`: `⊤` fails `HasDisjointTupleExpansion 2 2 (1 / 32)`. -/
theorem not_hasDisjointTupleExpansion_top_fin4 :
    Nontrivial (Fin 4) ∧ ¬ (⊤ : SimpleGraph (Fin 4)).HasDisjointTupleExpansion 2 2 (1 / 32) := by
  refine ⟨inferInstance, fun hexp ↦ ?_⟩
  have hstep := hexp 1 le_rfl (by omega) 1 le_rfl (fun _ ↦ ({0} : Finset (Fin 4)))
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ by decide)
    ({1} : Finset (Fin 4)) (fun _ ↦ by decide) (by decide) (by decide)
  rw [Fintype.sum_unique, filter_congr_decidable] at hstep
  rw [show #(({1} : Finset (Fin 4)).filter fun v ↦
      ∀ w ∈ ({0} : Finset (Fin 4)), (⊤ : SimpleGraph (Fin 4)).Adj w v) = 1 by decide] at hstep
  norm_num at hstep

/-- Positive witness on `Fin 4`: `⊥` satisfies `HasOneSidedInheritanceAt`. -/
theorem hasOneSidedInheritanceAt_bot_fin4 : Nontrivial (Fin 4) ∧
    (⊥ : SimpleGraph (Fin 4)).HasOneSidedInheritanceAt (3 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 2)
      1 1 2 := by
  refine ⟨inferInstance, fun G _ hG _ A B _ _ _ _ _ _ _ hd₀ ↦ ?_⟩
  have hinter : G.interedges A B = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hG (G.mem_interedges_iff.mp hx).2.2
  rw [G.sparseDensity_def, edgeDensity_def, hinter] at hd₀
  norm_num at hd₀

/-- Negative witness on `Fin 4`: `⊤` fails `HasOneSidedInheritanceAt`. -/
theorem not_hasOneSidedInheritanceAt_top_fin4 : Nontrivial (Fin 4) ∧
    ¬ (⊤ : SimpleGraph (Fin 4)).HasOneSidedInheritanceAt (3 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 2)
      1 1 2 := by
  refine ⟨inferInstance, fun hinh ↦ ?_⟩
  rcases witnessGraph_fin4_props with ⟨hreg, hd₀, hd_zero⟩
  let G := edgeSampleGraph ({s(0, 2), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4)))
  have hstep := hinh G le_top {0} {1, 2} {3} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hreg hd₀
  have hAz : (({1, 2} : Finset (Fin 4)).filter (G.Adj 0 ·)) = {2} := by decide
  rw [card_singleton] at hstep
  refine absurd (le_trans (a := (1 : ℝ)) ?_ hstep) (by norm_num)
  refine Nat.one_le_cast.mpr (card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_singleton_self 0, ?_, ?_⟩⟩)
  · rw [hAz, show #({1, 2} : Finset (Fin 4)) = 2 by decide, card_singleton]
    norm_num
  · rw [hAz, hd_zero]
    exact fun hgood ↦ by linarith [hgood.2]

/-- Positive witness on `Fin 4`: `⊥` satisfies `HasTwoSidedInheritanceAt`. -/
theorem hasTwoSidedInheritanceAt_bot_fin4 : Nontrivial (Fin 4) ∧
    (⊥ : SimpleGraph (Fin 4)).HasTwoSidedInheritanceAt (3 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 2)
      1 1 := by
  refine ⟨inferInstance, fun G _ hG _ A B _ _ _ _ _ _ _ hd₀ ↦ ?_⟩
  have hinter : G.interedges A B = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hG (G.mem_interedges_iff.mp hx).2.2
  rw [G.sparseDensity_def, edgeDensity_def, hinter] at hd₀
  norm_num at hd₀

/-- Negative witness on `Fin 4`: `⊤` fails `HasTwoSidedInheritanceAt`. -/
theorem not_hasTwoSidedInheritanceAt_top_fin4 : Nontrivial (Fin 4) ∧
    ¬ (⊤ : SimpleGraph (Fin 4)).HasTwoSidedInheritanceAt (3 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 2)
      1 1 := by
  refine ⟨inferInstance, fun hinh ↦ ?_⟩
  rcases witnessGraph_fin4_props with ⟨hreg, hd₀, hd_zero⟩
  let G := edgeSampleGraph ({s(0, 2), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4)))
  have hstep := hinh G le_top {0} {1, 2} {3} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hreg hd₀
  have hAz : (({1, 2} : Finset (Fin 4)).filter (G.Adj 0 ·)) = {2} := by decide
  have hBz : (({3} : Finset (Fin 4)).filter (G.Adj 0 ·)) = {3} := by decide
  rw [card_singleton] at hstep
  refine absurd (le_trans (a := (1 : ℝ)) ?_ hstep) (by norm_num)
  refine Nat.one_le_cast.mpr (card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_singleton_self 0, ?_, ?_, ?_⟩⟩)
  · rw [hAz, show #({1, 2} : Finset (Fin 4)) = 2 by decide, card_singleton]
    norm_num
  · rw [hBz, card_singleton]
    norm_num
  · rw [hAz, hBz, hd_zero]
    exact fun hgood ↦ by linarith [hgood.2]

end PredicatesAndWitnesses

/-! ### 2. Edge-Count, Pair-Uniformity, and Tuple-Expansion Event Bounds -/

section FirstThreeEvents

private lemma card_powersetCard_univ_le (N k : ℕ) :
    #((univ : Finset (Fin N)).powersetCard k) ≤ N ^ k := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    (Nat.descFactorial_eq_factorial_mul_choose _ k ▸ Nat.descFactorial_le_pow _ k)

private lemma pow_nat_eq_exp_mul_log {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((N ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log (N : ℝ)) := by
  rw [Nat.cast_pow, Real.exp_natCast_mul, Real.exp_log (Nat.cast_pos.mpr hN)]

private lemma badEdges_prob_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    let ground := (⊤ : SimpleGraph (Fin N)).edgeFinset
    ∑ E ∈ ground.powerset.filter (fun E ↦ 2 * p * (N : ℝ) ^ 2 < (#E : ℝ)),
        Finset.bernoulliWeight p ground E ≤ 1 / 2 := by
  intro ground
  have hg_le : (#ground : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hsub : ground ⊆ ((univ : Finset (Fin N)) ×ˢ (univ : Finset (Fin N))).image
        (fun q ↦ s(q.1, q.2)) := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ x y => exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨mem_univ x, mem_univ y⟩, rfl⟩
    have hc : #ground ≤ N * N := ((card_le_card hsub).trans card_image_le).trans_eq
      (by rw [card_product, card_univ, Fintype.card_fin])
    simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hc
  have hexp : ∑ E ∈ ground.powerset, Finset.bernoulliWeight p ground E * (#E : ℝ) =
      p * (#ground : ℝ) := by
    have hcard_eq : ∀ E ∈ ground.powerset, (#E : ℝ) =
        ∑ e ∈ ground, if ({e} : Finset (Sym2 (Fin N))) ⊆ E then (1 : ℝ) else 0 := fun E hE ↦ by
      simp only [singleton_subset_iff, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powerset.mp hE), sum_const, nsmul_eq_mul, mul_one]
    rw [sum_congr rfl fun E hE ↦ by rw [hcard_eq E hE, mul_sum], sum_comm]
    have he_eq : ∀ e ∈ ground, ∑ E ∈ ground.powerset, Finset.bernoulliWeight p ground E *
        (if ({e} : Finset _) ⊆ E then (1 : ℝ) else 0) = p := fun e he ↦ by
      simpa only [mul_boole, ← sum_filter, card_singleton, pow_one] using
        Finset.sum_bernoulliWeight_filter_subset p (singleton_subset_iff.mpr he)
    rw [sum_congr rfl he_eq, sum_const, nsmul_eq_mul, mul_comm]
  have hden : 0 < 2 * p * (N : ℝ) ^ 2 := by positivity
  have hmarkov : (2 * p * (N : ℝ) ^ 2) * ∑ E ∈ ground.powerset.filter
      (fun E ↦ 2 * p * (N : ℝ) ^ 2 < (#E : ℝ)), Finset.bernoulliWeight p ground E ≤
        p * (N : ℝ) ^ 2 := by
    rw [mul_sum]
    refine ((sum_le_sum fun E hE ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ ↦
        mul_nonneg (Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
          (Nat.cast_nonneg _))).trans (hexp.trans_le (mul_le_mul_of_nonneg_left hg_le hp₀.le))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hE).2.le
      (Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
  exact le_of_mul_le_mul_left (by linarith) hden

private lemma four_thirds_le_log_four : (4 / 3 : ℝ) ≤ Real.log 4 := by
  have h1 : Real.exp 4 ≤ (4 : ℝ) ^ (3 : ℕ) := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ 14 / 5 by linarith [Real.exp_one_lt_d9]) 4).trans (by norm_num)
  have h2 := Real.log_le_log (Real.exp_pos 4) h1
  rw [Real.log_exp, Real.log_pow] at h2
  norm_num at h2
  linarith

private lemma badUniform_prob_lt {N s_min : ℕ} (hN : 18 ≤ N) (hs_min : 1 ≤ s_min)
    {η p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hconc : 5 * Real.log (N : ℝ) ≤ (η ^ 2 / 8) * (p * (s_min : ℝ))) :
    let ground := (⊤ : SimpleGraph (Fin N)).edgeFinset
    ∑ E ∈ ground.powerset.filter
        (fun E ↦ ¬ PaperLib.SimpleGraph.IsUniformFrom (edgeSampleGraph E) η p s_min),
        Finset.bernoulliWeight p ground E < 1 / 8 := by
  intro ground
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let Idx := (Icc 1 N ×ˢ Icc 1 N).filter fun q ↦ s_min ≤ q.1 ∧ q.1 ≤ q.2
  let Pairs (q : ℕ × ℕ) := (((univ : Finset (Fin N)).powersetCard q.1) ×ˢ
    ((univ : Finset (Fin N)).powersetCard q.2)).filter fun r ↦ Disjoint r.1 r.2
  let BadPair (r : Finset (Fin N) × Finset (Fin N)) :=
    ground.powerset.filter fun E ↦ η * (p * (#(pairEdges r.1 r.2) : ℝ)) <
      |(∑ _e ∈ pairEdges r.1 r.2 ∩ E, (1 : ℝ)) - p * (∑ _e ∈ pairEdges r.1 r.2, (1 : ℝ))|
  have hcover : ground.powerset.filter
      (fun E ↦ ¬ PaperLib.SimpleGraph.IsUniformFrom (edgeSampleGraph E) η p s_min) ⊆
      Idx.biUnion fun q ↦ (Pairs q).biUnion BadPair := fun E hE ↦ by
    rcases mem_filter.mp hE with ⟨hEp, hnot⟩
    by_contra hno
    refine hnot (PaperLib.SimpleGraph.isUniformFrom_iff.mpr fun X₀ Y₀ hd₀ hcX₀ hcY₀ ↦
      Decidable.byContradiction fun hfail₀ ↦ hno ?_)
    have hwlog : ∃ X Y : Finset (Fin N), Disjoint X Y ∧ s_min ≤ #X ∧ #X ≤ #Y ∧
        ¬ ((1 - η) * p ≤ ((edgeSampleGraph E).edgeDensity X Y : ℝ) ∧
          ((edgeSampleGraph E).edgeDensity X Y : ℝ) ≤ (1 + η) * p) := by
      by_cases hle : #X₀ ≤ #Y₀
      · exact ⟨X₀, Y₀, hd₀, hcX₀, hle, hfail₀⟩
      · exact ⟨Y₀, X₀, hd₀.symm, hcY₀, by omega, by rwa [(edgeSampleGraph E).edgeDensity_comm]⟩
    rcases hwlog with ⟨X, Y, hdr, hcr1, hcr12, hfail⟩
    refine mem_biUnion.mpr ⟨(#X, #Y), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hs_min.trans hcr1, (card_le_univ X).trans_eq (Fintype.card_fin N)⟩,
        mem_Icc.mpr ⟨(hs_min.trans hcr1).trans hcr12,
          (card_le_univ Y).trans_eq (Fintype.card_fin N)⟩⟩, hcr1, hcr12⟩,
      mem_biUnion.mpr ⟨(X, Y), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩,
        hdr⟩, mem_filter.mpr ⟨hEp, ?_⟩⟩⟩
    by_contra! habs
    simp only [sum_const, nsmul_eq_mul, mul_one, card_pairEdges_of_disjoint hdr,
      Nat.cast_mul] at habs
    have h1pos : (0 : ℝ) < (#X : ℝ) * (#Y : ℝ) := mul_pos
      (Nat.cast_pos.mpr (hs_min.trans hcr1)) (Nat.cast_pos.mpr ((hs_min.trans hcr1).trans hcr12))
    have hed_eq : ((edgeSampleGraph E).edgeDensity X Y : ℝ) * ((#X : ℝ) * (#Y : ℝ)) =
        (#(pairEdges X Y ∩ E) : ℝ) := by
      rw [edgeDensity_def, PaperLib.SimpleGraph.card_interedges_edgeSampleGraph hdr E,
        Rat.cast_div, Rat.cast_natCast,
        Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ h1pos.ne']
    rw [← hed_eq] at habs
    exact hfail ⟨le_of_mul_le_mul_right (by linarith [(abs_le.mp habs).1]) h1pos,
      le_of_mul_le_mul_right (by linarith [(abs_le.mp habs).2]) h1pos⟩
  have hq_bound : ∀ q ∈ Idx, ∑ E ∈ (Pairs q).biUnion BadPair, Finset.bernoulliWeight p ground E ≤
      2 * Real.exp (-3 * Real.log (N : ℝ)) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨_, hq1_smin, hq12⟩
    have hr_bound : ∀ r ∈ Pairs q, ∑ E ∈ BadPair r, Finset.bernoulliWeight p ground E ≤
        2 * Real.exp (-5 * (q.2 : ℝ) * Real.log (N : ℝ)) := fun r hr ↦ by
      rcases mem_filter.mp hr with ⟨hrP, hdr⟩
      rcases mem_product.mp hrP with ⟨hr1, hr2⟩
      refine (PaperLib.Finset.bernoulliWeight_weighted_sum_approx
          (pairEdges_subset_top_edgeFinset hdr) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
          hp₀.le hp₁ hη₀ hη₁ le_rfl).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [card_pairEdges_of_disjoint hdr, (mem_powersetCard.mp hr1).2,
        (mem_powersetCard.mp hr2).2, Nat.cast_mul]
      have hq1_ge : (s_min : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1_smin
      have h5 : 5 * Real.log (N : ℝ) ≤ (η ^ 2 / 8) * (p * (q.1 : ℝ)) :=
        hconc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1_ge hp₀.le)
          (by positivity))
      linarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg q.2)]
    have hcard_pairs : (#(Pairs q) : ℝ) ≤ Real.exp (2 * (q.2 : ℝ) * Real.log (N : ℝ)) := by
      have hc : #(Pairs q) ≤ N ^ (2 * q.2) :=
        ((card_filter_le _ _).trans_eq (card_product _ _)).trans
          ((Nat.mul_le_mul (card_powersetCard_univ_le N q.1)
            (card_powersetCard_univ_le N q.2)).trans
            ((pow_add N q.1 q.2).symm.trans_le (Nat.pow_le_pow_right hN1 (by omega))))
      exact ((Nat.cast_le (α := ℝ)).mpr hc).trans_eq
        (by rw [pow_nat_eq_exp_mul_log hN1, Nat.cast_mul, Nat.cast_ofNat])
    have hq2_ge1 : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast (hs_min.trans hq1_smin).trans hq12
    calc ∑ E ∈ (Pairs q).biUnion BadPair, Finset.bernoulliWeight p ground E
        ≤ (#(Pairs q) : ℝ) * (2 * Real.exp (-5 * (q.2 : ℝ) * Real.log (N : ℝ))) :=
          ((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp₁ ground _ _).trans
            (sum_le_sum hr_bound)).trans_eq (by rw [sum_const, nsmul_eq_mul])
      _ ≤ Real.exp (2 * (q.2 : ℝ) * Real.log (N : ℝ)) *
            (2 * Real.exp (-5 * (q.2 : ℝ) * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
      _ = 2 * Real.exp (-3 * (q.2 : ℝ) * Real.log (N : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add, show 2 * (q.2 : ℝ) * Real.log (N : ℝ) +
            -5 * (q.2 : ℝ) * Real.log (N : ℝ) = -3 * (q.2 : ℝ) * Real.log (N : ℝ) by ring]
      _ ≤ 2 * Real.exp (-3 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
  have hcard_Idx : (#Idx : ℝ) ≤ Real.exp (2 * Real.log (N : ℝ)) := by
    have hc : #Idx ≤ N ^ 2 :=
      (card_filter_le _ _).trans_eq (by rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, sq])
    exact ((Nat.cast_le (α := ℝ)).mpr hc).trans_eq
      (by rw [pow_nat_eq_exp_mul_log hN1 2, Nat.cast_ofNat])
  calc ∑ E ∈ ground.powerset.filter
        (fun E ↦ ¬ PaperLib.SimpleGraph.IsUniformFrom (edgeSampleGraph E) η p s_min),
        Finset.bernoulliWeight p ground E
      ≤ (#Idx : ℝ) * (2 * Real.exp (-3 * Real.log (N : ℝ))) :=
        (((sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦
          Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground _).trans
            (PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp₁ ground _ _)).trans
              (sum_le_sum hq_bound)).trans_eq (by rw [sum_const, nsmul_eq_mul])
    _ ≤ Real.exp (2 * Real.log (N : ℝ)) * (2 * Real.exp (-3 * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_Idx (by positivity)
    _ = 2 * (N : ℝ)⁻¹ := by
        rw [mul_left_comm, ← Real.exp_add, show 2 * Real.log (N : ℝ) + -3 * Real.log (N : ℝ) =
          -Real.log (N : ℝ) by ring, Real.exp_neg, Real.exp_log hN_pos]
    _ < 1 / 8 := by
        have h18 : (18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        rw [← div_eq_mul_inv, div_lt_iff₀ hN_pos]
        linarith

private lemma badExpansion_prob_lt {N Δ n : ℕ} (hΔ : 2 ≤ Δ) (hΔN : Δ ≤ N) (hN : 18 ≤ N)
    (_hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hconc : 2 * Real.log (N : ℝ) ≤ p ^ Δ * (n : ℝ)) :
    let ground := (⊤ : SimpleGraph (Fin N)).edgeFinset
    ∑ E ∈ ground.powerset.filter (fun E ↦ ¬ (edgeSampleGraph E).HasDisjointTupleExpansion Δ n p),
        Finset.bernoulliWeight p ground E < 1 / 8 := by
  intro ground
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let Idx := (Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter fun t ↦
    t.1 ≤ Δ ∧ t.2.2 ≤ n ∧ t.2.2 ≤ Δ * t.2.1
  let Tuples (j k_j u : ℕ) := (((Fintype.piFinset fun _ : Fin k_j ↦
    (univ : Finset (Fin N)).powersetCard j) ×ˢ ((univ : Finset (Fin N)).powersetCard u)).filter
      fun P ↦ (Pairwise fun a b ↦ Disjoint (P.1 a) (P.1 b)) ∧ ∀ a, Disjoint (P.1 a) P.2)
  let BadTup (j k_j : ℕ) (T : Fin k_j → Finset (Fin N)) (U : Finset (Fin N)) :=
    ground.powerset.filter fun E ↦ 4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j <
      (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, (edgeSampleGraph E).Adj w v) : ℝ)
  have hcover : ground.powerset.filter
      (fun E ↦ ¬ (edgeSampleGraph E).HasDisjointTupleExpansion Δ n p) ⊆ Idx.biUnion
        fun ⟨j, k_j, u⟩ ↦ (Tuples j k_j u).biUnion (fun P ↦ BadTup j k_j P.1 P.2) := fun E hE ↦ by
    rcases mem_filter.mp hE with ⟨hEp, hnot⟩
    by_contra hno
    refine hnot fun j hj1 hjΔ k_j hk1 T hTdisj hTcard U hTU hUn hUΔ ↦ le_of_not_gt fun hgt ↦ hno ?_
    have hkN : k_j ≤ N := by
      have hbi : ∑ a : Fin k_j, #(T a) ≤ N := (card_biUnion fun a _ b _ hne ↦ hTdisj hne).symm
        |>.trans_le ((card_le_univ _).trans_eq (Fintype.card_fin N))
      simp only [hTcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hbi
      nlinarith
    have hu1 : 1 ≤ #U := by
      by_contra! hu0
      rcases card_eq_zero.mp (by omega : #U = 0) with rfl
      simp only [filter_empty, card_empty, Nat.cast_zero, sum_const_zero] at hgt
      linarith [show (0 : ℝ) ≤ 4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j by positivity]
    exact mem_biUnion.mpr ⟨(j, k_j, #U), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hj1, hjΔ.trans hΔN⟩, mem_product.mpr ⟨mem_Icc.mpr ⟨hk1, hkN⟩,
        mem_Icc.mpr ⟨hu1, (card_le_univ U).trans_eq (Fintype.card_fin N)⟩⟩⟩, hjΔ, hUn, hUΔ⟩,
      mem_biUnion.mpr ⟨(T, U), mem_filter.mpr ⟨mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun a ↦ mem_powersetCard.mpr ⟨subset_univ _, hTcard a⟩,
          mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, hTdisj, hTU⟩,
        (mem_filter.mpr ⟨hEp, hgt.trans_eq (sum_congr rfl fun _ _ ↦
          by rw [filter_congr_decidable])⟩ : E ∈ BadTup j k_j T U)⟩⟩
  have ht_bound : ∀ t ∈ Idx,
      ∑ E ∈ (Tuples t.1 t.2.1 t.2.2).biUnion (fun P ↦ BadTup t.1 t.2.1 P.1 P.2),
        Finset.bernoulliWeight p ground E ≤ Real.exp (-8 * Real.log (N : ℝ)) :=
    fun ⟨j, k_j, u⟩ ht ↦ by
    rcases mem_filter.mp ht with ⟨htI, hjΔ, hun, huΔ⟩
    have hk1 : 1 ≤ k_j := (mem_Icc.mp (mem_product.mp (mem_product.mp htI).2).1).1
    have hP_bound : ∀ P ∈ Tuples j k_j u,
        ∑ E ∈ BadTup j k_j P.1 P.2, Finset.bernoulliWeight p ground E ≤
          Real.exp (-6 * (Δ : ℝ) * (k_j : ℝ) * Real.log (N : ℝ)) := fun ⟨T, U⟩ hTU_mem ↦ by
      rcases mem_filter.mp hTU_mem with ⟨hTU_prod, hTdisj, hTU⟩
      rcases mem_product.mp hTU_prod with ⟨hTpi, hUpc⟩
      have hTcard (a) : #(T a) = j := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hTpi a)).2
      have hUcard : #U = u := (mem_powersetCard.mp hUpc).2
      let I := (univ : Finset (Fin k_j)) ×ˢ U
      let B : Fin k_j × Fin N → Finset (Sym2 (Fin N)) := fun q ↦ pairEdges (T q.1) {q.2}
      have hB_sub : ∀ q ∈ I, B q ⊆ ground := fun q hq ↦ pairEdges_subset_top_edgeFinset
        (Disjoint.mono_right (singleton_subset_iff.mpr (mem_product.mp hq).2) (hTU q.1))
      have hB_card : ∀ q ∈ I, #(B q) = j := fun q hq ↦ by
        rw [card_pairEdges_of_disjoint (Disjoint.mono_right
          (singleton_subset_iff.mpr (mem_product.mp hq).2) (hTU q.1)), hTcard q.1,
          card_singleton, mul_one]
      have hB_disj : (I : Set (Fin k_j × Fin N)).PairwiseDisjoint B :=
        fun q₁ hq₁ q₂ _ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne <| by
          rcases mem_pairEdges.mp he₁ with ⟨w₁, hw₁, v₁, hv₁, rfl⟩
          rcases mem_pairEdges.mp he₂ with ⟨w₂, hw₂, v₂, hv₂, hEq⟩
          rw [mem_singleton.mp hv₁] at *
          rw [mem_singleton.mp hv₂] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨hw_eq, hv_eq⟩ | ⟨hwv, _⟩
          · exact Prod.ext (by_contra fun ha ↦
              Finset.disjoint_left.mp (hTdisj ha) hw₁ (hw_eq ▸ hw₂)) hv_eq.symm
          · exact False.elim (Finset.disjoint_left.mp (hTU q₂.1) hw₂
              (hwv ▸ (mem_product.mp hq₁).2))
      have hcnt_eq : ∀ E ∈ ground.powerset,
          (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, (edgeSampleGraph E).Adj w v)) =
            #(I.filter fun q ↦ B q ⊆ E) := fun E _ ↦ by
        rw [← card_sigma]
        refine card_bij (fun p _ ↦ (p.1, p.2))
          (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ p.1,
            (mem_filter.mp (mem_sigma.mp hp).2).1⟩, fun e he ↦ by
              rcases mem_pairEdges.mp he with ⟨w, hw, v, hv, rfl⟩
              rw [mem_singleton.mp hv]
              exact (edgeSampleGraph_adj.mp ((mem_filter.mp (mem_sigma.mp hp).2).2 w hw)).1⟩)
          (fun _ _ _ _ hEq ↦ Sigma.ext (Prod.mk.inj hEq).1 (heq_of_eq (Prod.mk.inj hEq).2))
          (fun q hq ↦ ⟨⟨q.1, q.2⟩, mem_sigma.mpr ⟨mem_univ q.1, mem_filter.mpr
            ⟨(mem_product.mp (mem_filter.mp hq).1).2, fun w hw ↦ edgeSampleGraph_adj.mpr
              ⟨(mem_filter.mp hq).2 (mem_pairEdges.mpr ⟨w, hw, q.2, mem_singleton_self _, rfl⟩),
                fun hEq ↦ Finset.disjoint_left.mp (hTU q.1) hw
                  (hEq ▸ (mem_product.mp (mem_filter.mp hq).1).2)⟩⟩⟩, rfl⟩)
      let M_thr : ℝ := 4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j
      have hmarkov : Real.exp (Real.log 4 * M_thr) * ∑ E ∈ BadTup j k_j T U,
          Finset.bernoulliWeight p ground E ≤ ∏ q ∈ I, (1 + (4 - 1 : ℝ) * p ^ #(B q)) := by
        rw [← PaperLib.Finset.sum_bernoulliWeight_prod_disjoint_bundles p 4 I B hB_disj hB_sub,
          mul_sum]
        refine (sum_le_sum fun E hE ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ ↦
            mul_nonneg (Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
              (prod_nonneg fun _ _ ↦ ite_nonneg (by norm_num) zero_le_one))
        rcases mem_filter.mp hE with ⟨hEp, hgt⟩
        have hgt' : M_thr ≤ (#(I.filter fun q ↦ B q ⊆ E) : ℝ) :=
          (by rw [← hcnt_eq E hEp, Nat.cast_sum] : (#(I.filter _) : ℝ) = _).symm ▸ hgt.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ((mul_comm (Real.log 4) M_thr)
          |>.trans_le (mul_le_mul_of_nonneg_right hgt'
            (by linarith [four_thirds_le_log_four])))).trans_eq (by
              rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), prod_ite,
                prod_const_one, mul_one, prod_const]))
          (Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground E)
      have hrhs_le : (∏ q ∈ I, (1 + (4 - 1 : ℝ) * p ^ #(B q))) ≤
          Real.exp (3 * (k_j : ℝ) * (n : ℝ) * p ^ j) :=
        ((show _ ≤ ∏ _q ∈ I, Real.exp (3 * p ^ j) by
          gcongr with q hq
          linarith [congrArg (p ^ ·) (hB_card q hq), Real.add_one_le_exp (3 * p ^ j)]).trans_eq
            (by rw [prod_const, ← Real.exp_natCast_mul])).trans (Real.exp_le_exp.mpr (by
              have hu_le : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hun
              rw [card_product, card_univ, Fintype.card_fin, hUcard, Nat.cast_mul]
              nlinarith [mul_nonneg (Nat.cast_nonneg k_j) (pow_nonneg hp₀.le j)]))
      have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans hrhs_le)
        (Real.exp_pos (-(Real.log 4 * M_thr))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add]
        at hmul
      refine hmul.trans (Real.exp_le_exp.mpr ?_)
      have hpΔ : p ^ Δ ≤ p ^ j := pow_le_pow_of_le_one hp₀.le hp₁ hjΔ
      have hΔ2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      have h1 := mul_le_mul_of_nonneg_right four_thirds_le_log_four (show 0 ≤ M_thr by positivity)
      have h2 := mul_le_mul_of_nonneg_right hΔ2 (show 0 ≤ (k_j : ℝ) * (n : ℝ) * p ^ j by positivity)
      have h3 : (Δ : ℝ) * (k_j : ℝ) * (p ^ Δ * (n : ℝ)) ≤
          (Δ : ℝ) * ((k_j : ℝ) * (n : ℝ) * p ^ j) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpΔ (Nat.cast_nonneg n))
          (by positivity : 0 ≤ (Δ : ℝ) * (k_j : ℝ))).trans_eq (by ring)
      have hM_eq : M_thr = 4 * ((Δ : ℝ) * ((k_j : ℝ) * (n : ℝ) * p ^ j)) := by
        dsimp only [M_thr]
        ring
      linarith [show 0 ≤ (k_j : ℝ) * (n : ℝ) * p ^ j by positivity,
        mul_le_mul_of_nonneg_left hconc (by positivity : 0 ≤ 3 * (Δ : ℝ) * (k_j : ℝ))]
    have hcard_tup : (#(Tuples j k_j u) : ℝ) ≤
        Real.exp (2 * (Δ : ℝ) * (k_j : ℝ) * Real.log (N : ℝ)) := by
      have hpi : #(Fintype.piFinset fun _ : Fin k_j ↦ (univ : Finset (Fin N)).powersetCard j) ≤
          (N ^ j) ^ k_j := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (card_powersetCard_univ_le N j) k_j
      have hc : #(Tuples j k_j u) ≤ N ^ (2 * Δ * k_j) :=
        (((card_filter_le _ _).trans_eq (card_product _ _)).trans
          (Nat.mul_le_mul hpi (card_powersetCard_univ_le N u))).trans
          ((by rw [← pow_mul, ← pow_add] : (N ^ j) ^ k_j * N ^ u = _).trans_le
            (Nat.pow_le_pow_right hN1 (by nlinarith)))
      exact ((Nat.cast_le (α := ℝ)).mpr hc).trans_eq
        (by rw [pow_nat_eq_exp_mul_log hN1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat])
    have hΔk : (2 : ℝ) ≤ (Δ : ℝ) * (k_j : ℝ) := by exact_mod_cast (show 2 ≤ Δ * k_j by nlinarith)
    calc ∑ E ∈ (Tuples j k_j u).biUnion (fun P ↦ BadTup j k_j P.1 P.2),
          Finset.bernoulliWeight p ground E
        ≤ (#(Tuples j k_j u) : ℝ) * Real.exp (-6 * (Δ : ℝ) * (k_j : ℝ) * Real.log (N : ℝ)) :=
          ((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp₁ ground _ _).trans
            (sum_le_sum hP_bound)).trans_eq (by rw [sum_const, nsmul_eq_mul])
      _ ≤ Real.exp (2 * (Δ : ℝ) * (k_j : ℝ) * Real.log (N : ℝ)) *
            Real.exp (-6 * (Δ : ℝ) * (k_j : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_tup (Real.exp_pos _).le
      _ ≤ Real.exp (-8 * Real.log (N : ℝ)) :=
          (Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith))
  have hcard_Idx : (#Idx : ℝ) ≤ Real.exp (3 * Real.log (N : ℝ)) := by
    have hc : #Idx ≤ N ^ 3 :=
      (card_filter_le _ _).trans_eq (by
        rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
        ring)
    exact ((Nat.cast_le (α := ℝ)).mpr hc).trans_eq
      (by rw [pow_nat_eq_exp_mul_log hN1 3, Nat.cast_ofNat])
  calc ∑ E ∈ ground.powerset.filter
        (fun E ↦ ¬ (edgeSampleGraph E).HasDisjointTupleExpansion Δ n p),
        Finset.bernoulliWeight p ground E
      ≤ (#Idx : ℝ) * Real.exp (-8 * Real.log (N : ℝ)) :=
        (((sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦
          Finset.bernoulliWeight_nonneg hp₀.le hp₁ ground _).trans
            (PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp₁ ground _ _)).trans
              (sum_le_sum ht_bound)).trans_eq (by rw [sum_const, nsmul_eq_mul])
    _ ≤ Real.exp (3 * Real.log (N : ℝ)) * Real.exp (-8 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_Idx (Real.exp_pos _).le
    _ = Real.exp (-5 * Real.log (N : ℝ)) := by
        rw [← Real.exp_add, show 3 * Real.log (N : ℝ) + -8 * Real.log (N : ℝ) =
          -5 * Real.log (N : ℝ) by ring]
    _ ≤ Real.exp (-Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN_pos]
    _ < 1 / 8 := by
        have h18 : (18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        rw [inv_lt_comm₀ hN_pos (by norm_num)]
        linarith

end FirstThreeEvents

/-! ### 3. Parameter Cascade, Scale Separation, and Main Host Existence Theorem -/

section MainHostExistence

private def finFoldMin : ∀ {T : ℕ}, ℝ → (Fin T → ℝ) → ℝ
  | 0, init, _ => init
  | _ + 1, init, f => min (f 0) (finFoldMin init (fun i ↦ f i.succ))

private lemma finFoldMin_pos : ∀ {T : ℕ} {init : ℝ} {f : Fin T → ℝ},
    0 < init → (∀ t, 0 < f t) → 0 < finFoldMin init f
  | 0, _, _, hinit, _ => hinit
  | _ + 1, _, _, hinit, hf => lt_min (hf 0) (finFoldMin_pos hinit (fun i ↦ hf i.succ))

private lemma finFoldMin_le_init : ∀ {T : ℕ} (init : ℝ) (f : Fin T → ℝ), finFoldMin init f ≤ init
  | 0, _, _ => le_rfl
  | _ + 1, init, f => (min_le_right _ _).trans (finFoldMin_le_init init (fun i ↦ f i.succ))

private lemma finFoldMin_le_apply : ∀ {T : ℕ} (init : ℝ) (f : Fin T → ℝ) (t : Fin T),
    finFoldMin init f ≤ f t
  | 0, _, _, t => Fin.elim0 t
  | _ + 1, init, f, t => Fin.cases (min_le_left _ _)
      (fun i ↦ (min_le_right _ _).trans (finFoldMin_le_apply init (fun j ↦ f j.succ) i)) t

private def finFoldMax : ∀ {T : ℕ}, ℝ → (Fin T → ℝ) → ℝ
  | 0, init, _ => init
  | _ + 1, init, f => max (f 0) (finFoldMax init (fun i ↦ f i.succ))

private lemma le_finFoldMax_apply : ∀ {T : ℕ} (init : ℝ) (f : Fin T → ℝ) (t : Fin T),
    f t ≤ finFoldMax init f
  | 0, _, _, t => Fin.elim0 t
  | _ + 1, init, f, t => Fin.cases (le_max_left _ _)
      (fun i ↦ (le_finFoldMax_apply init (fun j ↦ f j.succ) i).trans (le_max_right _ _)) t

private lemma isUniformFrom_mono_eta {N s_min : ℕ} {F : SimpleGraph (Fin N)} [DecidableRel F.Adj]
    {η₁ η₂ p : ℝ} (h : PaperLib.SimpleGraph.IsUniformFrom F η₁ p s_min)
    (hη : η₁ ≤ η₂) (hp : 0 ≤ p) :
    PaperLib.SimpleGraph.IsUniformFrom F η₂ p s_min :=
  PaperLib.SimpleGraph.isUniformFrom_iff.mpr fun X Y hd hX hY ↦
    ⟨(mul_le_mul_of_nonneg_right (by linarith) hp).trans
        (PaperLib.SimpleGraph.isUniformFrom_iff.mp h X Y hd hX hY).1,
      (PaperLib.SimpleGraph.isUniformFrom_iff.mp h X Y hd hX hY).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) hp)⟩

private lemma hasOneSidedInheritanceAt_mono_eps {N s_sub s_large : ℕ} {F : SimpleGraph (Fin N)}
    {ε₁' ε₂ d₀ ε₁ d' β_z p : ℝ} (h : F.HasOneSidedInheritanceAt ε₂ d₀ ε₁ d' β_z p s_sub s_large)
    (hle : ε₁' ≤ ε₂) : F.HasOneSidedInheritanceAt ε₁' d₀ ε₁ d' β_z p s_sub s_large :=
  fun G _ hGF Z A B hdZA hdZB hdAB hcZ hcA hcB hreg hd ↦
    h G hGF Z A B hdZA hdZB hdAB hcZ hcA hcB (hreg.mono_eps hle) hd

private lemma hasTwoSidedInheritanceAt_mono_eps {N s_large : ℕ} {F : SimpleGraph (Fin N)}
    {ε₁' ε₂ d₀ ε₁ d' β_z p : ℝ} (h : F.HasTwoSidedInheritanceAt ε₂ d₀ ε₁ d' β_z p s_large)
    (hle : ε₁' ≤ ε₂) : F.HasTwoSidedInheritanceAt ε₁' d₀ ε₁ d' β_z p s_large :=
  fun G _ hGF Z A B hdZA hdZB hdAB hcZ hcA hcB hreg hd ↦
    h G hGF Z A B hdZA hdZB hdAB hcZ hcA hcB (hreg.mono_eps hle) hd

private abbrev OrcBound (η_small p d_in ε_in ε_out M β : ℝ) (N s_min : ℕ) : Prop :=
  ∀ (F G : SimpleGraph (Fin N)) [DecidableRel F.Adj] [DecidableRel G.Adj],
    G ≤ F → PaperLib.SimpleGraph.IsUniformFrom F η_small p s_min →
    ∀ {U W : Finset (Fin N)}, Disjoint U W →
      G.IsSparseRegular ε_in p U W → d_in ≤ G.sparseDensity p U W →
      2 * (s_min : ℝ) ≤ ε_in * (#W : ℝ) →
      ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_in * (q : ℝ) → M ≤ p * (q : ℝ) →
        (#((U.powersetCard q).filter fun Q ↦
            ¬ (G.IsSparseRegular ε_out p Q W ∧ d_in - ε_out ≤ G.sparseDensity p Q W)) : ℝ) ≤
          β ^ q * ((#U).choose q : ℝ)

private abbrev OrcGood (η_small p d_in ε_in γ_out d₀ M β : ℝ) (N s_min : ℕ) : Prop :=
  ∀ (F G : SimpleGraph (Fin N)) [DecidableRel F.Adj] [DecidableRel G.Adj],
    G ≤ F → PaperLib.SimpleGraph.IsUniformFrom F η_small p s_min →
    ∀ {U W : Finset (Fin N)}, Disjoint U W →
      G.IsSparseRegular ε_in p U W → d_in ≤ G.sparseDensity p U W →
      2 * (s_min : ℝ) ≤ ε_in * (#W : ℝ) →
      ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_in * (q : ℝ) → M ≤ p * (q : ℝ) →
        (#((U.powersetCard q).filter fun Q ↦
            ¬ PaperLib.SimpleGraph.IsGoodSparsePair G γ_out d₀ p Q W) : ℝ) ≤
          β ^ q * ((#U).choose q : ℝ)

private lemma orcGood_of_orcBound {η_small p d_in d_lo ε_in ε_out γ_out d₀ M β : ℝ} {N s_min : ℕ}
    (h : OrcBound η_small p d_in ε_in ε_out M β N s_min)
    (hd : d_in ≤ d_lo) (hε : ε_out ≤ γ_out) (hd_out : d₀ - γ_out ≤ d_in - ε_out) :
    OrcGood η_small p d_lo ε_in γ_out d₀ M β N s_min := by
  intro F G _ _ hGF hunif U W hdUW hreg hd_uw hW q hq1 h2q hq_s hM'
  refine le_trans ?_ (h F G hGF hunif hdUW hreg (hd.trans hd_uw) hW hq1 h2q hq_s hM')
  refine (Nat.cast_le (α := ℝ)).mpr (card_le_card fun Q hQ ↦ ?_)
  rw [mem_filter] at hQ ⊢
  exact ⟨hQ.1, fun hg ↦ hQ.2
    (PaperLib.SimpleGraph.isGoodSparsePair_iff.mpr ⟨hg.1.mono_eps hε, hd_out.trans hg.2⟩)⟩

private lemma upgrade_oracle
    (hBadOneSided : ∀ {d₀ ε₁ β : ℝ}, 0 < d₀ → 0 < ε₁ → ε₁ ≤ 1 → 0 < β →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ / 4 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ M_px : ℝ, 1 ≤ M_px ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
          G ≤ F → ∀ {s_min : ℕ}, 1 ≤ s_min → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
            (∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
              (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p) →
            ∀ {A B : Finset V}, Disjoint A B →
              G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
              2 * (s_min : ℝ) ≤ ε * (#B : ℝ) → ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #A →
                2 * (s_min : ℝ) ≤ ε * (q : ℝ) → M_px ≤ p * (q : ℝ) →
                (#((A.powersetCard q).filter fun Q ↦
                    ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) : ℝ) ≤
                  β ^ q * ((#A).choose q : ℝ))
    {d_in ε_out β : ℝ} (hd_in : 0 < d_in) (hε_out : 0 < ε_out) (hε_le : ε_out ≤ 1) (hβ : 0 < β) :
    ∃ (ε η M : ℝ), 0 < ε ∧ ε ≤ ε_out / 4 ∧ 0 < η ∧ η ≤ 1 / 8 ∧ 1 ≤ M ∧
      ∀ {N s_min : ℕ}, 1 ≤ s_min → ∀ {η_small M' p : ℝ}, 0 < p → p ≤ 1 →
        η_small ≤ η → M ≤ M' → OrcBound η_small p d_in ε ε_out M' β N s_min := by
  obtain ⟨ε, hε₀, hε₁, η, hη₀, hη₁, M, hM, horc⟩ := hBadOneSided hd_in hε_out hε_le hβ
  refine ⟨ε, η, M, hε₀, hε₁, hη₀, hη₁, hM, ?_⟩
  intro N s_min hs_min η_small M' p hp₀ hp₁ hη_le hM_le F G _ _ hGF hunif _ _ hdUW hreg hd hW _
    hq1 h2q hq_s hM'
  exact horc F G hGF hs_min hp₀ hp₁
    (PaperLib.SimpleGraph.isUniformFrom_iff.mp (isUniformFrom_mono_eta hunif hη_le hp₀.le))
    hdUW hreg hd hW hq1 h2q hq_s (hM_le.trans hM')

private abbrev UpOracle : Prop :=
  ∀ {d_in ε_out β : ℝ}, 0 < d_in → 0 < ε_out → ε_out ≤ 1 → 0 < β →
    ∃ (ε η M : ℝ), 0 < ε ∧ ε ≤ ε_out / 4 ∧ 0 < η ∧ η ≤ 1 / 8 ∧ 1 ≤ M ∧
      ∀ {N s_min : ℕ}, 1 ≤ s_min → ∀ {η_small M' p : ℝ}, 0 < p → p ≤ 1 →
        η_small ≤ η → M ≤ M' → OrcBound η_small p d_in ε ε_out M' β N s_min

private def CascadeAt (_hUp : UpOracle) (d₀ ε₁ β_t ε_req : ℝ) : Prop :=
  ∃ (ε_o4 ε_o3 ε_t4 ε_t3 ε_t2 ε_t1 η_t M_t : ℝ),
    (0 < ε_req ∧ ε_req ≤ ε₁ / 4) ∧ ε_req ≤ ε_o4 ∧ ε_req ≤ ε_t4 ∧
    0 < ε_o4 ∧ 0 < ε_o3 ∧ ε_o4 ≤ ε_o3 ∧ ε_o3 ≤ min ε₁ (d₀ / 2) / 16 ∧
    0 < ε_t4 ∧ 0 < ε_t3 ∧ 0 < ε_t2 ∧ 0 < ε_t1 ∧
    ε_t4 ≤ ε_t3 ∧ ε_t3 ≤ ε_t2 ∧ ε_t2 ≤ ε_t1 ∧ ε_t1 ≤ min ε₁ (d₀ / 2) / 16 ∧
    0 < η_t ∧ η_t ≤ 1 / 8 ∧ 1 ≤ M_t ∧
    ∀ {N s_min : ℕ}, 1 ≤ s_min → ∀ {η_small p : ℝ}, 0 < p → p ≤ 1 → η_small ≤ η_t →
      OrcBound η_small p d₀ ε_o4 ε_o3 M_t (1 / 8) N s_min ∧
      OrcGood η_small p (d₀ - ε_o3) ε_o3 (min ε₁ (d₀ / 2) / 2) d₀ M_t β_t N s_min ∧
      OrcBound η_small p d₀ ε_t4 ε_t3 M_t (1 / 8) N s_min ∧
      OrcBound η_small p (d₀ - min ε₁ (d₀ / 2) / 16) ε_t3 ε_t2 M_t (1 / 8) N s_min ∧
      OrcBound η_small p (d₀ - 2 * (min ε₁ (d₀ / 2) / 16)) ε_t2 ε_t1 M_t β_t N s_min ∧
      OrcGood η_small p (d₀ - 3 * (min ε₁ (d₀ / 2) / 16))
        ε_t1 (min ε₁ (d₀ / 2) / 4) d₀ M_t β_t N s_min

private lemma exists_level_cascade (hUp : UpOracle)
    {d₀ ε₁ β_t : ℝ} (hd₀ : 0 < d₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hβ_t : 0 < β_t) :
    ∃ ε_req : ℝ, CascadeAt hUp d₀ ε₁ β_t ε_req := by
  let γ : ℝ := min ε₁ (d₀ / 2)
  have hγ₀ : 0 < γ := lt_min hε₁ (half_pos hd₀)
  have hγ_le_ε₁ : γ ≤ ε₁ := min_le_left _ _
  have hγ_le_d : γ ≤ d₀ / 2 := min_le_right _ _
  have hγ1 : γ ≤ 1 := hγ_le_ε₁.trans hε₁_le
  obtain ⟨ε_o3, η_o3, M_o3, hεo3_0, hεo3_1, hηo3_0, hηo3_1, hMo3, ho3⟩ :=
    hUp (d_in := d₀ - γ / 16) (ε_out := γ / 4) (by linarith) (by linarith) (by linarith) hβ_t
  obtain ⟨ε_o4, η_o4, M_o4, hεo4_0, hεo4_1, hηo4_0, _hηo4_1, _hMo4, ho4⟩ :=
    hUp (d_in := d₀) (ε_out := ε_o3) hd₀ hεo3_0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨ε_t1, η_t1, M_t1, hεt1_0, hεt1_1, hηt1_0, _hηt1_1, _hMt1, ht1⟩ :=
    hUp (d_in := d₀ - 3 * (γ / 16)) (ε_out := γ / 16)
      (by linarith) (by linarith) (by linarith) hβ_t
  obtain ⟨ε_t2, η_t2, M_t2, hεt2_0, hεt2_1, hηt2_0, _hηt2_1, _hMt2, ht2⟩ :=
    hUp (d_in := d₀ - 2 * (γ / 16)) (ε_out := ε_t1) (by linarith) hεt1_0 (by linarith) hβ_t
  obtain ⟨ε_t3, η_t3, M_t3, hεt3_0, hεt3_1, hηt3_0, _hηt3_1, _hMt3, ht3⟩ :=
    hUp (d_in := d₀ - γ / 16) (ε_out := ε_t2)
      (by linarith) hεt2_0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨ε_t4, η_t4, M_t4, hεt4_0, hεt4_1, hηt4_0, _hηt4_1, _hMt4, ht4⟩ :=
    hUp (d_in := d₀) (ε_out := ε_t3) hd₀ hεt3_0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 8)
  let η_t := min (min η_o3 η_o4) (min (min η_t1 η_t2) (min η_t3 η_t4))
  let M_t := max (max M_o3 M_o4) (max (max M_t1 M_t2) (max M_t3 M_t4))
  have hη_o3 : η_t ≤ η_o3 := (min_le_left _ _).trans (min_le_left _ _)
  have hM_o3 : M_o3 ≤ M_t := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨min ε_o4 ε_t4, ε_o4, ε_o3, ε_t4, ε_t3, ε_t2, ε_t1, η_t, M_t,
    ⟨lt_min hεo4_0 hεt4_0, (min_le_left _ _).trans (by linarith)⟩,
    min_le_left _ _, min_le_right _ _, hεo4_0, hεo3_0, by linarith, by linarith,
    hεt4_0, hεt3_0, hεt2_0, hεt1_0, by linarith, by linarith, by linarith, by linarith,
    lt_min (lt_min hηo3_0 hηo4_0) (lt_min (lt_min hηt1_0 hηt2_0) (lt_min hηt3_0 hηt4_0)),
    hη_o3.trans hηo3_1, hMo3.trans hM_o3, ?_⟩
  intro N s_min hs_min η_small p hp₀ hp₁ hη_sm
  exact ⟨ho4 hs_min hp₀ hp₁ (hη_sm.trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((le_max_right _ _).trans (le_max_left _ _)),
    orcGood_of_orcBound (ho3 hs_min hp₀ hp₁ (hη_sm.trans hη_o3) hM_o3)
      (by linarith) (by linarith) (by linarith), ht4 hs_min hp₀ hp₁
      (hη_sm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ht3 hs_min hp₀ hp₁
      (hη_sm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ht2 hs_min hp₀ hp₁
      (hη_sm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
    orcGood_of_orcBound (ht1 hs_min hp₀ hp₁
      (hη_sm.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      le_rfl (by linarith) (by linarith)⟩

private lemma exists_chain_cascade (hUp : UpOracle)
    {β_t ε_cap : ℝ} (hβ_t : 0 < β_t) (hε_cap : 0 < ε_cap) (hε_cap_le : ε_cap ≤ 1) :
    ∀ (T : ℕ) {d_seq : Fin (T + 1) → ℝ}, (∀ s, 0 < d_seq s) →
      ∃ ε_seq : Fin (T + 1) → ℝ, (∀ s, 0 < ε_seq s ∧ ε_seq s ≤ ε_cap) ∧
        ∀ t : Fin T, CascadeAt hUp (d_seq t.castSucc) (ε_seq t.succ) β_t (ε_seq t.castSucc)
  | 0, _, _ => ⟨fun _ ↦ ε_cap, fun _ ↦ ⟨hε_cap, le_rfl⟩, fun t ↦ Fin.elim0 t⟩
  | T + 1, d_seq, hd => by
    obtain ⟨ε_tl, hε_tl, htl⟩ := exists_chain_cascade hUp hβ_t hε_cap hε_cap_le T
      (d_seq := fun s ↦ d_seq s.succ) (fun s ↦ hd s.succ)
    obtain ⟨ε₀, ε_o4, ε_o3, ε_t4, ε_t3, ε_t2, ε_t1, η_t, M_t, h0⟩ :=
      exists_level_cascade hUp (hd 0) (hε_tl 0).1 ((hε_tl 0).2.trans hε_cap_le) hβ_t
    have hε₀_cap : ε₀ ≤ ε_cap :=
      h0.1.2.trans ((by linarith [(hε_tl 0).1] : ε_tl 0 / 4 ≤ ε_tl 0).trans (hε_tl 0).2)
    refine ⟨Fin.cons ε₀ ε_tl, Fin.cases ⟨h0.1.1, hε₀_cap⟩ hε_tl, Fin.cases ?_ (fun t ↦ ?_)⟩
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using
        ⟨ε_o4, ε_o3, ε_t4, ε_t3, ε_t2, ε_t1, η_t, M_t, h0⟩
    · simpa only [Fin.castSucc_succ, Fin.cons_succ] using htl t

private lemma beta_rates_le {β_z d' : ℝ} (hβ_z : 0 < β_z) (hd' : 0 < d') (hd'_le : d' ≤ 1) :
    ∃ β_t : ℝ, 0 < β_t ∧ β_t * (Real.exp 1 / d') ≤ Real.exp (-80 / (β_z * d')) ∧
      β_t * (2 * Real.exp 1 / d') ^ (1 + ⌈64 / d'⌉₊) ≤ Real.exp (-1200 / (β_z * d')) := by
  let E2 : ℝ := 2 * Real.exp 1 / d'
  let β_t : ℝ := Real.exp (-1200 / (β_z * d')) / E2 ^ (1 + ⌈64 / d'⌉₊)
  have hE2_pos : 0 < E2 := div_pos (by positivity) hd'
  have hβ_pos : 0 < β_t := div_pos (Real.exp_pos _) (pow_pos hE2_pos _)
  have htwo : β_t * E2 ^ (1 + ⌈64 / d'⌉₊) = Real.exp (-1200 / (β_z * d')) :=
    div_mul_cancel₀ _ (pow_ne_zero _ hE2_pos.ne')
  have hE2_ge_e : Real.exp 1 / d' ≤ E2 :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos 1]) hd'.le
  have hE2_ge1 : 1 ≤ E2 := (one_le_div hd').mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact ⟨β_t, hβ_pos, (mul_le_mul_of_nonneg_left
    (hE2_ge_e.trans (le_self_pow₀ hE2_ge1 (Nat.add_comm 1 _ ▸ Nat.succ_ne_zero _)))
    hβ_pos.le).trans (htwo.trans_le (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))), htwo.le⟩

private lemma pow_delta_and_p_le {Δ K_mult n : ℕ} (hΔ : 2 ≤ Δ) (hK : 2 ≤ K_mult)
    (hn18 : 18 ≤ n) (hnK : K_mult ≤ n) {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (hn_p : 4 * (8 * C₁) ^ (2 * Δ) ≤ (n : ℝ)) :
    let N := K_mult * n
    let p := C₁ * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (Δ : ℝ))
    18 ≤ N ∧ 1 ≤ Real.log (n : ℝ) ∧ 1 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) ∧ 0 < p ∧ p ≤ 1 / 8 ∧
      p ^ Δ * (n : ℝ) = C₁ ^ Δ * Real.log (n : ℝ) ∧ 2 * p * (N : ℝ) ^ 2 =
        2 * (K_mult : ℝ) ^ 2 * C₁ *
          (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
  intro N p
  have hN18 : 18 ≤ N := hn18.trans (Nat.le_mul_of_pos_left n (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n_ge1 : 1 ≤ Real.log (n : ℝ) := by
    linarith [four_thirds_le_log_four,
      Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 4 ≤ n))]
  have hlog_N_ge1 : 1 ≤ Real.log (N : ℝ) := by
    linarith [four_thirds_le_log_four,
      Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 4 ≤ N))]
  have hlog_N_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log hN_pos (show (N : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) by
      rw [sq, ← Nat.cast_mul]
      exact_mod_cast Nat.mul_le_mul_right n hnK)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  have hq_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos (by linarith) hn_pos
  have hp_pos : 0 < p := mul_pos (by positivity) (Real.rpow_pos_of_pos hq_pos _)
  have hp_le : p ≤ 1 / 8 := by
    let s := (n : ℝ) ^ (1 / 2 : ℝ)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hn_pos _
    have hs_sq : s * s = (n : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hlog_le : Real.log (n : ℝ) ≤ 2 * s := by
      linarith [Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)]
    have hq_le_2s : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / s := by
      nth_rw 2 [← hs_sq]
      exact (div_le_div_of_nonneg_right hlog_le (by positivity)).trans_eq
        (mul_div_mul_right 2 s hs_pos.ne')
    let r := (1 / (8 * C₁)) ^ Δ
    have hr_pos : 0 < r := by positivity
    have h2s_le_r : 2 / s ≤ r := by
      have hsq : (2 / s) ^ 2 ≤ r ^ 2 := by
        rw [div_pow, sq s, hs_sq, show (2 : ℝ) ^ 2 = 4 by norm_num,
          show r ^ 2 = 1 / (8 * C₁) ^ (2 * Δ) by
            dsimp only [r]
            rw [← pow_mul, Nat.mul_comm Δ 2, one_div_pow],
          div_le_div_iff₀ hn_pos (by positivity), one_mul]
        exact hn_p
      by_contra! hlt
      nlinarith
    have hrpow : (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (Δ : ℝ)) ≤ 1 / (8 * C₁) :=
      (Real.rpow_le_rpow hq_pos.le (hq_le_2s.trans h2s_le_r) (by positivity)).trans_eq (by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hΔ_pos.ne', Real.rpow_one])
    exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by field_simp)
  have hp_pow : p ^ Δ * (n : ℝ) = C₁ ^ Δ * Real.log (n : ℝ) := by
    dsimp only [p]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) Δ, ← Real.rpow_mul hq_pos.le,
      one_div_mul_cancel hΔ_pos.ne', Real.rpow_one, mul_assoc, div_mul_cancel₀ _ hn_pos.ne']
  have hed_eq : 2 * p * (N : ℝ) ^ 2 = 2 * (K_mult : ℝ) ^ 2 * C₁ *
      (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by
    dsimp only [p, N]
    rw [Nat.cast_mul, Real.div_rpow (by linarith) hn_pos.le,
      show (2 : ℝ) - 1 / (Δ : ℝ) = ((2 : ℕ) : ℝ) - 1 / (Δ : ℝ) by norm_num,
      Real.rpow_sub hn_pos, Real.rpow_natCast,
      div_eq_mul_inv ((Real.log (n : ℝ)) ^ _), div_eq_mul_inv ((n : ℝ) ^ 2)]
    ring
  exact ⟨hN18, hlog_n_ge1, hlog_N_ge1, hlog_N_le, hp_pos, hp_le, hp_pow, hed_eq⟩

private lemma scale_lower_bounds {Δ n N : ℕ} (hΔ : 2 ≤ Δ) {p C₁ α_min α_sub α_large : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 8) (hC₁ : 1 ≤ C₁)
    (hlog_n1 : 1 ≤ Real.log (n : ℝ)) (hlog_N1 : 1 ≤ Real.log (N : ℝ))
    (hlog_N_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ))
    (hp_pow : p ^ Δ * (n : ℝ) = C₁ ^ Δ * Real.log (n : ℝ))
    (hα_min : 0 < α_min) (hα_min1 : α_min ≤ 1) (hα_sub : 0 < α_sub) (hα_large : 0 < α_large)
    (hC₁_α : 4 / min α_min (min α_sub α_large) ≤ C₁) :
    let Base := p ^ (Δ - 1) * (n : ℝ)
    let s_min := ⌊α_min * p ^ (Δ - 1) * (n : ℝ)⌋₊
    let s_sub := ⌊α_sub * p ^ (Δ - 1) * (n : ℝ)⌋₊
    let s_large := ⌊α_large * p ^ (Δ - 2) * (n : ℝ)⌋₊
    let Q_log := min (α_min / 4) (min (α_sub / 4) (α_large / 4)) * C₁ * Real.log (N : ℝ)
    1 ≤ s_min ∧ 1 ≤ s_sub ∧ 1 ≤ s_large ∧ (s_min : ℝ) ≤ α_min * Base ∧
      (1 / 2) * α_sub * Base ≤ (s_sub : ℝ) ∧ (1 / 2) * α_large * Base ≤ p * (s_large : ℝ) ∧
      (1 / 2) * α_large * Base ≤ (s_large : ℝ) ∧ Q_log ≤ p ^ Δ * (n : ℝ) ∧
      Q_log ≤ p * (s_min : ℝ) ∧ Q_log ≤ (s_sub : ℝ) ∧ Q_log ≤ p * (s_sub : ℝ) ∧
      Q_log ≤ (s_large : ℝ) ∧ Q_log ≤ p * (s_large : ℝ) ∧ Q_log ≤ p ^ 2 * (s_large : ℝ) := by
  intro Base s_min s_sub s_large Q_log
  have hp1 : p ≤ 1 := by linarith
  have hBase_nn : 0 ≤ Base := by positivity
  have hpBase_eq : p * Base = C₁ ^ Δ * Real.log (n : ℝ) := by
    dsimp only [Base]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Δ), hp_pow]
  have hpBase_ge : C₁ * Real.log (n : ℝ) ≤ p * Base :=
    hpBase_eq ▸ mul_le_mul_of_nonneg_right (le_self_pow₀ hC₁ (by omega)) (by linarith)
  have hpBase_le : p * Base ≤ Base := mul_le_of_le_one_left hBase_nn hp1
  have hC₁_N : (1 / 2) * C₁ * Real.log (N : ℝ) ≤ p * Base :=
    (by nlinarith : (1 / 2) * C₁ * Real.log (N : ℝ) ≤ C₁ * Real.log (n : ℝ)).trans hpBase_ge
  let α_all := min α_min (min α_sub α_large)
  have hα_all_pos : 0 < α_all := lt_min hα_min (lt_min hα_sub hα_large)
  have h4_le : ∀ {α : ℝ}, α_all ≤ α → 4 ≤ α * Base := fun {α} hle ↦ by
    have h4c : 4 ≤ C₁ * α_all := (div_le_iff₀ hα_all_pos).mp hC₁_α
    have h1 : C₁ * α_all ≤ α * (C₁ * Real.log (n : ℝ)) :=
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans
        (le_mul_of_one_le_right (mul_nonneg (by positivity) (hα_all_pos.le.trans hle))
          hlog_n1)).trans_eq (by ring)
    exact h4c.trans (h1.trans (mul_le_mul_of_nonneg_left (hpBase_ge.trans hpBase_le)
      (hα_all_pos.le.trans hle)))
  have h4_min : 4 ≤ α_min * p ^ (Δ - 1) * (n : ℝ) :=
    (h4_le (min_le_left _ _)).trans_eq (mul_assoc _ _ _).symm
  have h4_sub : 4 ≤ α_sub * p ^ (Δ - 1) * (n : ℝ) :=
    (h4_le ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (mul_assoc _ _ _).symm
  have h4_large : 4 ≤ α_large * Base := h4_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmin_1 : 1 ≤ s_min := Nat.le_floor ((Nat.cast_one (R := ℝ)).trans_le (by linarith))
  have hssub_1 : 1 ≤ s_sub := Nat.le_floor ((Nat.cast_one (R := ℝ)).trans_le (by linarith))
  let X_L := α_large * p ^ (Δ - 2) * (n : ℝ)
  have hpXL : p * X_L = α_large * Base := by
    dsimp only [X_L, Base]
    have hpow : p * p ^ (Δ - 2) = p ^ (Δ - 1) := by
      rw [← pow_succ', show Δ - 2 + 1 = Δ - 1 by omega]
    linear_combination α_large * (n : ℝ) * hpow
  have h4_XL : 4 ≤ X_L := h4_large.trans (hpXL ▸ mul_le_of_le_one_left (by positivity) hp1)
  have hslarge_1 : 1 ≤ s_large := Nat.le_floor ((Nat.cast_one (R := ℝ)).trans_le (by linarith))
  have hsmin_le : (s_min : ℝ) ≤ α_min * Base :=
    (Nat.floor_le (by positivity)).trans_eq (mul_assoc _ _ _)
  have hsmin_ge : (1 / 2) * α_min * Base ≤ (s_min : ℝ) := by
    linarith [(Nat.sub_one_lt_floor (α_min * p ^ (Δ - 1) * (n : ℝ))).le,
      mul_assoc α_min (p ^ (Δ - 1)) (n : ℝ)]
  have hssub_ge : (1 / 2) * α_sub * Base ≤ (s_sub : ℝ) := by
    linarith [(Nat.sub_one_lt_floor (α_sub * p ^ (Δ - 1) * (n : ℝ))).le,
      mul_assoc α_sub (p ^ (Δ - 1)) (n : ℝ)]
  have hpslarge_ge : (1 / 2) * α_large * Base ≤ p * (s_large : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (Nat.sub_one_lt_floor X_L).le hp₀.le]
  have hslarge_ge : (1 / 2) * α_large * Base ≤ (s_large : ℝ) :=
    hpslarge_ge.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)
  let cs := min (α_min / 4) (min (α_sub / 4) (α_large / 4))
  have hcs_pos : 0 < cs := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcs_le_half : cs ≤ 1 / 2 := (min_le_left _ _).trans (by linarith)
  have hCN_nn : 0 ≤ C₁ * Real.log (N : ℝ) := mul_nonneg (by positivity) (by linarith)
  have hQ_eq : Q_log = cs * (C₁ * Real.log (N : ℝ)) := mul_assoc _ _ _
  have hQ_pBase : ∀ {α : ℝ}, cs ≤ α / 4 → Q_log ≤ (α / 2) * (p * Base) := fun {α} hcs ↦
    (hQ_eq.trans_le (mul_le_mul_of_nonneg_right hcs hCN_nn)).trans
      ((by ring : (α / 4) * (C₁ * Real.log (N : ℝ)) =
        (α / 2) * ((1 / 2) * C₁ * Real.log (N : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left hC₁_N (by linarith)))
  have hQ_pow : Q_log ≤ p ^ Δ * (n : ℝ) := by
    rw [hp_pow, ← hpBase_eq, hQ_eq]
    exact ((mul_le_mul_of_nonneg_right hcs_le_half hCN_nn).trans_eq (by ring)).trans hC₁_N
  have hQ_psmin : Q_log ≤ p * (s_min : ℝ) :=
    (hQ_pBase (min_le_left _ _)).trans ((by ring : (α_min / 2) * (p * Base) =
      p * ((1 / 2) * α_min * Base)).trans_le (mul_le_mul_of_nonneg_left hsmin_ge hp₀.le))
  have hQ_pssub : Q_log ≤ p * (s_sub : ℝ) :=
    (hQ_pBase ((min_le_right _ _).trans (min_le_left _ _))).trans
      ((by ring : (α_sub / 2) * (p * Base) = p * ((1 / 2) * α_sub * Base)).trans_le
        (mul_le_mul_of_nonneg_left hssub_ge hp₀.le))
  have hQ_ssub : Q_log ≤ (s_sub : ℝ) :=
    hQ_pssub.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)
  have hQ_p2slarge : Q_log ≤ p ^ 2 * (s_large : ℝ) :=
    (hQ_pBase ((min_le_right _ _).trans (min_le_right _ _))).trans
      ((by ring : (α_large / 2) * (p * Base) = p * ((1 / 2) * α_large * Base)).trans_le
        ((mul_le_mul_of_nonneg_left hpslarge_ge hp₀.le).trans_eq (by ring)))
  have hQ_pslarge : Q_log ≤ p * (s_large : ℝ) :=
    hQ_p2slarge.trans ((by ring : p ^ 2 * (s_large : ℝ) = p * (p * (s_large : ℝ))).trans_le
      (mul_le_of_le_one_left (by positivity) hp1))
  have hQ_slarge : Q_log ≤ (s_large : ℝ) :=
    hQ_pslarge.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp1)
  exact ⟨hsmin_1, hssub_1, hslarge_1, hsmin_le, hssub_ge, hpslarge_ge, hslarge_ge,
    hQ_pow, hQ_psmin, hQ_ssub, hQ_pssub, hQ_slarge, hQ_pslarge, hQ_p2slarge⟩

private lemma exp_neg_four_log_bounds {N : ℕ} (hN : 18 ≤ N) {X : ℝ}
    (hX : 4 * Real.log (N : ℝ) ≤ X) :
    2 * Real.exp (-X) < 1 / 8 ∧ (N : ℝ) * (2 * Real.exp (-X)) < 1 / 8 ∧
      (N : ℝ) * (8 * Real.exp (-X)) < 1 / 8 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have h18 : (18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp_le : Real.exp (-X) ≤ ((N : ℝ) ^ (4 : ℕ))⁻¹ :=
    (Real.exp_le_exp.mpr (show -X ≤ -(((4 : ℕ) : ℝ) * Real.log (N : ℝ)) by
      push_cast
      linarith)).trans_eq
      (by rw [Real.exp_neg, ← pow_nat_eq_exp_mul_log (by omega : 1 ≤ N) 4, Nat.cast_pow])
  have hmain : (N : ℝ) * (8 * Real.exp (-X)) < 1 / 8 := by
    have hle : (N : ℝ) * (8 * Real.exp (-X)) ≤ 8 * (N : ℝ) / (N : ℝ) ^ (4 : ℕ) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
        hN_pos.le).trans_eq (by ring)
    refine hle.trans_lt ((div_lt_iff₀ (pow_pos hN_pos 4)).mpr ?_)
    have h3 : (5832 : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) :=
      (by norm_num : (5832 : ℝ) = 18 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) h18 3)
    have h4 : (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ (3 : ℕ) * (N : ℝ) := by ring
    nlinarith
  have he_pos : 0 < Real.exp (-X) := Real.exp_pos (-X)
  exact ⟨(by nlinarith : 2 * Real.exp (-X) ≤ (N : ℝ) * (8 * Real.exp (-X))).trans_lt hmain,
    (by nlinarith : (N : ℝ) * (2 * Real.exp (-X)) ≤ (N : ℝ) * (8 * Real.exp (-X))).trans_lt hmain,
    hmain⟩

private lemma cap_prob_bounds {N T_lvl : ℕ} (hN : 18 ≤ N) (hNT : 16 * max 1 T_lvl + 1 ≤ N) :
    let prob_cap : ℝ := 1 / (16 * ((max 1 T_lvl : ℕ) : ℝ))
    (N : ℝ) ^ 2 * Real.exp (-20 * Real.log (N : ℝ)) < prob_cap ∧
      (T_lvl : ℝ) * prob_cap ≤ 1 / 16 := by
  intro prob_cap
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hexp_le : Real.exp (-20 * Real.log (N : ℝ)) ≤ ((N : ℝ) ^ (3 : ℕ))⁻¹ :=
    (Real.exp_le_exp.mpr (show -20 * Real.log (N : ℝ) ≤ -(((3 : ℕ) : ℝ) * Real.log (N : ℝ)) by
      push_cast
      linarith)).trans_eq
      (by rw [Real.exp_neg, ← pow_nat_eq_exp_mul_log hN1 3, Nat.cast_pow])
  have hm_pos : (0 : ℝ) < ((max 1 T_lvl : ℕ) : ℝ) := Nat.cast_pos.mpr (le_max_left 1 T_lvl)
  have hlt_N : 16 * ((max 1 T_lvl : ℕ) : ℝ) < (N : ℝ) := by
    linarith [show 16 * ((max 1 T_lvl : ℕ) : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast hNT]
  have hcap : (N : ℝ) ^ 2 * Real.exp (-20 * Real.log (N : ℝ)) < prob_cap :=
    ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by field_simp)).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) hlt_N)
  have hT_le : (T_lvl : ℝ) * prob_cap ≤ 1 / 16 := by
    dsimp only [prob_cap]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right 1 T_lvl))
      (by positivity)).trans_eq (by field_simp)
  exact ⟨hcap, hT_le⟩

private lemma smin_scale_le {s_min Base α_min c a b X : ℝ}
    (hBase : 0 ≤ Base) (hk : 0 ≤ c) (ha0 : 0 ≤ a)
    (hsmin : s_min ≤ α_min * Base) (hα : c * α_min ≤ (1 / 2) * a * b)
    (hX : (1 / 2) * b * Base ≤ X) : c * s_min ≤ a * X :=
  (((mul_le_mul_of_nonneg_left hsmin hk).trans_eq (mul_assoc _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_right hα hBase).trans_eq (by ring))).trans
    (mul_le_mul_of_nonneg_left hX ha0)

private lemma card_filter_dec {α : Type*} {s : Finset α} {P : α → Prop} {d₁ d₂ : DecidablePred P}
    {b : ℝ} (h : (#(@filter α P d₁ s) : ℝ) ≤ b) : (#(@filter α P d₂ s) : ℝ) ≤ b :=
  Subsingleton.elim d₁ d₂ ▸ h

private lemma sum_filter_lt_dec {α : Type*} {s : Finset α} {P : α → Prop} {d₁ d₂ : DecidablePred P}
    {f : α → ℝ} {b : ℝ} (h : ∑ x ∈ @filter α P d₁ s, f x < b) :
    ∑ x ∈ @filter α P d₂ s, f x < b := Subsingleton.elim d₁ d₂ ▸ h

/-- Existence of a sparse Erdős–Rényi host graph `F : SimpleGraph (Fin N)` (`N = K_mult * n`)
simultaneously achieving edge-count control, two-sided pair uniformity, disjoint-tuple expansion,
and one-sided and two-sided sparse regularity inheritance across all `T_lvl` parameter levels. -/
theorem exists_sparse_partition_host
    (hBadOneSided : ∀ {d₀ ε₁ β : ℝ}, 0 < d₀ → 0 < ε₁ → ε₁ ≤ 1 → 0 < β →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ / 4 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ ∃ M_px : ℝ, 1 ≤ M_px ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
          G ≤ F → ∀ {s_min : ℕ}, 1 ≤ s_min → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
            (∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
              (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p) →
            ∀ {A B : Finset V}, Disjoint A B →
              G.IsSparseRegular ε p A B → d₀ ≤ G.sparseDensity p A B →
              2 * (s_min : ℝ) ≤ ε * (#B : ℝ) →
              ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #A →
                2 * (s_min : ℝ) ≤ ε * (q : ℝ) → M_px ≤ p * (q : ℝ) →
                (#((A.powersetCard q).filter fun Q ↦
                    ¬ (G.IsSparseRegular ε₁ p Q B ∧ d₀ - ε₁ ≤ G.sparseDensity p Q B)) : ℝ) ≤
                  β ^ q * ((#A).choose q : ℝ))
    {Δ T_lvl : ℕ} (hΔ : 2 ≤ Δ) {d' β_z ε_cap : ℝ}
    (hd' : 0 < d') (hd'_le : d' ≤ 1) (hβ_z : 0 < β_z) (hβ_z_le : β_z ≤ 1)
    (hε_cap : 0 < ε_cap) (hε_cap_le : ε_cap ≤ 1)
    {d_seq : Fin (T_lvl + 1) → ℝ} (hd_seq : ∀ s, 0 < d_seq s) :
    ∃ ε_seq : Fin (T_lvl + 1) → ℝ, (∀ s, 0 < ε_seq s ∧ ε_seq s ≤ ε_cap) ∧
      ∀ {K_mult : ℕ}, 2 ≤ K_mult →
        ∀ {η_amb α_sub α_large : ℝ}, 0 < η_amb → η_amb ≤ 1 / 4 → 0 < α_sub → 0 < α_large →
          ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
            ∀ n : ℕ, N₀ ≤ n →
              let N := K_mult * n
              let p := C₁ * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (Δ : ℝ))
              let s_sub := ⌊α_sub * p ^ (Δ - 1) * (n : ℝ)⌋₊
              let s_large := ⌊α_large * p ^ (Δ - 2) * (n : ℝ)⌋₊
              0 < p ∧ p ≤ 1 / 8 ∧ 1 ≤ s_sub ∧ 1 ≤ s_large ∧
                ∃ F : SimpleGraph (Fin N),
                  (F.edgeSet.ncard : ℝ) ≤
                    2 * (K_mult : ℝ) ^ 2 * C₁ *
                      (n : ℝ) ^ ((2 : ℝ) - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) ∧
                  (∀ X Y : Finset (Fin N), Disjoint X Y →
                    η_amb * (N : ℝ) ≤ (#X : ℝ) → η_amb * (N : ℝ) ≤ (#Y : ℝ) →
                    (1 - η_amb) * p ≤ (F.edgeDensity X Y : ℝ) ∧
                      (F.edgeDensity X Y : ℝ) ≤ (1 + η_amb) * p) ∧
                  F.HasDisjointTupleExpansion Δ n p ∧
                  (∀ t : Fin T_lvl,
                    F.HasOneSidedInheritanceAt (ε_seq t.castSucc) (d_seq t.castSucc) (ε_seq t.succ)
                      d' β_z p s_sub s_large ∧
                    F.HasTwoSidedInheritanceAt (ε_seq t.castSucc) (d_seq t.castSucc) (ε_seq t.succ)
                      d' β_z p s_large) := by
  obtain ⟨β_t, hβ_t, hβ_rate1, hβ_rate2⟩ := beta_rates_le hβ_z hd' hd'_le
  obtain ⟨ε_seq, hε_seq, hchain⟩ := exists_chain_cascade (upgrade_oracle @hBadOneSided)
    hβ_t hε_cap hε_cap_le T_lvl hd_seq
  refine ⟨ε_seq, hε_seq, fun {K_mult} hK {η_amb α_sub α_large} hη hη_le hα_sub hα_large ↦ ?_⟩
  let d_lvl : Fin T_lvl → ℝ := fun t ↦ d_seq t.castSucc
  let ε_next : Fin T_lvl → ℝ := fun t ↦ ε_seq t.succ
  let ε_req : Fin T_lvl → ℝ := fun t ↦ ε_seq t.castSucc
  have hd_lvl : ∀ t, 0 < d_lvl t := fun t ↦ hd_seq t.castSucc
  have hε_next : ∀ t, 0 < ε_next t ∧ ε_next t ≤ 1 :=
    fun t ↦ ⟨(hε_seq t.succ).1, (hε_seq t.succ).2.trans hε_cap_le⟩
  choose ε_o4 ε_o3 ε_t4 ε_t3 ε_t2 ε_t1 η_lvl M_lvl hcas using hchain
  obtain ⟨η_small, hη_sm_pos, hη_sm_amb, hη_sm_t⟩ :
      ∃ x, 0 < x ∧ x ≤ η_amb ∧ ∀ t, x ≤ η_lvl t :=
    ⟨finFoldMin η_amb η_lvl, finFoldMin_pos hη fun t ↦ (hcas t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      finFoldMin_le_init _ _, finFoldMin_le_apply _ _⟩
  have hη_sm_le : η_small ≤ 1 / 4 := hη_sm_amb.trans hη_le
  obtain ⟨M_max, hM_le⟩ : ∃ x, ∀ t, M_lvl t ≤ x :=
    ⟨finFoldMax 1 M_lvl, le_finFoldMax_apply 1 M_lvl⟩
  let γ_fn : Fin T_lvl → ℝ := fun t ↦ min (ε_next t) (d_lvl t / 2)
  have hγ_pos : ∀ t, 0 < γ_fn t := fun t ↦ lt_min (hε_next t).1 (half_pos (hd_lvl t))
  obtain ⟨γ_min, hγ_min_pos, hγ_min_le1, hγ_le⟩ : ∃ x, 0 < x ∧ x ≤ 1 ∧ ∀ t, x ≤ γ_fn t :=
    ⟨finFoldMin 1 γ_fn, finFoldMin_pos zero_lt_one hγ_pos,
      finFoldMin_le_init 1 γ_fn, finFoldMin_le_apply 1 γ_fn⟩
  obtain ⟨ε_req_min, hε_req_min_pos, hreq_le⟩ : ∃ x, 0 < x ∧ ∀ t, x ≤ ε_req t :=
    ⟨finFoldMin 1 ε_req, finFoldMin_pos zero_lt_one (fun t ↦ (hcas t).1.1),
      finFoldMin_le_apply 1 ε_req⟩
  let ε_mid_fn : Fin T_lvl → ℝ := fun t ↦ min (ε_o3 t) (ε_t2 t)
  obtain ⟨ε_mid_min, hε_mid_pos, hmid_le⟩ : ∃ x, 0 < x ∧ ∀ t, x ≤ ε_mid_fn t :=
    ⟨finFoldMin 1 ε_mid_fn, finFoldMin_pos zero_lt_one
      (fun t ↦ lt_min (hcas t).2.2.2.2.1 (hcas t).2.2.2.2.2.2.2.2.2.1),
      finFoldMin_le_apply 1 ε_mid_fn⟩
  obtain ⟨α_min, hα_min_pos, hα_min_amb, hα_c0, hα_c1, hα_c2, hα_c3, hα_c4, hα_c5⟩ :
      ∃ α : ℝ, 0 < α ∧ α ≤ η_amb ∧ α ≤ (β_z * min α_sub α_large) / 8 ∧
        α ≤ (ε_req_min * min α_sub α_large) / 4 ∧ α ≤ (γ_min ^ 2 * α_sub) / (256 : ℝ) ∧
        α ≤ ((γ_min / 2) ^ 2 * d' * α_large) / (256 : ℝ) ∧
        α ≤ (γ_min * d' * α_large) / 8 ∧ α ≤ (ε_mid_min * d' * α_large) / 8 := by
    let α_m := min α_sub α_large
    have hα_m_pos : 0 < α_m := lt_min hα_sub hα_large
    let α_lo := min ((γ_min ^ 2 * α_sub) / (256 : ℝ))
      (min (((γ_min / 2) ^ 2 * d' * α_large) / (256 : ℝ))
        (min ((γ_min * d' * α_large) / 8) ((ε_mid_min * d' * α_large) / 8)))
    have hα_lo_pos : 0 < α_lo :=
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    let α := min η_amb (min ((β_z * α_m) / 8) (min ((ε_req_min * α_m) / 4) α_lo))
    have hlo : α ≤ α_lo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨α, lt_min hη (lt_min (by positivity) (lt_min (by positivity) hα_lo_pos)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      hlo.trans (min_le_left _ _), hlo.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hlo.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hlo.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hα_min1 : α_min ≤ 1 := hα_min_amb.trans (hη_le.trans (by norm_num))
  obtain ⟨c_scale, hc_scale_pos, hc_scale_def⟩ :
      ∃ x, 0 < x ∧ x = min (α_min / 4) (min (α_sub / 4) (α_large / 4)) :=
    ⟨_, lt_min (by positivity) (lt_min (by positivity) (by positivity)), rfl⟩
  obtain ⟨c_exp, hc_exp_pos, hc_exp_def⟩ : ∃ x, 0 < x ∧ x = γ_min ^ 3 * d' / (524288 : ℝ) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C₁, hC₁_1, hC₁_α, hC₁_unif, hC₁_M, hC₁_exp⟩ :
      ∃ C : ℝ, 1 ≤ C ∧ 4 / min α_min (min α_sub α_large) ≤ C ∧
        40 / (η_small ^ 2 * c_scale) ≤ C ∧ 2 * M_max / (d' * c_scale) ≤ C ∧
        4 / (c_exp * c_scale) ≤ C := by
    let C_hi := max (2 * M_max / (d' * c_scale)) (4 / (c_exp * c_scale))
    let C_unif := max (40 / (η_small ^ 2 * c_scale)) C_hi
    let C := max 1 (max (4 / min α_min (min α_sub α_large)) C_unif)
    have hhi : C_hi ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨C, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans hhi, (le_max_right _ _).trans hhi⟩
  obtain ⟨N₀, hN₀_2, hN₀⟩ : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n, N₀ ≤ n →
      18 ≤ n ∧ K_mult ≤ n ∧ Δ ≤ n ∧ 16 * max 1 T_lvl + 1 ≤ n ∧
      4 * (8 * C₁) ^ (2 * Δ) ≤ (n : ℝ) := by
    let N₀ := max 18 (max K_mult (max Δ (max (16 * max 1 T_lvl + 1) ⌈4 * (8 * C₁) ^ (2 * Δ)⌉₊)))
    refine ⟨N₀, (by omega : 2 ≤ 18).trans (le_max_left 18 _), fun n hn ↦ ?_⟩
    have hr := (le_max_right 18 _).trans hn
    have hr2 := (le_max_right Δ _).trans ((le_max_right K_mult _).trans hr)
    exact ⟨(le_max_left 18 _).trans hn, (le_max_left K_mult _).trans hr,
      ((le_max_left Δ _).trans (le_max_right K_mult _)).trans hr, (le_max_left _ _).trans hr2,
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hr2))⟩
  refine ⟨C₁, hC₁_1, N₀, hN₀_2, fun n hn ↦ ?_⟩
  intro N p s_sub s_large
  rcases hN₀ n hn with ⟨hn18, hnK, hnΔ, hnT, hn_p⟩
  clear hN₀ hn
  rcases pow_delta_and_p_le hΔ hK hn18 hnK hC₁_1 hn_p with
    ⟨hN18, hlog_n1, hlog_N1, hlog_N_le, hp₀, hp₁, hp_pow, hed_eq⟩
  have hp_le1 : p ≤ 1 := hp₁.trans (by norm_num)
  have hlog_N_nn : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlog_N1
  let Base := p ^ (Δ - 1) * (n : ℝ)
  let s_min := ⌊α_min * p ^ (Δ - 1) * (n : ℝ)⌋₊
  obtain ⟨Q_log, hQ_def⟩ : ∃ x, x = c_scale * C₁ * Real.log (N : ℝ) := ⟨_, rfl⟩
  have hQ_scale := scale_lower_bounds hΔ hp₀ hp₁ hC₁_1 hlog_n1 hlog_N1 hlog_N_le hp_pow
    hα_min_pos hα_min1 hα_sub hα_large hC₁_α
  rw [← hc_scale_def, ← hQ_def] at hQ_scale
  rcases hQ_scale with ⟨hsmin_1, hssub_1, hslarge_1, hsmin_le, hssub_ge, hpslarge_ge, hslarge_ge,
    hQ_pow, hQ_psmin, hQ_ssub, hQ_pssub, hQ_slarge, hQ_pslarge, hQ_p2slarge⟩
  refine ⟨hp₀, hp₁, hssub_1, hslarge_1, ?_⟩
  have hQ_nn : 0 ≤ Q_log := hQ_def ▸ mul_nonneg (mul_nonneg hc_scale_pos.le (by positivity))
    hlog_N_nn
  have hQ_ge_40 : 40 * Real.log (N : ℝ) ≤ η_small ^ 2 * Q_log :=
    hQ_def ▸ (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hC₁_unif)
      hlog_N_nn).trans_eq (by ring)
  have hQ_ge_24 : 24 * Real.log (N : ℝ) ≤ Q_log := by
    have hη_sq : η_small ^ 2 ≤ 1 / 16 :=
      (pow_le_pow_left₀ hη_sm_pos.le hη_sm_le 2).trans_eq (by norm_num)
    linarith only [hQ_ge_40, hlog_N_nn, mul_le_mul_of_nonneg_right hη_sq hQ_nn]
  have hQ_M : M_max ≤ (d' / 2) * Q_log := by
    have h1 : 2 * M_max ≤ C₁ * (d' * c_scale) := (div_le_iff₀ (by positivity)).mp hC₁_M
    have h2 : C₁ * (d' * c_scale) ≤ d' * Q_log := hQ_def ▸
      ((mul_one (C₁ * (d' * c_scale))).symm.trans_le
        (mul_le_mul_of_nonneg_left hlog_N1 (by positivity))).trans_eq (by ring)
    linarith only [h1, h2]
  have hQ_exp : 4 * Real.log (N : ℝ) ≤ c_exp * Q_log :=
    hQ_def ▸ (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hC₁_exp)
      hlog_N_nn).trans_eq (by ring)
  clear hc_scale_def hQ_def hC₁_α hC₁_unif hC₁_M hC₁_exp hn_p hlog_n1 hlog_N1 hlog_N_le hp_pow
  have hNT : 16 * max 1 T_lvl + 1 ≤ N := hnT.trans (Nat.le_mul_of_pos_left n (by omega))
  let prob_cap : ℝ := 1 / (16 * ((max 1 T_lvl : ℕ) : ℝ))
  rcases cap_prob_bounds hN18 hNT with ⟨hcap_lt, hT_cap_le⟩
  have hΔN : Δ ≤ N := hnΔ.trans (Nat.le_mul_of_pos_left n (by omega))
  have hconc_unif : 5 * Real.log (N : ℝ) ≤ (η_small ^ 2 / 8) * (p * (s_min : ℝ)) := by
    linarith only [hQ_ge_40,
      mul_le_mul_of_nonneg_left hQ_psmin (by positivity : 0 ≤ η_small ^ 2 / 8)]
  have hconc_exp : 2 * Real.log (N : ℝ) ≤ p ^ Δ * (n : ℝ) := by
    linarith only [hQ_ge_24, hQ_pow, hlog_N_nn]
  have h12_Q : 12 * Real.log (N : ℝ) ≤ Q_log := by linarith only [hQ_ge_24, hlog_N_nn]
  have hBase_nn : 0 ≤ Base := by positivity
  have hc_exp_le_64 : c_exp ≤ (1 / 4 : ℝ) ^ 2 / 8 * 2 := by
    rw [hc_exp_def]
    linarith only [(mul_le_of_le_one_right (by positivity : 0 ≤ γ_min ^ 3) hd'_le).trans
      (pow_le_one₀ hγ_min_pos.le hγ_min_le1)]
  have hexp_ssub : 2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * (s_sub : ℝ))) < 1 / 8 := by
    rw [neg_mul, ← mul_assoc]
    exact (exp_neg_four_log_bounds hN18 (hQ_exp.trans
      (mul_le_mul hc_exp_le_64 hQ_ssub hQ_nn (by norm_num)))).1
  have hexp_slarge : 2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * (s_large : ℝ))) < 1 / 8 := by
    rw [neg_mul, ← mul_assoc]
    exact (exp_neg_four_log_bounds hN18 (hQ_exp.trans
      (mul_le_mul hc_exp_le_64 hQ_slarge hQ_nn (by norm_num)))).1
  have hexp_deg : (N : ℝ) *
      (2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (4 * p * (s_large : ℝ)))) < 1 / 8 := by
    rw [show -((1 / 4 : ℝ) ^ 2 / 8) * (4 * p * (s_large : ℝ)) =
      -((1 / 4 : ℝ) ^ 2 / 8 * 4 * (p * (s_large : ℝ))) by ring]
    exact (exp_neg_four_log_bounds hN18 (hQ_exp.trans
      (mul_le_mul (by linarith only [hc_exp_le_64] : c_exp ≤ (1 / 4 : ℝ) ^ 2 / 8 * 4)
        hQ_pslarge hQ_nn (by norm_num)))).2.1
  have hd_pslarge : (1 / 2) * (d' * α_large) * Base ≤ d' * p * (s_large : ℝ) :=
    ((by ring : (1 / 2) * (d' * α_large) * Base = d' * ((1 / 2) * α_large * Base)).trans_le
      (mul_le_mul_of_nonneg_left hpslarge_ge hd'.le)).trans_eq (by ring)
  have hd2_pslarge : (1 / 2) * ((d' / 2) * α_large) * Base ≤ (d' / 2) * p * (s_large : ℝ) :=
    ((by ring : (1 / 2) * ((d' / 2) * α_large) * Base =
      (d' / 2) * ((1 / 2) * α_large * Base)).trans_le
        (mul_le_mul_of_nonneg_left hpslarge_ge (by positivity))).trans_eq (by ring)
  let ground := (⊤ : SimpleGraph (Fin N)).edgeFinset
  let S_valid := ground.powerset.filter
    (fun E ↦ PaperLib.SimpleGraph.IsUniformFrom (edgeSampleGraph E) η_small p s_min)
  let BadPred1 (t : Fin T_lvl) (E : Finset (Sym2 (Fin N))) : Prop :=
    ¬ (edgeSampleGraph E).HasOneSidedInheritanceAt (ε_o4 t) (d_lvl t) (ε_next t) d' β_z p s_sub
      s_large
  let BadPred2 (t : Fin T_lvl) (E : Finset (Sym2 (Fin N))) : Prop :=
    ¬ (edgeSampleGraph E).HasTwoSidedInheritanceAt (ε_t4 t) (d_lvl t) (ε_next t) d' β_z p s_large
  have ht_probs : ∀ t : Fin T_lvl,
      ∑ E ∈ S_valid.filter (BadPred1 t), Finset.bernoulliWeight p ground E < prob_cap ∧
      ∑ E ∈ S_valid.filter (BadPred2 t), Finset.bernoulliWeight p ground E < prob_cap := fun t ↦ by
    rcases hcas t with ⟨_, hreq_o4, hreq_t4, hεo4_0, hεo3_0, ho43, ho3_le,
      hεt4_0, hεt3_0, hεt2_0, hεt1_0, ht43, ht32, ht21, ht1_le, _, _, _, horcs⟩
    rcases horcs (N := N) hsmin_1 hp₀ hp_le1 (hη_sm_t t) with
      ⟨ho_sub, ho_star, ht_o4, ht_o3, ht_o2, ht_o1⟩
    have hγt : 0 < γ_fn t := hγ_pos t
    have hsmin_Z_sub : 4 * (s_min : ℝ) ≤ β_z * (s_sub : ℝ) :=
      smin_scale_le hBase_nn (by norm_num) hβ_z.le hsmin_le
        (by linarith only [hα_c0, mul_le_mul_of_nonneg_left (min_le_left α_sub α_large) hβ_z.le])
        hssub_ge
    have hsmin_Z_large : 4 * (s_min : ℝ) ≤ β_z * (s_large : ℝ) :=
      smin_scale_le hBase_nn (by norm_num) hβ_z.le hsmin_le
        (by linarith only [hα_c0, mul_le_mul_of_nonneg_left (min_le_right α_sub α_large) hβ_z.le])
        hslarge_ge
    have h2_req_large : 2 * α_min ≤ (1 / 2) * ε_req_min * α_large := by
      linarith only [hα_c1,
        mul_le_mul_of_nonneg_left (min_le_right α_sub α_large) hε_req_min_pos.le]
    have hsmin_o4_sub : 2 * (s_min : ℝ) ≤ ε_o4 t * (s_sub : ℝ) :=
      (smin_scale_le (c := 2) (a := ε_req_min) hBase_nn zero_le_two hε_req_min_pos.le hsmin_le
        (by linarith only [hα_c1,
          mul_le_mul_of_nonneg_left (min_le_left α_sub α_large) hε_req_min_pos.le])
        hssub_ge).trans
        (mul_le_mul_of_nonneg_right ((hreq_le t).trans hreq_o4) (Nat.cast_nonneg _))
    have hsmin_o4_large : 2 * (s_min : ℝ) ≤ ε_o4 t * (s_large : ℝ) :=
      (smin_scale_le (c := 2) (a := ε_req_min) hBase_nn zero_le_two hε_req_min_pos.le hsmin_le
        h2_req_large hslarge_ge).trans
        (mul_le_mul_of_nonneg_right ((hreq_le t).trans hreq_o4) (Nat.cast_nonneg _))
    have hsmin_t4_large : 2 * (s_min : ℝ) ≤ ε_t4 t * (s_large : ℝ) :=
      (smin_scale_le (c := 2) (a := ε_req_min) hBase_nn zero_le_two hε_req_min_pos.le hsmin_le
        h2_req_large hslarge_ge).trans
        (mul_le_mul_of_nonneg_right ((hreq_le t).trans hreq_t4) (Nat.cast_nonneg _))
    have hg2 : γ_min ^ 2 ≤ (γ_fn t) ^ 2 := pow_le_pow_left₀ hγ_min_pos.le (hγ_le t) 2
    have hsmin_cW1 : (256 : ℝ) * (s_min : ℝ) ≤ (γ_fn t) ^ 2 * (2 * (s_sub : ℝ)) :=
      ((smin_scale_le (c := 256) (a := 2 * γ_min ^ 2) hBase_nn (by norm_num) (by positivity)
        hsmin_le (by linarith only [hα_c2]) hssub_ge).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 zero_le_two)
          (Nat.cast_nonneg _))).trans_eq (by ring)
    have hg2_half : (γ_min / 2) ^ 2 ≤ (γ_fn t / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hγ_le t]) 2
    have hsmin_cW2 : (256 : ℝ) * (s_min : ℝ) ≤ (γ_fn t / 2) ^ 2 * (2 * d' * p * (s_large : ℝ)) :=
      ((smin_scale_le (c := 256) (a := 2 * (γ_min / 2) ^ 2) hBase_nn (by norm_num) (by positivity)
        hsmin_le (by linarith only [hα_c3]) hd_pslarge).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg2_half zero_le_two) (by positivity))).trans_eq (by ring)
    have hsmin_Bz : (s_min : ℝ) ≤ (γ_fn t / 2) * ((d' / 2) * p * (s_large : ℝ)) :=
      ((one_mul (s_min : ℝ)).symm.trans_le
        (smin_scale_le (c := 1) (a := γ_min / 2) hBase_nn zero_le_one (by positivity) hsmin_le
          (by linarith only [hα_c4]) hd2_pslarge)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hγ_le t] : γ_min / 2 ≤ γ_fn t / 2)
          (by positivity))
    have hsmin_Az : (s_min : ℝ) ≤ γ_fn t * (d' * p * (s_large : ℝ)) := hsmin_Bz.trans (by
      linarith only [mul_nonneg hγt.le (show 0 ≤ d' * p * (s_large : ℝ) by positivity)])
    have hsmin_q_base : 2 * (s_min : ℝ) ≤ ε_mid_fn t * ((d' / 2) * p * (s_large : ℝ)) :=
      (smin_scale_le (c := 2) (a := ε_mid_min) hBase_nn zero_le_two hε_mid_pos.le hsmin_le
        (by linarith only [hα_c5]) hd2_pslarge).trans
        (mul_le_mul_of_nonneg_right (hmid_le t) (by positivity))
    have hsmin_q1 : 2 * (s_min : ℝ) ≤ ε_o3 t * (d' * p * (s_large : ℝ)) :=
      hsmin_q_base.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by linarith only [show 0 ≤ ε_o3 t * (d' * p * (s_large : ℝ)) by positivity]))
    have hsmin_q2 : 2 * (s_min : ℝ) ≤ ε_t2 t * ((d' / 2) * p * (s_large : ℝ)) :=
      hsmin_q_base.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hM_sub : M_lvl t ≤ p * (s_sub : ℝ) := ((hM_le t).trans hQ_M).trans
      ((mul_le_of_le_one_left hQ_nn (by linarith only [hd'_le])).trans hQ_pssub)
    have hM_large : M_lvl t ≤ p * (s_large : ℝ) := ((hM_le t).trans hQ_M).trans
      ((mul_le_of_le_one_left hQ_nn (by linarith only [hd'_le])).trans hQ_pslarge)
    have hM_star2 : M_lvl t ≤ (d' / 2) * p ^ 2 * (s_large : ℝ) := ((hM_le t).trans hQ_M).trans
      ((mul_le_mul_of_nonneg_left hQ_p2slarge (by positivity)).trans_eq (by ring))
    have hM_star1 : M_lvl t ≤ d' * p ^ 2 * (s_large : ℝ) :=
      hM_star2.trans (by linarith only [show 0 ≤ d' * p ^ 2 * (s_large : ℝ) by positivity])
    have hγ3_t : γ_min ^ 3 ≤ (γ_fn t) ^ 3 := pow_le_pow_left₀ hγ_min_pos.le (hγ_le t) 3
    have hexp_wit1 : (N : ℝ) * (8 * Real.exp (-((γ_fn t / (128 : ℝ)) ^ 2 / 8) *
        (γ_fn t * (2 * (s_sub : ℝ))))) < 1 / 8 := by
      rw [neg_mul]
      refine (exp_neg_four_log_bounds hN18 (hQ_exp.trans ?_)).2.2
      have hc : c_exp ≤ ((γ_fn t / (128 : ℝ)) ^ 2 / 8) * (γ_fn t * 2) := by
        rw [show ((γ_fn t / (128 : ℝ)) ^ 2 / 8) * (γ_fn t * 2) =
          (γ_fn t) ^ 3 / (65536 : ℝ) by ring, hc_exp_def]
        linarith only [hγ3_t, mul_le_of_le_one_right (pow_nonneg hγ_min_pos.le 3) hd'_le,
          pow_nonneg hγt.le 3]
      exact (mul_le_mul hc hQ_ssub hQ_nn (by positivity)).trans_eq (by ring)
    have hexp_wit2 : (N : ℝ) * (8 * Real.exp (-(((γ_fn t / 2) / (128 : ℝ)) ^ 2 / 8) *
        ((γ_fn t / 2) * (2 * d' * p * (s_large : ℝ))))) < 1 / 8 := by
      rw [neg_mul]
      refine (exp_neg_four_log_bounds hN18 (hQ_exp.trans ?_)).2.2
      have hc : c_exp ≤ (((γ_fn t / 2) / (128 : ℝ)) ^ 2 / 8) * ((γ_fn t / 2) * (2 * d')) := by
        rw [show (((γ_fn t / 2) / (128 : ℝ)) ^ 2 / 8) * ((γ_fn t / 2) * (2 * d')) =
          (γ_fn t) ^ 3 * d' / (524288 : ℝ) by ring, hc_exp_def]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ3_t hd'.le) (by norm_num)
      exact (mul_le_mul hc hQ_pslarge hQ_nn (by positivity)).trans_eq (by ring)
    have hV : 2 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
    have hγ16 : γ_fn t / 16 ≤ 1 := (div_le_one (by norm_num)).mpr
      ((min_le_left _ _).trans (by linarith only [(hε_next t).2]))
    exact ⟨sum_filter_lt_dec (PaperLib.SimpleGraph.badOneSided_prob_lt
        hV hsmin_1 hssub_1 hslarge_1 (by omega : 5 ≤ 8) hp₀ (hp₁.trans (by norm_num))
        (hη_sm_le.trans (by norm_num)) (hd_lvl t) (hε_next t).1 (hε_next t).2 hd'
        hβ_z hβ_z_le hεo4_0 hεo3_0 ho43 (ho3_le.trans hγ16) hβ_t
        (by norm_num : (0 : ℝ) ≤ 80) (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (0 : ℝ) < 12)
        (by norm_num : (0 : ℝ) < 12) (filter_subset _ _) (fun _ hE ↦ (mem_filter.mp hE).2)
        (BadPred1 t)
        (fun _ _ h hok ↦ h fun G _ a Z A B b c d e f g i j ↦
          card_filter_dec (hok G a Z A B b c d e f g i j))
        (fun F G _ _ a b _ _ c d e f _ g i j k ↦ card_filter_dec (ho_sub F G a b c d e f g i j k))
        (fun F G _ _ a b _ _ c d e f _ g i j k ↦ card_filter_dec (ho_star F G a b c d e f g i j k))
        hsmin_Z_sub hsmin_o4_sub hsmin_o4_large hsmin_cW1 hsmin_Az hsmin_q1
        hM_sub hM_star1 hexp_ssub (by simpa only [Fintype.card_fin] using hexp_wit1) hβ_rate1
        (by simpa only [Fintype.card_fin] using h12_Q.trans hQ_pslarge)
        (by simpa only [Fintype.card_fin] using h12_Q.trans hQ_pssub) (by norm_num)
        (by simpa only [Fintype.card_fin] using hcap_lt)),
      sum_filter_lt_dec (PaperLib.SimpleGraph.badTwoSided_prob_lt
        hV hsmin_1 hslarge_1 (by omega : 5 ≤ 8) (d₃ := d_lvl t - γ_fn t / 16)
        (d₂ := d_lvl t - 2 * (γ_fn t / 16)) (d₁ := d_lvl t - 3 * (γ_fn t / 16))
        hp₀ hp₁ (hη_sm_le.trans (by norm_num)) (hd_lvl t) (hε_next t).1 (hε_next t).2
        hd' hd'_le hβ_z hβ_z_le hεt4_0 hεt3_0 hεt2_0 hεt1_0 ht43 ht32 ht21 (ht1_le.trans hγ16)
        (by linarith only [ht32, ht21, ht1_le]) (by linarith only [ht21, ht1_le])
        (by linarith only [ht1_le]) hβ_t (by norm_num : (0 : ℝ) ≤ 1200)
        (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (0 : ℝ) < 24) (filter_subset _ _)
        (fun _ hE ↦ (mem_filter.mp hE).2) (BadPred2 t)
        (fun _ _ h hok ↦ h fun G _ a Z A B b c d e f g i j ↦
          card_filter_dec (hok G a Z A B b c d e f g i j))
        (fun F G _ _ a b _ _ c d e f _ g i j k ↦ card_filter_dec (ht_o4 F G a b c d e f g i j k))
        (fun F G _ _ a b _ _ c d e f _ g i j k ↦ card_filter_dec (ht_o3 F G a b c d e f g i j k))
        (fun F G _ _ a b _ _ c d e f _ g i j k ↦ card_filter_dec (ht_o2 F G a b c d e f g i j k))
        (fun F G _ _ a b _ _ c d e f _ g i j k ↦ card_filter_dec (ht_o1 F G a b c d e f g i j k))
        hsmin_Z_large hsmin_t4_large hsmin_cW2 hsmin_Bz hsmin_q2
        hM_large hM_large hM_star2 hM_star2 hexp_slarge
        (by simpa only [Fintype.card_fin] using hexp_deg)
        (by simpa only [Fintype.card_fin] using hexp_wit2)
        (by simpa only [show 8 * ((8 : ℕ) : ℝ) / d' = 64 / d' by norm_num] using hβ_rate2)
        (by simpa only [Fintype.card_fin] using hQ_ge_24.trans hQ_pslarge) (by norm_num)
        (by simpa only [Fintype.card_fin] using hcap_lt))⟩
  let Bad₁ := ground.powerset.filter (fun E ↦ 2 * p * (N : ℝ) ^ 2 < (#E : ℝ))
  let Bad₂ := ground.powerset.filter
    (fun E ↦ ¬ PaperLib.SimpleGraph.IsUniformFrom (edgeSampleGraph E) η_small p s_min)
  let Bad₃ := ground.powerset.filter (fun E ↦ ¬ (edgeSampleGraph E).HasDisjointTupleExpansion Δ n p)
  let Bad₄ := (univ : Finset (Fin T_lvl)).biUnion (fun t ↦ S_valid.filter (BadPred1 t))
  let Bad₅ := (univ : Finset (Fin T_lvl)).biUnion (fun t ↦ S_valid.filter (BadPred2 t))
  have hw1 : ∑ E ∈ Bad₁, Finset.bernoulliWeight p ground E ≤ 1 / 2 :=
    badEdges_prob_le (by omega) hp₀ hp_le1
  have hw2 : ∑ E ∈ Bad₂, Finset.bernoulliWeight p ground E < 1 / 8 :=
    badUniform_prob_lt hN18 hsmin_1 hp₀ hp_le1 hη_sm_pos (hη_sm_le.trans (by norm_num)) hconc_unif
  have hw3 : ∑ E ∈ Bad₃, Finset.bernoulliWeight p ground E < 1 / 8 :=
    badExpansion_prob_lt hΔ hΔN hN18 (by omega) hp₀ hp_le1 hconc_exp
  have hw4 : ∑ E ∈ Bad₄, Finset.bernoulliWeight p ground E ≤ 1 / 16 :=
    (((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp_le1 ground _ _).trans
      (sum_le_sum fun t _ ↦ (ht_probs t).1.le)).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])).trans hT_cap_le
  have hw5 : ∑ E ∈ Bad₅, Finset.bernoulliWeight p ground E ≤ 1 / 16 :=
    (((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp_le1 ground _ _).trans
      (sum_le_sum fun t _ ↦ (ht_probs t).2.le)).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])).trans hT_cap_le
  let BadAll := Bad₁ ∪ (Bad₂ ∪ (Bad₃ ∪ (Bad₄ ∪ Bad₅)))
  have hBad_sub : BadAll ⊆ ground.powerset := union_subset (filter_subset _ _)
    (union_subset (filter_subset _ _) (union_subset (filter_subset _ _)
      (union_subset (biUnion_subset.mpr fun _ _ ↦ (filter_subset _ _).trans (filter_subset _ _))
        (biUnion_subset.mpr fun _ _ ↦ (filter_subset _ _).trans (filter_subset _ _)))))
  have hw345 : ∑ E ∈ Bad₃ ∪ (Bad₄ ∪ Bad₅), Finset.bernoulliWeight p ground E < 1 / 4 :=
    ((PaperLib.Finset.sum_union_bernoulliWeight_le hp₀.le hp_le1 ground Bad₃ _).trans_lt
      (add_lt_add_of_lt_of_le hw3 ((PaperLib.Finset.sum_union_bernoulliWeight_le hp₀.le hp_le1
          ground _ _).trans
        (add_le_add hw4 hw5)))).trans_eq (by norm_num)
  have hw_all : ∑ E ∈ BadAll, Finset.bernoulliWeight p ground E < 1 :=
    ((PaperLib.Finset.sum_union_bernoulliWeight_le hp₀.le hp_le1 ground Bad₁ _).trans_lt
      (add_lt_add_of_le_of_lt hw1 ((PaperLib.Finset.sum_union_bernoulliWeight_le hp₀.le hp_le1
          ground Bad₂ _).trans_lt
        (add_lt_add hw2 hw345)))).trans (by norm_num)
  obtain ⟨E, hEp, hEnot⟩ :=
    PaperLib.Finset.exists_mem_powerset_notMem_of_sum_lt hp₀.le hp_le1 hBad_sub hw_all
  let F := edgeSampleGraph E
  have hE_card : (#E : ℝ) ≤ 2 * p * (N : ℝ) ^ 2 :=
    le_of_not_gt fun hgt ↦ hEnot (mem_union_left _ (mem_filter.mpr ⟨hEp, hgt⟩))
  have hunif : PaperLib.SimpleGraph.IsUniformFrom F η_small p s_min :=
    Decidable.byContradiction fun hnu ↦
    hEnot (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hEp, hnu⟩)))
  have hES : E ∈ S_valid := mem_filter.mpr ⟨hEp, hunif⟩
  have hexp : F.HasDisjointTupleExpansion Δ n p := Decidable.byContradiction fun hne ↦
    hEnot (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hEp, hne⟩))))
  have hsmin_N : (s_min : ℝ) ≤ η_amb * (N : ℝ) := hsmin_le.trans (mul_le_mul hα_min_amb
    (by rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hp₀.le hp_le1) (Nat.cast_nonneg n)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ K_mult))
            (Nat.cast_nonneg n))) hBase_nn hη.le)
  refine ⟨F, (PaperLib.SimpleGraph.edgeSampleGraph_edgeSet_ncard_le E).trans
      (hE_card.trans_eq hed_eq),
    fun X Y hdisj hX hY ↦ ?_, hexp, fun t ↦ ?_⟩
  · rw [congrArg (fun d ↦ @edgeDensity (Fin N) F d X Y)
      (Subsingleton.elim _ (fun a b ↦ instDecidableRelEdgeSampleGraphAdj E a b))]
    exact PaperLib.SimpleGraph.isUniformFrom_iff.mp
      (isUniformFrom_mono_eta hunif hη_sm_amb hp₀.le) X Y
      hdisj (by exact_mod_cast hsmin_N.trans hX) (by exact_mod_cast hsmin_N.trans hY)
  · exact ⟨hasOneSidedInheritanceAt_mono_eps (Decidable.byContradiction fun hn1 ↦ hEnot
        (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_biUnion.mpr ⟨t, mem_univ t, mem_filter.mpr ⟨hES, hn1⟩⟩)))))) (hcas t).2.1,
      hasTwoSidedInheritanceAt_mono_eps (Decidable.byContradiction fun hn2 ↦ hEnot
        (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_biUnion.mpr ⟨t, mem_univ t, mem_filter.mpr ⟨hES, hn2⟩⟩)))))) (hcas t).2.2.1⟩

end MainHostExistence

end SimpleGraph

end
