module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteMarkedPartition

import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Star-Bag Decompositions and Template Refinement

Foundational library for refining forward $d$-join templates equipped with covering and
co-covering step witnesses (`PaperLib.BipartiteGraph.StarBagDecomposition`) into two-sided
refined $(n', m', m'', k, \pi(n, r, k)^2, d)$-join templates on unmarked vertices, proved under
standard Lean axioms.

## Main definitions

- `PaperLib.BipartiteGraph.starCoverPi1`, `PaperLib.BipartiteGraph.starCoverPi2`,
  `PaperLib.BipartiteGraph.starCoverPi3`, `PaperLib.BipartiteGraph.starCoverPiMax`: uniform
  partition-size bounds $\pi_1, \pi_2, \pi_3, \pi$.
- `PaperLib.BipartiteGraph.StarBagDecomposition`: forward $d$-join templates equipped with
  initial, superdiagonal, and diagonal covering and co-covering step witnesses.

## Main results

- `PaperLib.BipartiteGraph.starCoverPi1_le_starCoverPiMax`,
  `PaperLib.BipartiteGraph.starCoverPi2_le_starCoverPiMax`,
  `PaperLib.BipartiteGraph.starCoverPi3_le_starCoverPiMax`,
  `PaperLib.BipartiteGraph.two_le_starCoverPiMax`: comparison and positivity bounds for $\pi$.
- `PaperLib.BipartiteGraph.isInducedSubgraphFree_compl_nUpsilon_of_coStar_extension`,
  `PaperLib.BipartiteGraph.exists_partition_choose_of_isBotRCovered`,
  `PaperLib.BipartiteGraph.exists_initial_case_partition`,
  `PaperLib.BipartiteGraph.exists_initial_case_partition_pi1`: initial-case superdiagonal bag
  partitions.
- `PaperLib.BipartiteGraph.isInducedSubgraphFree_compl_nLambda_of_coStar_extension`,
  `PaperLib.BipartiteGraph.exists_partition_choose_of_isTopRCovered`,
  `PaperLib.BipartiteGraph.exists_general_case_partition_of_coCovering`,
  `PaperLib.BipartiteGraph.exists_general_case_partition`,
  `PaperLib.BipartiteGraph.exists_diag_partition_of_complete`,
  `PaperLib.BipartiteGraph.exists_general_case_diag_partition_of_covering`: general-case
  superdiagonal and diagonal bag partitions.
- `PaperLib.BipartiteGraph.StarBagDecomposition.exists_refined_partition`,
  `PaperLib.BipartiteGraph.StarBagDecomposition.exists_unmarked_refinedJoinTemplate`: star-bag
  refinement into unmarked `PaperLib.BipartiteGraph.RefinedJoinTemplate` structures.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section PrivateHelpers

variable {A B : Type*}

private lemma exists_embedding_fin_of_le_ncard [Finite B] {S : Set B} {s : ℕ}
    (hs : s ≤ S.ncard) : ∃ e : Fin s ↪ B, ∀ j, e j ∈ S := by
  have := Fintype.ofFinite S
  let e0 : Fin s ↪ S :=
    (Fin.castLEEmb (by simpa [Set.ncard, Nat.card_eq_fintype_card] using hs)).trans
      (Fintype.equivFin S).symm.toEmbedding
  exact ⟨e0.trans (Function.Embedding.subtype _), fun j ↦ (e0 j).property⟩

private lemma not_le_one_of_two_distinct [Finite B] {X : Type*} {S : Set B} (f : X ↪ ↑S)
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) (hS : S.ncard ≤ 1) : False := by
  let g : Fin 2 → B := fun i ↦ (f (if i = 0 then x₀ else x₁)).val
  have hinj : Function.Injective g := fun i₁ i₂ heq ↦ by
    have h_emb := f.injective (Subtype.ext heq)
    fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact False.elim (hne h_emb) |
      exact False.elim (hne h_emb.symm)
  have h1 := Set.ncard_le_ncard (s := g '' Set.univ) (t := S)
    (by rintro _ ⟨j, _, rfl⟩; exact (f _).property)
  rw [Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_fin] at h1; omega

private lemma isInducedSubgraphFree_nUpsilon_of_ncard_bot_le_one [Finite B]
    {G : BipartiteGraph A B} {m k : ℕ} (hm : 2 ≤ m) (A' : Set A) {B' : Set B}
    (hB' : B'.ncard ≤ 1) : (G.induce A' B').IsInducedSubgraphFree (nUpsilon m k) :=
  fun ⟨f⟩ ↦ not_le_one_of_two_distinct f.botEmbedding (x₀ := (⟨0, by omega⟩, ()))
    (x₁ := (⟨1, by omega⟩, ()))
    (fun h ↦ by have : (0 : ℕ) = 1 := congrArg (·.1.val) h; omega) hB'

private lemma isInducedSubgraphFree_compl_nUpsilon_of_ncard_bot_le_one [Finite B]
    {G : BipartiteGraph A B} {m k : ℕ} (hm : 2 ≤ m) (A' : Set A) {B' : Set B}
    (hB' : B'.ncard ≤ 1) : (G.induce A' B').IsInducedSubgraphFree (nUpsilon m k).compl := by
  rw [← isInducedSubgraphFree_compl_iff, compl_compl]
  exact isInducedSubgraphFree_nUpsilon_of_ncard_bot_le_one (G := G.compl) hm A' hB'

private lemma isInducedSubgraphFree_compl_nLambda_of_ncard_top_le_one [Finite A]
    {G : BipartiteGraph A B} {m k : ℕ} (hm : 2 ≤ m) {A' : Set A} (B' : Set B)
    (hA' : A'.ncard ≤ 1) : (G.induce A' B').IsInducedSubgraphFree (nLambda m k).compl := by
  rw [← isInducedSubgraphFree_compl_iff, compl_compl, ← isInducedSubgraphFree_swap_iff,
    nLambda_swap]
  exact isInducedSubgraphFree_nUpsilon_of_ncard_bot_le_one (G := G.compl.swap) hm B' hA'

private lemma isInducedSubgraphFree_nUpsilon_of_ncard_top_le_one [Finite A]
    {G : BipartiteGraph A B} {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) {A' : Set A} (B' : Set B)
    (hA' : A'.ncard ≤ 1) : (G.induce A' B').IsInducedSubgraphFree (nUpsilon m k) :=
  fun ⟨f⟩ ↦ not_le_one_of_two_distinct f.topEmbedding
    (x₀ := (⟨0, by omega⟩, ⟨0, hk⟩)) (x₁ := (⟨1, by omega⟩, ⟨0, hk⟩))
    (fun h ↦ by have : (0 : ℕ) = 1 := congrArg (·.1.val) h; omega) hA'

private lemma isInducedSubgraphFree_compl_nLambda_of_ncard_bot_le_one [Finite B]
    {G : BipartiteGraph A B} {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (A' : Set A) {B' : Set B}
    (hB' : B'.ncard ≤ 1) : (G.induce A' B').IsInducedSubgraphFree (nLambda m k).compl := by
  rw [← isInducedSubgraphFree_compl_iff, compl_compl, ← isInducedSubgraphFree_swap_iff,
    nLambda_swap]
  exact isInducedSubgraphFree_nUpsilon_of_ncard_top_le_one (G := G.compl.swap) hm hk A' hB'

private lemma isInducedSubgraphFree_nUpsilon_of_joined {G : BipartiteGraph A B} {m k : ℕ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) {A' : Set A} {B' : Set B} (hjoin : G.IsJoined A' B') :
    (G.induce A' B').IsInducedSubgraphFree (nUpsilon m k) := by
  rintro ⟨f⟩
  have h_rel :=
    (f.map_rel_iff (a := (⟨0, by omega⟩, ⟨0, hk⟩)) (b := (⟨1, by omega⟩, ()))).mp
      (hjoin _ (f.topEmbedding _).property _ (f.botEmbedding _).property)
  simp only [nUpsilon_adj] at h_rel; have : (0 : ℕ) = 1 := congrArg Fin.val h_rel; omega

private def padPartition {α : Type*} {p M : ℕ} (P : Fin p → Set α) (j : Fin M) : Set α :=
  if hj : j.val < p then P ⟨j.val, hj⟩ else ∅

private lemma pairwise_disjoint_padPartition {α : Type*} {p M : ℕ} {P : Fin p → Set α}
    (hdisj : Pairwise (fun j₁ j₂ ↦ Disjoint (P j₁) (P j₂))) :
    Pairwise (fun j₁ j₂ : Fin M ↦ Disjoint (padPartition P j₁) (padPartition P j₂)) := by
  intro j₁ j₂ hne; dsimp [padPartition]; split_ifs with h₁ h₂
  · exact hdisj (fun h ↦ hne (Fin.ext (congrArg (fun x : Fin p ↦ x.val) h)))
  all_goals simp

private lemma iUnion_padPartition {α : Type*} {p M : ℕ} (hp : p ≤ M) {P : Fin p → Set α}
    {S : Set α} (hunion : (⋃ j : Fin p, P j) = S) : (⋃ j : Fin M, padPartition P j) = S := by
  ext x; simp only [Set.mem_iUnion, padPartition]
  refine ⟨fun ⟨j, hj⟩ ↦ by
      split_ifs at hj with h
      exacts [hunion ▸ Set.mem_iUnion.mpr ⟨⟨j.val, h⟩, hj⟩, False.elim hj],
    fun hx ↦ let ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hunion.symm ▸ hx)
      ⟨⟨j₀.val, j₀.isLt.trans_le hp⟩, by simpa [j₀.isLt] using hj₀⟩⟩

private lemma exists_singleton_partition_of_ncard_le {α : Type*} [Finite α] {S : Set α} {M : ℕ}
    (hS : S.ncard ≤ M) :
    ∃ partS : Fin M → Set α, Pairwise (fun i j ↦ Disjoint (partS i) (partS j)) ∧
      (⋃ j : Fin M, partS j) = S ∧ ∀ j : Fin M, (partS j).ncard ≤ 1 := by
  have := Fintype.ofFinite S; let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨padPartition (fun i ↦ {(e i).val}),
    pairwise_disjoint_padPartition fun _ _ h ↦
      Set.disjoint_singleton.mpr (fun heq ↦ h (e.injective (Subtype.ext heq))),
    iUnion_padPartition (by simpa [Set.ncard, Nat.card_eq_fintype_card] using hS) (by
      ext y; simp only [Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩),
    fun j ↦ by dsimp [padPartition]; split_ifs <;> simp⟩

private lemma pairwise_disjoint_sumPartition {α : Type*} {p₁ p₂ : ℕ} {U₁ U₂ : Set α}
    {P₁ : Fin p₁ → Set α} {P₂ : Fin p₂ → Set α}
    (hdisj₁ : Pairwise (fun i j ↦ Disjoint (P₁ i) (P₁ j))) (hU₁ : ∀ i, P₁ i ⊆ U₁)
    (hdisj₂ : Pairwise (fun i j ↦ Disjoint (P₂ i) (P₂ j))) (hU₂ : ∀ i, P₂ i ⊆ U₂)
    (hU_disj : Disjoint U₁ U₂) :
    Pairwise (fun l₁ l₂ : Fin (p₁ + p₂) ↦
      Disjoint (Sum.elim P₁ P₂ (finSumFinEquiv.symm l₁))
        (Sum.elim P₁ P₂ (finSumFinEquiv.symm l₂))) := by
  intro l₁ l₂ hne; have h_ne := finSumFinEquiv.symm.injective.ne hne
  rcases h₁ : finSumFinEquiv.symm l₁ with j₁ | j₁ <;>
    rcases h₂ : finSumFinEquiv.symm l₂ with j₂ | j₂
  · rw [h₁, h₂] at h_ne; exact hdisj₁ (fun h ↦ h_ne (congrArg Sum.inl h))
  · exact Set.disjoint_of_subset (hU₁ j₁) (hU₂ j₂) hU_disj
  · exact Set.disjoint_of_subset (hU₂ j₁) (hU₁ j₂) hU_disj.symm
  · rw [h₁, h₂] at h_ne; exact hdisj₂ (fun h ↦ h_ne (congrArg Sum.inr h))

private lemma iUnion_sumPartition {α : Type*} {p₁ p₂ : ℕ} {U₁ U₂ : Set α}
    {P₁ : Fin p₁ → Set α} {P₂ : Fin p₂ → Set α}
    (hU₁ : (⋃ i : Fin p₁, P₁ i) = U₁) (hU₂ : (⋃ i : Fin p₂, P₂ i) = U₂) :
    (⋃ l : Fin (p₁ + p₂), Sum.elim P₁ P₂ (finSumFinEquiv.symm l)) = U₁ ∪ U₂ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun hx ↦ hx.elim
      (fun h ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp (hU₁.symm ▸ h)
        ⟨finSumFinEquiv (Sum.inl j), by simpa using hj⟩)
      (fun h ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp (hU₂.symm ▸ h)
        ⟨finSumFinEquiv (Sum.inr j), by simpa using hj⟩)⟩
  rcases h : finSumFinEquiv.symm l with j | j <;> rw [h] at hl
  · exact Or.inl (hU₁ ▸ Set.mem_iUnion.mpr ⟨j, hl⟩)
  · exact Or.inr (hU₂ ▸ Set.mem_iUnion.mpr ⟨j, hl⟩)

private lemma exists_sdiff_singleton_refinement {α : Type*} [Finite α] {p M : ℕ}
    (hp : p ≤ M) (hM : 2 ≤ M) {S S_ss : Set α} {part₀ : Fin p → Set α}
    (hdisj₀ : Pairwise (fun i j ↦ Disjoint (part₀ i) (part₀ j)))
    (hunion₀ : (⋃ l : Fin p, part₀ l) = S) (hss_sub : S_ss ⊆ S) (hss_card : S_ss.ncard ≤ M) :
    ∃ sub : Fin (M ^ 2) → Set α, Pairwise (fun i j ↦ Disjoint (sub i) (sub j)) ∧
      (⋃ g : Fin (M ^ 2), sub g) = S ∧ ∀ g : Fin (M ^ 2),
        (∃ l : Fin p, sub g ⊆ part₀ l ∧ sub g ⊆ S \ S_ss) ∨ (sub g).ncard ≤ 1 := by
  obtain ⟨part_ss, hss_disj, hss_union, hss_le_one⟩ :=
    exists_singleton_partition_of_ncard_le hss_card
  let part₁ : Fin M → Set α := fun j ↦ padPartition part₀ j \ S_ss
  let comb : Fin (M + M) → Set α := fun j ↦ Sum.elim part₁ part_ss (finSumFinEquiv.symm j)
  have h_part₁_union : (⋃ i : Fin M, part₁ i) = S \ S_ss := by
    rw [← Set.iUnion_sdiff, iUnion_padPartition hp hunion₀]
  refine ⟨padPartition comb, pairwise_disjoint_padPartition (pairwise_disjoint_sumPartition
      (fun _ _ h ↦ Set.disjoint_of_subset Set.sdiff_subset Set.sdiff_subset
        (pairwise_disjoint_padPartition hdisj₀ h))
      (fun i ↦ h_part₁_union ▸ Set.subset_iUnion part₁ i)
      hss_disj (fun i ↦ hss_union ▸ Set.subset_iUnion part_ss i) disjoint_sdiff_self_left),
    iUnion_padPartition (by rw [← Nat.two_mul, sq]; exact Nat.mul_le_mul_right M hM)
      ((iUnion_sumPartition h_part₁_union hss_union).trans (Set.sdiff_union_of_subset hss_sub)),
    fun g ↦ ?_⟩
  dsimp [padPartition]; split_ifs with hlt
  · dsimp [comb]; rcases finSumFinEquiv.symm ⟨g.val, hlt⟩ with i | i
    · dsimp [part₁, padPartition]; split_ifs with hip
      · exact Or.inl ⟨⟨i.val, hip⟩, Set.sdiff_subset, fun _ hx ↦
          ⟨hunion₀ ▸ Set.mem_iUnion.mpr ⟨⟨i.val, hip⟩, hx.1⟩, hx.2⟩⟩
      · exact Or.inr (by simp)
    · exact Or.inr (hss_le_one i)
  · exact Or.inr (by simp)

private lemma exists_inter_refinement {α : Type*} {p₁ p₂ M : ℕ} (hp₁ : p₁ ≤ M)
    (hp₂ : p₂ ≤ M) {S : Set α} {part₁ : Fin p₁ → Set α} {part₂ : Fin p₂ → Set α}
    (hdisj₁ : Pairwise (fun i j ↦ Disjoint (part₁ i) (part₁ j)))
    (hunion₁ : (⋃ l : Fin p₁, part₁ l) = S)
    (hdisj₂ : Pairwise (fun i j ↦ Disjoint (part₂ i) (part₂ j)))
    (hunion₂ : (⋃ l : Fin p₂, part₂ l) = S) :
    ∃ sub : Fin (M ^ 2) → Set α, Pairwise (fun i j ↦ Disjoint (sub i) (sub j)) ∧
      (⋃ g : Fin (M ^ 2), sub g) = S ∧ ∀ g : Fin (M ^ 2), sub g = ∅ ∨
        ∃ l₁ l₂, sub g ⊆ part₁ l₁ ∧ sub g ⊆ part₂ l₂ := by
  let eProd : Fin (M ^ 2) ≃ Fin M × Fin M :=
    (Fin.castOrderIso (sq M)).toEquiv.trans finProdFinEquiv.symm
  let sub : Fin (M ^ 2) → Set α :=
    fun g ↦ padPartition part₁ (eProd g).1 ∩ padPartition part₂ (eProd g).2
  refine ⟨sub, fun g₁ g₂ hne ↦ ?_, ?_, fun g ↦ ?_⟩
  · have hne_prod := eProd.injective.ne hne; dsimp [sub]
    by_cases h1 : (eProd g₁).1 = (eProd g₂).1
    · exact Set.disjoint_of_subset Set.inter_subset_right Set.inter_subset_right
        (pairwise_disjoint_padPartition hdisj₂ (fun h2 ↦ hne_prod (Prod.ext h1 h2)))
    · exact Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left
        (pairwise_disjoint_padPartition hdisj₁ h1)
  · ext x; simp only [Set.mem_iUnion, sub, Set.mem_inter_iff]
    refine ⟨fun ⟨g, hx₁, _⟩ ↦
        iUnion_padPartition hp₁ hunion₁ ▸ Set.mem_iUnion.mpr ⟨(eProd g).1, hx₁⟩,
      fun hxS ↦ ?_⟩
    have ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp ((iUnion_padPartition hp₁ hunion₁).symm ▸ hxS)
    have ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp ((iUnion_padPartition hp₂ hunion₂).symm ▸ hxS)
    exact ⟨eProd.symm (i₁, i₂), by simpa using ⟨hi₁, hi₂⟩⟩
  · dsimp [sub, padPartition]; split_ifs with h₁ h₂
    · exact Or.inr ⟨⟨(eProd g).1.val, h₁⟩, ⟨(eProd g).2.val, h₂⟩, Set.inter_subset_left,
        Set.inter_subset_right⟩
    all_goals exact Or.inl (by simp)

private lemma finCases_prod_injective {X L : Type*} {m : ℕ} {U : Set X} {g₀ : L → X}
    (hg₀_inj : Function.Injective g₀) (hg₀_not : ∀ l, g₀ l ∉ U) {g₁ : Fin m × L ↪ ↑U} :
    Function.Injective (fun p : Fin (m + 1) × L ↦
      (Fin.cases (g₀ p.2) (fun i ↦ (g₁ (i, p.2)).val) p.1 : X)) := by
  rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq
  induction i₁ using Fin.cases with
  | zero => induction i₂ using Fin.cases with
    | zero => exact Prod.ext rfl (hg₀_inj (by simpa using heq))
    | succ j₂ => exact (hg₀_not l₁ ((by simpa using heq : g₀ l₁ = _) ▸ (g₁ (j₂, l₂)).property)).elim
  | succ j₁ => induction i₂ using Fin.cases with
    | zero =>
      exact (hg₀_not l₂ ((by simpa using heq.symm : g₀ l₂ = _) ▸ (g₁ (j₁, l₁)).property)).elim
    | succ j₂ => rcases g₁.injective (Subtype.ext (by simpa using heq)) with ⟨rfl, rfl⟩; rfl

end PrivateHelpers

section PartitionBounds

/-- The initial-case partition bound $\pi_1(n, k) = \binom{nk}{k} + nk^5$. -/
def starCoverPi1 (n k : ℕ) : ℕ := (n * k).choose k + n * k ^ 5

/-- The general-case partition bound $\pi_2(n, r) = \binom{(n - 1)r}{r}$. -/
def starCoverPi2 (n r : ℕ) : ℕ := ((n - 1) * r).choose r

/-- The residual small-set bound $\pi_3(n, r, k) = (n - 1)r(k + 1)$. -/
def starCoverPi3 (n r k : ℕ) : ℕ := (n - 1) * r * (k + 1)

/-- The combined partition bound
$\pi(n, r, k) = \max(\pi_1(n, k), \max(\pi_2(n, r), \pi_3(n, r, k)))$. -/
def starCoverPiMax (n r k : ℕ) : ℕ :=
  max (starCoverPi1 n k) (max (starCoverPi2 n r) (starCoverPi3 n r k))

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starCoverPi1`. -/
lemma starCoverPi1_def (n k : ℕ) : starCoverPi1 n k = (n * k).choose k + n * k ^ 5 := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starCoverPi2`. -/
lemma starCoverPi2_def (n r : ℕ) : starCoverPi2 n r = ((n - 1) * r).choose r := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starCoverPi3`. -/
lemma starCoverPi3_def (n r k : ℕ) : starCoverPi3 n r k = (n - 1) * r * (k + 1) := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starCoverPiMax`. -/
lemma starCoverPiMax_def (n r k : ℕ) :
    starCoverPiMax n r k =
      max (starCoverPi1 n k) (max (starCoverPi2 n r) (starCoverPi3 n r k)) := by rfl

/-- The initial-case bound $\pi_1(n, k)$ is at most $\pi(n, r, k)$. -/
lemma starCoverPi1_le_starCoverPiMax (n r k : ℕ) :
    starCoverPi1 n k ≤ starCoverPiMax n r k := by exact le_max_left _ _

/-- The general-case partition bound $\pi_2(n, r)$ is at most $\pi(n, r, k)$. -/
lemma starCoverPi2_le_starCoverPiMax (n r k : ℕ) :
    starCoverPi2 n r ≤ starCoverPiMax n r k := by
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- The residual subset bound $\pi_3(n, r, k)$ is at most $\pi(n, r, k)$. -/
lemma starCoverPi3_le_starCoverPiMax (n r k : ℕ) :
    starCoverPi3 n r k ≤ starCoverPiMax n r k := by
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- When $2 \le n$ and $1 \le k$, the combined partition bound $\pi(n, r, k)$ is at least $2$. -/
lemma two_le_starCoverPiMax {n r k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    2 ≤ starCoverPiMax n r k := by
  exact (show 2 ≤ starCoverPi1 n k by
    have := Nat.mul_le_mul hn (Nat.one_le_pow 5 k hk); rw [starCoverPi1_def]; omega).trans
    (starCoverPi1_le_starCoverPiMax n r k)

@[simp] lemma starCoverPi1_zero_right (n : ℕ) : starCoverPi1 n 0 = 1 := by
  simp [starCoverPi1_def]

@[simp] lemma starCoverPi2_zero_right (n : ℕ) : starCoverPi2 n 0 = 1 := by
  simp [starCoverPi2_def]

@[simp] lemma starCoverPi3_zero_mid (n k : ℕ) : starCoverPi3 n 0 k = 0 := by
  simp [starCoverPi3_def]

@[simp] lemma starCoverPi3_one_left (r k : ℕ) : starCoverPi3 1 r k = 0 := by
  simp [starCoverPi3_def]

end PartitionBounds

section InitialCasePartition

variable {A B : Type*}

/-- Co-star extension: if $G = (A, B, \mathcal{E})$ is
$\overline{m'\varUpsilon_k}^{\mathrm{bip}}$-free, $b \in B$ is adjacent to every vertex of
$A_i \subseteq A$, $S \subseteq A \setminus N_G(b)$ has size at least $k \ge 1$, and $S$ is joined
to $B' \subseteq B$, then $G[A_i, B']$ is $\overline{(m' - 1)\varUpsilon_k}^{\mathrm{bip}}$-free.
-/
theorem isInducedSubgraphFree_compl_nUpsilon_of_coStar_extension [Finite A]
    {G : BipartiteGraph A B} {m' k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    {b : B} {Ai S : Set A} {B' : Set B} (hAi : Ai ⊆ G.botNeighborSet b)
    (hS_nonadj : ∀ a ∈ S, ¬ G.Adj a b) (hS_card : k ≤ S.ncard) (hB'_join : G.IsJoined S B') :
    (G.induce Ai B').IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl := by
  rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · simpa using hG.induce Ai B'
  rcases Nat.exists_eq_succ_of_ne_zero hm'.ne' with ⟨m₀, rfl⟩
  rintro ⟨f⟩
  obtain ⟨eS, heS⟩ := exists_embedding_fin_of_le_ncard hS_card
  have hb_not_B' : b ∉ B' := fun hbB' ↦
    hS_nonadj (eS ⟨0, hk⟩) (heS ⟨0, hk⟩) (hB'_join _ (heS ⟨0, hk⟩) b hbB')
  have htop_inj := finCases_prod_injective eS.injective
    (fun l ha ↦ hS_nonadj _ (heS l) (hAi ha)) (g₁ := f.topEmbedding)
  have hbot_inj := finCases_prod_injective (g₀ := fun _ : Unit ↦ b)
    (fun _ _ _ ↦ rfl) (fun _ ↦ hb_not_B') (g₁ := f.botEmbedding)
  refine not_isInducedSubgraphFree_of_embedding ⟨⟨_, htop_inj⟩, ⟨_, hbot_inj⟩, ?_⟩ hG
  rintro ⟨i₁, l₁⟩ ⟨i₂, ⟨⟩⟩
  simp only [Function.Embedding.coeFn_mk, compl_adj, nUpsilon_adj]
  induction i₁ using Fin.cases with
  | zero => induction i₂ using Fin.cases with
    | zero => exact iff_of_false (hS_nonadj (eS l₁) (heS l₁)) (Classical.not_not.mpr rfl)
    | succ j₂ =>
      exact iff_of_true (hB'_join _ (heS l₁) _ (f.botEmbedding (j₂, ())).property)
        (Fin.succ_ne_zero j₂).symm
  | succ j₁ => induction i₂ using Fin.cases with
    | zero => exact iff_of_true (hAi (f.topEmbedding (j₁, l₁)).property) (Fin.succ_ne_zero j₁)
    | succ j₂ =>
      have h_rel := f.map_rel_iff (a := (j₁, l₁)) (b := (j₂, ()))
      simp only [induce_adj, compl_adj, nUpsilon_adj] at h_rel
      exact h_rel.trans (not_congr Fin.succ_inj.symm)

/-- If a bottom subset $B^c \subseteq B$ is $k$-covered by $A' \subseteq A$ with $|A'| \le M$, then
$B^c$ can be partitioned into $\binom{M}{k}$ pairwise disjoint subsets such that each non-empty
part is joined to a $k$-element subset $S \subseteq A'$. -/
theorem exists_partition_choose_of_isBotRCovered [Finite A] {G : BipartiteGraph A B}
    {k M : ℕ} {A' : Set A} {Bc : Set B} (hA' : A'.ncard ≤ M)
    (hcov : IsBotRCovered G k A' Bc) :
    ∃ partBc : Fin (M.choose k) → Set B,
      Pairwise (fun j₁ j₂ ↦ Disjoint (partBc j₁) (partBc j₂)) ∧
      (⋃ j : Fin (M.choose k), partBc j) = Bc ∧
      ∀ j : Fin (M.choose k),
        partBc j = ∅ ∨ ∃ S ⊆ A', S.ncard = k ∧ G.IsJoined S (partBc j) := by
  classical
  cases nonempty_fintype A
  let K : Finset (Finset A) := A'.toFinset.powersetCard k
  have hK_card : Fintype.card K ≤ M.choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Set.ncard_eq_toFinset_card' A'] at *
    exact Nat.choose_le_choose k hA'
  let eK : K ↪ Fin (Fintype.card K) := (Fintype.equivFin K).toEmbedding
  have h_has_sub : ∀ y ∈ Bc, ∃ s ∈ K, ∀ a ∈ s, G.Adj a y := fun y hy ↦ by
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Set.exists_subset_card_eq ((isBotRCovered_def _ _ _ _).mp hcov y hy)
    exact ⟨S.toFinset, Finset.mem_powersetCard.mpr
      ⟨fun a ha ↦ Set.mem_toFinset.mpr (hS_sub (Set.mem_toFinset.mp ha)).2,
       by rw [← Set.ncard_eq_toFinset_card' S, hS_card]⟩,
      fun a ha ↦ (hS_sub (Set.mem_toFinset.mp ha)).1⟩
  choose sOf hsOf_mem hsOf_adj using h_has_sub
  let idxOf : ∀ y ∈ Bc, Fin (M.choose k) := fun y hy ↦
    ⟨(eK ⟨sOf y hy, hsOf_mem y hy⟩).val,
      (eK ⟨sOf y hy, hsOf_mem y hy⟩).isLt.trans_le hK_card⟩
  let partBc : Fin (M.choose k) → Set B := fun j ↦ {y : B | ∃ hy : y ∈ Bc, idxOf y hy = j}
  refine ⟨partBc, fun _ _ hne ↦ Set.disjoint_left.mpr (fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦
      hne (h₁.symm.trans h₂)),
    by ext y; simp only [Set.mem_iUnion, partBc, Set.mem_ofPred_eq]
       exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨idxOf y hy, hy, rfl⟩⟩, fun j ↦ ?_⟩
  by_cases hj : (partBc j).Nonempty
  · rcases hj with ⟨y₀, hy₀, hidx₀⟩
    refine Or.inr ⟨(sOf y₀ hy₀ : Set A),
      fun a ha ↦ Set.mem_toFinset.mp ((Finset.mem_powersetCard.mp (hsOf_mem y₀ hy₀)).1 ha),
      by rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp (hsOf_mem y₀ hy₀)).2,
      fun a ha y ⟨hy, hidx⟩ ↦ ?_⟩
    have h_eq : sOf y hy = sOf y₀ hy₀ := congrArg Subtype.val (eK.injective
      (Fin.ext (congrArg (fun x : Fin (M.choose k) ↦ x.val) (hidx.trans hidx₀.symm))))
    exact hsOf_adj y hy a (h_eq.symm ▸ ha)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hj)

private lemma isBotRCovered_sdiff_of_isBotRCoCovered_of_min_degree [Finite A]
    {G : BipartiteGraph A B} {r : ℕ} {b : B} {A_after : Set A} {B_next : Set B}
    (hco : IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) B_next)
    (hmin : ∀ y ∈ B_next,
      (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard) :
    IsBotRCovered G r (A_after \ (G.botNeighborSet b ∩ A_after)) B_next := by
  rw [isBotRCovered_def]; intro y hy; let Ai_plus : Set A := G.botNeighborSet b ∩ A_after
  have h1 : r ≤ ((G.botNeighborSet y)ᶜ ∩ Ai_plus).ncard :=
    (isBotRCoCovered_def _ _ _ _).mp hco y hy
  have h2 : Ai_plus.ncard ≤ (G.botNeighborSet y ∩ A_after).ncard := hmin y hy
  have h3 : Ai_plus.ncard =
      (G.botNeighborSet y ∩ Ai_plus).ncard + ((G.botNeighborSet y)ᶜ ∩ Ai_plus).ncard :=
    (congrArg Set.ncard (by ext a; by_cases h : a ∈ G.botNeighborSet y <;> simp [h])).trans
      (Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1 h₁.1))
  have h4 : (G.botNeighborSet y ∩ A_after).ncard =
      (G.botNeighborSet y ∩ Ai_plus).ncard + (G.botNeighborSet y ∩ (A_after \ Ai_plus)).ncard :=
    (congrArg Set.ncard (by ext a; by_cases h : a ∈ G.botNeighborSet b <;>
      simp [Ai_plus, h])).trans
      (Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.2 h₁.2))
  dsimp [Ai_plus] at h1 h2 h3 h4; omega

private lemma exists_initial_covering_decomposition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' k r : ℕ} (hk : 1 ≤ k) (hr : (n - 1) * k + k ≤ r)
    (hG_lam : G.IsInducedSubgraphFree (nLambda n k))
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    {A_rem : Set A} {B_next : Set B} (hcov : IsBotRCovered G r A_rem B_next) :
    ∃ (A' : Set A) (Bc Bs : Set B),
      A' ⊆ A_rem ∧ A'.ncard ≤ (n - 1) * k ∧ Disjoint Bc Bs ∧ Bc ∪ Bs = B_next ∧
      IsBotRCovered G k A' Bc ∧ Bs.ncard ≤ n' * k ^ 5 := by
  by_cases hA_rem : (n - 1) * k ≤ A_rem.ncard
  · let H : BipartiteGraph ↑A_rem ↑B_next := G.induce A_rem B_next
    obtain ⟨W, Bc_sub, _, hW_card, ha_lt, hBc_cov, _, _, _, _⟩ :=
      exists_covering_subset_of_isInducedSubgraphFree_nLambda hk hk
        (hG_lam.induce A_rem B_next) (by rwa [Set.ncard_univ, Nat.card_coe_set_eq])
    let A' : Set A := Subtype.val '' W; let Bc : Set B := Subtype.val '' Bc_sub
    let Bs : Set B := B_next \ Bc
    have hA'_card : A'.ncard = (n - 1) * k := by
      rw [Set.ncard_image_of_injective W Subtype.val_injective, hW_card]
    have ha_deg : ∀ a ∈ A_rem \ A', (G.topNeighborSet a ∩ Bs).ncard < k ^ 2 := by
      intro a ⟨ha_rem, ha_not_A'⟩
      rw [← show Subtype.val '' (H.topNeighborSet ⟨a, ha_rem⟩ \ Bc_sub) =
          G.topNeighborSet a ∩ Bs by
        refine Set.ext fun y ↦ ⟨?_, ?_⟩
        · rintro ⟨⟨y', hy'⟩, ⟨hadj, hnot⟩, rfl⟩
          exact ⟨hadj, hy', fun ⟨z, hz, hzeq⟩ ↦ hnot (Subtype.ext hzeq.symm ▸ hz)⟩
        · rintro ⟨hadj, hyB, hnot⟩
          exact ⟨⟨y, hyB⟩, ⟨hadj, fun hz ↦ hnot ⟨⟨y, hyB⟩, hz, rfl⟩⟩, rfl⟩,
        Set.ncard_image_of_injective _ Subtype.val_injective, sq]
      exact ha_lt ⟨a, ha_rem⟩ (fun hW ↦ ha_not_A' ⟨⟨a, ha_rem⟩, hW, rfl⟩)
    have hBs_kcov : IsBotRCovered G k (A_rem \ A') Bs :=
      (isBotRCovered_def _ _ _ _).mpr fun y hyBs ↦ by
        have h_rcov := (isBotRCovered_def _ _ _ _).mp hcov y hyBs.1
        have h_le : (G.botNeighborSet y ∩ A_rem).ncard ≤
            (G.botNeighborSet y ∩ (A_rem \ A')).ncard + A'.ncard :=
          (Set.ncard_le_ncard (t := (G.botNeighborSet y ∩ (A_rem \ A')) ∪ A') (by
            rintro a ⟨h1, h2⟩; by_cases haA' : a ∈ A'
            exacts [Or.inr haA', Or.inl ⟨h1, h2, haA'⟩])).trans (Set.ncard_union_le _ _)
        omega
    have hBs_bound : Bs.ncard ≤ n' * k ^ 5 := by
      let Hs : BipartiteGraph ↑Bs ↑(A_rem \ A') := G.swap.induce Bs (A_rem \ A')
      have hG_swap : G.swap.IsInducedSubgraphFree (nLambda n' k) := by
        rwa [← isInducedSubgraphFree_swap_iff, swap_swap, nLambda_swap]
      have hHs_bot : ∀ a : ↑(A_rem \ A'), (Hs.botNeighborSet a).ncard ≤ k ^ 2 := fun a ↦ by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard (t := G.topNeighborSet a.val ∩ Bs)
          (by rintro _ ⟨y, h, rfl⟩; exact ⟨h, y.property⟩)).trans (ha_deg a.val a.property).le
      have h_univ : {y : ↑Bs | k ≤ (Hs.topNeighborSet y).ncard} = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ by
          change k ≤ (Hs.topNeighborSet y).ncard
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
            show Subtype.val '' Hs.topNeighborSet y = G.botNeighborSet y.val ∩ (A_rem \ A') by
              ext a; simp [Hs, mem_botNeighborSet]]
          exact (isBotRCovered_def _ _ _ _).mp hBs_kcov y.val y.property
      have h_bound := ncard_le_of_isInducedSubgraphFree_nLambda_of_botNeighborSet_ncard_le hk
        (hG_swap.induce Bs (A_rem \ A')) hHs_bot
      rw [h_univ, Set.ncard_univ, Nat.card_coe_set_eq] at h_bound
      rwa [show n' * k * (k ^ 2) ^ 2 = n' * k ^ 5 by
        rw [← pow_mul, Nat.mul_assoc, ← pow_succ']] at h_bound
    refine ⟨A', Bc, Bs, by rintro _ ⟨a, _, rfl⟩; exact a.property, hA'_card.le,
      disjoint_sdiff_self_right,
      Set.union_sdiff_cancel (by rintro _ ⟨b, _, rfl⟩; exact b.property), ?_, hBs_bound⟩
    rw [isBotRCovered_def]; rintro _ ⟨b, hb_mem, rfl⟩
    have hb := (isBotRCovered_def _ _ _ _).mp hBc_cov b hb_mem
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at hb
    exact hb.trans (Set.ncard_le_ncard
      (by rintro _ ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, a, h2, rfl⟩))
  · push Not at hA_rem
    have hB_empty : B_next = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
      have := (isBotRCovered_def _ _ _ _).mp hcov y hy
      have := Set.ncard_le_ncard (s := G.botNeighborSet y ∩ A_rem) Set.inter_subset_right; omega
    exact hB_empty ▸ ⟨A_rem, ∅, ∅, Set.Subset.rfl, hA_rem.le, disjoint_bot_left,
      Set.empty_union ∅, (isBotRCovered_def _ _ _ _).mpr fun _ h ↦ False.elim h, by simp⟩

/-- Initial-case partition (sharp bound): if $b \in B$ is adjacent to all of
$A_i \subseteq A_{\mathrm{after}}$, $B_{\mathrm{next}}$ is $r$-co-covered by
$N_G(b) \cap A_{\mathrm{after}}$ with $b$ minimizing $|N_G(y) \cap A_{\mathrm{after}}|$ over
$y \in B_{\mathrm{next}}$, and $G$ is
$(n\Lambda_k, n'\varUpsilon_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}})$-free, then
$B_{\mathrm{next}}$ partitions into $\binom{(n - 1)k}{k} + n' k^5$ pairwise disjoint parts
$B_{(i+1)l}$ such that $G[A_i, B_{(i+1)l}]$ is
$\overline{(m' - 1)\varUpsilon_k}^{\mathrm{bip}}$-free. -/
theorem exists_initial_case_partition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' m' k r : ℕ} (hk : 1 ≤ k) (hm' : 3 ≤ m')
    (hr : (n - 1) * k + k ≤ r) (hG_lam : G.IsInducedSubgraphFree (nLambda n k))
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    {b : B} {A_after Ai : Set A} {B_next : Set B}
    (hAi : Ai ⊆ G.botNeighborSet b ∩ A_after)
    (hco : IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) B_next)
    (hmin : ∀ y ∈ B_next,
      (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard) :
    let p : ℕ := ((n - 1) * k).choose k + n' * k ^ 5
    ∃ partB : Fin p → Set B,
      Pairwise (fun l₁ l₂ ↦ Disjoint (partB l₁) (partB l₂)) ∧
      (⋃ l : Fin p, partB l) = B_next ∧
      ∀ l : Fin p, (G.induce Ai (partB l)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl := by
  intro p
  obtain ⟨A', Bc, Bs, hA'_sub, hA'_card, h_disj_cs, h_union_cs, hBc_cov, hBs_bound⟩ :=
    exists_initial_covering_decomposition hk hr hG_lam hG_ups
      (isBotRCovered_sdiff_of_isBotRCoCovered_of_min_degree hco hmin)
  obtain ⟨partBc, hBc_disj, hBc_union, hBc_prop⟩ :=
    exists_partition_choose_of_isBotRCovered hA'_card hBc_cov
  obtain ⟨partBs, hBs_disj, hBs_union, hBs_card⟩ :=
    exists_singleton_partition_of_ncard_le hBs_bound
  refine ⟨fun l ↦ Sum.elim partBc partBs (finSumFinEquiv.symm l),
    pairwise_disjoint_sumPartition hBc_disj (fun j ↦ hBc_union ▸ Set.subset_iUnion partBc j)
      hBs_disj (fun j ↦ hBs_union ▸ Set.subset_iUnion partBs j) h_disj_cs,
    (iUnion_sumPartition hBc_union hBs_union).trans h_union_cs, fun l ↦ ?_⟩
  dsimp only; rcases finSumFinEquiv.symm l with j | j
  · dsimp only [Sum.elim_inl]
    exact (hBc_prop j).elim
      (fun he ↦ he ▸ isInducedSubgraphFree_compl_nUpsilon_of_ncard_bot_le_one (by omega) Ai
        (by simp))
      (fun ⟨S, hSA', hS_card, hS_join⟩ ↦
        isInducedSubgraphFree_compl_nUpsilon_of_coStar_extension hk hG_compl_ups
          (hAi.trans Set.inter_subset_left)
          (fun a haS hab ↦ (hA'_sub (hSA' haS)).2 ⟨hab, (hA'_sub (hSA' haS)).1⟩)
          hS_card.ge hS_join)
  · exact isInducedSubgraphFree_compl_nUpsilon_of_ncard_bot_le_one (by omega) Ai (hBs_card j)

/-- Initial-case partition with uniform bound $\pi_1(n, k)$: under the hypotheses of
`exists_initial_case_partition` with $n', n'' \le n$, $B_{\mathrm{next}}$ partitions into
`starCoverPi1 n k` $= \binom{nk}{k} + nk^5$ pairwise disjoint subsets $B_{(i+1)l}$ such that
$G[A_i, B_{(i+1)l}]$ is $\overline{(m' - 1)\varUpsilon_k}^{\mathrm{bip}}$-free. -/
theorem exists_initial_case_partition_pi1 [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' n'' m' k r : ℕ} (hk : 1 ≤ k) (hm' : 3 ≤ m')
    (hn' : n' ≤ n) (hn'' : n'' ≤ n) (hr : (n - 1) * k + k ≤ r)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    {b : B} {A_after Ai : Set A} {B_next : Set B}
    (hAi : Ai ⊆ G.botNeighborSet b ∩ A_after)
    (hco : IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) B_next)
    (hmin : ∀ y ∈ B_next,
      (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard) :
    ∃ partB : Fin (starCoverPi1 n k) → Set B,
      Pairwise (fun l₁ l₂ ↦ Disjoint (partB l₁) (partB l₂)) ∧
      (⋃ l : Fin (starCoverPi1 n k), partB l) = B_next ∧
      ∀ l : Fin (starCoverPi1 n k),
        (G.induce Ai (partB l)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl := by
  obtain ⟨partB₀, h_disj₀, h_union₀, h_free₀⟩ := exists_initial_case_partition hk hm' hr
    (hG_lam.mono_right ⟨nLambdaEmbeddingOfLe hn'' le_rfl⟩) hG_ups hG_compl_ups hAi hco hmin
  refine ⟨padPartition partB₀, pairwise_disjoint_padPartition h_disj₀,
    iUnion_padPartition (by
      rw [starCoverPi1_def]
      exact Nat.add_le_add
        (Nat.choose_le_choose k (Nat.mul_le_mul_right k (Nat.sub_le n 1)))
        (Nat.mul_le_mul_right (k ^ 5) hn')) h_union₀, fun l ↦ ?_⟩
  by_cases hlt : l.val < ((n - 1) * k).choose k + n' * k ^ 5
  · rw [padPartition, dite_eq_left hlt]; exact h_free₀ ⟨l.val, hlt⟩
  · rw [padPartition, dite_eq_right hlt]
    exact isInducedSubgraphFree_compl_nUpsilon_of_ncard_bot_le_one (by omega) Ai (by simp)

end InitialCasePartition

section GeneralCaseAndDiagonalPartitions

variable {A B : Type*}

/-- Dual co-star extension: if $G = (A, B, \mathcal{E})$ is
$\overline{m''\Lambda_k}^{\mathrm{bip}}$-free, $v \in A$ is adjacent to every vertex of
$B' \subseteq B$, $S \subseteq B \setminus N_G(v)$ has size at least $k \ge 1$, and $A'$ is joined
to $S$, then $G[A', B']$ is $\overline{(m'' - 1)\Lambda_k}^{\mathrm{bip}}$-free. -/
theorem isInducedSubgraphFree_compl_nLambda_of_coStar_extension [Finite B]
    {G : BipartiteGraph A B} {m'' k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsInducedSubgraphFree (nLambda m'' k).compl)
    {v : A} {A' : Set A} {B' S : Set B} (hB' : B' ⊆ G.topNeighborSet v)
    (hS_nonadj : ∀ y ∈ S, ¬ G.Adj v y) (hS_card : k ≤ S.ncard) (hA'_join : G.IsJoined A' S) :
    (G.induce A' B').IsInducedSubgraphFree (nLambda (m'' - 1) k).compl := by
  have hG_swap : G.swap.IsInducedSubgraphFree (nUpsilon m'' k).compl := by
    rwa [← isInducedSubgraphFree_swap_iff, swap_swap, swap_compl, nUpsilon_swap]
  have h_res := isInducedSubgraphFree_compl_nUpsilon_of_coStar_extension hk hG_swap hB' hS_nonadj
    hS_card ((isJoined_swap_iff G A' S).mpr hA'_join)
  rwa [← isInducedSubgraphFree_swap_iff, swap_compl, nLambda_swap]

/-- If a top subset $A^c \subseteq A$ is $r$-covered by $B' \subseteq B$ with $|B'| \le M$, then
$A^c$ can be partitioned into $\binom{M}{r}$ pairwise disjoint subsets such that each non-empty
part is joined to an $r$-element subset $F \subseteq B'$. -/
theorem exists_partition_choose_of_isTopRCovered [Finite B] {G : BipartiteGraph A B}
    {r M : ℕ} {B' : Set B} {Ac : Set A} (hB' : B'.ncard ≤ M)
    (hcov : IsTopRCovered G r B' Ac) :
    ∃ partAc : Fin (M.choose r) → Set A,
      Pairwise (fun j₁ j₂ ↦ Disjoint (partAc j₁) (partAc j₂)) ∧
      (⋃ j : Fin (M.choose r), partAc j) = Ac ∧
      ∀ j : Fin (M.choose r),
        partAc j = ∅ ∨ ∃ F ⊆ B', F.ncard = r ∧ G.IsJoined (partAc j) F := by
  obtain ⟨partAc, hdisj, hunion, hprop⟩ :=
    exists_partition_choose_of_isBotRCovered (G := G.swap) hB'
      ((isBotRCovered_swap_iff G r B' Ac).mpr hcov)
  exact ⟨partAc, hdisj, hunion, fun j ↦ (hprop j).imp_right fun ⟨F, hFB', hFc, hjoin⟩ ↦
    ⟨F, hFB', hFc, (isJoined_swap_iff G (partAc j) F).mp hjoin⟩⟩

/-- General-case superdiagonal partition from a co-covering witness: $A_i$ partitions into
`starCoverPi2 n r` $= \binom{(n - 1)r}{r}$ pairwise disjoint subsets $A_{il}$ and there exists
$B_{\mathrm{ss}} \subseteq B_{\mathrm{next}}$ of size at most
`starCoverPi3 n r k` $= (n - 1)r(k + 1)$ such that
$G[A_{il}, B_{\mathrm{next}} \setminus B_{\mathrm{ss}}]$ is
$\overline{(m'' - 1)\Lambda_k}^{\mathrm{bip}}$-free. -/
theorem exists_general_case_partition_of_coCovering [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n m'' k r : ℕ} (hk : 1 ≤ k) (hm'' : 3 ≤ m'')
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl)
    {Acc Ai : Set A} {Bi_plus Bi_prime B_next : Set B}
    (hBi_prime_card : Bi_prime.ncard ≤ (n - 1) * r) (hAi_cov : IsTopRCovered G r Bi_prime Ai)
    (hBi_inter_card : (Bi_plus ∩ B_next).ncard ≤ (n - 1) * r) (hAcc_card : Acc.ncard ≤ n - 1)
    (hAcc_codeg : ∀ a ∈ Acc, ((B_next \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r)
    (hAcc_pigeonhole : ∀ F ⊆ Bi_prime, F.ncard = r →
      ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard) :
    ∃ (partA : Fin (starCoverPi2 n r) → Set A) (B_ss : Set B),
      Pairwise (fun l₁ l₂ ↦ Disjoint (partA l₁) (partA l₂)) ∧
      (⋃ l : Fin (starCoverPi2 n r), partA l) = Ai ∧ B_ss ⊆ B_next ∧
      B_ss.ncard ≤ starCoverPi3 n r k ∧
      ∀ l : Fin (starCoverPi2 n r),
        (G.induce (partA l) (B_next \ B_ss)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl := by
  classical
  cases nonempty_fintype A
  obtain ⟨partA, hA_disj, hA_union, hA_prop⟩ :=
    exists_partition_choose_of_isTopRCovered hBi_prime_card hAi_cov
  let B_sc : Set B := ⋃ a ∈ Acc, ((B_next \ Bi_plus) \ G.topNeighborSet a)
  let B_ss : Set B := B_sc ∪ (Bi_plus ∩ B_next)
  have hB_sc_card : B_sc.ncard ≤ (n - 1) * (k * r) := by
    have h : ∀ s : Finset A,
        (∀ a ∈ s, ((B_next \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) →
        (⋃ a ∈ s, ((B_next \ Bi_plus) \ G.topNeighborSet a)).ncard ≤ s.card * (k * r) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hs a (Finset.mem_insert_self a s))
          (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)))
    have h1 := h Acc.toFinset fun a ha ↦ hAcc_codeg a (Set.mem_toFinset.mp ha)
    simp only [Set.mem_toFinset, ← Set.ncard_eq_toFinset_card' Acc] at h1
    exact h1.trans (Nat.mul_le_mul_right (k * r) hAcc_card)
  have hB_ss_card : B_ss.ncard ≤ starCoverPi3 n r k := by
    rw [starCoverPi3_def]
    exact ((Set.ncard_union_le _ _).trans (Nat.add_le_add hB_sc_card hBi_inter_card)).trans_eq
      (by rw [Nat.mul_comm k r, ← Nat.mul_assoc, Nat.mul_succ])
  refine ⟨partA, B_ss, hA_disj, hA_union,
    Set.union_subset (fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨_, _, ⟨h, _⟩, _⟩; exact h)
      Set.inter_subset_right, hB_ss_card, fun l ↦ ?_⟩
  rcases hA_prop l with h_empty | ⟨F, hF_sub, hF_card, hF_join⟩
  · rw [h_empty]
    exact isInducedSubgraphFree_compl_nLambda_of_ncard_top_le_one (by omega) _ (by simp)
  · obtain ⟨v, hvAcc, hv_nonadj⟩ := hAcc_pigeonhole F hF_sub hF_card
    have hv_join : B_next \ B_ss ⊆ G.topNeighborSet v := fun y ⟨hy_next, hy_not_ss⟩ ↦ by
      by_contra hnot_adj
      have hyBi : y ∉ Bi_plus := fun h ↦ hy_not_ss (Set.mem_union_right _ ⟨h, hy_next⟩)
      exact hy_not_ss (Set.mem_union_left _
        (Set.mem_biUnion hvAcc ⟨⟨hy_next, hyBi⟩, hnot_adj⟩))
    exact isInducedSubgraphFree_compl_nLambda_of_coStar_extension (S := F \ G.topNeighborSet v) hk
      hG_compl_lam hv_join (fun _ hy ↦ hy.2) hv_nonadj (hF_join.mono subset_rfl Set.sdiff_subset)

/-- General-case superdiagonal partition combining co-covering extraction and bag splitting. -/
theorem exists_general_case_partition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n m'' k r : ℕ} (hk : 1 ≤ k) (hm'' : 3 ≤ m'')
    (hm''_le : m'' ≤ n) (hr : (n - 1) * k ≤ r)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl)
    {A_prev_plus : Set A} {B_rem : Set B} (hA_card : (n - 1) * r ≤ A_prev_plus.ncard) :
    ∃ (A_prev_prime : Set A) (Bi_plus : Set B) (Acc : Set A),
      A_prev_prime ⊆ A_prev_plus ∧ A_prev_prime.ncard = (n - 1) * r ∧
      Bi_plus ⊆ B_rem ∧ IsBotRCoCovered G r A_prev_prime Bi_plus ∧
      Acc ⊆ {a ∈ A_prev_plus | ((B_rem \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r} ∧
      Acc.ncard = n - 1 ∧
      ∀ {Bi_prime B_next : Set B} {Ai : Set A},
        Bi_prime ⊆ Bi_plus → Bi_prime.ncard ≤ (n - 1) * r →
        IsTopRCovered G r Bi_prime Ai → B_next ⊆ B_rem →
        (Bi_plus ∩ B_next).ncard ≤ (n - 1) * r →
        ∃ (partA : Fin (starCoverPi2 n r) → Set A) (B_ss : Set B),
          Pairwise (fun l₁ l₂ ↦ Disjoint (partA l₁) (partA l₂)) ∧
          (⋃ l : Fin (starCoverPi2 n r), partA l) = Ai ∧ B_ss ⊆ B_next ∧
          B_ss.ncard ≤ starCoverPi3 n r k ∧
          ∀ l : Fin (starCoverPi2 n r),
            (G.induce (partA l) (B_next \ B_ss)).IsInducedSubgraphFree
              (nLambda (m'' - 1) k).compl := by
  obtain ⟨A_prev_prime, Bi_plus, Acc, hAp_sub, hAp_card, hBi_sub, hBi_rco, _, _,
      hAcc_in, hAcc_card, _, hAcc_Bnext, hAcc_pigeonhole⟩ :=
    exists_coCovering_subset_of_isInducedSubgraphFree_compl_nLambda (by omega) hk hm''_le hr
      hG_compl_lam hA_card
  exact ⟨A_prev_prime, Bi_plus, Acc, hAp_sub, hAp_card, hBi_sub, hBi_rco,
    fun _ ha ↦ let ⟨h₁, h₂⟩ := hAcc_in ha; ⟨h₁, h₂.le⟩, hAcc_card,
    fun hBi_prime_sub hBi_prime_card hAi_cov hB_next_sub hBi_inter_card ↦
      exists_general_case_partition_of_coCovering hk hm'' hG_compl_lam hBi_prime_card hAi_cov
        hBi_inter_card hAcc_card.le (hAcc_Bnext _ hB_next_sub)
        (fun F hF hF_card ↦ hAcc_pigeonhole F (hF.trans hBi_prime_sub) hF_card.ge)⟩

/-- Diagonal-bag partition when $A_i$ and $B_i$ are completely joined: $B_i$ partitions into
`starCoverPi2 n r` pairwise disjoint parts with empty residual set $A_i^{\mathrm{ss}} = \emptyset$
so that $G[A_i \setminus A_i^{\mathrm{ss}}, B_{il}]$ is $(n' - 1)\varUpsilon_k$-free. -/
theorem exists_diag_partition_of_complete {G : BipartiteGraph A B} {n n' k r : ℕ}
    (hn : 2 ≤ n) (hn' : 3 ≤ n') (hk : 1 ≤ k) {Ai : Set A} {Bi : Set B}
    (hjoin : G.IsJoined Ai Bi) :
    ∃ (partB : Fin (starCoverPi2 n r) → Set B) (A_ss : Set A),
      Pairwise (fun l₁ l₂ ↦ Disjoint (partB l₁) (partB l₂)) ∧
      (⋃ l : Fin (starCoverPi2 n r), partB l) = Bi ∧ A_ss ⊆ Ai ∧
      A_ss.ncard ≤ starCoverPi3 n r k ∧
      ∀ l : Fin (starCoverPi2 n r),
        (G.induce (Ai \ A_ss) (partB l)).IsInducedSubgraphFree (nUpsilon (n' - 1) k) := by
  have hpos : 1 ≤ starCoverPi2 n r := by
    rw [starCoverPi2_def]
    exact Nat.choose_pos (by simpa using Nat.mul_le_mul_right r (by omega : 1 ≤ n - 1))
  refine ⟨padPartition (fun _ : Fin 1 ↦ Bi), ∅,
    pairwise_disjoint_padPartition fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _)),
    iUnion_padPartition hpos (by ext; simp), Set.empty_subset Ai, by simp, fun l ↦ ?_⟩
  exact isInducedSubgraphFree_nUpsilon_of_joined (by omega) hk fun a ha b hb ↦ by
    dsimp [padPartition] at hb; split_ifs at hb with h; exacts [hjoin a ha.1 b hb, False.elim hb]

/-- Diagonal-bag partition from a covering witness, factored by complement-and-swap duality from
`exists_general_case_partition_of_coCovering`: $B_i$ partitions into `starCoverPi2 n r` pairwise
disjoint parts $B_{il}$ and there exists $A_i^{\mathrm{ss}} \subseteq A_i$ of size at most
`starCoverPi3 n r k` $= (n - 1)r(k + 1)$ such that $G[A_i \setminus A_i^{\mathrm{ss}}, B_{il}]$
is $(n' - 1)\varUpsilon_k$-free. -/
theorem exists_general_case_diag_partition_of_covering [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' k r : ℕ} (hk : 1 ≤ k) (hn' : 3 ≤ n')
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    {Bcc Bi : Set B} {A_prev_plus A_prev_prime Ai : Set A}
    (hAp_card : A_prev_prime.ncard ≤ (n - 1) * r)
    (hBi_cocov : IsBotRCoCovered G r A_prev_prime Bi)
    (hAp_inter_card : (A_prev_plus ∩ Ai).ncard ≤ (n - 1) * r) (hBcc_card : Bcc.ncard ≤ n - 1)
    (hBcc_deg : ∀ b ∈ Bcc, ((Ai \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r)
    (hBcc_pigeonhole : ∀ F ⊆ A_prev_prime, F.ncard = r →
      ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard) :
    ∃ (partB : Fin (starCoverPi2 n r) → Set B) (A_ss : Set A),
      Pairwise (fun l₁ l₂ ↦ Disjoint (partB l₁) (partB l₂)) ∧
      (⋃ l : Fin (starCoverPi2 n r), partB l) = Bi ∧ A_ss ⊆ Ai ∧
      A_ss.ncard ≤ starCoverPi3 n r k ∧
      ∀ l : Fin (starCoverPi2 n r),
        (G.induce (Ai \ A_ss) (partB l)).IsInducedSubgraphFree (nUpsilon (n' - 1) k) := by
  have hH_compl_lam : G.compl.swap.IsInducedSubgraphFree (nLambda n' k).compl := by
    rwa [← isInducedSubgraphFree_swap_iff, swap_swap, swap_compl, nLambda_swap,
      ← isInducedSubgraphFree_compl_iff, compl_compl, compl_compl]
  obtain ⟨partB, A_ss, hB_disj, hB_union, hA_ss_sub, hA_ss_card, h_free⟩ :=
    exists_general_case_partition_of_coCovering hk hn' hH_compl_lam hAp_card
      ((isTopRCovered_swap_iff G.compl r A_prev_prime Bi).mpr
        ((isBotRCovered_compl_iff G r A_prev_prime Bi).mpr hBi_cocov))
      hAp_inter_card hBcc_card hBcc_deg hBcc_pigeonhole
  refine ⟨partB, A_ss, hB_disj, hB_union, hA_ss_sub, hA_ss_card, fun l ↦ ?_⟩
  have hl := (isInducedSubgraphFree_swap_iff _ _).mpr (h_free l)
  rw [swap_compl (nLambda (n' - 1) k), nLambda_swap, induce_swap, swap_swap, induce_compl] at hl
  exact (isInducedSubgraphFree_compl_iff _ _).mp hl

end GeneralCaseAndDiagonalPartitions

section StarBagDecompositionAndRefinement

variable {A B : Type*}

/-- A star-bag decomposition of length $z$ for a bipartite graph $G = (A, B, \mathcal{E})$,
extending a forward $d$-join template (`ForwardJoinTemplate G z d`) with a distinguished index
subset $I \subseteq \{0, \dots, z - 1\}$ and covering/co-covering witnesses for each initial
superdiagonal step ($i \in I$), general superdiagonal step ($i \notin I$), and diagonal bag. -/
@[ext]
structure StarBagDecomposition (G : BipartiteGraph A B) (z n k r d : ℕ) extends
    ForwardJoinTemplate G z d where
  /-- The distinguished subset of starting-point indices $I \subseteq \{0, \dots, z - 1\}$. -/
  indexSet : Set (Fin z)
  /-- Initial-case witness for $i \in I$ and $j = i + 1$. -/
  initial_step : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ indexSet →
    ∃ (b : B) (A_after : Set A),
      bagA i ⊆ G.botNeighborSet b ∩ A_after ∧
      IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) (bagB j) ∧
      ∀ y ∈ bagB j,
        (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard
  /-- General-case co-covering witness for $i \notin I$ and $j = i + 1$. -/
  general_superdiag_step : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ indexSet →
    ∃ (Acc : Set A) (Bi_plus Bi_prime : Set B),
      Bi_prime.ncard ≤ (n - 1) * r ∧ IsTopRCovered G r Bi_prime (bagA i) ∧
      (Bi_plus ∩ bagB j).ncard ≤ (n - 1) * r ∧ Acc.ncard ≤ n - 1 ∧
      (∀ a ∈ Acc, ((bagB j \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
      (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard)
  /-- Diagonal-bag witness for each $i$: either $A_i$ and $B_i$ are joined, or there is a dual
  covering witness on $(\overline{G}^{\mathrm{bip}})^{\top}$. -/
  diag_step : ∀ i : Fin z,
    G.IsJoined (bagA i) (bagB i) ∨
    ∃ (Bcc : Set B) (A_prev_plus A_prev_prime : Set A),
      A_prev_prime.ncard ≤ (n - 1) * r ∧ IsBotRCoCovered G r A_prev_prime (bagB i) ∧
      (A_prev_plus ∩ bagA i).ncard ≤ (n - 1) * r ∧ Bcc.ncard ≤ n - 1 ∧
      (∀ b ∈ Bcc, ((bagA i \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
      (∀ F ⊆ A_prev_prime, F.ncard = r →
        ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard)

/-- For a finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph equipped with a
`StarBagDecomposition`, each bag $A_i$ and $B_i$ refines into `starCoverPiMax n r k ^ 2` pairwise
disjoint sub-bags satisfying diagonal $(n' - 1)\varUpsilon_k$-freeness and superdiagonal
$\overline{(m' - 1)\varUpsilon_k}^{\mathrm{bip}}$-freeness (for $i \in I$) or
$\overline{(m'' - 1)\Lambda_k}^{\mathrm{bip}}$-freeness (for $i \notin I$). -/
theorem StarBagDecomposition.exists_refined_partition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {z n n' n'' m' m'' k r d : ℕ}
    (P : StarBagDecomposition G z n k r d)
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k) (hn'_le : n' ≤ n)
    (hn''_le : n'' ≤ n) (hr : (n - 1) * k + k ≤ r)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    let q : ℕ := starCoverPiMax n r k ^ 2
    ∃ (subA : Fin z → Fin q → Set A) (subB : Fin z → Fin q → Set B),
      (∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h))) ∧
      (∀ i : Fin z, (⋃ g : Fin q, subA i g) = P.bagA i) ∧
      (∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h))) ∧
      (∀ i : Fin z, (⋃ h : Fin q, subB i h) = P.bagB i) ∧
      (∀ (i : Fin z) (g h : Fin q),
        (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k)) ∧
      (∀ (i j : Fin z), j.val = i.val + 1 → i ∈ P.indexSet → ∀ g h : Fin q,
        (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl) ∧
      (∀ (i j : Fin z), j.val = i.val + 1 → i ∉ P.indexSet → ∀ g h : Fin q,
        (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl) := by
  classical
  intro q; let M : ℕ := starCoverPiMax n r k; have hn : 2 ≤ n := by omega
  have hM2 : 2 ≤ M := two_le_starCoverPiMax hn hk
  choose subB_diag A_ss hB_diag_disj hB_diag_union hA_ss_sub hA_ss_card h_diag_free using
    fun i : Fin z ↦ (P.diag_step i).elim (exists_diag_partition_of_complete hn hn' hk)
      fun ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ ↦
        exists_general_case_diag_partition_of_covering hk hn' hG_ups h1 h2 h3 h4 h5 h6
  have hA_ref : ∀ i : Fin z, ∃ subAi : Fin (M ^ 2) → Set A,
      Pairwise (fun g₁ g₂ ↦ Disjoint (subAi g₁) (subAi g₂)) ∧
      (⋃ g : Fin (M ^ 2), subAi g) = P.bagA i ∧
      (∀ g : Fin (M ^ 2), subAi g ⊆ P.bagA i \ A_ss i ∨ (subAi g).ncard ≤ 1) ∧
      (∀ j : Fin z, j.val = i.val + 1 → i ∉ P.indexSet →
        ∃ B_ss ⊆ P.bagB j, B_ss.ncard ≤ starCoverPi3 n r k ∧ ∀ g : Fin (M ^ 2),
          (G.induce (subAi g) (P.bagB j \ B_ss)).IsInducedSubgraphFree
            (nLambda (m'' - 1) k).compl) := fun i ↦ by
    by_cases h_next : ∃ j : Fin z, j.val = i.val + 1 ∧ i ∉ P.indexSet
    · rcases h_next with ⟨j₀, hj₀, hi_not⟩
      obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ := P.general_superdiag_step i j₀ hj₀ hi_not
      obtain ⟨subA_gen, B_ss, hA_gen_disj, hA_gen_union, hB_ss_sub, hB_ss_card, hA_gen_free⟩ :=
        exists_general_case_partition_of_coCovering hk hm'' hG_compl_lam h1 h2 h3 h4 h5 h6
      obtain ⟨subAi, hAi_disj, hAi_union, hAi_prop⟩ :=
        exists_sdiff_singleton_refinement (starCoverPi2_le_starCoverPiMax n r k) hM2 hA_gen_disj
          hA_gen_union (hA_ss_sub i) ((hA_ss_card i).trans (starCoverPi3_le_starCoverPiMax n r k))
      refine ⟨subAi, hAi_disj, hAi_union,
        fun g ↦ (hAi_prop g).imp (fun ⟨_, _, hs⟩ ↦ hs) id, fun j hj _ ↦ ?_⟩
      obtain rfl : j = j₀ := Fin.ext (hj.trans hj₀.symm)
      exact ⟨B_ss, hB_ss_sub, hB_ss_card, fun g ↦ (hAi_prop g).elim
        (fun ⟨l, hsub_l, _⟩ ↦ (hA_gen_free l).induce_mono hsub_l subset_rfl)
        (isInducedSubgraphFree_compl_nLambda_of_ncard_top_le_one (by omega) _)⟩
    · push Not at h_next
      obtain ⟨subAi, hAi_disj, hAi_union, hAi_prop⟩ :=
        exists_sdiff_singleton_refinement (p := 1) (part₀ := fun _ ↦ P.bagA i) (by omega) hM2
          (fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _))) (by ext; simp) (hA_ss_sub i)
          ((hA_ss_card i).trans (starCoverPi3_le_starCoverPiMax n r k))
      exact ⟨subAi, hAi_disj, hAi_union,
        fun g ↦ (hAi_prop g).imp (fun ⟨_, _, hs⟩ ↦ hs) id,
        fun j hj hi ↦ False.elim (hi (h_next j hj))⟩
  choose subA hsubA_disj hsubA_union hsubA_diag hsubA_sup using hA_ref
  have hB_ref : ∀ j : Fin z, ∃ subBj : Fin (M ^ 2) → Set B,
      Pairwise (fun h₁ h₂ ↦ Disjoint (subBj h₁) (subBj h₂)) ∧
      (⋃ h : Fin (M ^ 2), subBj h) = P.bagB j ∧
      (∀ h : Fin (M ^ 2),
        (∃ l : Fin (starCoverPi2 n r), subBj h ⊆ subB_diag j l) ∨ (subBj h).ncard ≤ 1) ∧
      (∀ i : Fin z, j.val = i.val + 1 → i ∈ P.indexSet → ∀ g h : Fin (M ^ 2),
        (G.induce (subA i g) (subBj h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl) ∧
      (∀ i : Fin z, j.val = i.val + 1 → i ∉ P.indexSet → ∀ g h : Fin (M ^ 2),
        (G.induce (subA i g) (subBj h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl) :=
    fun j ↦ by
    by_cases h_prev : ∃ i : Fin z, j.val = i.val + 1
    · rcases h_prev with ⟨i₀, hi₀⟩
      by_cases hi₀_mem : i₀ ∈ P.indexSet
      · obtain ⟨_, _, hAi, hco, hmin⟩ := P.initial_step i₀ j hi₀ hi₀_mem
        obtain ⟨subB_init, hB_init_disj, hB_init_union, hB_init_free⟩ :=
          exists_initial_case_partition_pi1 hk hm' hn'_le hn''_le hr hG_ups hG_lam hG_compl_ups
            hAi hco hmin
        obtain ⟨subBj, hBj_disj, hBj_union, hBj_prop⟩ :=
          exists_inter_refinement (starCoverPi2_le_starCoverPiMax n r k)
            (starCoverPi1_le_starCoverPiMax n r k) (hB_diag_disj j) (hB_diag_union j)
            hB_init_disj hB_init_union
        refine ⟨subBj, hBj_disj, hBj_union,
          fun h ↦ (hBj_prop h).elim (fun he ↦ Or.inr (by simp [he]))
            (fun ⟨l₁, _, hs, _⟩ ↦ Or.inl ⟨l₁, hs⟩), fun i hij _ g h ↦ ?_,
          fun i hij hi ↦ False.elim (hi ((Fin.ext (by omega) : i = i₀) ▸ hi₀_mem))⟩
        obtain rfl : i = i₀ := Fin.ext (by omega)
        exact (hBj_prop h).elim
          (fun he ↦ he ▸ isInducedSubgraphFree_compl_nUpsilon_of_ncard_bot_le_one (by omega) _
            (by simp))
          (fun ⟨_, l₂, _, hsub₂⟩ ↦ (hB_init_free l₂).induce_mono
            (hsubA_union i ▸ Set.subset_iUnion (subA i) g) hsub₂)
      · obtain ⟨B_ss, hB_ss_sub, hB_ss_card, hB_ss_free⟩ := hsubA_sup i₀ j hi₀ hi₀_mem
        obtain ⟨subBj, hBj_disj, hBj_union, hBj_prop⟩ :=
          exists_sdiff_singleton_refinement (starCoverPi2_le_starCoverPiMax n r k) hM2
            (hB_diag_disj j) (hB_diag_union j) hB_ss_sub
            (hB_ss_card.trans (starCoverPi3_le_starCoverPiMax n r k))
        refine ⟨subBj, hBj_disj, hBj_union,
          fun h ↦ (hBj_prop h).imp (fun ⟨l, hl, _⟩ ↦ ⟨l, hl⟩) id,
          fun i hij hi ↦ False.elim (hi₀_mem ((Fin.ext (by omega) : i = i₀) ▸ hi)),
          fun i hij _ g h ↦ ?_⟩
        obtain rfl : i = i₀ := Fin.ext (by omega)
        exact (hBj_prop h).elim (fun ⟨_, _, hs⟩ ↦ (hB_ss_free g).induce_mono subset_rfl hs)
          (isInducedSubgraphFree_compl_nLambda_of_ncard_bot_le_one (by omega) hk _)
    · push Not at h_prev
      obtain ⟨subBj, hBj_disj, hBj_union, hBj_prop⟩ :=
        exists_sdiff_singleton_refinement (starCoverPi2_le_starCoverPiMax n r k) hM2
          (hB_diag_disj j) (hB_diag_union j) (Set.empty_subset (P.bagB j)) (by simp)
      exact ⟨subBj, hBj_disj, hBj_union,
        fun h ↦ (hBj_prop h).imp (fun ⟨l, hl, _⟩ ↦ ⟨l, hl⟩) id,
        fun i hij _ ↦ False.elim (h_prev i hij), fun i hij _ ↦ False.elim (h_prev i hij)⟩
  choose subB hsubB_disj hsubB_union hsubB_diag hsubB_mem hsubB_notMem using hB_ref
  exact ⟨subA, subB, hsubA_disj, hsubA_union, hsubB_disj, hsubB_union,
    fun i g h ↦ (hsubA_diag i g).elim
      (fun hA_sdiff ↦ (hsubB_diag i h).elim
        (fun ⟨l, hB_l⟩ ↦ (h_diag_free i l).induce_mono hA_sdiff hB_l)
        (isInducedSubgraphFree_nUpsilon_of_ncard_bot_le_one (by omega) _))
      (isInducedSubgraphFree_nUpsilon_of_ncard_top_le_one (by omega) hk _),
    fun i j hij hi g h ↦ hsubB_mem j i hij hi g h,
    fun i j hij hi g h ↦ hsubB_notMem j i hij hi g h⟩

/-- Restricting the refined bag partition of a `StarBagDecomposition` to the unmarked vertex sets
$A \setminus M$ and $B \setminus N$ yields a `RefinedJoinTemplate` on
$G[A \setminus M, B \setminus N]$ with parameters $(n', m', m'', k, \pi(n, r, k)^2, d)$. -/
theorem StarBagDecomposition.exists_unmarked_refinedJoinTemplate [Finite A] [Finite B]
    {G : BipartiteGraph A B} {z n n' n'' m' m'' k r d : ℕ}
    (P : StarBagDecomposition G z n k r d)
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k) (hn'_le : n' ≤ n)
    (hn''_le : n'' ≤ n) (hr : (n - 1) * k + k ≤ r)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    Nonempty (RefinedJoinTemplate (G.induce P.unmarkedTop P.unmarkedBot)
      z n' m' m'' k (starCoverPiMax n r k ^ 2) d) :=
  let ⟨subA, subB, h1, h2, h3, h4, h5, h6, h7⟩ :=
    P.exists_refined_partition hn' hm' hm'' hk hn'_le hn''_le hr hG_ups hG_lam hG_compl_ups
      hG_compl_lam
  ⟨P.toForwardJoinTemplate.unmarkedRefinedJoinTemplate P.indexSet subA subB h1 h2 h3 h4 h5 h6 h7⟩

/-- Positive non-vacuity witness for `StarBagDecomposition`: `matching 2` admits a length-$2$
`StarBagDecomposition` with parameters $n = 2$, $k = 1$, $r = 1$, $d = 0$. -/
private def matchingTwoStarBagDecomposition :
    StarBagDecomposition (matching 2) 2 2 1 1 0 where
  bagA i := {i}
  bagB i := {i}
  pairwise_disjoint_bagA _ _ hij := Set.disjoint_singleton.mpr hij
  iUnion_bagA := by ext a; simp
  pairwise_disjoint_bagB _ _ hij := Set.disjoint_singleton.mpr hij
  iUnion_bagB := by ext b; simp
  top_dJoined i := (isTopDJoined_iff _ _ _ _).mpr fun a _ ↦ by
    rw [show (⋃ h : Fin 2, if i.val + 2 ≤ h.val then ({h} : Set (Fin 2)) else ∅) = ∅ by
      ext b; fin_cases i <;> fin_cases b <;> simp]; simp
  bot_dCoJoined i := (isBotDCoJoined_iff _ _ _ _).mpr fun b hb ↦ by
    rw [Set.mem_singleton_iff.mp hb,
      show (matching 2).botNeighborSet i ∩
          (⋃ h : Fin 2, if i.val < h.val then ({h} : Set (Fin 2)) else ∅) = ∅ by
        ext a; fin_cases i <;> fin_cases a <;> simp [matching_adj]]; simp
  indexSet := {0}
  initial_step i j hij hi := by
    rw [Set.mem_singleton_iff.mp hi] at hij ⊢; obtain rfl : j = 1 := Fin.ext hij
    have hbot : ∀ x : Fin 2, (matching 2).botNeighborSet x ∩ Set.univ = {x} := fun x ↦ by
      ext a; fin_cases x <;> fin_cases a <;> simp [matching_adj]
    refine ⟨0, Set.univ, fun _ ha ↦ ⟨by simpa [matching_adj] using ha, trivial⟩,
      (isBotRCoCovered_def _ _ _ _).mpr fun y hy ↦ ?_,
      fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, hbot 0, hbot 1]; simp⟩
    rw [Set.mem_singleton_iff.mp hy, hbot 0,
      show ((matching 2).botNeighborSet 1)ᶜ ∩ {0} = ({0} : Set (Fin 2)) by
        ext a; fin_cases a <;> simp [matching_adj], Set.ncard_singleton]
  general_superdiag_step i j hij hi := by fin_cases i <;> fin_cases j <;> simp at hij hi
  diag_step i := Or.inl fun a ha b hb ↦ (Set.mem_singleton_iff.mp ha).trans
    (Set.mem_singleton_iff.mp hb).symm

private lemma matchingTwoStarBagDecomposition_bagA (i : Fin 2) :
    matchingTwoStarBagDecomposition.bagA i = {i} := by rfl

private lemma matchingTwoStarBagDecomposition_bagB (i : Fin 2) :
    matchingTwoStarBagDecomposition.bagB i = {i} := by rfl

private lemma matchingTwoStarBagDecomposition_indexSet :
    matchingTwoStarBagDecomposition.indexSet = {0} := by rfl

/-- Negative witness for `StarBagDecomposition`: `matching 2` admits no length-$0$
`StarBagDecomposition` for any parameters $n, k, r, d$. -/
private theorem isEmpty_starBagDecomposition_zero_matching_two (n k r d : ℕ) :
    IsEmpty (StarBagDecomposition (matching 2) 0 n k r d) :=
  ⟨fun P ↦ by
    have h0 : (0 : Fin 2) ∈ ⋃ i : Fin 0, P.bagA i := P.iUnion_bagA.symm ▸ Set.mem_univ 0
    simp at h0⟩

end StarBagDecompositionAndRefinement

end PaperLib.BipartiteGraph
