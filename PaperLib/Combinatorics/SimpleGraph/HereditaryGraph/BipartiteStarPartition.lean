module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteAlternatingCover
public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteTemplateRefinement
public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteStarRefinement

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bipartite Star-Forest Partitions

Foundational library synthesizing the bipartite star-forest partition theorem for finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graphs, proved under standard Lean axioms.

## Main definitions

- `PaperLib.BipartiteGraph.TailCoverDecomposition.toStarBagDecomposition`: conversion from full
  alternating tail cover decompositions to star-bag decompositions.
- `PaperLib.BipartiteGraph.starInductionStepBound`,
  `PaperLib.BipartiteGraph.starStepR`, `PaperLib.BipartiteGraph.starStepD`,
  `PaperLib.BipartiteGraph.starStepK`, `PaperLib.BipartiteGraph.starStepParts`,
  `PaperLib.BipartiteGraph.starsEitherS`, `PaperLib.BipartiteGraph.starsEitherBound`,
  `PaperLib.BipartiteGraph.bipartiteStarBound`: explicit recursive partition-size bounds for the
  iterated induction.

## Main results

- `PaperLib.BipartiteGraph.exists_unmarked_refinedJoinTemplate_of_isInducedSubgraphFree`,
  `PaperLib.BipartiteGraph.exists_unmarked_refinedJoinTemplate_canonical`: unmarked refined join
  templates from alternating tail cover decompositions.
- `PaperLib.BipartiteGraph.starInductionStepBound_def`,
  `PaperLib.BipartiteGraph.exists_induction_step_partition`,
  `PaperLib.BipartiteGraph.exists_induction_step_partition_canonical`: single induction step
  partitioning a graph into $4\pi(n, r, k)^2 + 3nkd^2$ parts reducing one star-forest
  multiplicity parameter.
- `PaperLib.BipartiteGraph.exists_partition_starsEitherBound`,
  `PaperLib.BipartiteGraph.exists_partition_isInducedSubgraphFree_two_stars_either`: iterated
  induction yielding partitions whose induced blocks are either $2\Lambda_s$-free or
  $2\varUpsilon_s$-free.
- `PaperLib.BipartiteGraph.bipartiteStarBound_zero`,
  `PaperLib.BipartiteGraph.bipartiteStarBound_of_ne_zero`,
  `PaperLib.BipartiteGraph.bipartiteStarBound_pos`,
  `PaperLib.BipartiteGraph.one_le_bipartiteStarBound`,
  `PaperLib.BipartiteGraph.exists_partition_bipartiteStarBound`,
  `PaperLib.BipartiteGraph.exists_partition_two_stars`: bounded-size partitions into
  simultaneously $2\Lambda_{2k-1}$-free and $2\varUpsilon_{2k-1}$-free induced subgraphs.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section PrivateHelpers

variable {A B : Type*}

private def subtypeImageEquiv {α : Type*} {U : Set α} (U' : Set ↑U) :
    ↑(Subtype.val '' U') ≃ ↑U' where
  toFun a :=
    ⟨⟨a.val, let ⟨x, _, hx⟩ := a.property; hx ▸ x.property⟩, by
      rcases a.property with ⟨x, hxU, hx⟩
      simpa only [show (⟨a.val, hx ▸ x.property⟩ : ↑U) = x from Subtype.ext hx.symm] using hxU⟩
  invFun a := ⟨a.val.val, ⟨a.val, a.property, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isInducedSubgraphFree_induce_image_val_iff {G : BipartiteGraph A B}
    {C D : Type*} {H : BipartiteGraph C D} {U : Set A} {V : Set B} {U' : Set ↑U} {V' : Set ↑V} :
    (G.induce (Subtype.val '' U') (Subtype.val '' V')).IsInducedSubgraphFree H ↔
      ((G.induce U V).induce U' V').IsInducedSubgraphFree H :=
  Iso.isInducedSubgraphFree_iff_left ⟨subtypeImageEquiv U', subtypeImageEquiv V', Iff.rfl⟩ H

private def sumPartition {α : Type*} {u₁ u₂ : ℕ} (P₁ : Fin u₁ → Set α) (P₂ : Fin u₂ → Set α)
    (idx : Fin (u₁ + u₂)) : Set α :=
  Sum.elim P₁ P₂ (finSumFinEquiv.symm idx)

private lemma sumPartition_spec {α : Type*} {u₁ u₂ : ℕ} {S : Set α}
    {P₁ : Fin u₁ → Set α} {P₂ : Fin u₂ → Set α}
    (hP₁_d : Pairwise (fun i j ↦ Disjoint (P₁ i) (P₁ j))) (hP₁_u : (⋃ i, P₁ i) = Sᶜ)
    (hP₂_d : Pairwise (fun i j ↦ Disjoint (P₂ i) (P₂ j))) (hP₂_u : (⋃ i, P₂ i) = S) :
    Pairwise (fun i j ↦ Disjoint (sumPartition P₁ P₂ i) (sumPartition P₁ P₂ j)) ∧
      (⋃ idx : Fin (u₁ + u₂), sumPartition P₁ P₂ idx) = Set.univ := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp [sumPartition]; have hne := finSumFinEquiv.symm.injective.ne hij
    rcases h₁ : finSumFinEquiv.symm i with u₁' | v₁' <;>
      rcases h₂ : finSumFinEquiv.symm j with u₂' | v₂'
    · rw [h₁, h₂] at hne; exact hP₁_d (fun h ↦ hne (congrArg Sum.inl h))
    · exact Set.disjoint_of_subset (hP₁_u ▸ Set.subset_iUnion P₁ u₁')
        (hP₂_u ▸ Set.subset_iUnion P₂ v₂') disjoint_compl_left
    · exact Set.disjoint_of_subset (hP₂_u ▸ Set.subset_iUnion P₂ v₁')
        (hP₁_u ▸ Set.subset_iUnion P₁ u₂') disjoint_compl_right
    · rw [h₁, h₂] at hne; exact hP₂_d (fun h ↦ hne (congrArg Sum.inr h))
  · dsimp [sumPartition]; rw [finSumFinEquiv.symm.surjective.iUnion_comp, Set.iUnion_sum]
    change (⋃ i, P₁ i) ∪ (⋃ i, P₂ i) = Set.univ; rw [hP₁_u, hP₂_u, Set.compl_union_self]

private def constPartition {α : Type*} (X : Set α) (m : ℕ) (i : Fin m) : Set α :=
  if i.val = 0 then X else ∅

private lemma constPartition_univ_spec {α : Type*} {M : ℕ} (hM : 0 < M) :
    Pairwise (fun i j : Fin M ↦ Disjoint (constPartition (Set.univ : Set α) M i)
      (constPartition Set.univ M j)) ∧
    (⋃ i : Fin M, constPartition (Set.univ : Set α) M i) = Set.univ := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp [constPartition]; split_ifs with hi hj
    · exact False.elim (hij (Fin.ext (hi.trans hj.symm)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, constPartition]
    exact ⟨⟨0, hM⟩, by simp⟩

private lemma exists_constPartition_of_or {G : BipartiteGraph A B} {M s : ℕ} (hM : 0 < M)
    (hG : G.IsInducedSubgraphFree (nLambda 2 s) ∨ G.IsInducedSubgraphFree (nUpsilon 2 s)) :
    ∃ (PA : Fin M → Set A) (PB : Fin M → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin M,
        (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 s) ∨
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 s) :=
  ⟨constPartition Set.univ M, constPartition Set.univ M,
    (constPartition_univ_spec (α := A) hM).1, (constPartition_univ_spec (α := A) hM).2,
    (constPartition_univ_spec (α := B) hM).1, (constPartition_univ_spec (α := B) hM).2,
    fun _ _ ↦ hG.imp (fun h ↦ h.induce _ _) (fun h ↦ h.induce _ _)⟩

private lemma exists_subsingleton_partition_of_ncard_le {α : Type*} [Finite α] {M : ℕ}
    (hM : (Set.univ : Set α).ncard ≤ M) :
    ∃ P : Fin M → Set α,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i : Fin M, (P i).Subsingleton := by
  have hF : Fintype α := Fintype.ofFinite α
  have hcard : Fintype.card α ≤ M := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hM
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let P : Fin M → Set α := fun i ↦ if hi : i.val < Fintype.card α then {e.symm ⟨i.val, hi⟩} else ∅
  refine ⟨P, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp [P]; split_ifs with hi hj
    · exact Set.disjoint_singleton.mpr (e.symm.injective.ne (fun h ↦ hij (Fin.ext (by
        have := congrArg (Fin.val (n := Fintype.card α)) h; exact this))))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]
    exact ⟨Fin.castLE hcard (e x), by simp [(e x).isLt]⟩
  · dsimp [P]; split_ifs; exacts [Set.subsingleton_singleton, Set.subsingleton_empty]

private lemma isInducedSubgraphFree_nLambda_two_of_subsingleton {G : BipartiteGraph A B} {s : ℕ}
    {U : Set A} (hU : U.Subsingleton) (V : Set B) :
    (G.induce U V).IsInducedSubgraphFree (nLambda 2 s) := by
  rintro ⟨f⟩
  have heq : f.topEmbedding (0, ()) = f.topEmbedding (1, ()) :=
    Subtype.ext (hU (f.topEmbedding (0, ())).property (f.topEmbedding (1, ())).property)
  exact absurd (congrArg Prod.fst (f.topEmbedding.injective heq)) (by decide)

private lemma isInducedSubgraphFree_nUpsilon_two_of_subsingleton {G : BipartiteGraph A B} {s : ℕ}
    (U : Set A) {V : Set B} (hV : V.Subsingleton) :
    (G.induce U V).IsInducedSubgraphFree (nUpsilon 2 s) := by
  rw [← isInducedSubgraphFree_swap_iff, nUpsilon_swap]
  exact isInducedSubgraphFree_nLambda_two_of_subsingleton (G := G.swap) hV U

end PrivateHelpers

/-! ### 1. Star-Bag Conversion and Induction Step -/

section StarBagAndInductionStep

variable {A B : Type*}

/-- Convert a full-universe `TailCoverDecomposition` into a `StarBagDecomposition` preserving its
underlying `ForwardJoinTemplate`, starting-point index set, and step witnesses. -/
def TailCoverDecomposition.toStarBagDecomposition {G : BipartiteGraph A B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    StarBagDecomposition G z n k r d where
  toForwardJoinTemplate := T.toForwardJoinTemplate
  indexSet := T.indexSet
  initial_step i j hij hi := by
    simpa only [T.toForwardJoinTemplate_bagA, T.toForwardJoinTemplate_bagB] using
      T.initial_step i j hij hi
  general_superdiag_step i j hij hi := by
    simpa only [T.toForwardJoinTemplate_bagA, T.toForwardJoinTemplate_bagB] using
      T.general_superdiag_step i j hij hi
  diag_step i := by
    simpa only [T.toForwardJoinTemplate_bagA, T.toForwardJoinTemplate_bagB] using
      T.diag_step i

@[simp]
lemma TailCoverDecomposition.toStarBagDecomposition_toForwardJoinTemplate
    {G : BipartiteGraph A B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    T.toStarBagDecomposition.toForwardJoinTemplate = T.toForwardJoinTemplate := by rfl

/-- Top bags of `T.toStarBagDecomposition` coincide with those of `T`. -/
lemma TailCoverDecomposition.toStarBagDecomposition_bagA {G : BipartiteGraph A B}
    {z n k r d : ℕ} (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    T.toStarBagDecomposition.bagA = T.bagA :=
  T.toForwardJoinTemplate_bagA

/-- Bottom bags of `T.toStarBagDecomposition` coincide with those of `T`. -/
lemma TailCoverDecomposition.toStarBagDecomposition_bagB {G : BipartiteGraph A B}
    {z n k r d : ℕ} (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    T.toStarBagDecomposition.bagB = T.bagB :=
  T.toForwardJoinTemplate_bagB

@[simp]
lemma TailCoverDecomposition.toStarBagDecomposition_indexSet {G : BipartiteGraph A B}
    {z n k r d : ℕ} (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    T.toStarBagDecomposition.indexSet = T.indexSet := by rfl

/-- End-to-end template construction and marked-vertex partitions: any finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ (with
$3 \le n', m', m''$, $1 \le k$, $\max(\max(n', n''), \max(m', m'')) \le n$,
$(n - 1)k + k \le r$, and $kr + (n - 1)r \le d$) admits a `StarBagDecomposition` of length
$z \ge 1$ whose unmarked subgraph $G[A \setminus M, B \setminus N]$ carries a refined
$(n', m', m'', k, \pi(n, r, k)^2, d)$-join template and whose marked sets $M$ and $N$ partition
into $3nkd^2$ parts inducing $2\Lambda_{2d}$-free and $2\varUpsilon_{2d}$-free subgraphs
respectively. -/
theorem exists_unmarked_refinedJoinTemplate_of_isInducedSubgraphFree [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' n'' m' m'' k r d : ℕ}
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k)
    (hmax : max (max n' n'') (max m' m'') ≤ n)
    (hr : (n - 1) * k + k ≤ r) (hd : k * r + (n - 1) * r ≤ d)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∃ z : ℕ, 0 < z ∧ ∃ P : StarBagDecomposition G z n k r d,
      Nonempty (RefinedJoinTemplate (G.induce P.unmarkedTop P.unmarkedBot)
        z n' m' m'' k (starCoverPiMax n r k ^ 2) d) ∧
      (∃ partM : Fin (3 * (n * k * d ^ 2)) → Set A,
        Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
        (⋃ s, partM s) = P.markedTop ∧
        ∀ s, (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * d))) ∧
      (∃ partN : Fin (3 * (n * k * d ^ 2)) → Set B,
        Pairwise (fun s t ↦ Disjoint (partN s) (partN t)) ∧
        (⋃ s, partN s) = P.markedBot ∧
        ∀ s, (G.induce Set.univ (partN s)).IsInducedSubgraphFree (nUpsilon 2 (2 * d))) := by
  have hn'_le : n' ≤ n := (le_max_left n' n'').trans ((le_max_left _ _).trans hmax)
  have hn''_le : n'' ≤ n := (le_max_right n' n'').trans ((le_max_left _ _).trans hmax)
  obtain ⟨z, hz, T, hM, hN⟩ :=
    exists_full_tailCoverDecomposition_and_marked_partitions (by omega) hk hmax (by omega) hd
      hG_ups hG_lam hG_compl_ups hG_compl_lam
  exact ⟨z, hz, T.toStarBagDecomposition,
    T.toStarBagDecomposition.exists_unmarked_refinedJoinTemplate hn' hm' hm'' hk hn'_le hn''_le hr
      hG_ups hG_lam hG_compl_ups hG_compl_lam, hM, hN⟩

/-- Canonical specialization of `exists_unmarked_refinedJoinTemplate_of_isInducedSubgraphFree`
to $n = \max(\max(n', n''), \max(m', m''))$, $r = kn$, and $d = (n - 1)(kn) + k(kn)$ under
$3 \le n', m', m''$ and $1 \le k$. -/
theorem exists_unmarked_refinedJoinTemplate_canonical [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n' n'' m' m'' k : ℕ}
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    let n : ℕ := max (max n' n'') (max m' m'')
    let r : ℕ := k * n
    let d : ℕ := (n - 1) * (k * n) + k * (k * n)
    ∃ z : ℕ, 0 < z ∧ ∃ P : StarBagDecomposition G z n k r d,
      Nonempty (RefinedJoinTemplate (G.induce P.unmarkedTop P.unmarkedBot)
        z n' m' m'' k (starCoverPiMax n r k ^ 2) d) ∧
      (∃ partM : Fin (3 * (n * k * d ^ 2)) → Set A,
        Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
        (⋃ s, partM s) = P.markedTop ∧
        ∀ s, (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * d))) ∧
      (∃ partN : Fin (3 * (n * k * d ^ 2)) → Set B,
        Pairwise (fun s t ↦ Disjoint (partN s) (partN t)) ∧
        (⋃ s, partN s) = P.markedBot ∧
        ∀ s, (G.induce Set.univ (partN s)).IsInducedSubgraphFree (nUpsilon 2 (2 * d))) := by
  intro n r d
  have hn1 : 1 ≤ n := by have : n' ≤ n := (le_max_left n' n'').trans (le_max_left _ _); omega
  have hr : (n - 1) * k + k = r := by
    rw [show (n - 1) * k + k = (n - 1 + 1) * k by rw [Nat.add_mul, Nat.one_mul],
      Nat.sub_add_cancel hn1, Nat.mul_comm]
  exact exists_unmarked_refinedJoinTemplate_of_isInducedSubgraphFree hn' hm' hm'' hk le_rfl hr.le
    (Nat.add_comm _ _).le hG_ups hG_lam hG_compl_ups hG_compl_lam

/-- The number of parts $4\pi(n, r, k)^2 + 3nkd^2$ produced by one induction step. -/
def starInductionStepBound (n r k d : ℕ) : ℕ :=
  4 * starCoverPiMax n r k ^ 2 + 3 * (n * k * d ^ 2)

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starInductionStepBound`. -/
lemma starInductionStepBound_def (n r k d : ℕ) :
    starInductionStepBound n r k d = 4 * starCoverPiMax n r k ^ 2 + 3 * (n * k * d ^ 2) := by rfl

/-- One induction step for bipartite graphs without star forests and their bipartite complements:
for any finite $(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ with
$3 \le n', m', m''$, $1 \le k$, $\max(\max(n', n''), \max(m', m'')) \le n$,
$(n - 1)k + k \le r$, and $kr + (n - 1)r \le d$, the parts $A$ and $B$ can be partitioned into
$4\pi(n, r, k)^2 + 3nkd^2$ pairwise disjoint subsets such that every induced bipartite subgraph
$G[A_i, B_j]$ is $(n' - 1)\varUpsilon_{k + 2d}$-free,
$\overline{(m' - 1)\varUpsilon_{k + 2d}}^{\mathrm{bip}}$-free, or
$\overline{(m'' - 1)\Lambda_{k + 2d}}^{\mathrm{bip}}$-free. -/
theorem exists_induction_step_partition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' n'' m' m'' k r d : ℕ}
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k)
    (hmax : max (max n' n'') (max m' m'') ≤ n)
    (hr : (n - 1) * k + k ≤ r) (hd : k * r + (n - 1) * r ≤ d)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∃ (PA : Fin (starInductionStepBound n r k d) → Set A)
      (PB : Fin (starInductionStepBound n r k d) → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin (starInductionStepBound n r k d),
        (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon (n' - 1) (k + 2 * d)) ∨
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon (m' - 1) (k + 2 * d)).compl ∨
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree
            (nLambda (m'' - 1) (k + 2 * d)).compl := by
  rw [starInductionStepBound_def]
  obtain ⟨z, _, P, ⟨T⟩, ⟨partM, hM_d, hM_u, hM_free⟩, ⟨partN, hN_d, hN_u, hN_free⟩⟩ :=
    exists_unmarked_refinedJoinTemplate_of_isInducedSubgraphFree hn' hm' hm'' hk hmax hr hd
      hG_ups hG_lam hG_compl_ups hG_compl_lam
  obtain ⟨partA₀, partB₀, hA₀_d, hA₀_u, hB₀_d, hB₀_u, hAB₀_free⟩ :=
    T.exists_partition_four_mul hn' hm' hm'' hk
  let partA' : Fin (4 * starCoverPiMax n r k ^ 2) → Set A := fun u ↦ Subtype.val '' partA₀ u
  let partB' : Fin (4 * starCoverPiMax n r k ^ 2) → Set B := fun v ↦ Subtype.val '' partB₀ v
  have hA'_d : Pairwise (fun u v ↦ Disjoint (partA' u) (partA' v)) :=
    fun _ _ huv ↦ Set.disjoint_image_of_injective Subtype.val_injective (hA₀_d huv)
  have hA'_u : (⋃ u, partA' u) = P.markedTopᶜ := by
    dsimp [partA']
    rw [← Set.image_iUnion, hA₀_u, Subtype.coe_image_univ,
      P.toForwardJoinTemplate.unmarkedTop_def]
  have hB'_d : Pairwise (fun u v ↦ Disjoint (partB' u) (partB' v)) :=
    fun _ _ huv ↦ Set.disjoint_image_of_injective Subtype.val_injective (hB₀_d huv)
  have hB'_u : (⋃ v, partB' v) = P.markedBotᶜ := by
    dsimp [partB']
    rw [← Set.image_iUnion, hB₀_u, Subtype.coe_image_univ,
      P.toForwardJoinTemplate.unmarkedBot_def]
  obtain ⟨hSA_d, hSA_u⟩ := sumPartition_spec hA'_d hA'_u hM_d hM_u
  obtain ⟨hSB_d, hSB_u⟩ := sumPartition_spec hB'_d hB'_u hN_d hN_u
  refine ⟨sumPartition partA' partM, sumPartition partB' partN, hSA_d, hSA_u, hSB_d, hSB_u,
    fun i j ↦ ?_⟩
  dsimp [sumPartition]
  rcases finSumFinEquiv.symm i with u | s <;> rcases finSumFinEquiv.symm j with v | t
  · dsimp [partA', partB']
    rcases hAB₀_free u v with h1 | h2 | h3
    · rw [← isInducedSubgraphFree_induce_image_val_iff] at h1; exact Or.inl h1
    · rw [← isInducedSubgraphFree_induce_image_val_iff] at h2; exact Or.inr (Or.inl h2)
    · rw [← isInducedSubgraphFree_induce_image_val_iff] at h3; exact Or.inr (Or.inr h3)
  · exact Or.inl (IsInducedSubgraphFree.nUpsilon_mono
      ((hN_free t).induce_mono (Set.subset_univ _) Set.Subset.rfl) (by omega) (by omega))
  · have h_ind := (hM_free s).induce_mono Set.Subset.rfl (Set.subset_univ (partB' v))
    exact Or.inr (Or.inr
      (IsInducedSubgraphFree.compl_nLambda_mono
        ((isInducedSubgraphFree_compl_nLambda_two_iff _ _).mpr h_ind) (by omega) (by omega)))
  · exact Or.inl (IsInducedSubgraphFree.nUpsilon_mono
      ((hN_free t).induce_mono (Set.subset_univ _) Set.Subset.rfl) (by omega) (by omega))

/-- Canonical specialization of `PaperLib.BipartiteGraph.exists_induction_step_partition` to
$n = \max(\max(n', n''), \max(m', m''))$, $r = kn$, and $d = (n - 1)(kn) + k(kn)$ under
$3 \le n', m', m''$ and $1 \le k$. -/
theorem exists_induction_step_partition_canonical [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n' n'' m' m'' k : ℕ}
    (hn' : 3 ≤ n') (hm' : 3 ≤ m') (hm'' : 3 ≤ m'') (hk : 1 ≤ k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    let n : ℕ := max (max n' n'') (max m' m'')
    let r : ℕ := k * n
    let d : ℕ := (n - 1) * (k * n) + k * (k * n)
    ∃ (PA : Fin (starInductionStepBound n r k d) → Set A)
      (PB : Fin (starInductionStepBound n r k d) → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin (starInductionStepBound n r k d),
        (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon (n' - 1) (k + 2 * d)) ∨
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon (m' - 1) (k + 2 * d)).compl ∨
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree
            (nLambda (m'' - 1) (k + 2 * d)).compl := by
  intro n r d
  have hn1 : 1 ≤ n := by have : n' ≤ n := (le_max_left n' n'').trans (le_max_left _ _); omega
  have hr : (n - 1) * k + k = r := by
    rw [show (n - 1) * k + k = (n - 1 + 1) * k by rw [Nat.add_mul, Nat.one_mul],
      Nat.sub_add_cancel hn1, Nat.mul_comm]
  exact exists_induction_step_partition hn' hm' hm'' hk le_rfl hr.le (Nat.add_comm _ _).le
    hG_ups hG_lam hG_compl_ups hG_compl_lam

end StarBagAndInductionStep

/-! ### 2. Either-Star-Free Partition -/

section StarsEither

variable {A B : Type*}

/-- The covering multiplicity parameter $r(\mu, k) = \mu k$ at induction step $(\mu, k)$. -/
def starStepR (μ k : ℕ) : ℕ := μ * k

/-- The template degree parameter $d(\mu, k) = (k + \mu - 1) r(\mu, k)$ at step $(\mu, k)$. -/
def starStepD (μ k : ℕ) : ℕ := (k + μ - 1) * starStepR μ k

/-- The updated star leaf count $k'(\mu, k) = k + 2 d(\mu, k)$ after one induction step. -/
def starStepK (μ k : ℕ) : ℕ := k + 2 * starStepD μ k

/-- The number of parts $c(\mu, k) = 4\pi(\mu, r, k)^2 + 3\mu k d^2$ at step $(\mu, k)$. -/
def starStepParts (μ k : ℕ) : ℕ :=
  starInductionStepBound μ (starStepR μ k) k (starStepD μ k)

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starStepR`. -/
lemma starStepR_def (μ k : ℕ) : starStepR μ k = μ * k := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starStepD`. -/
lemma starStepD_def (μ k : ℕ) : starStepD μ k = (k + μ - 1) * starStepR μ k := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starStepK`. -/
lemma starStepK_def (μ k : ℕ) : starStepK μ k = k + 2 * starStepD μ k := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.starStepParts`. -/
lemma starStepParts_def (μ k : ℕ) :
    starStepParts μ k = starInductionStepBound μ (starStepR μ k) k (starStepD μ k) := by rfl

/-- The star leaf-count constant $s(\mu, k)$ for partitioning into induced subgraphs that are
either $2\Lambda_{s(\mu, k)}$-free or $2\varUpsilon_{s(\mu, k)}$-free. -/
def starsEitherS : ℕ → ℕ → ℕ
  | 0, k => max k 1
  | μ + 1, k => starsEitherS μ (starStepK (μ + 1) (max k 1))

@[simp]
lemma starsEitherS_zero (k : ℕ) : starsEitherS 0 k = max k 1 := by rfl

lemma starsEitherS_succ (μ k : ℕ) :
    starsEitherS (μ + 1) k = starsEitherS μ (starStepK (μ + 1) (max k 1)) := by rfl

/-- The partition size bound $U'(\mu, k)$ for partitioning into induced subgraphs that are either
$2\Lambda_{s(\mu, k)}$-free or $2\varUpsilon_{s(\mu, k)}$-free. -/
def starsEitherBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | μ + 1, k =>
    let k₀ := max k 1
    let c := starStepParts (μ + 1) k₀
    let M := starsEitherBound μ (starStepK (μ + 1) k₀)
    c * M ^ c

@[simp]
lemma starsEitherBound_zero (k : ℕ) : starsEitherBound 0 k = 1 := by rfl

lemma starsEitherBound_succ (μ k : ℕ) :
    starsEitherBound (μ + 1) k =
      let k₀ := max k 1
      let c := starStepParts (μ + 1) k₀
      let M := starsEitherBound μ (starStepK (μ + 1) k₀)
      c * M ^ c := by rfl

private lemma le_starsEitherS_max (μ k : ℕ) : max k 1 ≤ starsEitherS μ k := by
  induction μ generalizing k with
  | zero => exact le_rfl
  | succ μ ih =>
    rw [starsEitherS]
    have hle : max k 1 ≤ max (starStepK (μ + 1) (max k 1)) 1 := by
      have : max k 1 ≤ starStepK (μ + 1) (max k 1) := Nat.le_add_right _ _
      omega
    exact hle.trans (ih (starStepK (μ + 1) (max k 1)))

/-- The leaf-count bound `starsEitherS μ k` is always at least `1`. -/
@[simp] lemma one_le_starsEitherS (μ k : ℕ) : 1 ≤ starsEitherS μ k :=
  (le_max_right k 1).trans (le_starsEitherS_max μ k)

/-- The leaf-count bound `starsEitherS μ k` is always at least `k`. -/
lemma le_starsEitherS (μ k : ℕ) : k ≤ starsEitherS μ k :=
  (le_max_left k 1).trans (le_starsEitherS_max μ k)

private lemma starsEitherS_eq_of_pos (μ : ℕ) {k : ℕ} (hk : 0 < k) :
    starsEitherS (μ + 1) k = starsEitherS μ (starStepK (μ + 1) k) := by
  have hk₀ : max k 1 = k := max_eq_left hk
  rw [starsEitherS, hk₀]

private lemma starsEitherBound_eq_of_pos (μ : ℕ) {k : ℕ} (hk : 0 < k) :
    starsEitherBound (μ + 1) k =
      starStepParts (μ + 1) k *
        (starsEitherBound μ (starStepK (μ + 1) k)) ^ (starStepParts (μ + 1) k) := by
  have hk₀ : max k 1 = k := max_eq_left hk
  rw [starsEitherBound, hk₀]

private lemma starStepParts_pos {μ : ℕ} (hμ : 0 < μ) (k : ℕ) : 0 < starStepParts μ k := by
  have h1 : 0 < starCoverPi1 μ k := by
    rw [starCoverPi1_def]
    exact Nat.add_pos_left (Nat.choose_pos (Nat.le_mul_of_pos_left k hμ)) _
  have hpi : 0 < starCoverPiMax μ (starStepR μ k) k :=
    lt_of_lt_of_le h1 (starCoverPi1_le_starCoverPiMax _ _ _)
  have hsq : 0 < starCoverPiMax μ (starStepR μ k) k ^ 2 := Nat.pow_pos hpi
  rw [starStepParts_def, starInductionStepBound_def]; omega

/-- The partition bound `starsEitherBound μ k` is always strictly positive. -/
@[simp] lemma starsEitherBound_pos (μ k : ℕ) : 0 < starsEitherBound μ k := by
  induction μ generalizing k with
  | zero => exact Nat.one_pos
  | succ μ ih =>
    rw [starsEitherBound]
    exact Nat.mul_pos (starStepParts_pos (Nat.succ_pos μ) (max k 1))
      (Nat.pow_pos (ih (starStepK (μ + 1) (max k 1))))

/-- The partition bound `starsEitherBound μ k` is always at least `1`. -/
@[simp] lemma one_le_starsEitherBound (μ k : ℕ) : 1 ≤ starsEitherBound μ k :=
  starsEitherBound_pos μ k

private theorem exists_partition_starsEitherBound_of_pos (μ : ℕ) :
    ∀ {n' n'' m' m'' k : ℕ}, n' + n'' + m' + m'' ≤ μ → 0 < k →
      ∀ {X Y : Type*} [Finite X] [Finite Y] (G : BipartiteGraph X Y),
        G.IsInducedSubgraphFree (nUpsilon n' k) →
        G.IsInducedSubgraphFree (nLambda n'' k) →
        G.IsInducedSubgraphFree (nUpsilon m' k).compl →
        G.IsInducedSubgraphFree (nLambda m'' k).compl →
        ∃ (PA : Fin (starsEitherBound μ k) → Set X)
          (PB : Fin (starsEitherBound μ k) → Set Y),
          Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
          Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
          ∀ i j : Fin (starsEitherBound μ k),
            (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 (starsEitherS μ k)) ∨
              (G.induce (PA i) (PB j)).IsInducedSubgraphFree
                (nUpsilon 2 (starsEitherS μ k)) := by
  induction μ with
  | zero =>
    intro n' n'' m' m'' k hμ _ X Y _ _ G hG_ups _ _ _
    exact exists_constPartition_of_or (starsEitherBound_pos 0 k)
      (Or.inr (IsInducedSubgraphFree.nUpsilon_mono hG_ups (by omega) (le_starsEitherS 0 k)))
  | succ μ ih =>
    intro n' n'' m' m'' k hμ hk X Y _ _ G hG_ups hG_lam hG_compl_ups hG_compl_lam
    have hM_pos : 0 < starsEitherBound (μ + 1) k := starsEitherBound_pos (μ + 1) k
    have hk_le : k ≤ starsEitherS (μ + 1) k := le_starsEitherS (μ + 1) k
    rcases le_or_gt n' 2 with hn' | hn'
    · exact exists_constPartition_of_or hM_pos
        (Or.inr (IsInducedSubgraphFree.nUpsilon_mono hG_ups hn' hk_le))
    · rcases le_or_gt n'' 2 with hn'' | hn''
      · exact exists_constPartition_of_or hM_pos
          (Or.inl (IsInducedSubgraphFree.nLambda_mono hG_lam hn'' hk_le))
      · rcases le_or_gt m' 2 with hm' | hm'
        · exact exists_constPartition_of_or hM_pos (Or.inr
            ((isInducedSubgraphFree_compl_nUpsilon_two_iff _ _).mp
              (IsInducedSubgraphFree.compl_nUpsilon_mono hG_compl_ups hm' hk_le)))
        · rcases le_or_gt m'' 2 with hm'' | hm''
          · exact exists_constPartition_of_or hM_pos (Or.inl
              ((isInducedSubgraphFree_compl_nLambda_two_iff _ _).mp
                (IsInducedSubgraphFree.compl_nLambda_mono hG_compl_lam hm'' hk_le)))
          · rw [starsEitherBound_eq_of_pos μ hk, starsEitherS_eq_of_pos μ hk]
            have hr : (μ + 1 - 1) * k + k ≤ starStepR (μ + 1) k := by
              rw [starStepR_def]; exact (Nat.succ_mul μ k).symm.le
            have hd : k * starStepR (μ + 1) k + (μ + 1 - 1) * starStepR (μ + 1) k ≤
                starStepD (μ + 1) k := by
              rw [starStepD_def, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
            obtain ⟨PA₀, PB₀, hPA₀_d, hPA₀_u, hPB₀_d, hPB₀_u, hcoarse⟩ :=
              exists_induction_step_partition (n := μ + 1) (r := starStepR (μ + 1) k)
                (d := starStepD (μ + 1) k) hn' hm' hm'' hk (by omega) hr hd
                hG_ups hG_lam hG_compl_ups hG_compl_lam
            let k' := starStepK (μ + 1) k
            let c := starStepParts (μ + 1) k
            let M := starsEitherBound μ k'
            have hk'_pos : 0 < k' := by
              rw [show k' = k + 2 * starStepD (μ + 1) k from rfl]; omega
            have hkk' : k ≤ k' := Nat.le_add_right k _
            let P : Set X → Set Y → Prop := fun A' B' ↦
              (G.induce A' B').IsInducedSubgraphFree (nLambda 2 (starsEitherS μ k')) ∨
                (G.induce A' B').IsInducedSubgraphFree (nUpsilon 2 (starsEitherS μ k'))
            have hsub : ∀ u v : Fin c,
                ∃ (SA : Fin M → Set X) (SB : Fin M → Set Y),
                  Pairwise (fun g h ↦ Disjoint (SA g) (SA h)) ∧ (⋃ g, SA g) = PA₀ u ∧
                  Pairwise (fun g h ↦ Disjoint (SB g) (SB h)) ∧ (⋃ h, SB h) = PB₀ v ∧
                  ∀ g h : Fin M, P (SA g) (SB h) := fun u v ↦ by
              let H := G.induce (PA₀ u) (PB₀ v)
              obtain ⟨SA', SB', hSA'_d, hSA'_u, hSB'_d, hSB'_u, hSAB'⟩ :
                  ∃ (SA' : Fin M → Set ↑(PA₀ u)) (SB' : Fin M → Set ↑(PB₀ v)),
                    Pairwise (fun g h ↦ Disjoint (SA' g) (SA' h)) ∧ (⋃ g, SA' g) = Set.univ ∧
                    Pairwise (fun g h ↦ Disjoint (SB' g) (SB' h)) ∧ (⋃ h, SB' h) = Set.univ ∧
                    ∀ g h : Fin M,
                      (H.induce (SA' g) (SB' h)).IsInducedSubgraphFree
                          (nLambda 2 (starsEitherS μ k')) ∨
                        (H.induce (SA' g) (SB' h)).IsInducedSubgraphFree
                          (nUpsilon 2 (starsEitherS μ k')) := by
                rcases hcoarse u v with h1 | h2 | h3
                · exact ih (by omega : (n' - 1) + n'' + m' + m'' ≤ μ) hk'_pos H h1
                    ((IsInducedSubgraphFree.nLambda_mono hG_lam le_rfl hkk').induce _ _)
                    ((IsInducedSubgraphFree.compl_nUpsilon_mono hG_compl_ups le_rfl hkk').induce
                      _ _)
                    ((IsInducedSubgraphFree.compl_nLambda_mono hG_compl_lam le_rfl hkk').induce
                      _ _)
                · exact ih (by omega : n' + n'' + (m' - 1) + m'' ≤ μ) hk'_pos H
                    ((IsInducedSubgraphFree.nUpsilon_mono hG_ups le_rfl hkk').induce _ _)
                    ((IsInducedSubgraphFree.nLambda_mono hG_lam le_rfl hkk').induce _ _) h2
                    ((IsInducedSubgraphFree.compl_nLambda_mono hG_compl_lam le_rfl hkk').induce
                      _ _)
                · exact ih (by omega : n' + n'' + m' + (m'' - 1) ≤ μ) hk'_pos H
                    ((IsInducedSubgraphFree.nUpsilon_mono hG_ups le_rfl hkk').induce _ _)
                    ((IsInducedSubgraphFree.nLambda_mono hG_lam le_rfl hkk').induce _ _)
                    ((IsInducedSubgraphFree.compl_nUpsilon_mono hG_compl_ups le_rfl hkk').induce
                      _ _) h3
              refine ⟨fun g ↦ Subtype.val '' SA' g, fun h ↦ Subtype.val '' SB' h,
                fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hSA'_d hne),
                by rw [← Set.image_iUnion, hSA'_u, Subtype.coe_image_univ],
                fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hSB'_d hne),
                by rw [← Set.image_iUnion, hSB'_u, Subtype.coe_image_univ], fun g h ↦ ?_⟩
              exact (hSAB' g h).imp
                (isInducedSubgraphFree_induce_image_val_iff.mpr)
                (isInducedSubgraphFree_induce_image_val_iff.mpr)
            choose SA SB hSA_d hSA_u hSB_d hSB_u hSAB_free using hsub
            exact exists_common_refinement_of_hereditary (P := P)
              (fun hA hB ↦ Or.imp (fun h ↦ h.induce_mono hA hB) (fun h ↦ h.induce_mono hA hB))
              hPA₀_d hPA₀_u hPB₀_d hPB₀_u hSA_d hSA_u hSB_d hSB_u hSAB_free

/-- For every $\mu, k \in \mathbb{N}$ and every finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ with
$n' + n'' + m' + m'' \le \mu$, there exist pairwise disjoint partitions of $A$ and $B$ into
`starsEitherBound μ k` parts such that every induced bipartite subgraph $G[A_i, B_j]$ is either
$2\Lambda_{s(\mu, k)}$-free or $2\varUpsilon_{s(\mu, k)}$-free, where
$s(\mu, k) = \mathrm{starsEitherS}\,\mu\,k$. -/
theorem exists_partition_starsEitherBound (μ : ℕ) {n' n'' m' m'' k : ℕ}
    (hμ : n' + n'' + m' + m'' ≤ μ) [Finite A] [Finite B] (G : BipartiteGraph A B)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∃ (PA : Fin (starsEitherBound μ k) → Set A) (PB : Fin (starsEitherBound μ k) → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin (starsEitherBound μ k),
        (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 (starsEitherS μ k)) ∨
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 (starsEitherS μ k)) := by
  have hk_le : k ≤ max k 1 := le_max_left k 1
  have hk_pos : 0 < max k 1 := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right k 1)
  have hS_eq : starsEitherS μ (max k 1) = starsEitherS μ k := by
    cases μ <;> simp [starsEitherS]
  have hB_eq : starsEitherBound μ (max k 1) = starsEitherBound μ k := by
    cases μ <;> simp [starsEitherBound]
  rw [← hS_eq, ← hB_eq]
  exact exists_partition_starsEitherBound_of_pos μ hμ hk_pos G
    (IsInducedSubgraphFree.nUpsilon_mono hG_ups le_rfl hk_le)
    (IsInducedSubgraphFree.nLambda_mono hG_lam le_rfl hk_le)
    (IsInducedSubgraphFree.compl_nUpsilon_mono hG_compl_ups le_rfl hk_le)
    (IsInducedSubgraphFree.compl_nLambda_mono hG_compl_lam le_rfl hk_le)

/-- For every $\mu, k \in \mathbb{N}$ there exist constants $U' = U'(\mu, k)$ and $s = s(\mu, k)$
such that for every finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ with
$n' + n'' + m' + m'' = \mu$, $A$ and $B$ can be partitioned into $u \le U'$ pairwise disjoint
parts such that each $G[A_i, B_j]$ is either $2\Lambda_s$-free or $2\varUpsilon_s$-free. -/
theorem exists_partition_isInducedSubgraphFree_two_stars_either (μ k : ℕ) :
    ∃ U' s : ℕ, ∀ {n' n'' m' m'' : ℕ}, n' + n'' + m' + m'' = μ →
      ∀ {X Y : Type*} [Finite X] [Finite Y] (G : BipartiteGraph X Y),
        G.IsInducedSubgraphFree (nUpsilon n' k) →
        G.IsInducedSubgraphFree (nLambda n'' k) →
        G.IsInducedSubgraphFree (nUpsilon m' k).compl →
        G.IsInducedSubgraphFree (nLambda m'' k).compl →
        ∃ (u : ℕ) (_ : u ≤ U') (PA : Fin u → Set X) (PB : Fin u → Set Y),
          Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
          Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
          ∀ i j : Fin u,
            (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 s) ∨
              (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 s) := by
  refine ⟨starsEitherBound μ k, starsEitherS μ k, ?_⟩
  intro n' n'' m' m'' hμ X Y _ _ G h1 h2 h3 h4
  obtain ⟨PA, PB, hPA_d, hPA_u, hPB_d, hPB_u, hfree⟩ :=
    exists_partition_starsEitherBound μ hμ.le G h1 h2 h3 h4
  exact ⟨starsEitherBound μ k, le_rfl, PA, PB, hPA_d, hPA_u, hPB_d, hPB_u, hfree⟩

end StarsEither

/-! ### 3. Main Two-Star-Free Partition Theorem -/

section MainStarsTheorem

variable {A B : Type*}

/-- The partition size bound $U(\mu, k)$ for partitioning into simultaneously
$2\Lambda_{2k-1}$-free and $2\varUpsilon_{2k-1}$-free induced subgraphs: $U(\mu, 0) = \max(\mu, 1)$,
and for $k > 0$, $U(\mu, k) = U'' \cdot \phi(\mu, k, 2k - 1)^{U''}$ where
$U'' = U'(\mu, k) \cdot \phi(\mu, k, s(\mu, k))^{U'(\mu, k)}$. -/
def bipartiteStarBound (μ k : ℕ) : ℕ :=
  if k = 0 then max μ 1
  else
    let U₁ := starsEitherBound μ k
    let U₂ := U₁ * (starOrAndBound μ k (starsEitherS μ k)) ^ U₁
    U₂ * (starOrAndBound μ k (2 * k - 1)) ^ U₂

@[simp] lemma bipartiteStarBound_zero (μ : ℕ) : bipartiteStarBound μ 0 = max μ 1 := by rfl

lemma bipartiteStarBound_of_ne_zero (μ : ℕ) {k : ℕ} (hk : k ≠ 0) :
    bipartiteStarBound μ k =
      let U₁ := starsEitherBound μ k
      let U₂ := U₁ * (starOrAndBound μ k (starsEitherS μ k)) ^ U₁
      U₂ * (starOrAndBound μ k (2 * k - 1)) ^ U₂ := by
  simp [bipartiteStarBound, hk]

/-- The partition bound `bipartiteStarBound μ k` is always strictly positive. -/
@[simp] lemma bipartiteStarBound_pos (μ k : ℕ) : 0 < bipartiteStarBound μ k := by
  by_cases hk : k = 0
  · subst hk; rw [bipartiteStarBound_zero]; exact lt_of_lt_of_le Nat.one_pos (le_max_right μ 1)
  · rw [bipartiteStarBound_of_ne_zero μ hk]
    have hU₁ : 0 < starsEitherBound μ k := starsEitherBound_pos μ k
    have hU₂ : 0 < starsEitherBound μ k *
        (starOrAndBound μ k (starsEitherS μ k)) ^ starsEitherBound μ k :=
      Nat.mul_pos hU₁ (Nat.pow_pos (starOrAndBound_pos _ _ _))
    exact Nat.mul_pos hU₂ (Nat.pow_pos (starOrAndBound_pos _ _ _))

/-- The partition bound `bipartiteStarBound μ k` is always at least `1`. -/
@[simp] lemma one_le_bipartiteStarBound (μ k : ℕ) : 1 ≤ bipartiteStarBound μ k :=
  bipartiteStarBound_pos μ k

/-- For every $\mu, k \in \mathbb{N}$ and every finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ with
$n' + n'' + m' + m'' \le \mu$, there exist pairwise disjoint partitions of $A$ and $B$ into
`bipartiteStarBound μ k` parts such that every induced bipartite subgraph $G[A_i, B_j]$ is both
$2\Lambda_{2k-1}$-free and $2\varUpsilon_{2k-1}$-free. -/
theorem exists_partition_bipartiteStarBound (μ k : ℕ) {n' n'' m' m'' : ℕ}
    (hμ : n' + n'' + m' + m'' ≤ μ) [Finite A] [Finite B] (G : BipartiteGraph A B)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∃ (PA : Fin (bipartiteStarBound μ k) → Set A)
      (PB : Fin (bipartiteStarBound μ k) → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin (bipartiteStarBound μ k),
        (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) ∧
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)) := by
  by_cases hk : k = 0
  · subst hk
    rw [bipartiteStarBound_zero]
    have hA_card : (Set.univ : Set A).ncard ≤ max μ 1 := by
      have := ncard_top_lt_of_isInducedSubgraphFree_nLambda_zero hG_lam; omega
    have hB_card : (Set.univ : Set B).ncard ≤ max μ 1 := by
      have := ncard_bot_lt_of_isInducedSubgraphFree_nUpsilon_zero hG_ups; omega
    obtain ⟨PA, hPA_d, hPA_u, hPA_sub⟩ := exists_subsingleton_partition_of_ncard_le hA_card
    obtain ⟨PB, hPB_d, hPB_u, hPB_sub⟩ := exists_subsingleton_partition_of_ncard_le hB_card
    exact ⟨PA, PB, hPA_d, hPA_u, hPB_d, hPB_u, fun i j ↦
      ⟨isInducedSubgraphFree_nLambda_two_of_subsingleton (hPA_sub i) (PB j),
        isInducedSubgraphFree_nUpsilon_two_of_subsingleton (PA i) (hPB_sub j)⟩⟩
  · rw [bipartiteStarBound_of_ne_zero μ hk]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨PA₀, PB₀, hPA₀_d, hPA₀_u, hPB₀_d, hPB₀_u, h_or₀⟩ :=
      exists_partition_starsEitherBound μ hμ G hG_ups hG_lam hG_compl_ups hG_compl_lam
    exact exists_twoStar_common_refinement hk_pos
      (IsInducedSubgraphFree.nUpsilon_mono hG_ups (by omega) le_rfl)
      (IsInducedSubgraphFree.nLambda_mono hG_lam (by omega) le_rfl)
      (IsInducedSubgraphFree.compl_nUpsilon_mono hG_compl_ups (by omega) le_rfl)
      (IsInducedSubgraphFree.compl_nLambda_mono hG_compl_lam (by omega) le_rfl)
      hPA₀_d hPA₀_u hPB₀_d hPB₀_u h_or₀

/-- For every $\mu, k \in \mathbb{N}$ there exists a constant $U = U(\mu, k)$ such that for every
finite $(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ with
$n' + n'' + m' + m'' = \mu$, $A$ and $B$ can be partitioned into $u \le U$ pairwise disjoint parts
such that every $G[A_i, B_j]$ is both $2\Lambda_{2k-1}$-free and $2\varUpsilon_{2k-1}$-free. -/
theorem exists_partition_two_stars (μ k : ℕ) :
    ∃ U : ℕ, ∀ {n' n'' m' m'' : ℕ}, n' + n'' + m' + m'' = μ →
      ∀ {X Y : Type*} [Finite X] [Finite Y] (G : BipartiteGraph X Y),
        G.IsInducedSubgraphFree (nUpsilon n' k) →
        G.IsInducedSubgraphFree (nLambda n'' k) →
        G.IsInducedSubgraphFree (nUpsilon m' k).compl →
        G.IsInducedSubgraphFree (nLambda m'' k).compl →
        ∃ (u : ℕ) (_ : u ≤ U) (PA : Fin u → Set X) (PB : Fin u → Set Y),
          Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
          Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
          ∀ i j : Fin u,
            (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) ∧
              (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)) := by
  refine ⟨bipartiteStarBound μ k, ?_⟩
  intro n' n'' m' m'' hμ X Y _ _ G h1 h2 h3 h4
  obtain ⟨PA, PB, hPA_d, hPA_u, hPB_d, hPB_u, hfree⟩ :=
    exists_partition_bipartiteStarBound μ k hμ.le G h1 h2 h3 h4
  exact ⟨bipartiteStarBound μ k, le_rfl, PA, PB, hPA_d, hPA_u, hPB_d, hPB_u, hfree⟩

end MainStarsTheorem

/-! ### 4. Non-Vacuity and Nontriviality Witnesses -/

section NonVacuityWitnesses

private lemma not_fin3_unit_embedding_fin2 (f : Fin 3 × Unit ↪ Fin 2) : False := by
  have hle : Fintype.card (Fin 3 × Unit) ≤ Fintype.card (Fin 2) := Fintype.card_le_of_embedding f
  revert hle; decide

private def univInduceEmbedding {A B : Type*} (G : BipartiteGraph A B) :
    G.Embedding (G.induce Set.univ Set.univ) where
  topEmbedding := ⟨fun a ↦ ⟨a, trivial⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  botEmbedding := ⟨fun b ↦ ⟨b, trivial⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  map_rel_iff' := Iff.rfl

/-- Non-vacuity witness for `PaperLib.BipartiteGraph.exists_partition_bipartiteStarBound` on
`matching 2`: it satisfies all four forbidden-star-forest hypotheses for
$n' = n'' = m' = m'' = 3$ and $k = 1$ ($\mu = 12$) and admits a valid `bipartiteStarBound 12 1`-part
partition into simultaneously $2\Lambda_1$-free and $2\varUpsilon_1$-free induced subgraphs. -/
private theorem exists_partition_bipartiteStarBound_matching_two_witness :
    (matching 2).IsInducedSubgraphFree (nUpsilon 3 1) ∧
    (matching 2).IsInducedSubgraphFree (nLambda 3 1) ∧
    (matching 2).IsInducedSubgraphFree (nUpsilon 3 1).compl ∧
    (matching 2).IsInducedSubgraphFree (nLambda 3 1).compl ∧
    ∃ (PA : Fin (bipartiteStarBound 12 1) → Set (Fin 2))
      (PB : Fin (bipartiteStarBound 12 1) → Set (Fin 2)),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin (bipartiteStarBound 12 1),
        ((matching 2).induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 1) ∧
          ((matching 2).induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 1) := by
  have h1 : (matching 2).IsInducedSubgraphFree (nUpsilon 3 1) :=
    fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.botEmbedding
  have h2 : (matching 2).IsInducedSubgraphFree (nLambda 3 1) :=
    fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.topEmbedding
  have h3 : (matching 2).IsInducedSubgraphFree (nUpsilon 3 1).compl :=
    fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.botEmbedding
  have h4 : (matching 2).IsInducedSubgraphFree (nLambda 3 1).compl :=
    fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.topEmbedding
  exact ⟨h1, h2, h3, h4, exists_partition_bipartiteStarBound 12 1 (by omega : 3 + 3 + 3 + 3 ≤ 12)
    (matching 2) h1 h2 h3 h4⟩

/-- Nontriviality witness for `PaperLib.BipartiteGraph.exists_partition_bipartiteStarBound`:
`matching 2` is not simultaneously $2\Lambda_1$-free and $2\varUpsilon_1$-free, and hence admits no
$1$-part partition whose induced subgraph is both $2\Lambda_1$-free and
$2\varUpsilon_1$-free. -/
private theorem not_exists_one_part_two_stars_matching_two :
    ¬ ((matching 2).IsInducedSubgraphFree (nLambda 2 1) ∧
        (matching 2).IsInducedSubgraphFree (nUpsilon 2 1)) ∧
    ¬ ∃ (PA : Fin 1 → Set (Fin 2)) (PB : Fin 1 → Set (Fin 2)),
      (⋃ i, PA i) = Set.univ ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin 1,
        ((matching 2).induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 1) ∧
          ((matching 2).induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 1) := by
  have hnot : ¬ ((matching 2).IsInducedSubgraphFree (nLambda 2 1) ∧
      (matching 2).IsInducedSubgraphFree (nUpsilon 2 1)) := by
    intro ⟨hlam, _⟩
    rw [isInducedSubgraphFree_nLambda_one_iff] at hlam
    exact hlam.elim (Embedding.refl (matching 2))
  refine ⟨hnot, ?_⟩
  rintro ⟨PA, PB, hPA, hPB, hfree⟩
  have hPA0 : PA 0 = Set.univ := by
    ext a; simp only [Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hPA.symm ▸ Set.mem_univ a) with ⟨i, hi⟩
    rwa [Subsingleton.elim i 0] at hi
  have hPB0 : PB 0 = Set.univ := by
    ext b; simp only [Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hPB.symm ▸ Set.mem_univ b) with ⟨j, hj⟩
    rwa [Subsingleton.elim j 0] at hj
  have h00 := hfree 0 0
  rw [hPA0, hPB0] at h00
  exact hnot ⟨h00.1.of_embedding (univInduceEmbedding (matching 2)),
    h00.2.of_embedding (univInduceEmbedding (matching 2))⟩

end NonVacuityWitnesses

end PaperLib.BipartiteGraph
