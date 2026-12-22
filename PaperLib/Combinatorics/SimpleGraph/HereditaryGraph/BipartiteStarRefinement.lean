module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteMarkedPartition

import Mathlib.Tactic.FinCases

/-!
# Oriented-Star Refinement and Common-Refinement Combinatorics

Foundational library for oriented-star refinement via greedy minimum-degree bag extraction and
marked-prefix partitioning, together with common-refinement combinatorics for hereditary bipartite
properties and star-forest freeness. All results use standard Lean axioms.

## Main definitions

- `PaperLib.BipartiteGraph.starOrAndBound`: partition-size bound
  $\phi(n, k, s) = 3 n k (n k s^2)^2 + 1$.

## Main results

- `PaperLib.BipartiteGraph.starOrAndBound_def`,
  `PaperLib.BipartiteGraph.one_le_starOrAndBound`,
  `PaperLib.BipartiteGraph.starOrAndBound_pos`: positivity and unfolding API for $\phi(n, k, s)$.
- `PaperLib.BipartiteGraph.ncard_sdiff_le_of_isInducedSubgraphFree_nUpsilon_two_of_ncard_le`:
  neighborhood overlap bound from minimum degree in a $2\varUpsilon_s$-free bipartite graph.
- `PaperLib.BipartiteGraph.exists_starOrAnd_single_step`,
  `PaperLib.BipartiteGraph.exists_starOrAnd_bag_partition`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_nLambda_unmarked_of_starOrAnd_bags`:
  greedy minimum-degree bag extraction and $2\Lambda_{2k-1}$-freeness on unmarked vertices.
- `PaperLib.BipartiteGraph.exists_top_partition_starOrAndBound`,
  `PaperLib.BipartiteGraph.exists_bot_partition_starOrAndBound`,
  `PaperLib.BipartiteGraph.exists_top_partition_starOrAnd_unrestricted`,
  `PaperLib.BipartiteGraph.exists_bot_partition_starOrAnd_unrestricted`: top and bottom
  refinements for $(2\varUpsilon_s, n\Lambda_k, \overline{n\Lambda_k}^{\mathrm{bip}})$-free
  and transposed bipartite graphs, in both $k > 0$ and unrestricted forms.
- `PaperLib.BipartiteGraph.exists_common_refinement_of_hereditary`,
  `PaperLib.BipartiteGraph.exists_starOrAnd_common_refinement`,
  `PaperLib.BipartiteGraph.exists_twoStar_common_refinement`: common refinement of hereditary
  bipartite partitions and two-step upgrade from ``$2\Lambda_s$-free or $2\varUpsilon_s$-free''
  to $(2\Lambda_{2k-1}, 2\varUpsilon_{2k-1})$-freeness.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section PrivateHelpers

variable {A B : Type*}

private lemma finCases_sdiff_spec {α : Type*} {m : ℕ} {S₁ Rem : Set α} (hS₁ : S₁ ⊆ Rem)
    {part' : Fin m → Set α} (h_disj' : Pairwise (fun i j ↦ Disjoint (part' i) (part' j)))
    (h_union' : (⋃ i : Fin m, part' i) = Rem \ S₁) :
    Pairwise (fun i j : Fin (m + 1) ↦
      Disjoint (Fin.cases (motive := fun _ ↦ Set α) S₁ part' i)
        (Fin.cases (motive := fun _ ↦ Set α) S₁ part' j)) ∧
      (⋃ i : Fin (m + 1), Fin.cases (motive := fun _ ↦ Set α) S₁ part' i) = Rem := by
  refine ⟨fun i₁ i₂ hne ↦ ?_, ?_⟩
  · induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => exact False.elim (hne rfl)
      | succ j₂ =>
        exact Set.disjoint_of_subset_right
          (h_union' ▸ Set.subset_iUnion part' j₂) disjoint_sdiff_self_right
    | succ j₁ =>
      induction i₂ using Fin.cases with
      | zero =>
        exact Set.disjoint_of_subset_left
          (h_union' ▸ Set.subset_iUnion part' j₁) disjoint_sdiff_self_left
      | succ j₂ => exact h_disj' (fun h ↦ hne (congrArg Fin.succ h))
  · ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · induction i using Fin.cases with
      | zero => exact hS₁ hx
      | succ j => exact (h_union' ▸ Set.mem_iUnion.mpr ⟨j, hx⟩).1
    · by_cases hx₁ : x ∈ S₁
      · exact ⟨0, hx₁⟩
      · have hx_next : x ∈ Rem \ S₁ := ⟨hx, hx₁⟩
        rcases Set.mem_iUnion.mp (h_union'.symm ▸ hx_next) with ⟨j, hj⟩; exact ⟨j.succ, hj⟩

private lemma biUnion_finCases_pos {α : Type*} {m : ℕ} (S₁ : Set α) (part' : Fin m → Set α) :
    (⋃ (h : Fin (m + 1)) (_ : 0 < h.val), Fin.cases (motive := fun _ ↦ Set α) S₁ part' h) =
      ⋃ j : Fin m, part' j := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨h, hh, hx⟩ ↦ ?_, fun ⟨j, hx⟩ ↦ ⟨j.succ, Nat.succ_pos _, hx⟩⟩
  induction h using Fin.cases with
  | zero => exact False.elim (Nat.lt_irrefl 0 hh)
  | succ j => exact ⟨j, hx⟩

private lemma biUnion_finCases_succ_lt {α : Type*} {m : ℕ} (S₁ : Set α) (part' : Fin m → Set α)
    (j : Fin m) :
    (⋃ (h : Fin (m + 1)) (_ : (j.succ).val < h.val),
        Fin.cases (motive := fun _ ↦ Set α) S₁ part' h) =
      ⋃ (h' : Fin m) (_ : j.val < h'.val), part' h' := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨h, hh, hx⟩ ↦ ?_, fun ⟨h', hh', hx⟩ ↦ ⟨h'.succ, Nat.succ_lt_succ hh', hx⟩⟩
  induction h using Fin.cases with
  | zero => exact False.elim (Nat.not_lt_zero _ hh)
  | succ h' => exact ⟨h', Nat.lt_of_succ_lt_succ hh, hx⟩

private def padPartition {α : Type*} {m₁ m₂ : ℕ} (P : Fin m₁ → Set α) (i : Fin m₂) : Set α :=
  if hi : i.val < m₁ then P ⟨i.val, hi⟩ else ∅

private lemma padPartition_spec {α : Type*} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {P : Fin m₁ → Set α}
    (hP_d : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (hP_u : (⋃ i, P i) = Set.univ) :
    Pairwise (fun i j : Fin m₂ ↦ Disjoint (padPartition P i) (padPartition P j)) ∧
      (⋃ i : Fin m₂, padPartition P i) = Set.univ := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp [padPartition]; split_ifs with hi hj
    · exact hP_d (fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := m₁)) h)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hP_u.symm ▸ Set.mem_univ x) with ⟨j, hj⟩
    exact ⟨Fin.castLE hm j, by simpa [padPartition, j.isLt] using hj⟩

private def constPartition {α : Type*} (X : Set α) (m : ℕ) (i : Fin m) : Set α :=
  if i.val = 0 then X else ∅

private lemma constPartition_spec {α : Type*} (X : Set α) {m : ℕ} (hm : 1 ≤ m) :
    Pairwise (fun i j : Fin m ↦ Disjoint (constPartition X m i) (constPartition X m j)) ∧
      (⋃ i : Fin m, constPartition X m i) = X ∧ ∀ i : Fin m, constPartition X m i ⊆ X := by
  refine ⟨fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp [constPartition]; split_ifs with hi hj
    · exact False.elim (hij (Fin.ext (hi.trans hj.symm)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · ext x; simp only [Set.mem_iUnion, constPartition]
    exact ⟨fun ⟨_, hx⟩ ↦ by split_ifs at hx; exacts [hx, False.elim hx],
      fun hx ↦ ⟨⟨0, hm⟩, by simp [hx]⟩⟩
  · dsimp [constPartition]; split_ifs; exacts [Set.Subset.rfl, Set.empty_subset X]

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
    {C D : Type*} {H : BipartiteGraph C D}
    {U : Set A} {V : Set B} {U' : Set ↑U} {V' : Set ↑V} :
    (G.induce (Subtype.val '' U') (Subtype.val '' V')).IsInducedSubgraphFree H ↔
      ((G.induce U V).induce U' V').IsInducedSubgraphFree H :=
  Iso.isInducedSubgraphFree_iff_left
    ⟨subtypeImageEquiv U', subtypeImageEquiv V', Iff.rfl⟩ H

private lemma commonRefinementSide_spec {α : Type*} {K M : ℕ}
    {P₀ : Fin K → Set α} (hP₀_d : Pairwise (fun u v ↦ Disjoint (P₀ u) (P₀ v)))
    (hP₀_u : (⋃ u, P₀ u) = Set.univ) {S : Fin K → Fin K → Fin M → Set α}
    (hS_d : ∀ u v : Fin K, Pairwise (fun g h ↦ Disjoint (S u v g) (S u v h)))
    (hS_u : ∀ u v : Fin K, (⋃ g, S u v g) = P₀ u) :
    let raw : Fin K × (Fin K → Fin M) → Set α := fun p ↦ P₀ p.1 ∩ ⋂ v : Fin K, S p.1 v (p.2 v)
    Pairwise (fun p₁ p₂ ↦ Disjoint (raw p₁) (raw p₂)) ∧ (⋃ p, raw p) = Set.univ := by
  intro raw
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, α₁⟩ ⟨u₂, α₂⟩ hne; rw [Set.disjoint_left]; intro a ha₁ ha₂
    by_cases hu : u₁ = u₂
    · subst hu
      obtain ⟨v, hv⟩ := Function.ne_iff.mp (fun hα ↦ hne (Prod.ext rfl hα))
      exact Set.disjoint_left.mp (hS_d u₁ v hv)
        (Set.mem_iInter.mp ha₁.2 v) (Set.mem_iInter.mp ha₂.2 v)
    · exact Set.disjoint_left.mp (hP₀_d hu) ha₁.1 ha₂.1
  · ext a
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, raw, Set.mem_inter_iff, Set.mem_iInter]
    obtain ⟨u, hau⟩ := Set.mem_iUnion.mp (hP₀_u.symm ▸ Set.mem_univ a)
    choose α hα using fun v : Fin K ↦ Set.mem_iUnion.mp ((hS_u u v).symm ▸ hau)
    exact ⟨(u, α), hau, hα⟩

end PrivateHelpers

section OrientedStarRefinement

variable {A B : Type*}

/-- Partition-size bound $\phi(n, k, s) = 3 n k (n k s^2)^2 + 1$ for oriented-star refinement. -/
def starOrAndBound (n k s : ℕ) : ℕ := 3 * (n * k * (n * k * s ^ 2) ^ 2) + 1

/-- Definitional unfolding lemma for `PaperLib.BipartiteGraph.starOrAndBound`. -/
lemma starOrAndBound_def (n k s : ℕ) :
    starOrAndBound n k s = 3 * (n * k * (n * k * s ^ 2) ^ 2) + 1 := by rfl

/-- The oriented-star refinement bound `starOrAndBound n k s` is at least `1`. -/
@[simp] lemma one_le_starOrAndBound (n k s : ℕ) : 1 ≤ starOrAndBound n k s :=
  Nat.le_add_left 1 _

/-- The oriented-star refinement bound `starOrAndBound n k s` is strictly positive. -/
@[simp] lemma starOrAndBound_pos (n k s : ℕ) : 0 < starOrAndBound n k s := Nat.succ_pos _

/-- If $G = (A, B, \mathcal{E})$ is finite-top and $2\varUpsilon_s$-free, and $b_0, b \in B$ are
distinct bottom vertices satisfying
$|N_G(b_0) \cap A_{\mathrm{rem}}| \le |N_G(b) \cap A_{\mathrm{rem}}|$, then $b$ has at most $s$
non-neighbors in $N_G(b_0) \cap A_{\mathrm{rem}}$. -/
theorem ncard_sdiff_le_of_isInducedSubgraphFree_nUpsilon_two_of_ncard_le [Finite A]
    {G : BipartiteGraph A B} {s : ℕ} (hG : G.IsInducedSubgraphFree (nUpsilon 2 s))
    {A_rem : Set A} {b₀ b : B} (hne : b₀ ≠ b)
    (hmin : (G.botNeighborSet b₀ ∩ A_rem).ncard ≤ (G.botNeighborSet b ∩ A_rem).ncard) :
    ((G.botNeighborSet b₀ ∩ A_rem) \ G.botNeighborSet b).ncard ≤ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine False.elim (hG.elim ⟨⟨fun p ↦ Fin.elim0 p.2, fun p ↦ Fin.elim0 p.2⟩,
      ⟨fun q : Fin 2 × Unit ↦ if q.1 = 0 then b₀ else b, fun ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ heq ↦ by
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp at heq
        exacts [rfl, False.elim (hne heq), False.elim (hne heq.symm), rfl]⟩,
      fun {p} _ ↦ Fin.elim0 p.2⟩)
  · let S₀ : Set A := G.botNeighborSet b₀ ∩ A_rem
    let S₁ : Set A := G.botNeighborSet b ∩ A_rem
    have h_sdiff : S₀ \ S₁ = S₀ \ G.botNeighborSet b := by
      ext a; simp only [S₀, S₁, Set.mem_sdiff, Set.mem_inter_iff]; tauto
    have h_c₀ : S₀.ncard = (S₀ ∩ S₁).ncard + (S₀ \ S₁).ncard :=
      (congrArg Set.ncard (Set.inter_union_sdiff S₀ S₁).symm).trans
        (Set.ncard_union_eq disjoint_inf_sdiff)
    have h_c₁ : S₁.ncard = (S₀ ∩ S₁).ncard + (S₁ \ S₀).ncard :=
      (congrArg Set.ncard
        (by rw [Set.inter_comm S₀ S₁]; exact (Set.inter_union_sdiff S₁ S₀).symm)).trans
        (Set.ncard_union_eq (by rw [Set.inter_comm]; exact disjoint_inf_sdiff))
    have h_ind := (isInducedSubgraphFree_nUpsilon_two_iff hs).mp (hG.induce A_rem Set.univ)
      ⟨b₀, trivial⟩ ⟨b, trivial⟩
    have h_img : ∀ x y : B,
        ((G.induce A_rem Set.univ).botNeighborSet ⟨x, trivial⟩ \
          (G.induce A_rem Set.univ).botNeighborSet ⟨y, trivial⟩).ncard =
        ((G.botNeighborSet x ∩ A_rem) \ (G.botNeighborSet y ∩ A_rem)).ncard := fun x y ↦ by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext a
      simp only [Set.mem_image, Set.mem_sdiff, mem_botNeighborSet, induce_adj, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_inter_iff]; tauto
    rw [h_img b₀ b, h_img b b₀] at h_ind
    dsimp [S₀, S₁] at h_c₀ h_c₁ h_sdiff; rw [← h_sdiff]
    rcases h_ind with hlt | hlt <;> omega

/-- Single greedy step of the bag extraction: given a nonempty remaining bottom set
$B_{\mathrm{rem}} \subseteq B$ and remaining top set $A_{\mathrm{rem}} \subseteq A$ in a finite
$(2\varUpsilon_s, \overline{n\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G$ (with $k > 0$),
choosing a vertex $b_0 \in B_{\mathrm{rem}}$ of minimal degree in $A_{\mathrm{rem}}$ and removing
vertices in $N_G(b_0) \cap A_{\mathrm{rem}}$ with at least $k$ non-neighbors in
$B_{\mathrm{rem}} \setminus \{b_0\}$ yields $A_1 \subseteq N_G(b_0) \cap A_{\mathrm{rem}}$ such
that every $a \in A_1$ has at most $k - 1$ non-neighbors in $B_{\mathrm{rem}} \setminus \{b_0\}$
and $b_0$ has at most $n k s^2$ neighbors in $A_{\mathrm{rem}} \setminus A_1$. -/
theorem exists_starOrAnd_single_step [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ} (hk : 0 < k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon 2 s))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl)
    {A_rem : Set A} {B_rem : Set B} (hB_ne : B_rem.Nonempty) :
    ∃ (b₀ : B) (A₁ : Set A),
      b₀ ∈ B_rem ∧
      A₁ ⊆ G.botNeighborSet b₀ ∩ A_rem ∧
      (∀ a ∈ A₁, ((B_rem \ {b₀}) \ G.topNeighborSet a).ncard ≤ k - 1) ∧
      (G.botNeighborSet b₀ ∩ (A_rem \ A₁)).ncard ≤ n * k * s ^ 2 := by
  obtain ⟨b₀, hb₀, hmin⟩ : ∃ b₀ ∈ B_rem, ∀ b ∈ B_rem,
      (G.botNeighborSet b₀ ∩ A_rem).ncard ≤ (G.botNeighborSet b ∩ A_rem).ncard := by
    let f : B → ℕ := fun b ↦ (G.botNeighborSet b ∩ A_rem).ncard
    obtain ⟨m, ⟨b₀, hb₀, rfl⟩, hm⟩ := Nat.lt_wfRel.wf.has_min (f '' B_rem) (hB_ne.image f)
    exact ⟨b₀, hb₀, fun b hb ↦ Nat.le_of_not_lt (hm (f b) ⟨b, hb, rfl⟩)⟩
  let B_next : Set B := B_rem \ {b₀}
  let A_plus : Set A := G.botNeighborSet b₀ ∩ A_rem
  let A_prime : Set A := {a ∈ A_plus | k ≤ (B_next \ G.topNeighborSet a).ncard}
  let A₁ : Set A := A_plus \ A_prime
  have hA_prime_card : A_prime.ncard ≤ n * k * s ^ 2 := by
    let H : BipartiteGraph ↑A_plus ↑B_next := G.compl.induce A_plus B_next
    have hG_cf : G.compl.IsInducedSubgraphFree (nLambda n k) := by
      rwa [← isInducedSubgraphFree_compl_iff, compl_compl]
    have hH_bot : ∀ y : ↑B_next, (H.botNeighborSet y).ncard ≤ s := fun y ↦ by
      have h_eq : Subtype.val '' H.botNeighborSet y = A_plus \ G.botNeighborSet y.val := by
        ext a; simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
          exists_prop, Set.mem_sdiff, mem_botNeighborSet, H, induce_adj, compl_adj]
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, h_eq]
      exact ncard_sdiff_le_of_isInducedSubgraphFree_nUpsilon_two_of_ncard_le hG_ups
        (fun h ↦ y.property.2 h.symm) (hmin y.val y.property.1)
    have h_top_card : ∀ a : ↑A_plus,
        (H.topNeighborSet a).ncard = (B_next \ G.topNeighborSet a.val).ncard := fun a ↦ by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext y
      simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        exists_prop, Set.mem_sdiff, mem_topNeighborSet, H, induce_adj, compl_adj]
    have h_img : Subtype.val '' {a : ↑A_plus | k ≤ (H.topNeighborSet a).ncard} = A_prime := by
      ext a; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, exists_prop, h_top_card, A_prime]
    rw [← h_img, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact ncard_le_of_isInducedSubgraphFree_nLambda_of_botNeighborSet_ncard_le hk
      (hG_cf.induce A_plus B_next) hH_bot
  refine ⟨b₀, A₁, hb₀, Set.sdiff_subset, fun a ⟨ha_plus, ha_not_prime⟩ ↦ ?_, ?_⟩
  · have hnot : ¬ k ≤ (B_next \ G.topNeighborSet a).ncard := fun hle ↦ ha_not_prime ⟨ha_plus, hle⟩
    dsimp [B_next] at hnot; omega
  · have h_eq : G.botNeighborSet b₀ ∩ (A_rem \ A₁) = A_prime := by
      ext a; simp only [A₁, A_prime, A_plus, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    rwa [h_eq]

private lemma exists_starOrAnd_bag_partition_aux [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ} (hk : 0 < k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon 2 s))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl) :
    ∀ (m : ℕ) (A_rem : Set A) (B_rem : Set B), B_rem.ncard = m →
      ∃ (partA : Fin (m + 1) → Set A) (partB : Fin (m + 1) → Set B),
        Pairwise (fun i j ↦ Disjoint (partA i) (partA j)) ∧ (⋃ i, partA i) = A_rem ∧
        Pairwise (fun i j ↦ Disjoint (partB i) (partB j)) ∧ (⋃ i, partB i) = B_rem ∧
        (∀ (i : Fin (m + 1)) (a : A) (b : B), a ∈ partA i → b ∈ partB i → G.Adj a b) ∧
        (∀ (i : Fin (m + 1)) (a : A), a ∈ partA i →
          ((⋃ (h : Fin (m + 1)) (_ : i.val < h.val), partB h) \ G.topNeighborSet a).ncard ≤ k - 1) ∧
        (∀ (i : Fin (m + 1)) (b : B), b ∈ partB i →
          (G.botNeighborSet b ∩ ⋃ (h : Fin (m + 1)) (_ : i.val < h.val), partA h).ncard ≤
            n * k * s ^ 2) := by
  intro m; induction m with
  | zero =>
    intro A_rem B_rem hB_card
    rw [Set.ncard_eq_zero] at hB_card; subst hB_card
    exact ⟨fun _ ↦ A_rem, fun _ ↦ ∅, fun _ _ hne ↦ False.elim (hne (Fin.ext (by omega))),
      Set.iUnion_const A_rem, fun _ _ hne ↦ False.elim (hne (Fin.ext (by omega))), by simp,
      fun _ _ _ _ hb ↦ False.elim hb, fun _ _ _ ↦ by simp, fun _ _ hb ↦ False.elim hb⟩
  | succ m ih =>
    intro A_rem B_rem hB_card
    obtain ⟨b₀, A₁, hb₀, hA₁_sub, hA₁_codeg, hb₀_deg⟩ :=
      exists_starOrAnd_single_step hk hG_ups hG_compl_lam (A_rem := A_rem)
        (Set.nonempty_of_ncard_ne_zero (s := B_rem) (by omega))
    have hB_next : (B_rem \ {b₀}).ncard = m := by
      have := Set.ncard_sdiff_singleton_add_one hb₀; omega
    obtain ⟨partA', partB', hA'_d, hA'_u, hB'_d, hB'_u, h_join', hP1', hP2'⟩ :=
      ih (A_rem \ A₁) (B_rem \ {b₀}) hB_next
    obtain ⟨hA_d, hA_u⟩ := finCases_sdiff_spec (hA₁_sub.trans Set.inter_subset_right) hA'_d hA'_u
    obtain ⟨hB_d, hB_u⟩ := finCases_sdiff_spec (Set.singleton_subset_iff.mpr hb₀) hB'_d hB'_u
    refine ⟨Fin.cases (motive := fun _ ↦ Set A) A₁ partA',
      Fin.cases (motive := fun _ ↦ Set B) {b₀} partB', hA_d, hA_u, hB_d, hB_u, ?_, ?_, ?_⟩
    · intro i a b ha hb
      induction i using Fin.cases with
      | zero => dsimp at ha hb; rw [Set.mem_singleton_iff] at hb; subst hb; exact (hA₁_sub ha).1
      | succ j => exact h_join' j a b ha hb
    · intro i a ha
      induction i using Fin.cases with
      | zero =>
        change ((⋃ (h : Fin (m + 2)) (_ : 0 < h.val),
          Fin.cases (motive := fun _ ↦ Set B) {b₀} partB' h) \ G.topNeighborSet a).ncard ≤ k - 1
        rw [biUnion_finCases_pos, hB'_u]; exact hA₁_codeg a ha
      | succ j => rw [biUnion_finCases_succ_lt]; exact hP1' j a ha
    · intro i b hb
      induction i using Fin.cases with
      | zero =>
        dsimp at hb; rw [Set.mem_singleton_iff] at hb; subst hb
        change (G.botNeighborSet b ∩ ⋃ (h : Fin (m + 2)) (_ : 0 < h.val),
          Fin.cases (motive := fun _ ↦ Set A) A₁ partA' h).ncard ≤ n * k * s ^ 2
        rw [biUnion_finCases_pos, hA'_u]; exact hb₀_deg
      | succ j => rw [biUnion_finCases_succ_lt]; exact hP2' j b hb

/-- Iterated greedy bag extraction: for any finite
$(2\varUpsilon_s, \overline{n\Lambda_k}^{\mathrm{bip}})$-free bipartite graph
$G = (A, B, \mathcal{E})$ (with $k > 0$), there exist $z = |B| + 1$ and pairwise disjoint
partitions $A = \bigcup_{i=0}^{z-1} A_i$, $B = \bigcup_{i=0}^{z-1} B_i$ such that every $a \in A_i$
is adjacent to every $b \in B_i$, every $a \in A_i$ has at most $k - 1$ non-neighbors in
$\bigcup_{h > i} B_h$, and every $b \in B_i$ has at most $n k s^2$ neighbors in
$\bigcup_{h > i} A_h$. -/
theorem exists_starOrAnd_bag_partition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ} (hk : 0 < k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon 2 s))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl) :
    ∃ (z : ℕ) (partA : Fin z → Set A) (partB : Fin z → Set B),
      Pairwise (fun i j ↦ Disjoint (partA i) (partA j)) ∧ (⋃ i : Fin z, partA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (partB i) (partB j)) ∧ (⋃ i : Fin z, partB i) = Set.univ ∧
      (∀ (i : Fin z) (a : A) (b : B), a ∈ partA i → b ∈ partB i → G.Adj a b) ∧
      (∀ (i : Fin z) (a : A), a ∈ partA i →
        ((⋃ (h : Fin z) (_ : i.val < h.val), partB h) \ G.topNeighborSet a).ncard ≤ k - 1) ∧
      (∀ (i : Fin z) (b : B), b ∈ partB i →
        (G.botNeighborSet b ∩ ⋃ (h : Fin z) (_ : i.val < h.val), partA h).ncard ≤ n * k * s ^ 2) :=
  ⟨(Set.univ : Set B).ncard + 1,
    exists_starOrAnd_bag_partition_aux hk hG_ups hG_compl_lam (Set.univ : Set B).ncard
      Set.univ Set.univ rfl⟩

/-- Given a partition $A = \bigcup_{i=0}^{z-1} A_i$, $B = \bigcup_{i=0}^{z-1} B_i$ of a
finite-bottom bipartite graph $G = (A, B, \mathcal{E})$ (with $k > 0$) in which every $a \in A_i$ is
adjacent to every $b \in B_i$ and has at most $k - 1$ non-neighbors in $\bigcup_{h > i} B_h$, the
unmarked subset $A \setminus M = A \setminus \bigcup_i \{a \in A_i \mid
|N_G(a) \cap \bigcup_{h < i} B_h| > k - 1\}$ induces a $2\Lambda_{2k-1}$-free bipartite subgraph
$G[A \setminus M, B]$. -/
theorem isInducedSubgraphFree_nLambda_unmarked_of_starOrAnd_bags [Finite B]
    {G : BipartiteGraph A B} {z k : ℕ} (hk : 0 < k)
    {partA : Fin z → Set A} {partB : Fin z → Set B}
    (hA_union : (⋃ i : Fin z, partA i) = Set.univ)
    (hB_union : (⋃ i : Fin z, partB i) = Set.univ)
    (h_join : ∀ (i : Fin z) (a : A) (b : B), a ∈ partA i → b ∈ partB i → G.Adj a b)
    (hP1 : ∀ (i : Fin z) (a : A), a ∈ partA i →
      ((⋃ (h : Fin z) (_ : i.val < h.val), partB h) \ G.topNeighborSet a).ncard ≤ k - 1) :
    let prefB : ℕ → Set B := fun l ↦ ⋃ (h : Fin z) (_ : h.val < l), partB h
    let M : Set A :=
      ⋃ i : Fin z, {a ∈ partA i | k - 1 < (G.topNeighborSet a ∩ prefB i.val).ncard}
    (G.induce Mᶜ Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) := by
  intro prefB M
  rw [isInducedSubgraphFree_nLambda_two_iff (by omega)]
  intro u v
  have h_card : ∀ x y : ↑Mᶜ,
      ((G.induce Mᶜ Set.univ).topNeighborSet x \
        (G.induce Mᶜ Set.univ).topNeighborSet y).ncard =
      (G.topNeighborSet x.val \ G.topNeighborSet y.val).ncard := fun x y ↦ by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext b
    simp only [Set.mem_image, Set.mem_sdiff, mem_topNeighborSet, induce_adj, Subtype.exists,
      Set.mem_univ, exists_true_left, exists_eq_right]
  have h_step : ∀ (x y : A) (i j : Fin z),
      x ∈ partA i → y ∈ partA j → y ∈ Mᶜ → i.val ≤ j.val →
      (G.topNeighborSet y \ G.topNeighborSet x).ncard < 2 * k - 1 := fun x y i j hxi hyj hy hij ↦ by
    have hy_deg : (G.topNeighborSet y ∩ prefB j.val).ncard ≤ k - 1 := by
      by_contra! hgt; exact hy (Set.mem_iUnion.mpr ⟨j, hyj, hgt⟩)
    have h_sub : G.topNeighborSet y \ G.topNeighborSet x ⊆
        (G.topNeighborSet y ∩ prefB j.val) ∪
          ((⋃ (h : Fin z) (_ : i.val < h.val), partB h) \ G.topNeighborSet x) := by
      intro b ⟨hby, hbx⟩
      rcases Set.mem_iUnion.mp (hB_union.symm ▸ Set.mem_univ b) with ⟨h, hbh⟩
      by_cases hlt : h.val < j.val
      · exact Set.mem_union_left _ ⟨hby, Set.mem_iUnion₂.mpr ⟨h, hlt, hbh⟩⟩
      · by_cases hgt : i.val < h.val
        · exact Set.mem_union_right _ ⟨Set.mem_iUnion₂.mpr ⟨h, hgt, hbh⟩, hbx⟩
        · have heq : h = i := Fin.ext (by omega); subst heq
          exact False.elim (hbx (h_join h x b hxi hbh))
    have h_le : (G.topNeighborSet y \ G.topNeighborSet x).ncard ≤ (k - 1) + (k - 1) :=
      (Set.ncard_le_ncard h_sub).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add hy_deg (hP1 i x hxi)))
    omega
  rw [h_card u v, h_card v u]
  rcases Set.mem_iUnion.mp (hA_union.symm ▸ Set.mem_univ u.val) with ⟨i, hui⟩
  rcases Set.mem_iUnion.mp (hA_union.symm ▸ Set.mem_univ v.val) with ⟨j, hvj⟩
  rcases le_total i.val j.val with hij | hji
  · exact Or.inr (h_step u.val v.val i j hui hvj v.property hij)
  · exact Or.inl (h_step v.val u.val j i hvj hui u.property hji)

/-- For any finite $(2\varUpsilon_s, n\Lambda_k, \overline{n\Lambda_k}^{\mathrm{bip}})$-free
bipartite graph $G = (A, B, \mathcal{E})$ (with $k > 0$), the top part $A$ admits a pairwise
disjoint partition into `starOrAndBound n k s` $= 3 n k (n k s^2)^2 + 1$ subsets $M_i$ such that
every induced subgraph $G[M_i, B]$ is both $2\varUpsilon_s$-free and $2\Lambda_{2k-1}$-free. -/
theorem exists_top_partition_starOrAndBound [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ} (hk : 0 < k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon 2 s))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n k))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl) :
    ∃ M : Fin (starOrAndBound n k s) → Set A,
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧ (⋃ i, M i) = Set.univ ∧
      ∀ i, (G.induce (M i) Set.univ).IsInducedSubgraphFree (nUpsilon 2 s) ∧
        (G.induce (M i) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) := by
  rw [starOrAndBound_def]
  obtain ⟨z, partA, partB, hA_disj, hA_union, _, hB_union, h_join, hP1, hP2⟩ :=
    exists_starOrAnd_bag_partition hk hG_ups hG_compl_lam
  let prefB : ℕ → Set B := fun l ↦ ⋃ (h : Fin z) (_ : h.val < l), partB h
  have hpref_mono : Monotone prefB := fun _ _ hle _ hb ↦ by
    rcases Set.mem_iUnion₂.mp hb with ⟨h, hlt, hbh⟩
    exact Set.mem_iUnion₂.mpr ⟨h, lt_of_lt_of_le hlt hle, hbh⟩
  have hfwd : ∀ (i : Fin z) (a : A), a ∈ partA i →
      ((prefB (i.val + 2))ᶜ \ G.topNeighborSet a).ncard ≤ k - 1 := fun i a ha ↦ by
    refine (Set.ncard_le_ncard ?_).trans (hP1 i a ha)
    intro b ⟨hb_np, hb_na⟩
    rcases Set.mem_iUnion.mp (hB_union.symm ▸ Set.mem_univ b) with ⟨h, hbh⟩
    have hge : i.val + 2 ≤ h.val := by
      by_contra hlt; exact hb_np (Set.mem_iUnion₂.mpr ⟨h, Nat.lt_of_not_ge hlt, hbh⟩)
    exact ⟨Set.mem_iUnion₂.mpr ⟨h, by omega, hbh⟩, hb_na⟩
  have hbwd : ∀ (l : ℕ) (b : B), b ∈ prefB l →
      (G.botNeighborSet b ∩ ⋃ (h : Fin z) (_ : l ≤ h.val), partA h).ncard ≤ n * k * s ^ 2 :=
    fun l b hb ↦ by
      rcases Set.mem_iUnion₂.mp hb with ⟨h₀, hh₀, hbh₀⟩
      refine (Set.ncard_le_ncard (Set.inter_subset_inter_right _ fun _ ha ↦ ?_)).trans
        (hP2 h₀ b hbh₀)
      rcases Set.mem_iUnion₂.mp ha with ⟨h, hle, hah⟩
      exact Set.mem_iUnion₂.mpr ⟨h, lt_of_lt_of_le hh₀ hle, hah⟩
  let M_set : Set A :=
    ⋃ i : Fin z, {a ∈ partA i | k - 1 < (G.topNeighborSet a ∩ prefB i.val).ncard}
  obtain ⟨partM, hM_disj, hM_union, hM_free⟩ :=
    exists_marked_partition_of_monotone_prefix hk (by omega : k ≤ (k - 1) + 1)
      hG_lam partA hA_disj prefB hpref_mono hfwd hbwd
  have hM_u' : (⋃ r, partM r) = Set.univ \ M_setᶜ := by
    simpa [Set.sdiff_compl, Set.univ_inter] using hM_union
  obtain ⟨hP_d, hP_u⟩ := finCases_sdiff_spec (Set.subset_univ M_setᶜ) hM_disj hM_u'
  refine ⟨Fin.cases (motive := fun _ ↦ Set A) M_setᶜ partM, hP_d, hP_u,
    fun i ↦ ⟨hG_ups.induce _ Set.univ, ?_⟩⟩
  induction i using Fin.cases with
  | zero =>
    exact isInducedSubgraphFree_nLambda_unmarked_of_starOrAnd_bags hk hA_union hB_union h_join hP1
  | succ j =>
    have h_eq : (k - 1) + (k - 1) + 1 = 2 * k - 1 := by omega
    rw [← h_eq]; exact hM_free j

/-- Transpose of `PaperLib.BipartiteGraph.exists_top_partition_starOrAndBound`: for any finite
$(2\Lambda_s, n\varUpsilon_k, \overline{n\varUpsilon_k}^{\mathrm{bip}})$-free bipartite graph
$G = (A, B, \mathcal{E})$ (with $k > 0$), the bottom part $B$ admits a pairwise disjoint partition
into `starOrAndBound n k s` $= 3 n k (n k s^2)^2 + 1$ subsets $N_j$ such that every induced
subgraph $G[A, N_j]$ is both $2\Lambda_s$-free and $2\varUpsilon_{2k-1}$-free. -/
theorem exists_bot_partition_starOrAndBound [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ} (hk : 0 < k)
    (hG_lam : G.IsInducedSubgraphFree (nLambda 2 s))
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon n k).compl) :
    ∃ N : Fin (starOrAndBound n k s) → Set B,
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧ (⋃ j, N j) = Set.univ ∧
      ∀ j, (G.induce Set.univ (N j)).IsInducedSubgraphFree (nLambda 2 s) ∧
        (G.induce Set.univ (N j)).IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)) := by
  obtain ⟨N, hN_d, hN_u, hN_free⟩ := exists_top_partition_starOrAndBound (G := G.swap) hk
    (by rwa [← isInducedSubgraphFree_swap_iff, swap_swap, nUpsilon_swap])
    (by rwa [← isInducedSubgraphFree_swap_iff, swap_swap, nLambda_swap])
    (by rwa [← isInducedSubgraphFree_swap_iff, swap_swap, swap_compl, nLambda_swap])
  refine ⟨N, hN_d, hN_u, fun j ↦ ⟨hG_lam.induce Set.univ (N j), ?_⟩⟩
  rw [← isInducedSubgraphFree_swap_iff, nUpsilon_swap]; exact (hN_free j).2

/-- Unrestricted version of `PaperLib.BipartiteGraph.exists_top_partition_starOrAndBound` valid
for all $n, k, s \in \mathbb{N}$ (including $k = 0$): for any finite
$(2\varUpsilon_s, n\Lambda_k, \overline{n\Lambda_k}^{\mathrm{bip}})$-free bipartite graph
$G = (A, B, \mathcal{E})$, the top part $A$ admits a pairwise disjoint partition into
$\max(\phi(n, k, s), n)$ subsets $M_i$ such that every $G[M_i, B]$ is both $2\varUpsilon_s$-free
and $2\Lambda_{2k-1}$-free. -/
theorem exists_top_partition_starOrAnd_unrestricted [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ}
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon 2 s))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n k))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl) :
    ∃ M : Fin (max (starOrAndBound n k s) n) → Set A,
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧ (⋃ i, M i) = Set.univ ∧
      ∀ i, (G.induce (M i) Set.univ).IsInducedSubgraphFree (nUpsilon 2 s) ∧
        (G.induce (M i) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hF : Fintype A := Fintype.ofFinite A
    have hcard_lt : Fintype.card A < n := by
      have h := ncard_top_lt_of_isInducedSubgraphFree_nLambda_zero hG_lam
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h
    let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let P₀ : Fin (Fintype.card A) → Set A := fun j ↦ {e.symm j}
    obtain ⟨hM_d, hM_u⟩ :=
      padPartition_spec (m₂ := max (starOrAndBound n 0 s) n) (hcard_lt.le.trans (le_max_right _ _))
        (fun _ _ hij ↦ Set.disjoint_singleton.mpr (e.symm.injective.ne hij)) (by ext a; simp)
    refine ⟨padPartition P₀, hM_d, hM_u, fun i ↦ ⟨hG_ups.induce _ Set.univ, ?_⟩⟩
    rintro ⟨f⟩
    have hsub : (padPartition P₀ i).Subsingleton := by
      dsimp [padPartition, P₀]; split_ifs
      exacts [Set.subsingleton_singleton, Set.subsingleton_empty]
    have heq : f.topEmbedding (0, ()) = f.topEmbedding (1, ()) :=
      Subtype.ext (hsub (f.topEmbedding (0, ())).property (f.topEmbedding (1, ())).property)
    exact absurd (congrArg Prod.fst (f.topEmbedding.injective heq)) (by decide)
  · obtain ⟨M₀, hM₀_d, hM₀_u, hM₀_free⟩ :=
      exists_top_partition_starOrAndBound hk hG_ups hG_lam hG_compl_lam
    obtain ⟨hM_d, hM_u⟩ :=
      padPartition_spec (m₂ := max (starOrAndBound n k s) n) (le_max_left _ _) hM₀_d hM₀_u
    refine ⟨padPartition M₀, hM_d, hM_u, fun i ↦ ⟨hG_ups.induce _ Set.univ, ?_⟩⟩
    by_cases hi : i.val < starOrAndBound n k s
    · rw [show padPartition M₀ i = M₀ ⟨i.val, hi⟩ by simp [padPartition, hi]]
      exact (hM₀_free ⟨i.val, hi⟩).2
    · rw [show padPartition M₀ i = ∅ by simp [padPartition, hi]]
      rintro ⟨f⟩; exact False.elim (f.topEmbedding (0, ())).property

/-- Unrestricted transpose of
`PaperLib.BipartiteGraph.exists_top_partition_starOrAnd_unrestricted` valid for all
$n, k, s \in \mathbb{N}$ (including $k = 0$): for any finite
$(2\Lambda_s, n\varUpsilon_k, \overline{n\varUpsilon_k}^{\mathrm{bip}})$-free bipartite graph
$G = (A, B, \mathcal{E})$, the bottom part $B$ admits a pairwise disjoint partition into
$\max(\phi(n, k, s), n)$ subsets $N_j$ such that every $G[A, N_j]$ is both $2\Lambda_s$-free and
$2\varUpsilon_{2k-1}$-free. -/
theorem exists_bot_partition_starOrAnd_unrestricted [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k s : ℕ}
    (hG_lam : G.IsInducedSubgraphFree (nLambda 2 s))
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon n k).compl) :
    ∃ N : Fin (max (starOrAndBound n k s) n) → Set B,
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧ (⋃ j, N j) = Set.univ ∧
      ∀ j, (G.induce Set.univ (N j)).IsInducedSubgraphFree (nLambda 2 s) ∧
        (G.induce Set.univ (N j)).IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)) := by
  obtain ⟨N, hN_d, hN_u, hN_free⟩ := exists_top_partition_starOrAnd_unrestricted (G := G.swap)
    (by rwa [← isInducedSubgraphFree_swap_iff, swap_swap, nUpsilon_swap])
    (by rwa [← isInducedSubgraphFree_swap_iff, swap_swap, nLambda_swap])
    (by rwa [← isInducedSubgraphFree_swap_iff, swap_swap, swap_compl, nLambda_swap])
  refine ⟨N, hN_d, hN_u, fun j ↦ ⟨hG_lam.induce Set.univ (N j), ?_⟩⟩
  rw [← isInducedSubgraphFree_swap_iff, nUpsilon_swap]; exact (hN_free j).2

end OrientedStarRefinement

section CommonRefinement

variable {A B : Type*}

/-- Common refinement of a $K$-part partition $(PA_0, PB_0)$ of $(A, B)$ and pairwise $M$-part
subpartitions $(SA_{u, v}, SB_{u, v})$ of $(PA_0(u), PB_0(v))$ into $K M^K$ pairwise disjoint
parts preserving any hereditary bipartite subset predicate $P$. -/
theorem exists_common_refinement_of_hereditary {K M : ℕ}
    {P : Set A → Set B → Prop}
    (hP_mono : ∀ {A₁ A₂ : Set A} {B₁ B₂ : Set B}, A₁ ⊆ A₂ → B₁ ⊆ B₂ → P A₂ B₂ → P A₁ B₁)
    {PA₀ : Fin K → Set A} {PB₀ : Fin K → Set B}
    (hPA₀_d : Pairwise (fun u v ↦ Disjoint (PA₀ u) (PA₀ v))) (hPA₀_u : (⋃ u, PA₀ u) = Set.univ)
    (hPB₀_d : Pairwise (fun u v ↦ Disjoint (PB₀ u) (PB₀ v))) (hPB₀_u : (⋃ v, PB₀ v) = Set.univ)
    {SA : Fin K → Fin K → Fin M → Set A} {SB : Fin K → Fin K → Fin M → Set B}
    (hSA_d : ∀ u v : Fin K, Pairwise (fun g h ↦ Disjoint (SA u v g) (SA u v h)))
    (hSA_u : ∀ u v : Fin K, (⋃ g, SA u v g) = PA₀ u)
    (hSB_d : ∀ u v : Fin K, Pairwise (fun g h ↦ Disjoint (SB u v g) (SB u v h)))
    (hSB_u : ∀ u v : Fin K, (⋃ h, SB u v h) = PB₀ v)
    (hfree : ∀ (u v : Fin K) (g h : Fin M), P (SA u v g) (SB u v h)) :
    ∃ (PA : Fin (K * M ^ K) → Set A) (PB : Fin (K * M ^ K) → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ idx, PA idx) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ idx, PB idx) = Set.univ ∧
      ∀ idx₁ idx₂ : Fin (K * M ^ K), P (PA idx₁) (PB idx₂) := by
  let Idx := Fin K × (Fin K → Fin M)
  have hcard : Fintype.card Idx = K * M ^ K := by simp [Idx]
  let e : Fin (K * M ^ K) ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let rawA : Idx → Set A := fun p ↦ PA₀ p.1 ∩ ⋂ v : Fin K, SA p.1 v (p.2 v)
  let rawB : Idx → Set B := fun q ↦ PB₀ q.1 ∩ ⋂ u : Fin K, SB u q.1 (q.2 u)
  obtain ⟨hrawA_d, hrawA_u⟩ := commonRefinementSide_spec hPA₀_d hPA₀_u hSA_d hSA_u
  obtain ⟨hrawB_d, hrawB_u⟩ := commonRefinementSide_spec hPB₀_d hPB₀_u
    (fun v u ↦ hSB_d u v) (fun v u ↦ hSB_u u v)
  refine ⟨fun idx ↦ rawA (e idx), fun idx ↦ rawB (e idx),
    fun _ _ hne ↦ hrawA_d (e.injective.ne hne), (e.surjective.iUnion_comp rawA).trans hrawA_u,
    fun _ _ hne ↦ hrawB_d (e.injective.ne hne), (e.surjective.iUnion_comp rawB).trans hrawB_u,
    fun idx₁ idx₂ ↦ ?_⟩
  let p := e idx₁; let q := e idx₂
  exact hP_mono (fun _ ha ↦ Set.mem_iInter.mp ha.2 q.1) (fun _ hb ↦ Set.mem_iInter.mp hb.2 p.1)
    (hfree p.1 q.1 (p.2 q.1) (q.2 p.1))

/-- Refining a $K$-part partition $(PA_0, PB_0)$ in which every pair $G[PA_0(u), PB_0(v)]$ is
$2\Lambda_s$-free or $2\varUpsilon_s$-free yields a $K \cdot \phi(n, k, s)^K$-part partition in
which every pair is either $(2\varUpsilon_s, 2\Lambda_{2k-1})$-free or
$(2\Lambda_s, 2\varUpsilon_{2k-1})$-free (for $k > 0$). -/
theorem exists_starOrAnd_common_refinement [Finite A] [Finite B]
    {G : BipartiteGraph A B} {K n k s : ℕ} (hk : 0 < k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon n k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl)
    {PA₀ : Fin K → Set A} {PB₀ : Fin K → Set B}
    (hPA₀_d : Pairwise (fun u v ↦ Disjoint (PA₀ u) (PA₀ v))) (hPA₀_u : (⋃ u, PA₀ u) = Set.univ)
    (hPB₀_d : Pairwise (fun u v ↦ Disjoint (PB₀ u) (PB₀ v))) (hPB₀_u : (⋃ v, PB₀ v) = Set.univ)
    (h_or : ∀ u v : Fin K,
      (G.induce (PA₀ u) (PB₀ v)).IsInducedSubgraphFree (nLambda 2 s) ∨
        (G.induce (PA₀ u) (PB₀ v)).IsInducedSubgraphFree (nUpsilon 2 s)) :
    ∃ (PA : Fin (K * (starOrAndBound n k s) ^ K) → Set A)
      (PB : Fin (K * (starOrAndBound n k s) ^ K) → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin (K * (starOrAndBound n k s) ^ K),
        ((G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 s) ∧
            (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 (2 * k - 1))) ∨
          ((G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 s) ∧
            (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1))) := by
  let φ := starOrAndBound n k s
  let P : Set A → Set B → Prop := fun A' B' ↦
    ((G.induce A' B').IsInducedSubgraphFree (nUpsilon 2 s) ∧
        (G.induce A' B').IsInducedSubgraphFree (nLambda 2 (2 * k - 1))) ∨
      ((G.induce A' B').IsInducedSubgraphFree (nLambda 2 s) ∧
        (G.induce A' B').IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)))
  have hsub : ∀ u v : Fin K,
      ∃ (SA : Fin φ → Set A) (SB : Fin φ → Set B),
        Pairwise (fun g h ↦ Disjoint (SA g) (SA h)) ∧ (⋃ g, SA g) = PA₀ u ∧
        Pairwise (fun g h ↦ Disjoint (SB g) (SB h)) ∧ (⋃ h, SB h) = PB₀ v ∧
        ∀ g h : Fin φ, P (SA g) (SB h) := fun u v ↦ by
    rcases h_or u v with hlam | hups
    · obtain ⟨N, hN_d, hN_u, hN_free⟩ := exists_bot_partition_starOrAndBound hk hlam
        (hG_ups.induce (PA₀ u) (PB₀ v)) (hG_compl_ups.induce (PA₀ u) (PB₀ v))
      obtain ⟨hA_d, hA_u, hA_sub⟩ := constPartition_spec (PA₀ u) (one_le_starOrAndBound n k s)
      refine ⟨constPartition (PA₀ u) φ, fun h ↦ Subtype.val '' N h, hA_d, hA_u,
        fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hN_d hne),
        by rw [← Set.image_iUnion, hN_u, Subtype.coe_image_univ], fun g h ↦ Or.inr ?_⟩
      have h1 := (hN_free h).1; have h2 := (hN_free h).2
      rw [← isInducedSubgraphFree_induce_image_val_iff, Subtype.coe_image_univ] at h1 h2
      exact ⟨h1.induce_mono (hA_sub g) Set.Subset.rfl, h2.induce_mono (hA_sub g) Set.Subset.rfl⟩
    · obtain ⟨M, hM_d, hM_u, hM_free⟩ := exists_top_partition_starOrAndBound hk hups
        (hG_lam.induce (PA₀ u) (PB₀ v)) (hG_compl_lam.induce (PA₀ u) (PB₀ v))
      obtain ⟨hB_d, hB_u, hB_sub⟩ := constPartition_spec (PB₀ v) (one_le_starOrAndBound n k s)
      refine ⟨fun g ↦ Subtype.val '' M g, constPartition (PB₀ v) φ,
        fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hM_d hne),
        by rw [← Set.image_iUnion, hM_u, Subtype.coe_image_univ], hB_d, hB_u, fun g h ↦ Or.inl ?_⟩
      have h1 := (hM_free g).1; have h2 := (hM_free g).2
      rw [← isInducedSubgraphFree_induce_image_val_iff, Subtype.coe_image_univ] at h1 h2
      exact ⟨h1.induce_mono Set.Subset.rfl (hB_sub h), h2.induce_mono Set.Subset.rfl (hB_sub h)⟩
  choose SA SB hSA_d hSA_u hSB_d hSB_u hSAB_free using hsub
  refine exists_common_refinement_of_hereditary (P := P)
    (fun hA hB ↦ Or.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.induce_mono hA hB, h2.induce_mono hA hB⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨h1.induce_mono hA hB, h2.induce_mono hA hB⟩))
    hPA₀_d hPA₀_u hPB₀_d hPB₀_u hSA_d hSA_u hSB_d hSB_u hSAB_free

/-- Two-step common refinement: applying
`PaperLib.BipartiteGraph.exists_starOrAnd_common_refinement` twice upgrades a $K$-part partition
$(PA_0, PB_0)$ whose induced subgraphs are $2\Lambda_s$-free or $2\varUpsilon_s$-free to a
partition of size $K_1 \cdot \phi(n, k, 2k - 1)^{K_1}$ (where $K_1 = K \cdot \phi(n, k, s)^K$)
whose induced subgraphs are all $2\Lambda_{2k-1}$-free and $2\varUpsilon_{2k-1}$-free. -/
theorem exists_twoStar_common_refinement [Finite A] [Finite B]
    {G : BipartiteGraph A B} {K n k s : ℕ} (hk : 0 < k)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon n k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda n k).compl)
    {PA₀ : Fin K → Set A} {PB₀ : Fin K → Set B}
    (hPA₀_d : Pairwise (fun u v ↦ Disjoint (PA₀ u) (PA₀ v))) (hPA₀_u : (⋃ u, PA₀ u) = Set.univ)
    (hPB₀_d : Pairwise (fun u v ↦ Disjoint (PB₀ u) (PB₀ v))) (hPB₀_u : (⋃ v, PB₀ v) = Set.univ)
    (h_or : ∀ u v : Fin K,
      (G.induce (PA₀ u) (PB₀ v)).IsInducedSubgraphFree (nLambda 2 s) ∨
        (G.induce (PA₀ u) (PB₀ v)).IsInducedSubgraphFree (nUpsilon 2 s)) :
    let K₁ := K * (starOrAndBound n k s) ^ K
    let K₂ := K₁ * (starOrAndBound n k (2 * k - 1)) ^ K₁
    ∃ (PA : Fin K₂ → Set A) (PB : Fin K₂ → Set B),
      Pairwise (fun i j ↦ Disjoint (PA i) (PA j)) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (fun i j ↦ Disjoint (PB i) (PB j)) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j : Fin K₂,
        (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nLambda 2 (2 * k - 1)) ∧
          (G.induce (PA i) (PB j)).IsInducedSubgraphFree (nUpsilon 2 (2 * k - 1)) := by
  intro K₁ K₂
  obtain ⟨PA₁, PB₁, hPA₁_d, hPA₁_u, hPB₁_d, hPB₁_u, h₁⟩ :=
    exists_starOrAnd_common_refinement hk hG_ups hG_lam hG_compl_ups hG_compl_lam
      hPA₀_d hPA₀_u hPB₀_d hPB₀_u h_or
  obtain ⟨PA₂, PB₂, hPA₂_d, hPA₂_u, hPB₂_d, hPB₂_u, h₂⟩ :=
    exists_starOrAnd_common_refinement hk hG_ups hG_lam hG_compl_ups hG_compl_lam
      hPA₁_d hPA₁_u hPB₁_d hPB₁_u (fun u v ↦ (h₁ u v).imp And.right And.right)
  refine ⟨PA₂, PB₂, hPA₂_d, hPA₂_u, hPB₂_d, hPB₂_u, fun i j ↦ ?_⟩
  rcases h₂ i j with ⟨hups, hlam⟩ | ⟨hlam, hups⟩ <;> exact ⟨hlam, hups⟩

end CommonRefinement

section NonVacuityWitnesses

private lemma not_fin3_unit_embedding_fin2 (f : Fin 3 × Unit ↪ Fin 2) : False := by
  have hle : Fintype.card (Fin 3 × Unit) ≤ Fintype.card (Fin 2) := Fintype.card_le_of_embedding f
  revert hle; decide

private def univInduceEmbedding {A B : Type*} (G : BipartiteGraph A B) :
    G.Embedding (G.induce Set.univ Set.univ) where
  topEmbedding := ⟨fun a ↦ ⟨a, trivial⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  botEmbedding := ⟨fun b ↦ ⟨b, trivial⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  map_rel_iff' := Iff.rfl

/-- Non-vacuity and non-triviality witness for
`PaperLib.BipartiteGraph.exists_top_partition_starOrAndBound` on `matching 2` (`Fin 2`):
`matching 2` satisfies all hypotheses for $n = 3, k = 1, s = 2$, is itself not $2\Lambda_1$-free,
and admits a valid top partition into `starOrAndBound 3 1 2` parts in which no single part covers
`Fin 2`. -/
private theorem exists_top_partition_starOrAndBound_matching_two_witness :
    ¬ (matching 2).IsInducedSubgraphFree (nLambda 2 1) ∧
    ∃ M : Fin (starOrAndBound 3 1 2) → Set (Fin 2),
      Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧ (⋃ i, M i) = Set.univ ∧
      (∀ i, M i ≠ Set.univ) ∧
      ∀ i, ((matching 2).induce (M i) Set.univ).IsInducedSubgraphFree (nUpsilon 2 2) ∧
        ((matching 2).induce (M i) Set.univ).IsInducedSubgraphFree (nLambda 2 1) := by
  have h_not_free : ¬ (matching 2).IsInducedSubgraphFree (nLambda 2 1) := by
    rw [isInducedSubgraphFree_nLambda_one_iff]
    exact not_isInducedSubgraphFree_of_embedding (Embedding.refl (matching 2))
  obtain ⟨M, hM_d, hM_u, hM_free⟩ :=
    exists_top_partition_starOrAndBound (G := matching 2) (n := 3) (k := 1) (s := 2) Nat.one_pos
      (by rw [← isInducedSubgraphFree_swap_iff, matching_swap, nUpsilon_swap]
          exact isInducedSubgraphFree_matching_two_nLambda_two_two)
      (fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.topEmbedding)
      (fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.topEmbedding)
  exact ⟨h_not_free, M, hM_d, hM_u,
    fun i hi ↦ h_not_free ((hi ▸ (hM_free i).2).of_embedding (univInduceEmbedding (matching 2))),
    hM_free⟩

/-- Non-vacuity and non-triviality witness for
`PaperLib.BipartiteGraph.exists_bot_partition_starOrAndBound` on `matching 2` (`Fin 2`):
`matching 2` satisfies all hypotheses for $n = 3, k = 1, s = 2$, is itself not
$2\varUpsilon_1$-free, and admits a valid bottom partition into `starOrAndBound 3 1 2` parts in
which no single part covers `Fin 2`. -/
private theorem exists_bot_partition_starOrAndBound_matching_two_witness :
    ¬ (matching 2).IsInducedSubgraphFree (nUpsilon 2 1) ∧
    ∃ N : Fin (starOrAndBound 3 1 2) → Set (Fin 2),
      Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧ (⋃ j, N j) = Set.univ ∧
      (∀ j, N j ≠ Set.univ) ∧
      ∀ j, ((matching 2).induce Set.univ (N j)).IsInducedSubgraphFree (nLambda 2 2) ∧
        ((matching 2).induce Set.univ (N j)).IsInducedSubgraphFree (nUpsilon 2 1) := by
  have h_not_free : ¬ (matching 2).IsInducedSubgraphFree (nUpsilon 2 1) := by
    rw [isInducedSubgraphFree_nUpsilon_one_iff]
    exact not_isInducedSubgraphFree_of_embedding (Embedding.refl (matching 2))
  obtain ⟨N, hN_d, hN_u, hN_free⟩ :=
    exists_bot_partition_starOrAndBound (n := 3) (k := 1) (s := 2) Nat.one_pos
      isInducedSubgraphFree_matching_two_nLambda_two_two
      (fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.botEmbedding)
      (fun ⟨f⟩ ↦ not_fin3_unit_embedding_fin2 f.botEmbedding)
  exact ⟨h_not_free, N, hN_d, hN_u,
    fun j hj ↦ h_not_free ((hj ▸ (hN_free j).2).of_embedding (univInduceEmbedding (matching 2))),
    hN_free⟩

end NonVacuityWitnesses

end PaperLib.BipartiteGraph
