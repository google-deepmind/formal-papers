module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteChainRefinement
public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import PaperLib.Combinatorics.HereditaryGraph.Speed

import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteStarPartition
import Mathlib.Tactic.FinCases

/-!
# Hereditary Cochromatic Bounds and Common-Refinement Partitions

Reusable hereditary graph theory combining $\chi$-boundedness of star forests, the
Chudnovsky–Seymour $p$-split theorem, common-refinement partitions for cochromatic decompositions,
and bipartite chain and star-forest refinement, proved under standard Lean axioms:

1. **Star-forest cochromatic bounds**: for any $n, k, l \in \mathbb{N}$, every finite
   $(n K_{1,k}, \overline{n K_{1,k}}, n K_l, \overline{n K_l})$-free simple graph has bounded
   cochromatic number via `PaperLib.SimpleGraph.starForestSplitCochromaticBound n k p =
   2 * starForestChiBound n k p`.
2. **Cochromatic common-refinement partitions**: given a $z$-cochromatic partition and an $M$-part
   ($1 \le M$) homogeneous-pair bipartite refinement satisfying a hereditary, swap-symmetric
   predicate holding on complete and edgeless bipartite graphs, construct a $(z \cdot M^z)$-part
   homogeneous partition satisfying the predicate between all distinct parts, together with its
   $(2\Lambda_s, 2\varUpsilon_s)$-free specialization.
3. **Bipartite $2\Lambda_s$-partition upgrade**: any finite
   $(n K_2, \overline{n K_2}^{\mathrm{bip}})$-free bipartite graph partitioned into $M$ parts with
   $2\Lambda_s$-free cross-pairs refines on the top part into $M \cdot W(n, s)^M$ parts
   (`W = PaperLib.BipartiteGraph.chainRefinementBound`) so that every pair of refined parts is
   $2 K_2$-free.
4. **Homogeneous-pair star-forest template partitions**: reducing finite simple-graph classes
   avoiding all split star-forest and disjoint-clique templates (both the general $(n, p, l)$
   double-star case and the $p = 1$, $l = 2$ matching case) to bounded homogeneous partitions with
   $(2\Lambda_{2p-1}, 2\Upsilon_{2p-1})$-free (respectively $2K_2$-free) cross-pairs.

## Main definitions

- `PaperLib.SimpleGraph.starForestSplitCochromaticBound`: cochromatic bound $2 \cdot
  \mathrm{starForestChiBound}(n, k, p)$ for star-forest-free $p$-split graphs.

## Main results

- `PaperLib.SimpleGraph.starForestSplitCochromaticBound_def`,
  `PaperLib.SimpleGraph.hasCochromaticNumberLE_of_starForest_free_of_isPSplit`,
  `PaperLib.SimpleGraph.cochromaticNumber_le_of_starForest_free_of_isPSplit`,
  `PaperLib.SimpleGraph.exists_hasCochromaticNumberLE_of_starForest_disjCliques_free`,
  `PaperLib.SimpleGraph.exists_cochromaticNumber_le_of_starForest_disjCliques_free`: star-forest
  and clique-union cochromatic bounds.
- `PaperLib.BipartiteGraph.isInducedSubgraphFree_matching_two_completeGraph`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_matching_two_emptyGraph`: $2K_2$-freeness of
  complete and edgeless bipartite graphs.
- `PaperLib.SimpleGraph.exists_partition_isCliqueOrIndep_and_betweenParts_of_bipartite`,
  `PaperLib.SimpleGraph.exists_partition_isCliqueOrIndep_and_nLambda_nUpsilon_two`: cochromatic
  common-refinement partitions.
- `PaperLib.BipartiteGraph.exists_top_partition_matching_two_of_nLambda_two_partition`,
  `PaperLib.BipartiteGraph.exists_partition_matching_two_of_nLambda_two_partition`: bipartite
  $2\Lambda_s$-partition upgrades.
- `PaperLib.SimpleGraph.exists_homogeneous_nLambda_nUpsilon_two_partition_of_templates`,
  `PaperLib.SimpleGraph.exists_homogeneous_matching_two_partition_of_templates`: homogeneous-pair
  star-forest template partitions.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib

/-! ### 1. Cochromatic Bounds for Star-Forest- and Clique-Union-Free Graphs -/

namespace SimpleGraph

open _root_.SimpleGraph

section StarForestCochromaticBounds

variable {V : Type*}

/-- Explicit cochromatic upper bound `2 * starForestChiBound n k p` for finite
$(n K_{1,k}, \overline{n K_{1,k}})$-free $p$-split graphs. -/
def starForestSplitCochromaticBound (n k p : ℕ) : ℕ :=
  2 * starForestChiBound n k p

/-- Definitional unfolding of `PaperLib.SimpleGraph.starForestSplitCochromaticBound`. -/
theorem starForestSplitCochromaticBound_def (n k p : ℕ) :
    starForestSplitCochromaticBound n k p = 2 * starForestChiBound n k p := by rfl

private lemma colorable_starForestChiBound_of_cliqueFree [Finite V] {G : SimpleGraph V}
    {n k p : ℕ} (hS : G.IsInducedSubgraphFree (starForest n k)) (hC : G.CliqueFree p) :
    G.Colorable (starForestChiBound n k p) := by
  cases p with
  | zero => exact False.elim (not_cliqueFree_zero hC)
  | succ ω =>
    exact (colorable_of_starForest_free_of_cliqueFree hS hC).mono
      (starForestChiBound_mono n k (Nat.le_succ ω))

/-- Every finite $(n K_{1,k}, \overline{n K_{1,k}})$-free $p$-split graph has cochromatic number at
most `starForestSplitCochromaticBound n k p`. -/
theorem hasCochromaticNumberLE_of_starForest_free_of_isPSplit [Finite V]
    {G : SimpleGraph V} {n k p : ℕ}
    (hS : G.IsInducedSubgraphFree (starForest n k))
    (hSc : G.IsInducedSubgraphFree (starForest n k)ᶜ)
    (hsplit : G.IsPSplit p) :
    G.HasCochromaticNumberLE (starForestSplitCochromaticBound n k p) := by
  have hGcS : Gᶜ.IsInducedSubgraphFree (starForest n k) := by
    simpa only [compl_compl] using (isInducedSubgraphFree_compl_iff G (starForest n k)ᶜ).mpr hSc
  rw [starForestSplitCochromaticBound_def, two_mul]
  exact hsplit.hasCochromaticNumberLE_of_forall_induce_colorable
    (fun S hC ↦ colorable_starForestChiBound_of_cliqueFree (hS.induce S) hC)
    (fun S hC ↦ colorable_starForestChiBound_of_cliqueFree (hGcS.induce S) hC)

/-- Every finite $(n K_{1,k}, \overline{n K_{1,k}})$-free $p$-split graph satisfies
$\zeta(G) \le \mathrm{starForestSplitCochromaticBound}\,n\,k\,p$. -/
theorem cochromaticNumber_le_of_starForest_free_of_isPSplit [Finite V]
    {G : SimpleGraph V} {n k p : ℕ}
    (hS : G.IsInducedSubgraphFree (starForest n k))
    (hSc : G.IsInducedSubgraphFree (starForest n k)ᶜ)
    (hsplit : G.IsPSplit p) :
    G.cochromaticNumber ≤ (starForestSplitCochromaticBound n k p : ℕ∞) :=
  (cochromaticNumber_le_coe_iff G _).mpr
    (hasCochromaticNumberLE_of_starForest_free_of_isPSplit hS hSc hsplit)

/-- For every $n, k, l \in \mathbb{N}$, there exists $z \in \mathbb{N}$ such that every finite
$(n K_{1,k}, \overline{n K_{1,k}}, n K_l, \overline{n K_l})$-free graph has cochromatic number at
most $z$. -/
theorem exists_hasCochromaticNumberLE_of_starForest_disjCliques_free (n k l : ℕ) :
    ∃ z : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (starForest n k) →
      G.IsInducedSubgraphFree (starForest n k)ᶜ →
      G.IsInducedSubgraphFree (disjCliques n l) →
      G.IsInducedSubgraphFree (disjCliques n l)ᶜ →
      G.HasCochromaticNumberLE z := by
  obtain ⟨p, hp⟩ := exists_isPSplit_of_disjCliques_free_symm n l
  exact ⟨starForestSplitCochromaticBound n k p, fun G hS hSc hK hKc ↦
    hasCochromaticNumberLE_of_starForest_free_of_isPSplit hS hSc (hp G hK hKc)⟩

/-- For every $n, k, l \in \mathbb{N}$, there exists $z \in \mathbb{N}$ such that every finite
$(n K_{1,k}, \overline{n K_{1,k}}, n K_l, \overline{n K_l})$-free graph satisfies
$\zeta(G) \le z$. -/
theorem exists_cochromaticNumber_le_of_starForest_disjCliques_free (n k l : ℕ) :
    ∃ z : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (starForest n k) →
      G.IsInducedSubgraphFree (starForest n k)ᶜ →
      G.IsInducedSubgraphFree (disjCliques n l) →
      G.IsInducedSubgraphFree (disjCliques n l)ᶜ →
      G.cochromaticNumber ≤ (z : ℕ∞) := by
  obtain ⟨z, hz⟩ := exists_hasCochromaticNumberLE_of_starForest_disjCliques_free n k l
  exact ⟨z, fun G hS hSc hK hKc ↦ (cochromaticNumber_le_coe_iff G z).mpr (hz G hS hSc hK hKc)⟩

end StarForestCochromaticBounds

end SimpleGraph

/-! ### 2. Common-Refinement Partitions from Cochromatic Covers -/

namespace BipartiteGraph

open _root_.BipartiteGraph

/-- Every complete bipartite graph `BipartiteGraph.completeGraph A B` is induced-$2 K_2$-free. -/
theorem isInducedSubgraphFree_matching_two_completeGraph (A B : Type*) :
    (completeGraph A B).IsInducedSubgraphFree (matching 2) := by
  rintro ⟨f⟩
  have hadj : (matching 2).Adj 0 1 := f.map_rel_iff.mp (completeGraph_adj _ _)
  exact absurd ((matching_adj 2 0 1).mp hadj) (by decide)

/-- Every edgeless bipartite graph `BipartiteGraph.emptyGraph A B` is induced-$2 K_2$-free. -/
theorem isInducedSubgraphFree_matching_two_emptyGraph (A B : Type*) :
    (emptyGraph A B).IsInducedSubgraphFree (matching 2) := by
  rintro ⟨f⟩
  exact not_emptyGraph_adj (f.topEmbedding 0) (f.botEmbedding 0) (f.map_rel_iff.mpr rfl)

private def padPartition {α : Type*} {M N : ℕ} (P : Fin M → Set α) (j : Fin N) : Set α :=
  if hj : j.val < M then P ⟨j.val, hj⟩ else ∅

private lemma padPartition_of_lt {α : Type*} {M N : ℕ} (P : Fin M → Set α) {j : Fin N}
    (hj : j.val < M) : padPartition P j = P ⟨j.val, hj⟩ := by
  simp [padPartition, hj]

private lemma padPartition_of_not_lt {α : Type*} {M N : ℕ} (P : Fin M → Set α) {j : Fin N}
    (hj : ¬ j.val < M) : padPartition P j = ∅ := by
  simp [padPartition, hj]

private lemma pairwise_disjoint_padPartition {α : Type*} {M N : ℕ} {P : Fin M → Set α}
    (hP : Pairwise (Function.onFun Disjoint P)) :
    Pairwise (Function.onFun Disjoint (padPartition (N := N) P)) := by
  intro j₁ j₂ hj
  change Disjoint (padPartition P j₁) (padPartition P j₂)
  dsimp only [padPartition]
  split_ifs with h₁ h₂
  · exact hP (fun heq ↦ hj (Fin.ext (congrArg (Fin.val (n := M)) heq)))
  · exact disjoint_bot_right
  · exact disjoint_bot_left
  · exact disjoint_bot_left

private lemma iUnion_padPartition {α : Type*} {M N : ℕ} {P : Fin M → Set α} (hMN : M ≤ N)
    (hP : (⋃ j, P j) = Set.univ) : (⋃ j : Fin N, padPartition P j) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, padPartition]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.symm ▸ Set.mem_univ x)
  exact ⟨Fin.castLE hMN j, by simpa [j.isLt] using hj⟩

end BipartiteGraph

namespace SimpleGraph

open _root_.SimpleGraph

section CommonRefinementPartition

universe u

private noncomputable def betweenPartsInduceImageIso {V : Type*} (G : SimpleGraph V)
    {A B : Set V} (U : Set A) (W : Set B) :
    ((_root_.BipartiteGraph.betweenParts G A B).induce U W).Iso
      (_root_.BipartiteGraph.betweenParts G (Subtype.val '' U) (Subtype.val '' W)) where
  topEquiv := Equiv.Set.image Subtype.val U Subtype.val_injective
  botEquiv := Equiv.Set.image Subtype.val W Subtype.val_injective
  map_rel_iff' := Iff.rfl

private def betweenPartsMonoEmbedding {V : Type*} (G : SimpleGraph V) {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    (_root_.BipartiteGraph.betweenParts G A₁ B₁).Embedding
      (_root_.BipartiteGraph.betweenParts G A₂ B₂) where
  topEmbedding := ⟨Set.inclusion hA, Set.inclusion_injective hA⟩
  botEmbedding := ⟨Set.inclusion hB, Set.inclusion_injective hB⟩
  map_rel_iff' := Iff.rfl

private lemma betweenParts_eq_completeGraph_of_subset_isClique {V : Type*} {G : SimpleGraph V}
    {S A B : Set V} (hS : G.IsClique S) (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : Disjoint A B) :
    _root_.BipartiteGraph.betweenParts G A B = _root_.BipartiteGraph.completeGraph A B := by
  refine _root_.BipartiteGraph.ext_adj fun a b ↦ ?_
  have hne : a.val ≠ b.val := fun heq ↦ Set.disjoint_left.mp hAB a.property (heq ▸ b.property)
  simpa using hS (hAS a.property) (hBS b.property) hne

private lemma betweenParts_eq_emptyGraph_of_subset_isIndepSet {V : Type*} {G : SimpleGraph V}
    {S A B : Set V} (hS : G.IsIndepSet S) (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : Disjoint A B) :
    _root_.BipartiteGraph.betweenParts G A B = _root_.BipartiteGraph.emptyGraph A B := by
  refine _root_.BipartiteGraph.ext_adj fun a b ↦ ?_
  have hne : a.val ≠ b.val := fun heq ↦ Set.disjoint_left.mp hAB a.property (heq ▸ b.property)
  simpa using hS (hAS a.property) (hBS b.property) hne

/-- General cochromatic common-refinement partition theorem: if $G$ admits a $z$-part homogeneous
cover, $1 \le M$, $\mathcal{Q}$ is a bipartite graph property preserved under part-preserving
induced embeddings and part transposition that holds for all complete and edgeless bipartite
graphs, and for every disjoint pair of homogeneous sets $A, B \subseteq V(G)$ the bipartite graph
`BipartiteGraph.betweenParts G A B` admits $M$-part partitions of $A$ and $B$ whose cross-pairs
all satisfy $\mathcal{Q}$, then $V(G)$ partitions into $z \cdot M^z$ pairwise-disjoint homogeneous
parts such that `BipartiteGraph.betweenParts G (P i) (P j)` satisfies $\mathcal{Q}$ for all
$i \neq j$. -/
theorem exists_partition_isCliqueOrIndep_and_betweenParts_of_bipartite
    {V : Type u} {G : SimpleGraph V} {z M : ℕ}
    (Q : ∀ {A B : Type u}, BipartiteGraph A B → Prop)
    (hQ_emb : ∀ {A₁ B₁ A₂ B₂ : Type u} {H₁ : BipartiteGraph A₁ B₁}
      {H₂ : BipartiteGraph A₂ B₂}, Q H₂ → H₁.Embedding H₂ → Q H₁)
    (hQ_swap : ∀ {A B : Type u} {H : BipartiteGraph A B}, Q H → Q H.swap)
    (hQ_complete : ∀ {A B : Type u}, Q (_root_.BipartiteGraph.completeGraph A B))
    (hQ_empty : ∀ {A B : Type u}, Q (_root_.BipartiteGraph.emptyGraph A B))
    (hM : 1 ≤ M) (hz : G.HasCochromaticNumberLE z)
    (hbip : ∀ {A B : Set V}, Disjoint A B → G.IsCliqueOrIndepSet A →
      G.IsCliqueOrIndepSet B →
      ∃ (PA : Fin M → Set A) (PB : Fin M → Set B),
        (⋃ g, PA g) = Set.univ ∧ Pairwise (Function.onFun Disjoint PA) ∧
        (⋃ h, PB h) = Set.univ ∧ Pairwise (Function.onFun Disjoint PB) ∧
        ∀ g h : Fin M, Q ((_root_.BipartiteGraph.betweenParts G A B).induce (PA g) (PB h))) :
    ∃ P : Fin (z * M ^ z) → Set V,
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
      (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
      ∀ i j, i ≠ j → Q (_root_.BipartiteGraph.betweenParts G (P i) (P j)) := by
  classical
  obtain ⟨P₀, hP₀_u, hP₀_d, hP₀_ci⟩ := (hasCochromaticNumberLE_iff_exists_disjoint G z).mp hz
  let pad1 : Set V → Fin M → Set V := fun S ↦ BipartiteGraph.padPartition (fun _ : Fin 1 ↦ S)
  have hpad1_u : ∀ S : Set V, (⋃ g, pad1 S g) = S := fun S ↦ by
    ext x
    simp only [Set.mem_iUnion, pad1, BipartiteGraph.padPartition]
    exact ⟨fun ⟨j, hj⟩ ↦ by split_ifs at hj; exacts [hj, False.elim hj],
      fun hx ↦ ⟨⟨0, hM⟩, by simp [hx]⟩⟩
  have hpad1_d : ∀ S : Set V, Pairwise (Function.onFun Disjoint (pad1 S)) := fun S ↦
    BipartiteGraph.pairwise_disjoint_padPartition
      (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))
  have hpair : ∀ i j : Fin z,
      ∃ (SA : Fin M → Set V) (SB : Fin M → Set V),
        (⋃ g, SA g) = P₀ i ∧ Pairwise (Function.onFun Disjoint SA) ∧
        (⋃ h, SB h) = P₀ j ∧ Pairwise (Function.onFun Disjoint SB) ∧
        (i ≠ j → ∀ g h : Fin M,
          Q (_root_.BipartiteGraph.betweenParts G (SA g) (SB h))) := fun i j ↦ by
    by_cases hij : i = j
    · exact ⟨pad1 (P₀ i), pad1 (P₀ j), hpad1_u (P₀ i), hpad1_d (P₀ i),
        hpad1_u (P₀ j), hpad1_d (P₀ j), fun hne ↦ False.elim (hne hij)⟩
    · obtain ⟨SA', SB', hSA'_u, hSA'_d, hSB'_u, hSB'_d, hQ⟩ :=
        hbip (hP₀_d hij) (hP₀_ci i) (hP₀_ci j)
      refine ⟨fun g ↦ Subtype.val '' SA' g, fun h ↦ Subtype.val '' SB' h,
        by rw [← Set.image_iUnion, hSA'_u, Subtype.coe_image_univ],
        fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hSA'_d hne),
        by rw [← Set.image_iUnion, hSB'_u, Subtype.coe_image_univ],
        fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hSB'_d hne),
        fun _ g h ↦ hQ_emb (hQ g h)
          (betweenPartsInduceImageIso G (SA' g) (SB' h)).symm.toEmbedding⟩
  choose SA SB hSA_u hSA_d hSB_u hSB_d hSAB_Q using hpair
  let Qpart : Fin z → Fin z → Fin M → Set V := fun i j ↦
    if i < j then SA i j else if j < i then SB j i else pad1 (P₀ i)
  have hQ_u : ∀ i j : Fin z, (⋃ g, Qpart i j g) = P₀ i := fun i j ↦ by
    dsimp only [Qpart]; split_ifs
    · exact hSA_u i j
    · exact hSB_u j i
    · exact hpad1_u (P₀ i)
  have hQ_d : ∀ i j : Fin z, Pairwise (Function.onFun Disjoint (Qpart i j)) := fun i j ↦ by
    dsimp only [Qpart]; split_ifs
    · exact hSA_d i j
    · exact hSB_d j i
    · exact hpad1_d (P₀ i)
  have hQ_sat : ∀ {i j : Fin z}, i ≠ j → ∀ g h : Fin M,
      Q (_root_.BipartiteGraph.betweenParts G (Qpart i j g) (Qpart j i h)) := fun {i j} hij g h ↦
    by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hnot : ¬ j < i := not_lt_of_gt hlt
        rw [show Qpart i j g = SA i j g by simp [Qpart, hlt],
          show Qpart j i h = SB i j h by simp [Qpart, hnot, hlt]]
        exact hSAB_Q i j hij g h
      · have hnot : ¬ i < j := not_lt_of_gt hgt
        rw [show Qpart i j g = SB j i g by simp [Qpart, hnot, hgt],
          show Qpart j i h = SA j i h by simp [Qpart, hgt],
          ← _root_.BipartiteGraph.betweenParts_swap]
        exact hQ_swap (hSAB_Q j i hij.symm h g)
  let Idx := Fin z × (Fin z → Fin M)
  let e : Fin (z * M ^ z) ≃ Idx := (Fintype.equivFinOfCardEq (by simp [Idx])).symm
  let rawP : Idx → Set V := fun p ↦ P₀ p.1 ∩ ⋂ j : Fin z, Qpart p.1 j (p.2 j)
  have hrawP_u : (⋃ p : Idx, rawP p) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, rawP, Set.mem_inter_iff, Set.mem_iInter]
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hP₀_u.symm ▸ Set.mem_univ v)
    choose α hα using fun j : Fin z ↦ Set.mem_iUnion.mp ((hQ_u i j).symm ▸ hvi)
    exact ⟨(i, α), hvi, hα⟩
  have hrawP_d : Pairwise (Function.onFun Disjoint rawP) := by
    rintro ⟨i₁, α₁⟩ ⟨i₂, α₂⟩ hne
    change Disjoint (rawP (i₁, α₁)) (rawP (i₂, α₂))
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    by_cases hi : i₁ = i₂
    · subst hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp fun hα ↦ hne (Prod.ext rfl hα)
      exact Set.disjoint_left.mp (hQ_d i₁ j hj)
        (Set.mem_iInter.mp hv₁.2 j) (Set.mem_iInter.mp hv₂.2 j)
    · exact Set.disjoint_left.mp (hP₀_d hi) hv₁.1 hv₂.1
  refine ⟨fun idx ↦ rawP (e idx), fun _ _ hne ↦ hrawP_d (e.injective.ne hne),
    (e.surjective.iUnion_comp rawP).trans hrawP_u,
    fun idx ↦ (hP₀_ci (e idx).1).mono Set.inter_subset_left, fun idx₁ idx₂ hne ↦ ?_⟩
  let p := e idx₁
  let q := e idx₂
  have hpq : p ≠ q := e.injective.ne hne
  by_cases hi : p.1 = q.1
  · rcases hP₀_ci p.1 with hcl | hind
    · rw [betweenParts_eq_completeGraph_of_subset_isClique hcl Set.inter_subset_left
        (hi ▸ Set.inter_subset_left) (hrawP_d hpq)]
      exact hQ_complete
    · rw [betweenParts_eq_emptyGraph_of_subset_isIndepSet hind Set.inter_subset_left
        (hi ▸ Set.inter_subset_left) (hrawP_d hpq)]
      exact hQ_empty
  · exact hQ_emb (hQ_sat hi (p.2 q.1) (q.2 p.1))
      (betweenPartsMonoEmbedding G (fun _ hv ↦ Set.mem_iInter.mp hv.2 q.1)
        (fun _ hv ↦ Set.mem_iInter.mp hv.2 p.1))

/-- Specialization of
`PaperLib.SimpleGraph.exists_partition_isCliqueOrIndep_and_betweenParts_of_bipartite`
for $(2\Lambda_s, 2\varUpsilon_s)$-freeness ($s \ge 1$). -/
theorem exists_partition_isCliqueOrIndep_and_nLambda_nUpsilon_two
    {V : Type*} {G : SimpleGraph V} {z M s : ℕ}
    (hs : 1 ≤ s) (hM : 1 ≤ M) (hz : G.HasCochromaticNumberLE z)
    (hbip : ∀ {A B : Set V}, Disjoint A B → G.IsCliqueOrIndepSet A →
      G.IsCliqueOrIndepSet B →
      ∃ (PA : Fin M → Set A) (PB : Fin M → Set B),
        (⋃ g, PA g) = Set.univ ∧ Pairwise (Function.onFun Disjoint PA) ∧
        (⋃ h, PB h) = Set.univ ∧ Pairwise (Function.onFun Disjoint PB) ∧
        ∀ g h : Fin M,
          ((_root_.BipartiteGraph.betweenParts G A B).induce (PA g) (PB h)).IsInducedSubgraphFree
            (_root_.BipartiteGraph.nLambda 2 s) ∧
          ((_root_.BipartiteGraph.betweenParts G A B).induce (PA g) (PB h)).IsInducedSubgraphFree
            (_root_.BipartiteGraph.nUpsilon 2 s)) :
    ∃ P : Fin (z * M ^ z) → Set V,
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
      (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
      ∀ i j, i ≠ j →
        (_root_.BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
          (_root_.BipartiteGraph.nLambda 2 s) ∧
        (_root_.BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
          (_root_.BipartiteGraph.nUpsilon 2 s) := by
  have hm2Lam :
      (_root_.BipartiteGraph.matching 2).IsInducedSubgraph (_root_.BipartiteGraph.nLambda 2 s) :=
    ⟨(_root_.BipartiteGraph.nLambdaOneIsoMatching 2).symm.toEmbedding.trans
      (_root_.BipartiteGraph.nLambdaEmbeddingOfLe le_rfl hs)⟩
  have hm2Ups :
      (_root_.BipartiteGraph.matching 2).IsInducedSubgraph (_root_.BipartiteGraph.nUpsilon 2 s) :=
    ⟨(_root_.BipartiteGraph.nUpsilonOneIsoMatching 2).symm.toEmbedding.trans
      (_root_.BipartiteGraph.nUpsilonEmbeddingOfLe le_rfl hs)⟩
  refine exists_partition_isCliqueOrIndep_and_betweenParts_of_bipartite
    (fun H ↦ H.IsInducedSubgraphFree (_root_.BipartiteGraph.nLambda 2 s) ∧
      H.IsInducedSubgraphFree (_root_.BipartiteGraph.nUpsilon 2 s))
    (fun h f ↦ ⟨h.1.of_embedding f, h.2.of_embedding f⟩)
    (fun h ↦ ⟨by rw [← _root_.BipartiteGraph.isInducedSubgraphFree_swap_iff,
      _root_.BipartiteGraph.nLambda_swap]; exact h.2,
      by rw [← _root_.BipartiteGraph.isInducedSubgraphFree_swap_iff,
        _root_.BipartiteGraph.nUpsilon_swap]; exact h.1⟩)
    (⟨(BipartiteGraph.isInducedSubgraphFree_matching_two_completeGraph _ _).mono_right hm2Lam,
      (BipartiteGraph.isInducedSubgraphFree_matching_two_completeGraph _ _).mono_right hm2Ups⟩)
    (⟨(BipartiteGraph.isInducedSubgraphFree_matching_two_emptyGraph _ _).mono_right hm2Lam,
      (BipartiteGraph.isInducedSubgraphFree_matching_two_emptyGraph _ _).mono_right hm2Ups⟩)
    hM hz hbip

end CommonRefinementPartition

end SimpleGraph

/-! ### 3. Bipartite $2\Lambda_s$-Partition to $2 K_2$-Partition Upgrade -/

namespace BipartiteGraph

open _root_.BipartiteGraph

section BipartiteChainPartitionUpgrade

private noncomputable def induceSubsetIso {A B : Type*} (G : BipartiteGraph A B)
    {A₀ : Set A} {B₀ : Set B} (U : Set A₀) :
    ((G.induce A₀ B₀).induce U Set.univ).Iso (G.induce (Subtype.val '' U) B₀) where
  topEquiv := Equiv.Set.image Subtype.val U Subtype.val_injective
  botEquiv := Equiv.Set.univ B₀
  map_rel_iff' := Iff.rfl

/-- Top-side bipartite chain-refinement upgrade: if a finite bipartite graph
$G = (A, B, \mathcal{E})$ is induced-$n K_2$-free and
induced-$\overline{n K_2}^{\mathrm{bip}}$-free, and admits partitions
$A = \bigsqcup_u A_u$ ($M_1$ parts) and $B = \bigsqcup_v B_v$ ($M_2$ parts) such that every
cross-pair $G[A_u, B_v]$ is induced-$2\Lambda_s$-free, then $A$ refines into
$M_1 \cdot W(n, s)^{M_2}$ pairwise-disjoint parts $A'_i$ such that every $G[A'_i, B_v]$ is
induced-$2 K_2$-free. -/
theorem exists_top_partition_matching_two_of_nLambda_two_partition
    {A B : Type*} [Finite A] [Finite B] {G : BipartiteGraph A B} {n s M₁ M₂ : ℕ}
    (hm_free : G.IsInducedSubgraphFree (matching n))
    (hc_free : G.IsInducedSubgraphFree (coMatching n))
    {PA₀ : Fin M₁ → Set A} {PB₀ : Fin M₂ → Set B}
    (hPA₀_u : (⋃ u, PA₀ u) = Set.univ) (hPA₀_d : Pairwise (Function.onFun Disjoint PA₀))
    (hlam : ∀ u v, (G.induce (PA₀ u) (PB₀ v)).IsInducedSubgraphFree (nLambda 2 s)) :
    ∃ PA : Fin (M₁ * (chainRefinementBound n s) ^ M₂) → Set A,
      Pairwise (Function.onFun Disjoint PA) ∧ (⋃ i, PA i) = Set.univ ∧
      ∀ i v, (G.induce (PA i) (PB₀ v)).IsInducedSubgraphFree (matching 2) := by
  classical
  have hstep : ∀ (u : Fin M₁) (v : Fin M₂),
      ∃ S : Fin (chainRefinementBound n s) → Set A,
        Pairwise (Function.onFun Disjoint S) ∧ (⋃ g, S g) = PA₀ u ∧
        ∀ g, (G.induce (S g) (PB₀ v)).IsInducedSubgraphFree (matching 2) := fun u v ↦ by
    obtain ⟨SA, hSA_d, hSA_u, hSA_m2⟩ := exists_partition_matching_two_of_nLambda_two
      (hlam u v) (hm_free.induce (PA₀ u) (PB₀ v)) (hc_free.induce (PA₀ u) (PB₀ v))
    refine ⟨fun g ↦ Subtype.val '' SA g,
      fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hSA_d hne),
      by rw [← Set.image_iUnion, hSA_u, Subtype.coe_image_univ], fun g ↦ ?_⟩
    exact ((induceSubsetIso G (SA g)).isInducedSubgraphFree_iff_left _).mp (hSA_m2 g)
  choose SA hSA_d hSA_u hSA_m2 using hstep
  let Idx := Fin M₁ × (Fin M₂ → Fin (chainRefinementBound n s))
  let e : Fin (M₁ * (chainRefinementBound n s) ^ M₂) ≃ Idx :=
    (Fintype.equivFinOfCardEq (by simp [Idx])).symm
  let rawPA : Idx → Set A := fun p ↦ PA₀ p.1 ∩ ⋂ v : Fin M₂, SA p.1 v (p.2 v)
  have hrawPA_u : (⋃ p : Idx, rawPA p) = Set.univ := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, rawPA, Set.mem_inter_iff, Set.mem_iInter]
    obtain ⟨u, hau⟩ := Set.mem_iUnion.mp (hPA₀_u.symm ▸ Set.mem_univ a)
    choose α hα using fun v : Fin M₂ ↦ Set.mem_iUnion.mp ((hSA_u u v).symm ▸ hau)
    exact ⟨(u, α), hau, hα⟩
  have hrawPA_d : Pairwise (Function.onFun Disjoint rawPA) := by
    rintro ⟨u₁, α₁⟩ ⟨u₂, α₂⟩ hne
    change Disjoint (rawPA (u₁, α₁)) (rawPA (u₂, α₂))
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    by_cases hu : u₁ = u₂
    · subst hu
      obtain ⟨v, hv⟩ := Function.ne_iff.mp fun hα ↦ hne (Prod.ext rfl hα)
      exact Set.disjoint_left.mp (hSA_d u₁ v hv)
        (Set.mem_iInter.mp ha₁.2 v) (Set.mem_iInter.mp ha₂.2 v)
    · exact Set.disjoint_left.mp (hPA₀_d hu) ha₁.1 ha₂.1
  refine ⟨fun i ↦ rawPA (e i), fun _ _ hne ↦ hrawPA_d (e.injective.ne hne),
    (e.surjective.iUnion_comp rawPA).trans hrawPA_u, fun i v ↦ ?_⟩
  exact (hSA_m2 (e i).1 v ((e i).2 v)).induce_mono
    (fun _ ha ↦ Set.mem_iInter.mp ha.2 v) Set.Subset.rfl

/-- Balanced bipartite chain-refinement upgrade: if a finite bipartite graph
$G = (A, B, \mathcal{E})$ is induced-$n K_2$-free and
induced-$\overline{n K_2}^{\mathrm{bip}}$-free, and admits $M$-part partitions
$(P_{A,0}, P_{B,0})$ such that every pair $G[P_{A,0}(u), P_{B,0}(v)]$ is
induced-$2\Lambda_s$-free, then $A$ and $B$ admit partitions $(P_A, P_B)$ into
$M \cdot W(n, s)^M$ pairwise-disjoint parts such that every $G[P_A(i), P_B(j)]$ is
induced-$2 K_2$-free. -/
theorem exists_partition_matching_two_of_nLambda_two_partition
    {A B : Type*} [Finite A] [Finite B] {G : BipartiteGraph A B} {n s M : ℕ}
    (hm_free : G.IsInducedSubgraphFree (matching n))
    (hc_free : G.IsInducedSubgraphFree (coMatching n))
    {PA₀ : Fin M → Set A} {PB₀ : Fin M → Set B}
    (hPA₀_u : (⋃ u, PA₀ u) = Set.univ) (hPA₀_d : Pairwise (Function.onFun Disjoint PA₀))
    (hPB₀_u : (⋃ v, PB₀ v) = Set.univ) (hPB₀_d : Pairwise (Function.onFun Disjoint PB₀))
    (hlam : ∀ u v, (G.induce (PA₀ u) (PB₀ v)).IsInducedSubgraphFree (nLambda 2 s)) :
    ∃ (PA : Fin (M * (chainRefinementBound n s) ^ M) → Set A)
      (PB : Fin (M * (chainRefinementBound n s) ^ M) → Set B),
      Pairwise (Function.onFun Disjoint PA) ∧ (⋃ i, PA i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint PB) ∧ (⋃ j, PB j) = Set.univ ∧
      ∀ i j, (G.induce (PA i) (PB j)).IsInducedSubgraphFree (matching 2) := by
  obtain ⟨PA, hPA_d, hPA_u, hPA_m2⟩ :=
    exists_top_partition_matching_two_of_nLambda_two_partition hm_free hc_free hPA₀_u hPA₀_d hlam
  have hle : M ≤ M * (chainRefinementBound n s) ^ M :=
    Nat.le_mul_of_pos_right M (Nat.pow_pos (chainRefinementBound_pos n s))
  refine ⟨PA, padPartition PB₀, hPA_d, hPA_u, pairwise_disjoint_padPartition hPB₀_d,
    iUnion_padPartition hle hPB₀_u, fun i j ↦ ?_⟩
  by_cases hj : j.val < M
  · rw [padPartition_of_lt PB₀ hj]
    exact hPA_m2 i ⟨j.val, hj⟩
  · rintro ⟨f⟩
    obtain ⟨b, hb⟩ : ∃ b : B, b ∈ padPartition PB₀ j :=
      ⟨(f.botEmbedding 0).val, (f.botEmbedding 0).property⟩
    rw [padPartition_of_not_lt PB₀ hj] at hb
    exact hb

end BipartiteChainPartitionUpgrade

end BipartiteGraph

/-! ### 4. Homogeneous-Pair Star-Forest Template Partitions -/

section HomogeneousStarForestPartitions

namespace SimpleGraph

open _root_.SimpleGraph

private def starForestEmbeddingOfNLambda {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : Disjoint A B) {n k : ℕ}
    {H : BipartiteGraph (Fin n × Unit) (Fin n × Fin k)}
    {T : SimpleGraph (Fin n × Option (Fin k))}
    (f : H.Embedding (_root_.BipartiteGraph.betweenParts G A B))
    (hAA : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (T.Adj (i₁, none) (i₂, none) ↔
        G.Adj (f.topEmbedding (i₁, ())).val (f.topEmbedding (i₂, ())).val))
    (hBB : ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin k), (i₁, j₁) ≠ (i₂, j₂) →
      (T.Adj (i₁, some j₁) (i₂, some j₂) ↔
        G.Adj (f.botEmbedding (i₁, j₁)).val (f.botEmbedding (i₂, j₂)).val))
    (hAB' : ∀ (i₁ i₂ : Fin n) (j : Fin k),
      T.Adj (i₁, none) (i₂, some j) ↔ H.Adj (i₁, ()) (i₂, j)) :
    T ↪g G where
  toFun u :=
    match u.2 with
    | none => (f.topEmbedding (u.1, ())).val
    | some j => (f.botEmbedding (u.1, j)).val
  inj' := by
    rintro ⟨i₁, _ | j₁⟩ ⟨i₂, _ | j₂⟩ h
    · change (f.topEmbedding (i₁, ())).val = (f.topEmbedding (i₂, ())).val at h
      rcases Prod.ext_iff.mp (f.topEmbedding.injective (Subtype.ext h)) with ⟨rfl, _⟩
      rfl
    · change (f.topEmbedding (i₁, ())).val = (f.botEmbedding (i₂, j₂)).val at h
      exact False.elim (Set.disjoint_left.mp hAB (f.topEmbedding (i₁, ())).property
        (h ▸ (f.botEmbedding (i₂, j₂)).property))
    · change (f.botEmbedding (i₁, j₁)).val = (f.topEmbedding (i₂, ())).val at h
      exact False.elim (Set.disjoint_left.mp hAB (f.topEmbedding (i₂, ())).property
        (h.symm ▸ (f.botEmbedding (i₁, j₁)).property))
    · change (f.botEmbedding (i₁, j₁)).val = (f.botEmbedding (i₂, j₂)).val at h
      rcases Prod.ext_iff.mp (f.botEmbedding.injective (Subtype.ext h)) with ⟨rfl, rfl⟩
      rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩
    · by_cases hi : i₁ = i₂
      · subst hi; simp
      · exact (hAA i₁ i₂ hi).symm
    · exact f.map_rel_iff.trans (hAB' i₁ i₂ j₂).symm
    · rw [G.adj_comm, T.adj_comm]
      exact f.map_rel_iff.trans (hAB' i₂ i₁ j₁).symm
    · by_cases hij : (i₁, j₁) = (i₂, j₂)
      · rcases Prod.ext_iff.mp hij with ⟨rfl, rfl⟩
        simp
      · exact (hBB i₁ i₂ j₁ j₂ hij).symm

private lemma isInducedSubgraphFree_betweenParts_nLambda_of_templates {V : Type*}
    {G : SimpleGraph V} {A B : Set V} (hAB : Disjoint A B)
    (hA : G.IsCliqueOrIndepSet A) (hB : G.IsCliqueOrIndepSet B) {n p : ℕ}
    (T : Bool → Bool → SimpleGraph (Fin n × Option (Fin p)))
    (hT : ∀ (cA cB : Bool) (u v : Fin n × Option (Fin p)),
      (T cA cB).Adj u v ↔
        u ≠ v ∧ ((starForest n p).Adj u v ∨
          (cA = true ∧ u.2 = none ∧ v.2 = none) ∨
          (cB = true ∧ u.2.isSome ∧ v.2.isSome)))
    (hfree : ∀ cA cB : Bool, G.IsInducedSubgraphFree (T cA cB)) :
    (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
      (_root_.BipartiteGraph.nLambda n p) := by
  have step : ∀ (cA cB : Bool),
      (∀ {x y : A}, x ≠ y → (G.Adj x.val y.val ↔ cA = true)) →
      (∀ {x y : B}, x ≠ y → (G.Adj x.val y.val ↔ cB = true)) →
      (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
        (_root_.BipartiteGraph.nLambda n p) :=
    fun cA cB hA_adj hB_adj ⟨f⟩ ↦ (hfree cA cB).elim ⟨starForestEmbeddingOfNLambda hAB f
      (fun i₁ i₂ hi ↦ by
        have hne : f.topEmbedding (i₁, ()) ≠ f.topEmbedding (i₂, ()) :=
          f.topEmbedding.injective.ne fun h ↦ hi (Prod.ext_iff.mp h).1
        rw [hT, hA_adj hne]
        simp [hi, starForest_adj])
      (fun i₁ i₂ j₁ j₂ hij ↦ by
        have hne : f.botEmbedding (i₁, j₁) ≠ f.botEmbedding (i₂, j₂) :=
          f.botEmbedding.injective.ne hij
        have hne_opt : (i₁, (some j₁ : Option (Fin p))) ≠ (i₂, some j₂) := fun h ↦ by
          rcases Prod.ext_iff.mp h with ⟨hi, hj⟩
          exact hij (Prod.ext hi (Option.some.inj hj))
        rw [hT, hB_adj hne]
        simp [hne_opt, starForest_adj])
      (fun i₁ i₂ j ↦ by simp [hT, starForest_adj, optionStarGraph_adj])⟩
  rcases hA with hAcl | hAind <;> rcases hB with hBcl | hBind
  · exact step true true
      (fun hne ↦ iff_of_true (hAcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
      (fun hne ↦ iff_of_true (hBcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
  · exact step true false
      (fun hne ↦ iff_of_true (hAcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
      (fun hne ↦ iff_of_false
        (hBind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)
  · exact step false true
      (fun hne ↦ iff_of_false
        (hAind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)
      (fun hne ↦ iff_of_true (hBcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
  · exact step false false
      (fun hne ↦ iff_of_false
        (hAind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)
      (fun hne ↦ iff_of_false
        (hBind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)

private lemma isInducedSubgraphFree_betweenParts_compl_nLambda_of_templates {V : Type*}
    {G : SimpleGraph V} {A B : Set V} (hAB : Disjoint A B)
    (hA : G.IsCliqueOrIndepSet A) (hB : G.IsCliqueOrIndepSet B) {n p : ℕ}
    (T : Bool → Bool → SimpleGraph (Fin n × Option (Fin p)))
    (hT : ∀ (cA cB : Bool) (u v : Fin n × Option (Fin p)),
      (T cA cB).Adj u v ↔
        u ≠ v ∧ ((starForest n p).Adj u v ∨
          (cA = true ∧ u.2 = none ∧ v.2 = none) ∨
          (cB = true ∧ u.2.isSome ∧ v.2.isSome)))
    (hfree : ∀ cA cB : Bool, G.IsInducedSubgraphFree (T cA cB)ᶜ) :
    (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
      (_root_.BipartiteGraph.nLambda n p).compl := by
  have step : ∀ (cA cB : Bool),
      (∀ {x y : A}, x ≠ y → (G.Adj x.val y.val ↔ cA = true)) →
      (∀ {x y : B}, x ≠ y → (G.Adj x.val y.val ↔ cB = true)) →
      (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
        (_root_.BipartiteGraph.nLambda n p).compl :=
    fun cA cB hA_adj hB_adj ⟨f⟩ ↦ (hfree (!cA) (!cB)).elim ⟨starForestEmbeddingOfNLambda hAB f
      (fun i₁ i₂ hi ↦ by
        have hne : f.topEmbedding (i₁, ()) ≠ f.topEmbedding (i₂, ()) :=
          f.topEmbedding.injective.ne fun h ↦ hi (Prod.ext_iff.mp h).1
        rw [compl_adj, hT, hA_adj hne]
        cases cA <;> simp [hi, starForest_adj])
      (fun i₁ i₂ j₁ j₂ hij ↦ by
        have hne : f.botEmbedding (i₁, j₁) ≠ f.botEmbedding (i₂, j₂) :=
          f.botEmbedding.injective.ne hij
        have hne_opt : (i₁, (some j₁ : Option (Fin p))) ≠ (i₂, some j₂) := fun h ↦ by
          rcases Prod.ext_iff.mp h with ⟨hi, hj⟩
          exact hij (Prod.ext hi (Option.some.inj hj))
        rw [compl_adj, hT, hB_adj hne]
        cases cB <;> simp [hne_opt, starForest_adj])
      (fun i₁ i₂ j ↦ by simp [compl_adj, hT, starForest_adj, optionStarGraph_adj])⟩
  rcases hA with hAcl | hAind <;> rcases hB with hBcl | hBind
  · exact step true true
      (fun hne ↦ iff_of_true (hAcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
      (fun hne ↦ iff_of_true (hBcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
  · exact step true false
      (fun hne ↦ iff_of_true (hAcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
      (fun hne ↦ iff_of_false
        (hBind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)
  · exact step false true
      (fun hne ↦ iff_of_false
        (hAind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)
      (fun hne ↦ iff_of_true (hBcl (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne))
        rfl)
  · exact step false false
      (fun hne ↦ iff_of_false
        (hAind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)
      (fun hne ↦ iff_of_false
        (hBind (Subtype.prop _) (Subtype.prop _) (Subtype.val_injective.ne hne)) Bool.false_ne_true)

private def optionFinOneSwapEquiv : Option (Fin 1) ≃ Option (Fin 1) where
  toFun
    | none => some 0
    | some _ => none
  invFun
    | none => some 0
    | some _ => none
  left_inv
    | none => rfl
    | some j => congrArg some (Subsingleton.elim 0 j)
  right_inv
    | none => rfl
    | some j => congrArg some (Subsingleton.elim 0 j)

private def finTwoEquivOptionFinOne : Fin 2 ≃ Option (Fin 1) where
  toFun
    | 0 => none
    | 1 => some 0
  invFun
    | none => 0
    | some _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | none => rfl
    | some j => congrArg some (Subsingleton.elim 0 j)

private def disjCliquesTwoIsoStarForestOne (n : ℕ) : disjCliques n 2 ≃g starForest n 1 where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquivOptionFinOne
  map_rel_iff' {u v} := by
    rcases u with ⟨i₁, a₁⟩; rcases v with ⟨i₂, a₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [finTwoEquivOptionFinOne, disjCliques_adj, starForest_adj, optionStarGraph_adj]

/-- **General homogeneous-pair star-forest partition theorem:** if a graph class `X` avoids
`starForest n p`, `(starForest n p)ᶜ`, `disjCliques n l`, `(disjCliques n l)ᶜ`, and all four
center/leaf split star-forest templates `T cA cB` and their complements `(T cA cB)ᶜ` (for
`n : ℕ`, `1 ≤ p`), then there exists `k : ℕ` such that every finite graph `G ∈ X` partitions into
`k` pairwise-disjoint homogeneous sets whose distinct cross-pairs are simultaneously
`2Λ_{2p-1}`-free and `2ϒ_{2p-1}`-free. -/
theorem exists_homogeneous_nLambda_nUpsilon_two_partition_of_templates
    {n p l : ℕ} (hp : 1 ≤ p) {X : GraphClass}
    (T : Bool → Bool → SimpleGraph (Fin n × Option (Fin p)))
    (hT : ∀ (cA cB : Bool) (u v : Fin n × Option (Fin p)),
      (T cA cB).Adj u v ↔
        u ≠ v ∧ ((starForest n p).Adj u v ∨
          (cA = true ∧ u.2 = none ∧ v.2 = none) ∨
          (cB = true ∧ u.2.isSome ∧ v.2.isSome)))
    (hX_free : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.IsInducedSubgraphFree (starForest n p) ∧
      G.IsInducedSubgraphFree (starForest n p)ᶜ ∧
      G.IsInducedSubgraphFree (disjCliques n l) ∧
      G.IsInducedSubgraphFree (disjCliques n l)ᶜ ∧
      ∀ cA cB : Bool,
        G.IsInducedSubgraphFree (T cA cB) ∧ G.IsInducedSubgraphFree (T cA cB)ᶜ) :
    ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      ∃ P : Fin k → Set V,
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
        (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
        ∀ i j, i ≠ j →
          (_root_.BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
            (_root_.BipartiteGraph.nLambda 2 (2 * p - 1)) ∧
          (_root_.BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
            (_root_.BipartiteGraph.nUpsilon 2 (2 * p - 1)) := by
  obtain ⟨z, hz⟩ := exists_hasCochromaticNumberLE_of_starForest_disjCliques_free n p l
  let M := BipartiteGraph.bipartiteStarBound (4 * n) p
  refine ⟨z * M ^ z, fun V _ G hG ↦ ?_⟩
  obtain ⟨hS, hSc, hK, hKc, hTfree⟩ := hX_free G hG
  have hGz : G.HasCochromaticNumberLE z := hz G hS hSc hK hKc
  have hT_pos : ∀ cA cB : Bool, G.IsInducedSubgraphFree (T cA cB) := fun cA cB ↦ (hTfree cA cB).1
  have hT_neg : ∀ cA cB : Bool, G.IsInducedSubgraphFree (T cA cB)ᶜ := fun cA cB ↦ (hTfree cA cB).2
  refine exists_partition_isCliqueOrIndep_and_nLambda_nUpsilon_two (by omega : 1 ≤ 2 * p - 1)
    (BipartiteGraph.one_le_bipartiteStarBound (4 * n) p) hGz fun {A B} hAB hA hB ↦ ?_
  have hLam : (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
      (_root_.BipartiteGraph.nLambda n p) :=
    isInducedSubgraphFree_betweenParts_nLambda_of_templates hAB hA hB T hT hT_pos
  have hUps : (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
      (_root_.BipartiteGraph.nUpsilon n p) := by
    rw [← _root_.BipartiteGraph.isInducedSubgraphFree_swap_iff,
      _root_.BipartiteGraph.nUpsilon_swap, _root_.BipartiteGraph.betweenParts_swap]
    exact isInducedSubgraphFree_betweenParts_nLambda_of_templates hAB.symm hB hA T hT hT_pos
  have hcLam : (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
      (_root_.BipartiteGraph.nLambda n p).compl :=
    isInducedSubgraphFree_betweenParts_compl_nLambda_of_templates hAB hA hB T hT hT_neg
  have hcUps : (_root_.BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree
      (_root_.BipartiteGraph.nUpsilon n p).compl := by
    rw [← _root_.BipartiteGraph.isInducedSubgraphFree_swap_iff, _root_.BipartiteGraph.swap_compl,
      _root_.BipartiteGraph.nUpsilon_swap, _root_.BipartiteGraph.betweenParts_swap]
    exact isInducedSubgraphFree_betweenParts_compl_nLambda_of_templates hAB.symm hB hA T hT hT_neg
  obtain ⟨PA, PB, hPA_d, hPA_u, hPB_d, hPB_u, hfree⟩ :=
    BipartiteGraph.exists_partition_bipartiteStarBound (4 * n) p (by omega : n + n + n + n ≤ 4 * n)
      (_root_.BipartiteGraph.betweenParts G A B) hUps hLam hcUps hcLam
  exact ⟨PA, PB, hPA_u, hPA_d, hPB_u, hPB_d, hfree⟩

/-- **Matching ($p = 1$) homogeneous-pair template partition theorem:** if `X` avoids
`starForest n 1`, `(starForest n 1)ᶜ`, the center-clique template `T₁₀`, `T₁₀ᶜ`, the biclique-
template `T₁₁`, and `T₁₁ᶜ`, then there exists `k : ℕ` such that every finite graph `G ∈ X`
partitions into `k` pairwise-disjoint homogeneous sets whose distinct cross-pairs are
`2K₂`-free. -/
theorem exists_homogeneous_matching_two_partition_of_templates
    {n : ℕ} {X : GraphClass}
    (T10 T11 : SimpleGraph (Fin n × Option (Fin 1)))
    (h10 : ∀ u v : Fin n × Option (Fin 1),
      T10.Adj u v ↔
        u ≠ v ∧ ((starForest n 1).Adj u v ∨ (u.2 = none ∧ v.2 = none)))
    (h11 : ∀ u v : Fin n × Option (Fin 1),
      T11.Adj u v ↔
        u ≠ v ∧ ((starForest n 1).Adj u v ∨
          (u.2 = none ∧ v.2 = none) ∨ (u.2.isSome ∧ v.2.isSome)))
    (hX_free : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.IsInducedSubgraphFree (starForest n 1) ∧
      G.IsInducedSubgraphFree (starForest n 1)ᶜ ∧
      G.IsInducedSubgraphFree T10 ∧ G.IsInducedSubgraphFree T10ᶜ ∧
      G.IsInducedSubgraphFree T11 ∧ G.IsInducedSubgraphFree T11ᶜ) :
    ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      ∃ P : Fin k → Set V,
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
        (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
        ∀ i j, i ≠ j →
          (_root_.BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
            (_root_.BipartiteGraph.matching 2) := by
  let eSwap : (Fin n × Option (Fin 1)) ≃ (Fin n × Option (Fin 1)) :=
    Equiv.prodCongr (Equiv.refl (Fin n)) optionFinOneSwapEquiv
  let T01 : SimpleGraph (Fin n × Option (Fin 1)) := T10.comap eSwap
  let T : Bool → Bool → SimpleGraph (Fin n × Option (Fin 1))
    | false, false => starForest n 1
    | true, false => T10
    | false, true => T01
    | true, true => T11
  have hT : ∀ (cA cB : Bool) (u v : Fin n × Option (Fin 1)),
      (T cA cB).Adj u v ↔
        u ≠ v ∧ ((starForest n 1).Adj u v ∨
          (cA = true ∧ u.2 = none ∧ v.2 = none) ∨
          (cB = true ∧ u.2.isSome ∧ v.2.isSome)) := by
    rintro ⟨⟩ ⟨⟩ u v
    · simp only [T, Bool.false_eq_true, false_and, or_self, or_false]
      exact ⟨fun h ↦ ⟨(starForest n 1).ne_of_adj h, h⟩, And.right⟩
    · rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩
      · simp [T, T01, eSwap, optionFinOneSwapEquiv, h10, starForest_adj, Prod.ext_iff]
      · simp [T, T01, eSwap, optionFinOneSwapEquiv, h10, starForest_adj, optionStarGraph_adj,
          Prod.ext_iff]
      · simp [T, T01, eSwap, optionFinOneSwapEquiv, h10, starForest_adj, optionStarGraph_adj,
          Prod.ext_iff]
      · simp [T, T01, eSwap, optionFinOneSwapEquiv, h10, starForest_adj, Prod.ext_iff,
          Subsingleton.elim j₁ j₂]
    · simp [T, h10]
    · simp [T, h11]
  have h_iso01 : T01 ≃g T10 := Iso.comap eSwap T10
  have h_iso01c : T01ᶜ ≃g T10ᶜ := h_iso01.compl
  have h_isodc : (disjCliques n 2)ᶜ ≃g (starForest n 1)ᶜ :=
    (disjCliquesTwoIsoStarForestOne n).compl
  obtain ⟨k, hk⟩ := exists_homogeneous_nLambda_nUpsilon_two_partition_of_templates (l := 2)
    le_rfl T hT fun _ _ G hG ↦ by
      obtain ⟨hS, hSc, h10f, h10cf, h11f, h11cf⟩ := hX_free G hG
      refine ⟨hS, hSc,
        ((disjCliquesTwoIsoStarForestOne n).isInducedSubgraphFree_iff_right G).mpr hS,
        (h_isodc.isInducedSubgraphFree_iff_right G).mpr hSc, fun cA cB ↦ ?_⟩
      cases cA <;> cases cB
      · exact ⟨hS, hSc⟩
      · exact ⟨(h_iso01.isInducedSubgraphFree_iff_right G).mpr h10f,
          (h_iso01c.isInducedSubgraphFree_iff_right G).mpr h10cf⟩
      · exact ⟨h10f, h10cf⟩
      · exact ⟨h11f, h11cf⟩
  refine ⟨k, fun _ _ G hG ↦ ?_⟩
  obtain ⟨P, hd, hu, hci, hcr⟩ := hk G hG
  exact ⟨P, hd, hu, hci, fun i j hij ↦
    (_root_.BipartiteGraph.isInducedSubgraphFree_nLambda_one_iff 2 _).mp (hcr i j hij).1⟩

end SimpleGraph

end HomogeneousStarForestPartitions

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace SimpleGraph

open _root_.SimpleGraph

private lemma cycleGraph_five_adj_sub (c a b : Fin 5) :
    (cycleGraph 5).Adj (a - c) (b - c) ↔ (cycleGraph 5).Adj a b := by
  simp [cycleGraph_adj, sub_sub_sub_cancel_right]

private lemma cycleGraph_five_adj_zero_iff {a : Fin 5} (h : (cycleGraph 5).Adj 0 a) :
    a = 1 ∨ a = 4 := by
  fin_cases a <;> revert h <;> decide

private lemma cycleGraph_five_nonadj_zero_iff {a : Fin 5} (hne : (0 : Fin 5) ≠ a)
    (h : ¬ (cycleGraph 5).Adj 0 a) : a = 2 ∨ a = 3 := by
  fin_cases a <;> revert hne h <;> decide

private lemma cycleGraph_five_matching_absurd {a₁ a₂ a₃ : Fin 5}
    (h01 : (cycleGraph 5).Adj 0 a₁) (h23 : (cycleGraph 5).Adj a₂ a₃)
    (hn02 : ¬ (cycleGraph 5).Adj 0 a₂) (hn03 : ¬ (cycleGraph 5).Adj 0 a₃)
    (hn12 : ¬ (cycleGraph 5).Adj a₁ a₂) (hn13 : ¬ (cycleGraph 5).Adj a₁ a₃)
    (hne02 : (0 : Fin 5) ≠ a₂) (hne03 : (0 : Fin 5) ≠ a₃) : False := by
  rcases cycleGraph_five_adj_zero_iff h01 with rfl | rfl <;>
    rcases cycleGraph_five_nonadj_zero_iff hne02 hn02 with rfl | rfl <;>
    rcases cycleGraph_five_nonadj_zero_iff hne03 hn03 with rfl | rfl <;>
    revert h23 hn12 hn13 <;> decide

private def cycleGraphFiveIsoCompl : cycleGraph 5 ≃g (cycleGraph 5)ᶜ where
  toFun i := 2 * i
  invFun j := 3 * j
  left_inv i := by fin_cases i <;> decide
  right_inv j := by fin_cases j <;> decide
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private lemma isInducedSubgraphFree_disjCliques_two_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (disjCliques 2 2) := by
  rintro ⟨f⟩
  let c := f (0, 0)
  have hadj : ∀ x y, (disjCliques 2 2).Adj x y → (cycleGraph 5).Adj (f x - c) (f y - c) :=
    fun x y h ↦ (cycleGraph_five_adj_sub c _ _).mpr (f.map_rel_iff'.mpr h)
  have hnad : ∀ x y, ¬ (disjCliques 2 2).Adj x y →
      ¬ (cycleGraph 5).Adj (f x - c) (f y - c) :=
    fun x y h h' ↦ h (f.map_rel_iff'.mp ((cycleGraph_five_adj_sub c _ _).mp h'))
  have hne : ∀ x, x ≠ (0, 0) → (0 : Fin 5) ≠ f x - c := fun x hx h ↦
    hx (f.injective (eq_of_sub_eq_zero h.symm))
  exact cycleGraph_five_matching_absurd
    (by simpa [c, sub_self] using hadj (0, 0) (0, 1) (by decide))
    (hadj (1, 0) (1, 1) (by decide))
    (by simpa [c, sub_self] using hnad (0, 0) (1, 0) (by decide))
    (by simpa [c, sub_self] using hnad (0, 0) (1, 1) (by decide))
    (hnad (0, 1) (1, 0) (by decide)) (hnad (0, 1) (1, 1) (by decide))
    (hne (1, 0) (by decide)) (hne (1, 1) (by decide))

private lemma isInducedSubgraphFree_compl_disjCliques_two_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (disjCliques 2 2)ᶜ :=
  (cycleGraphFiveIsoCompl.isInducedSubgraphFree_iff_left _).mpr
    ((isInducedSubgraphFree_compl_iff _ _).mpr
      isInducedSubgraphFree_disjCliques_two_cycleGraph_five)

private lemma not_hasCochromaticNumberLE_two_cycleGraph_five :
    ¬ (cycleGraph 5).HasCochromaticNumberLE 2 := by
  rintro ⟨P, hU, hP⟩
  have hcard_le : ∀ i : Fin 2, (P i).ncard ≤ 2 := fun i ↦ by
    classical
    rcases hP i with hcl | hind
    · have hs : (cycleGraph 5).IsClique ((P i).toFinset : Set (Fin 5)) := by simpa using hcl
      have hle := hs.card_le_cliqueNum.trans (cliqueNum_le_homogNum (cycleGraph 5))
      rwa [← Set.ncard_eq_toFinset_card', homogNum_cycleGraph_five] at hle
    · have hs : (cycleGraph 5).IsIndepSet ((P i).toFinset : Set (Fin 5)) := by simpa using hind
      have hle := hs.card_le_indepNum.trans (indepNum_le_homogNum (cycleGraph 5))
      rwa [← Set.ncard_eq_toFinset_card', homogNum_cycleGraph_five] at hle
  have hcov : P 0 ∪ P 1 = Set.univ := by
    ext x
    simp only [Set.mem_union, ← hU, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩),
      fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi]⟩
  have h5 : 5 ≤ (P 0).ncard + (P 1).ncard := by
    calc 5 = (Set.univ : Set (Fin 5)).ncard := by simp
      _ = (P 0 ∪ P 1).ncard := by rw [hcov]
      _ ≤ (P 0).ncard + (P 1).ncard := Set.ncard_union_le (P 0) (P 1)
  have h0 := hcard_le 0
  have h1 := hcard_le 1
  omega

/-- Active non-vacuity and sharpness witness on the $5$-cycle $C_5$ (`cycleGraph 5`): $C_5$ is
$(3 K_{1,1}, \overline{3 K_{1,1}}, 2 K_2, \overline{2 K_2})$-free and $4$-split, hence satisfies
the cochromatic bound `starForestSplitCochromaticBound 3 1 4`, while not being $2$-cochromatic. -/
private theorem cycleGraph_five_starForest_cochromatic_witness :
    (cycleGraph 5).IsInducedSubgraphFree (starForest 3 1) ∧
      (cycleGraph 5).IsInducedSubgraphFree (starForest 3 1)ᶜ ∧
      (cycleGraph 5).IsInducedSubgraphFree (disjCliques 2 2) ∧
      (cycleGraph 5).IsInducedSubgraphFree (disjCliques 2 2)ᶜ ∧
      (cycleGraph 5).IsPSplit 4 ∧
      (cycleGraph 5).HasCochromaticNumberLE (starForestSplitCochromaticBound 3 1 4) ∧
      ¬ (cycleGraph 5).HasCochromaticNumberLE 2 := by
  have hcard : ∀ f : Fin 3 × Option (Fin 1) ↪ Fin 5, False := fun f ↦ by
    have hle := Fintype.card_le_of_embedding f
    revert hle; decide
  have hS : (cycleGraph 5).IsInducedSubgraphFree (starForest 3 1) :=
    fun ⟨f⟩ ↦ hcard f.toEmbedding
  have hSc : (cycleGraph 5).IsInducedSubgraphFree (starForest 3 1)ᶜ :=
    fun ⟨f⟩ ↦ hcard f.toEmbedding
  have hK : (cycleGraph 5).IsInducedSubgraphFree (disjCliques 2 2) :=
    isInducedSubgraphFree_disjCliques_two_cycleGraph_five
  have hKc : (cycleGraph 5).IsInducedSubgraphFree (disjCliques 2 2)ᶜ :=
    isInducedSubgraphFree_compl_disjCliques_two_cycleGraph_five
  have h3 : (cycleGraph 5).HasCochromaticNumberLE 3 :=
    (chromaticNumber_le_iff_colorable.mp chromaticNumber_cycleGraph_five.le).hasCochromaticNumberLE
  have hsplit : (cycleGraph 5).IsPSplit 4 := h3.isPSplit_add_one
  exact ⟨hS, hSc, hK, hKc, hsplit,
    hasCochromaticNumberLE_of_starForest_free_of_isPSplit hS hSc hsplit,
    not_hasCochromaticNumberLE_two_cycleGraph_five⟩

/-- Non-vacuity witness for
`PaperLib.SimpleGraph.exists_homogeneous_matching_two_partition_of_templates`
on the class of edgeless simple graphs with $n = 2$ templates. -/
private theorem edgeless_template_partition_witness :
    ∃ k : ℕ, ∀ (m : ℕ), ∃ P : Fin k → Set (Fin m),
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
      (∀ i, (⊥ : SimpleGraph (Fin m)).IsCliqueOrIndepSet (P i)) ∧
      ∀ i j, i ≠ j →
        (_root_.BipartiteGraph.betweenParts
          (⊥ : SimpleGraph (Fin m)) (P i) (P j)).IsInducedSubgraphFree
          (_root_.BipartiteGraph.matching 2) := by
  let X : GraphClass := fun ⦃_⦄ G ↦ G = ⊥
  let T10 : SimpleGraph (Fin 2 × Option (Fin 1)) :=
    { Adj u v := u ≠ v ∧ ((starForest 2 1).Adj u v ∨ (u.2 = none ∧ v.2 = none))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦
        ⟨hne.symm, h.elim (fun h' ↦ Or.inl h'.symm) fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨h₂, h₁⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let T11 : SimpleGraph (Fin 2 × Option (Fin 1)) :=
    { Adj u v := u ≠ v ∧
        ((starForest 2 1).Adj u v ∨ (u.2 = none ∧ v.2 = none) ∨ (u.2.isSome ∧ v.2.isSome))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h' ↦ Or.inl h'.symm)
        fun h' ↦ Or.inr (h'.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have bot_free : ∀ {V W : Type} {H : SimpleGraph W} {u v : W} {G : SimpleGraph V},
      G = ⊥ → H.Adj u v → G.IsInducedSubgraphFree H := fun {_ _ _ _ _ _} hG hadj ⟨f⟩ ↦ by
    subst hG; exact f.map_rel_iff'.mpr hadj
  obtain ⟨k, hk⟩ := exists_homogeneous_matching_two_partition_of_templates (n := 2)
    (X := X) T10 T11 (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) fun _ _ G hG ↦
      ⟨bot_free (u := (0, none)) (v := (0, some 0)) hG (by simp),
        bot_free (u := (0, none)) (v := (1, none)) hG (by simp [starForest_adj]),
        bot_free (u := (0, none)) (v := (1, none)) hG (by simp [T10]),
        bot_free (u := (0, some 0)) (v := (1, some 0)) hG
          (by simp [T10, starForest_adj, optionStarGraph_adj]),
        bot_free (u := (0, none)) (v := (1, none)) hG (by simp [T11]),
        bot_free (u := (0, none)) (v := (1, some 0)) hG
          (by simp [T11, starForest_adj, optionStarGraph_adj])⟩
  exact ⟨k, fun m ↦ hk (⊥ : SimpleGraph (Fin m)) rfl⟩

end SimpleGraph

namespace BipartiteGraph

open _root_.BipartiteGraph

/-- Non-vacuity witness for
`PaperLib.BipartiteGraph.exists_partition_matching_two_of_nLambda_two_partition`
on `matching 2` with $n = 3$, $s = 2$, $M = 1$. -/
private theorem matching_two_nLambda_two_partition_witness :
    (matching 2).IsInducedSubgraphFree (matching 3) ∧
      (matching 2).IsInducedSubgraphFree (coMatching 3) ∧
      (matching 2).IsInducedSubgraphFree (nLambda 2 2) ∧
      ¬ (matching 2).IsInducedSubgraphFree (matching 2) ∧
      ∃ (PA : Fin (1 * (chainRefinementBound 3 2) ^ 1) → Set (Fin 2))
        (PB : Fin (1 * (chainRefinementBound 3 2) ^ 1) → Set (Fin 2)),
        Pairwise (Function.onFun Disjoint PA) ∧ (⋃ i, PA i) = Set.univ ∧
        Pairwise (Function.onFun Disjoint PB) ∧ (⋃ j, PB j) = Set.univ ∧
        ∀ i j, ((matching 2).induce (PA i) (PB j)).IsInducedSubgraphFree (matching 2) := by
  have hcard : ∀ f : Fin 3 ↪ Fin 2, False := fun f ↦
    absurd (Fintype.card_le_of_injective f f.injective) (by decide)
  have hm3 : (matching 2).IsInducedSubgraphFree (matching 3) := fun ⟨f⟩ ↦ hcard f.topEmbedding
  have hc3 : (matching 2).IsInducedSubgraphFree (coMatching 3) := fun ⟨f⟩ ↦ hcard f.topEmbedding
  have hnot : ¬ (matching 2).IsInducedSubgraphFree (matching 2) :=
    not_isInducedSubgraphFree_of_embedding (Embedding.refl (matching 2))
  refine ⟨hm3, hc3, isInducedSubgraphFree_matching_two_nLambda_two_two, hnot,
    exists_partition_matching_two_of_nLambda_two_partition hm3 hc3
      (PA₀ := fun _ ↦ Set.univ) (PB₀ := fun _ ↦ Set.univ)
      (Set.iUnion_const Set.univ) (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))
      (Set.iUnion_const Set.univ) (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))
      fun _ _ ↦ isInducedSubgraphFree_matching_two_nLambda_two_two.induce _ _⟩

end BipartiteGraph

end Witnesses

end PaperLib
