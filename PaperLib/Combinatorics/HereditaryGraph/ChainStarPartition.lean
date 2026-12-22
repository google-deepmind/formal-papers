module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import PaperLib.Combinatorics.HereditaryGraph.ImplicitRepresentation
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.SymmetricDifference

import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.HereditaryCochromaticPartition
import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Chain Partition Number, Double-Star Partition Number, and Atminas's Characterizations

This module develops chain partitions, unbalanced double-star-free bipartite graphs, and
double-star partitions of hereditary graph classes on canonical `SimpleGraph` and `BipartiteGraph`
carriers, together with the open implicit-representation conjecture for bounded symmetric
difference and Atminas's characterizations of hereditary classes of bounded chain partition number
and bounded double-star partition number (Atminas, *Discrete Mathematics* 345 (2022), 113089,
Theorems 1.1 and 1.2).

## Main definitions

- **Bounded symmetric difference conjecture**: `SimpleGraph.BoundedSymmetricDiffImplicitConjecture`.
- **Unbalanced double-star-free bipartite graphs & chain/double-star partitions**:
  `BipartiteGraph.IsUnbalancedDoubleStarFree`, `SimpleGraph.HasChainPartitionLE`,
  `SimpleGraph.chainPartitionNumber`, `SimpleGraph.HasDoubleStarPartitionLE`.
- **Star-forest templates & minimal obstructions**: `SimpleGraph.starForestCenterClique`,
  `SimpleGraph.starForestLeafClique`, `SimpleGraph.starForestBipartiteComplCompl`,
  `SimpleGraph.AvoidsMinimalChainClasses`, `SimpleGraph.AvoidsMinimalDoubleStarClasses`.

## Main results

- `SimpleGraph.boundedSymmetricDiffImplicitConjecture_iff_forall_graphClass`: equivalent form of
  the bounded symmetric difference implicit-representation conjecture.
- `SimpleGraph.isChainGraph_inducedBipartite_iff`, `SimpleGraph.isChainGraph_induce_union_iff`,
  `SimpleGraph.admitsImplicitRepresentation_of_hasChainPartitionLE`,
  `SimpleGraph.hasDoubleStarPartitionLE_one_iff`: chain and double-star partition API.
- `SimpleGraph.avoidsMinimalChainClasses_of_bipartite_matching_free_cycleSix_free`,
  `SimpleGraph.disjCliquesClass_iff_isInducedSubgraphFree_pathGraph_three`: minimal obstruction
  characterizations.
- `SimpleGraph.hasDoubleStarPartitionLE_two_two_starForest_one`,
  `SimpleGraph.not_exists_hasChainPartitionLE_of_not_avoidsMinimalChainClasses`,
  `SimpleGraph.not_exists_hasDoubleStarPartitionLE_of_not_avoidsMinimalDoubleStarClasses`,
  `SimpleGraph.exists_not_hereditary_avoidsMinimalChainClasses_unbounded`,
  `SimpleGraph.exists_chainPartition_of_avoidsMinimalChainClasses`,
  `SimpleGraph.exists_doubleStarPartition_of_avoidsMinimalDoubleStarClasses`,
  `SimpleGraph.exists_hasChainPartitionLE_iff_avoidsMinimalChainClasses`,
  `SimpleGraph.exists_hasDoubleStarPartitionLE_iff_avoidsMinimalDoubleStarClasses`,
  `SimpleGraph.admitsImplicitRepresentation_bipartite_matching_free_cycleSix_free`: necessity,
  sufficiency, and characterizations under standard Lean axioms.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`
  (Theorems 1.1 and 1.2).
- B. Alecu, V. E. Alekseev, A. Atminas, V. Lozin, and V. Zamaraev, *Graph parameters, implicit
  representations and factorial properties*, `arXiv:2303.04453` (2023), Conjecture 2.
-/

public section

/-! ### 1. Bounded Symmetric Difference Implicit Representation Conjecture -/

namespace SimpleGraph

private lemma admitsImplicitRepresentation_of_finite_imp {X Y : GraphClass}
    (hY : AdmitsImplicitRepresentation Y)
    (hXY : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → Y G) :
    AdmitsImplicitRepresentation X := by
  obtain ⟨C, hC⟩ := (admitsImplicitRepresentation_iff Y).mp hY
  refine (admitsImplicitRepresentation_iff X).mpr ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨b, dec, hb, hlab⟩ := hC n hn
  exact ⟨b, dec, hb, fun G hG ↦ hlab G (hXY G hG)⟩

/-- **Bounded symmetric difference implicit-representation conjecture** (Alecu–Alekseev–Atminas–
Lozin–Zamaraev, `arXiv:2303.04453` (2023), Conjecture 2). For every `d : ℕ`, the hereditary
graph class of graphs of symmetric difference at most `d` admits an implicit representation. -/
def BoundedSymmetricDiffImplicitConjecture : Prop :=
  ∀ d : ℕ, AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ G.HasSymmDiffLE d)
lemma boundedSymmetricDiffImplicitConjecture_def :
    BoundedSymmetricDiffImplicitConjecture =
      (∀ d : ℕ, AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ G.HasSymmDiffLE d)) := by rfl
@[grind =] theorem boundedSymmetricDiffImplicitConjecture_iff :
    BoundedSymmetricDiffImplicitConjecture ↔
      ∀ d : ℕ, AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ G.HasSymmDiffLE d) := by rfl

/-- Under `BoundedSymmetricDiffImplicitConjecture`, every graph class `X` of bounded symmetric
difference on finite graphs admits an implicit representation. -/
theorem BoundedSymmetricDiffImplicitConjecture.admitsImplicitRepresentation
    (hconj : BoundedSymmetricDiffImplicitConjecture) {X : GraphClass}
    (hX : ∃ d : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.symmDiff ≤ d) :
    AdmitsImplicitRepresentation X :=
  let ⟨d, hd⟩ := hX
  admitsImplicitRepresentation_of_finite_imp (boundedSymmetricDiffImplicitConjecture_iff.mp hconj d)
    fun _ _ G hG ↦ (G.symmDiff_le_iff d).mp (hd G hG)

/-- `BoundedSymmetricDiffImplicitConjecture` holds if and only if every graph class whose finite
members have uniformly bounded symmetric difference admits an implicit representation. -/
theorem boundedSymmetricDiffImplicitConjecture_iff_forall_graphClass :
    BoundedSymmetricDiffImplicitConjecture ↔
      ∀ X : GraphClass,
        (∃ d : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.symmDiff ≤ d) →
          AdmitsImplicitRepresentation X := by
  refine ⟨fun hconj _ hX ↦ hconj.admitsImplicitRepresentation hX, fun hall ↦ ?_⟩
  rw [boundedSymmetricDiffImplicitConjecture_iff]
  exact fun d ↦ hall _ ⟨d, fun _ _ G hG ↦ (G.symmDiff_le_iff d).mpr hG⟩

end SimpleGraph

/-! ### 2. Unbalanced Double-Star-Free Bipartite Graphs and Chain/Double-Star Partitions -/

namespace BipartiteGraph
section UnbalancedDoubleStarFree

variable {A B A₁ B₁ A₂ B₂ : Type*}

/-- Canonical bipartite isomorphism witnessing `(nLambda 2 p).compl ≅ nLambda 2 p`. -/
def nLambdaTwoComplIso (p : ℕ) : (nLambda 2 p).compl.Iso (nLambda 2 p) :=
  ⟨Equiv.refl _, Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin p)), by
    rintro ⟨i, ⟨⟩⟩ ⟨j, _⟩
    simp only [nLambda_adj, compl_adj, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.revPerm_apply]
    fin_cases i <;> fin_cases j <;> decide⟩

/-- Canonical bipartite isomorphism witnessing `(nUpsilon 2 p).compl ≅ nUpsilon 2 p`. -/
def nUpsilonTwoComplIso (p : ℕ) : (nUpsilon 2 p).compl.Iso (nUpsilon 2 p) :=
  ⟨Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin p)), Equiv.refl _, by
    rintro ⟨i, _⟩ ⟨j, ⟨⟩⟩
    simp only [nUpsilon_adj, compl_adj, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.revPerm_apply]
    fin_cases i <;> fin_cases j <;> decide⟩

/-- Canonical bipartite isomorphism witnessing `(matching 2).compl ≅ matching 2`. -/
def matchingTwoComplIso : (matching 2).compl.Iso (matching 2) :=
  ⟨Equiv.refl _, Fin.revPerm, fun {i j} ↦ by
    simp only [matching_adj, compl_adj, Equiv.refl_apply, Fin.revPerm_apply]
    fin_cases i <;> fin_cases j <;> decide⟩

@[simp, grind =] theorem isInducedSubgraphFree_compl_matching_two_iff (G : BipartiteGraph A B) :
    G.compl.IsInducedSubgraphFree (matching 2) ↔ G.IsInducedSubgraphFree (matching 2) :=
  (matchingTwoComplIso.symm.isInducedSubgraphFree_iff_right G.compl).trans
    (isInducedSubgraphFree_compl_iff G (matching 2))

/-- A bipartite graph `G = (A, B, E)` is `p`-unbalanced-double-star-free if it avoids both
`nLambda 2 p` and `nUpsilon 2 p` as part-preserving induced bipartite subgraphs. -/
def IsUnbalancedDoubleStarFree (p : ℕ) (G : BipartiteGraph A B) : Prop :=
  G.IsInducedSubgraphFree (nLambda 2 p) ∧ G.IsInducedSubgraphFree (nUpsilon 2 p)
lemma isUnbalancedDoubleStarFree_def (p : ℕ) (G : BipartiteGraph A B) :
    G.IsUnbalancedDoubleStarFree p =
      (G.IsInducedSubgraphFree (nLambda 2 p) ∧ G.IsInducedSubgraphFree (nUpsilon 2 p)) := by rfl
@[grind =] theorem isUnbalancedDoubleStarFree_iff {p : ℕ} {G : BipartiteGraph A B} :
    G.IsUnbalancedDoubleStarFree p ↔
      G.IsInducedSubgraphFree (nLambda 2 p) ∧ G.IsInducedSubgraphFree (nUpsilon 2 p) := by rfl
theorem IsUnbalancedDoubleStarFree.swap {p : ℕ} {G : BipartiteGraph A B}
    (h : G.IsUnbalancedDoubleStarFree p) : G.swap.IsUnbalancedDoubleStarFree p := by
  rcases isUnbalancedDoubleStarFree_iff.mp h with ⟨h₁, h₂⟩
  exact isUnbalancedDoubleStarFree_iff.mpr
    ⟨by rwa [← nUpsilon_swap, isInducedSubgraphFree_swap_iff],
     by rwa [← nLambda_swap, isInducedSubgraphFree_swap_iff]⟩
theorem isUnbalancedDoubleStarFree_swap_iff {p : ℕ} (G : BipartiteGraph A B) :
    G.swap.IsUnbalancedDoubleStarFree p ↔ G.IsUnbalancedDoubleStarFree p :=
  ⟨fun h ↦ G.swap_swap ▸ h.swap, IsUnbalancedDoubleStarFree.swap⟩
theorem IsUnbalancedDoubleStarFree.compl {p : ℕ} {G : BipartiteGraph A B}
    (h : G.IsUnbalancedDoubleStarFree p) : G.compl.IsUnbalancedDoubleStarFree p := by
  rcases isUnbalancedDoubleStarFree_iff.mp h with ⟨h₁, h₂⟩
  exact isUnbalancedDoubleStarFree_iff.mpr
    ⟨((nLambdaTwoComplIso p).isInducedSubgraphFree_iff_right G.compl).mp
      ((isInducedSubgraphFree_compl_iff G (nLambda 2 p)).mpr h₁),
     ((nUpsilonTwoComplIso p).isInducedSubgraphFree_iff_right G.compl).mp
      ((isInducedSubgraphFree_compl_iff G (nUpsilon 2 p)).mpr h₂)⟩
theorem isUnbalancedDoubleStarFree_compl_iff {p : ℕ} (G : BipartiteGraph A B) :
    G.compl.IsUnbalancedDoubleStarFree p ↔ G.IsUnbalancedDoubleStarFree p :=
  ⟨fun h ↦ G.compl_compl ▸ h.compl, IsUnbalancedDoubleStarFree.compl⟩
theorem IsUnbalancedDoubleStarFree.mono {p₁ p₂ : ℕ} {G : BipartiteGraph A B}
    (h : G.IsUnbalancedDoubleStarFree p₁) (hp : p₁ ≤ p₂) : G.IsUnbalancedDoubleStarFree p₂ :=
  let ⟨h₁, h₂⟩ := isUnbalancedDoubleStarFree_iff.mp h
  isUnbalancedDoubleStarFree_iff.mpr ⟨h₁.mono_right ⟨nLambdaEmbeddingOfLe le_rfl hp⟩,
    h₂.mono_right ⟨nUpsilonEmbeddingOfLe le_rfl hp⟩⟩
theorem IsUnbalancedDoubleStarFree.of_embedding {p : ℕ} {G₁ : BipartiteGraph A₁ B₁}
    {G₂ : BipartiteGraph A₂ B₂} (h : G₂.IsUnbalancedDoubleStarFree p) (f : G₁.Embedding G₂) :
    G₁.IsUnbalancedDoubleStarFree p :=
  let ⟨h₁, h₂⟩ := isUnbalancedDoubleStarFree_iff.mp h
  isUnbalancedDoubleStarFree_iff.mpr ⟨h₁.of_embedding f, h₂.of_embedding f⟩
theorem IsUnbalancedDoubleStarFree.induce {p : ℕ} {G : BipartiteGraph A B}
    (h : G.IsUnbalancedDoubleStarFree p) (A' : Set A) (B' : Set B) :
    (G.induce A' B').IsUnbalancedDoubleStarFree p :=
  h.of_embedding (Embedding.induce G A' B')
theorem Iso.isUnbalancedDoubleStarFree_iff {p : ℕ} {G₁ : BipartiteGraph A₁ B₁}
    {G₂ : BipartiteGraph A₂ B₂} (e : G₁.Iso G₂) :
    G₁.IsUnbalancedDoubleStarFree p ↔ G₂.IsUnbalancedDoubleStarFree p :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩
theorem isUnbalancedDoubleStarFree_one_iff (G : BipartiteGraph A B) :
    G.IsUnbalancedDoubleStarFree 1 ↔ G.IsInducedSubgraphFree (matching 2) := by
  rw [isUnbalancedDoubleStarFree_iff, isInducedSubgraphFree_nLambda_one_iff,
    isInducedSubgraphFree_nUpsilon_one_iff, and_self]

private lemma isInducedSubgraphFree_matching_two_of_subsingleton_left [Subsingleton A]
    (G : BipartiteGraph A B) : G.IsInducedSubgraphFree (matching 2) :=
  (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦
    absurd (f.topEmbedding.injective (Subsingleton.elim _ _)) (by decide : (0 : Fin 2) ≠ 1)⟩
private lemma isUnbalancedDoubleStarFree_of_isEmpty_left {p : ℕ} (hp : 1 ≤ p) [IsEmpty A]
    (G : BipartiteGraph A B) : G.IsUnbalancedDoubleStarFree p :=
  isUnbalancedDoubleStarFree_iff.mpr
    ⟨(isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ isEmptyElim (f.topEmbedding (0, ()))⟩,
     (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ isEmptyElim (f.topEmbedding (0, ⟨0, hp⟩))⟩⟩
private lemma isUnbalancedDoubleStarFree_of_isEmpty_right {p : ℕ} (hp : 1 ≤ p) [IsEmpty B]
    (G : BipartiteGraph A B) : G.IsUnbalancedDoubleStarFree p :=
  (isUnbalancedDoubleStarFree_swap_iff G).mp (isUnbalancedDoubleStarFree_of_isEmpty_left hp G.swap)

end UnbalancedDoubleStarFree
end BipartiteGraph

namespace SimpleGraph
section ChainAndDoubleStarPartitions

variable {V W : Type*}

/-- For disjoint vertex sets `A, B ⊆ V`, the cross-part bipartite graph `G.inducedBipartite A B`
is a chain graph if and only if `BipartiteGraph.betweenParts G A B` is `matching 2`-free. -/
theorem isChainGraph_inducedBipartite_iff (G : SimpleGraph V) {A B : Set V} (hAB : Disjoint A B) :
    (G.inducedBipartite A B).IsChainGraph ↔
      (BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree (BipartiteGraph.matching 2) := by
  constructor
  · intro hchain
    refine (BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩
    let a (i : Fin 2) : (A ∪ B : Set V) :=
        ⟨(f.topEmbedding i).val, Or.inl (f.topEmbedding i).property⟩
    let b (i : Fin 2) : (A ∪ B : Set V) :=
        ⟨(f.botEmbedding i).val, Or.inr (f.botEmbedding i).property⟩
    exact hchain.isEmpty_twoK2Graph_embedding.false (twoK2GraphEmbedding
      ((inducedBipartite_adj G A B (a 0) (b 0)).mpr
        ⟨f.map_rel_iff.mpr rfl, Or.inl ⟨(f.topEmbedding 0).property, (f.botEmbedding 0).property⟩⟩)
      ((inducedBipartite_adj G A B (a 1) (b 1)).mpr
        ⟨f.map_rel_iff.mpr rfl, Or.inl ⟨(f.topEmbedding 1).property, (f.botEmbedding 1).property⟩⟩)
      (fun h ↦ ((inducedBipartite_adj G A B (a 0) (a 1)).mp h).2.elim
        (fun ⟨_, hB⟩ ↦ Set.disjoint_left.mp hAB (f.topEmbedding 1).property hB)
        (fun ⟨hB, _⟩ ↦ Set.disjoint_left.mp hAB (f.topEmbedding 0).property hB))
      (fun h ↦ absurd (f.map_rel_iff.mp ((inducedBipartite_adj G A B (a 0) (b 1)).mp h).1)
        (by simp [BipartiteGraph.matching_adj]))
      (fun h ↦ absurd (f.map_rel_iff.mp ((inducedBipartite_adj G A B (b 0) (a 1)).mp h).1.symm)
        (by simp [BipartiteGraph.matching_adj]))
      (fun h ↦ ((inducedBipartite_adj G A B (b 0) (b 1)).mp h).2.elim
        (fun ⟨hA, _⟩ ↦ Set.disjoint_left.mp hAB hA (f.botEmbedding 0).property)
        (fun ⟨_, hA⟩ ↦ Set.disjoint_left.mp hAB hA (f.botEmbedding 1).property)))
  · intro hfree; rw [isChainGraph_iff_exists_isNestedBipartition]
    have hbip : (G.inducedBipartite A B).IsBipartiteWith {x | x.val ∈ A} {x | x.val ∈ B} :=
      ⟨Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp hAB hxA hxB,
        fun {_ _} hadj ↦ ((inducedBipartite_adj G A B _ _).mp hadj).2⟩
    refine ⟨_, _, isNestedBipartition_of_left hbip (Set.eq_univ_of_forall fun x ↦ x.property)
      fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have step {x y : (A ∪ B : Set V)} (hx : x.val ∈ A) (hy : y.val ∈ A)
        (hsub : (BipartiteGraph.betweenParts G A B).topNeighborSet ⟨x.val, hx⟩ ⊆
          (BipartiteGraph.betweenParts G A B).topNeighborSet ⟨y.val, hy⟩) :
        ∀ z, (G.inducedBipartite A B).Adj x z → (G.inducedBipartite A B).Adj y z := fun z hz ↦ by
      have hzadj := (inducedBipartite_adj G A B x z).mp hz
      have hzB : z.val ∈ B := hzadj.2.elim And.right
        fun h ↦ False.elim (Set.disjoint_left.mp hAB hx h.1)
      exact (inducedBipartite_adj G A B y z).mpr ⟨@hsub ⟨z.val, hzB⟩ hzadj.1, Or.inl ⟨hy, hzB⟩⟩
    exact (BipartiteGraph.isInducedSubgraphFree_matching_two_iff.mp hfree
      ⟨u₁.val, hu₁⟩ ⟨u₂.val, hu₂⟩).imp (step hu₁ hu₂) (step hu₂ hu₁)

/-- When `A` and `B` are independent sets in `G`, `G.induce (A ∪ B) = G.inducedBipartite A B`. -/
theorem induce_union_eq_inducedBipartite (G : SimpleGraph V) {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    G.induce (A ∪ B) = G.inducedBipartite A B := by
  ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, inducedBipartite_adj]
  refine ⟨fun hxy ↦ ⟨hxy, ?_⟩, And.left⟩
  rcases x.property with hxA | hxB <;> rcases y.property with hyA | hyB
  exacts [False.elim (hA hxA hyA (G.ne_of_adj hxy) hxy), Or.inl ⟨hxA, hyB⟩,
    Or.inr ⟨hxB, hyA⟩, False.elim (hB hxB hyB (G.ne_of_adj hxy) hxy)]

/-- For disjoint independent sets `A, B ⊆ V` in `G`, `G.induce (A ∪ B)` is a chain graph if and
only if `BipartiteGraph.betweenParts G A B` is `matching 2`-free. -/
theorem isChainGraph_induce_union_iff (G : SimpleGraph V) {A B : Set V}
    (hAB : Disjoint A B) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce (A ∪ B)).IsChainGraph ↔
      (BipartiteGraph.betweenParts G A B).IsInducedSubgraphFree (BipartiteGraph.matching 2) := by
  rw [induce_union_eq_inducedBipartite G hA hB, isChainGraph_inducedBipartite_iff G hAB]

private def betweenPartsPreimageEmbedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ ↪g G₂) (A B : Set W) :
    (BipartiteGraph.betweenParts G₁ (f ⁻¹' A) (f ⁻¹' B)).Embedding
      (BipartiteGraph.betweenParts G₂ A B) :=
  ⟨⟨fun a ↦ ⟨f a.val, a.property⟩, fun _ _ h ↦ Subtype.ext (f.injective (Subtype.ext_iff.mp h))⟩,
   ⟨fun b ↦ ⟨f b.val, b.property⟩, fun _ _ h ↦ Subtype.ext (f.injective (Subtype.ext_iff.mp h))⟩,
   f.map_rel_iff'⟩

private def padPartition {k₁ k₂ : ℕ} (P : Fin k₁ → Set V) (j : Fin k₂) : Set V :=
  if hj : j.val < k₁ then P ⟨j.val, hj⟩ else ∅
private lemma padPartition_lt {k₁ k₂ : ℕ} (P : Fin k₁ → Set V) {j : Fin k₂} (hj : j.val < k₁) :
    padPartition P j = P ⟨j.val, hj⟩ := by simp [padPartition, hj]
private lemma padPartition_not_lt {k₁ k₂ : ℕ} (P : Fin k₁ →
    Set V) {j : Fin k₂} (hj : ¬ j.val < k₁) :
    padPartition P j = ∅ := by simp [padPartition, hj]
private lemma padPartition_props {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {P : Fin k₁ → Set V} (hdisj : Pairwise (Function.onFun Disjoint P))
    (hcov : (⋃ i, P i) = Set.univ) (hdiag : ∀ i, G.IsCliqueOrIndepSet (P i)) :
    Pairwise (Function.onFun Disjoint (padPartition (k₂ := k₂) P)) ∧
      (⋃ j, padPartition (k₂ := k₂) P j) = Set.univ ∧
      ∀ j, G.IsCliqueOrIndepSet (padPartition (k₂ := k₂) P j) := by
  refine ⟨fun i j hij ↦ ?_, ?_, fun j ↦ ?_⟩
  · change Disjoint (padPartition P i) (padPartition P j)
    by_cases hi : i.val < k₁ <;> by_cases hj : j.val < k₁ <;>
      simp only [padPartition_lt, padPartition_not_lt, hi, hj, not_false_eq_true]
    exacts [hdisj (fun heq ↦ hij (Fin.ext (Fin.mk.inj_iff.mp heq))),
      Set.disjoint_empty _, Set.empty_disjoint _, Set.disjoint_empty _]
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
    exact ⟨Fin.castLE hk i, by simpa [padPartition, i.isLt] using hi⟩
  · by_cases hj : j.val < k₁ <;>
      simp only [padPartition_lt, padPartition_not_lt, hj, not_false_eq_true]
    exacts [hdiag ⟨j.val, hj⟩, G.isCliqueOrIndepSet_empty]

/-- `G` has chain partition number at most `k` if `V` can be partitioned into `k` homogeneous sets
such that every pair of distinct parts induces a `matching 2`-free bipartite graph. -/
def HasChainPartitionLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V, Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
    (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
    ∀ i j, i ≠ j →
      (BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree (BipartiteGraph.matching 2)
lemma hasChainPartitionLE_def (G : SimpleGraph V) (k : ℕ) :
    G.HasChainPartitionLE k =
      (∃ P : Fin k → Set V, Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
        (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
        ∀ i j, i ≠ j → (BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
          (BipartiteGraph.matching 2)) := by rfl
theorem hasChainPartitionLE_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasChainPartitionLE k ↔
      ∃ P : Fin k → Set V, Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
        (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
        ∀ i j, i ≠ j → (BipartiteGraph.betweenParts G (P i) (P j)).IsInducedSubgraphFree
          (BipartiteGraph.matching 2) := by rfl

/-- `G` admits a `(k, p)`-double-star partition if `V` can be partitioned into `k` homogeneous sets
such that every pair of distinct parts induces a `p`-unbalanced-double-star-free bipartite graph. -/
def HasDoubleStarPartitionLE (G : SimpleGraph V) (k p : ℕ) : Prop :=
  ∃ P : Fin k → Set V, Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
    (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
    ∀ i j, i ≠ j → (BipartiteGraph.betweenParts G (P i) (P j)).IsUnbalancedDoubleStarFree p
lemma hasDoubleStarPartitionLE_def (G : SimpleGraph V) (k p : ℕ) :
    G.HasDoubleStarPartitionLE k p =
      (∃ P : Fin k → Set V, Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
        (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
        ∀ i j, i ≠ j →
          (BipartiteGraph.betweenParts G (P i) (P j)).IsUnbalancedDoubleStarFree p) := by rfl
theorem hasDoubleStarPartitionLE_iff {G : SimpleGraph V} {k p : ℕ} :
    G.HasDoubleStarPartitionLE k p ↔
      ∃ P : Fin k → Set V, Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = Set.univ ∧
        (∀ i, G.IsCliqueOrIndepSet (P i)) ∧
        ∀ i j, i ≠ j →
          (BipartiteGraph.betweenParts G (P i) (P j)).IsUnbalancedDoubleStarFree p := by rfl
@[simp, grind =] theorem hasDoubleStarPartitionLE_one_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasDoubleStarPartitionLE k 1 ↔ G.HasChainPartitionLE k := by
  simp only [hasDoubleStarPartitionLE_iff, hasChainPartitionLE_iff,
    BipartiteGraph.isUnbalancedDoubleStarFree_one_iff]

theorem HasDoubleStarPartitionLE.hasCochromaticNumberLE {G : SimpleGraph V} {k p : ℕ}
    (h : G.HasDoubleStarPartitionLE k p) : G.HasCochromaticNumberLE k :=
  let ⟨P, _, hcov, hdiag, _⟩ := h; ⟨P, hcov, hdiag⟩
theorem HasDoubleStarPartitionLE.mono_right {G : SimpleGraph V} {k p₁ p₂ : ℕ}
    (h : G.HasDoubleStarPartitionLE k p₁) (hp : p₁ ≤ p₂) : G.HasDoubleStarPartitionLE k p₂ :=
  let ⟨P, hdisj, hcov, hdiag, hcross⟩ := h
  ⟨P, hdisj, hcov, hdiag, fun i j hij ↦ (hcross i j hij).mono hp⟩
theorem HasDoubleStarPartitionLE.mono_left {G : SimpleGraph V} {k₁ k₂ p : ℕ}
    (h : G.HasDoubleStarPartitionLE k₁ p) (hk : k₁ ≤ k₂) (hp : 1 ≤ p) :
    G.HasDoubleStarPartitionLE k₂ p := by
  obtain ⟨P, hdisj, hcov, hdiag, hcross⟩ := h
  obtain ⟨hQdisj, hQcov, hQdiag⟩ := padPartition_props hk hdisj hcov hdiag
  refine ⟨padPartition P, hQdisj, hQcov, hQdiag, fun i j hij ↦ ?_⟩
  by_cases hi : i.val < k₁
  · by_cases hj : j.val < k₁
    · rw [padPartition_lt P hi, padPartition_lt P hj]
      exact hcross ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun heq ↦ hij (Fin.ext (Fin.mk.inj_iff.mp heq))
    · rw [padPartition_not_lt P hj]
      exact BipartiteGraph.isUnbalancedDoubleStarFree_of_isEmpty_right hp _
  · rw [padPartition_not_lt P hi]
    exact BipartiteGraph.isUnbalancedDoubleStarFree_of_isEmpty_left hp _
theorem HasDoubleStarPartitionLE.mono {G : SimpleGraph V} {k₁ k₂ p₁ p₂ : ℕ}
    (h : G.HasDoubleStarPartitionLE k₁ p₁) (hk : k₁ ≤ k₂) (hp : p₁ ≤ p₂) (hp₁ : 1 ≤ p₁) :
    G.HasDoubleStarPartitionLE k₂ p₂ :=
  (h.mono_left hk hp₁).mono_right hp
theorem HasDoubleStarPartitionLE.of_embedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {k p : ℕ}
    (h : G₂.HasDoubleStarPartitionLE k p) (f : G₁ ↪g G₂) : G₁.HasDoubleStarPartitionLE k p :=
  let ⟨P, hdisj, hcov, hdiag, hcross⟩ := h
  ⟨fun i ↦ f ⁻¹' P i, fun _ _ hij ↦ (hdisj hij).preimage f,
    by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ],
    fun i ↦ (hdiag i).preimage_of_embedding f,
    fun i j hij ↦ (hcross i j hij).of_embedding (betweenPartsPreimageEmbedding f (P i) (P j))⟩
theorem HasDoubleStarPartitionLE.induce {G : SimpleGraph V} {k p : ℕ}
    (h : G.HasDoubleStarPartitionLE k p) (S : Set V) : (G.induce S).HasDoubleStarPartitionLE k p :=
  h.of_embedding (Embedding.induce S)
theorem Iso.hasDoubleStarPartitionLE_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {k p : ℕ} :
    G₁.HasDoubleStarPartitionLE k p ↔ G₂.HasDoubleStarPartitionLE k p :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩
private lemma HasDoubleStarPartitionLE.compl {G : SimpleGraph V} {k p : ℕ}
    (h : G.HasDoubleStarPartitionLE k p) : Gᶜ.HasDoubleStarPartitionLE k p := by
  obtain ⟨P, hdisj, hcov, hdiag, hcross⟩ := h
  refine ⟨P, hdisj, hcov, fun i ↦ (isCliqueOrIndepSet_compl_iff G (P i)).mpr (hdiag i),
    fun i j hij ↦ ?_⟩
  rw [BipartiteGraph.betweenParts_compl G (hdisj hij),
    BipartiteGraph.isUnbalancedDoubleStarFree_compl_iff]
  exact hcross i j hij
@[simp, grind =] theorem hasDoubleStarPartitionLE_compl_iff (G : SimpleGraph V) (k p : ℕ) :
    Gᶜ.HasDoubleStarPartitionLE k p ↔ G.HasDoubleStarPartitionLE k p :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, HasDoubleStarPartitionLE.compl⟩

theorem HasChainPartitionLE.hasCochromaticNumberLE {G : SimpleGraph V} {k : ℕ}
    (h : G.HasChainPartitionLE k) : G.HasCochromaticNumberLE k :=
  ((hasDoubleStarPartitionLE_one_iff G k).mpr h).hasCochromaticNumberLE
theorem HasChainPartitionLE.mono {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : G.HasChainPartitionLE k₁) (hk : k₁ ≤ k₂) : G.HasChainPartitionLE k₂ :=
  (hasDoubleStarPartitionLE_one_iff G k₂).mp
    (((hasDoubleStarPartitionLE_one_iff G k₁).mpr h).mono_left hk le_rfl)
theorem HasChainPartitionLE.of_embedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {k : ℕ}
    (h : G₂.HasChainPartitionLE k) (f : G₁ ↪g G₂) : G₁.HasChainPartitionLE k :=
  (hasDoubleStarPartitionLE_one_iff G₁ k).mp
    (((hasDoubleStarPartitionLE_one_iff G₂ k).mpr h).of_embedding f)
theorem HasChainPartitionLE.induce {G : SimpleGraph V} {k : ℕ}
    (h : G.HasChainPartitionLE k) (S : Set V) : (G.induce S).HasChainPartitionLE k :=
  h.of_embedding (Embedding.induce S)
theorem Iso.hasChainPartitionLE_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {k : ℕ} : G₁.HasChainPartitionLE k ↔ G₂.HasChainPartitionLE k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩
@[simp, grind =] theorem hasChainPartitionLE_compl_iff (G : SimpleGraph V) (k : ℕ) :
    Gᶜ.HasChainPartitionLE k ↔ G.HasChainPartitionLE k := by
  rw [← hasDoubleStarPartitionLE_one_iff, ← hasDoubleStarPartitionLE_one_iff G,
    hasDoubleStarPartitionLE_compl_iff]
@[simp] theorem hasChainPartitionLE_zero_iff (G : SimpleGraph V) :
    G.HasChainPartitionLE 0 ↔ IsEmpty V :=
  ⟨fun ⟨_, _, hcov, _, _⟩ ↦ ⟨fun v ↦
     let ⟨i, _⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v); i.elim0⟩,
   fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, Set.eq_univ_of_forall isEmptyElim,
     fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
theorem hasChainPartitionLE_natCard [Finite V] (G : SimpleGraph V) :
    G.HasChainPartitionLE (Nat.card V) :=
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  ⟨fun i ↦ {e.symm i}, fun _ _ hij ↦ Set.disjoint_singleton.mpr (e.symm.injective.ne hij),
    Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨e v, (e.symm_apply_apply v).symm⟩,
    fun _ ↦ G.isCliqueOrIndepSet_singleton _,
    fun _ _ _ ↦ BipartiteGraph.isInducedSubgraphFree_matching_two_of_subsingleton_left _⟩

/-- The **chain partition number** of a simple graph `G`: the minimum `k : ℕ` for which `G` admits
a `k`-part chain partition (`G.HasChainPartitionLE k`). -/
noncomputable def chainPartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasChainPartitionLE k}
lemma chainPartitionNumber_def (G : SimpleGraph V) :
    G.chainPartitionNumber = sInf {k : ℕ | G.HasChainPartitionLE k} := by rfl
theorem hasChainPartitionLE_chainPartitionNumber [Finite V] (G : SimpleGraph V) :
    G.HasChainPartitionLE G.chainPartitionNumber := by
  rw [chainPartitionNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | G.HasChainPartitionLE k}) ⟨_, G.hasChainPartitionLE_natCard⟩
@[simp, grind =] theorem chainPartitionNumber_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.chainPartitionNumber ≤ k ↔ G.HasChainPartitionLE k :=
  ⟨fun hle ↦ G.hasChainPartitionLE_chainPartitionNumber.mono hle, fun hk ↦ by
    rw [chainPartitionNumber_def]; exact Nat.sInf_le hk⟩
theorem chainPartitionNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.chainPartitionNumber ≤ Nat.card V :=
  (G.chainPartitionNumber_le_iff _).mpr G.hasChainPartitionLE_natCard
@[simp] theorem chainPartitionNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.chainPartitionNumber = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, chainPartitionNumber_le_iff, hasChainPartitionLE_zero_iff]
theorem one_le_chainPartitionNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.chainPartitionNumber :=
  Nat.one_le_iff_ne_zero.mpr (mt G.chainPartitionNumber_eq_zero_iff.mp (not_isEmpty_of_nonempty V))
theorem Embedding.chainPartitionNumber_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.chainPartitionNumber ≤ H.chainPartitionNumber := by
  have : Finite V := Finite.of_injective f f.injective
  exact (G.chainPartitionNumber_le_iff _).mpr
    (H.hasChainPartitionLE_chainPartitionNumber.of_embedding f)
theorem chainPartitionNumber_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).chainPartitionNumber ≤ G.chainPartitionNumber :=
  (Embedding.induce S).chainPartitionNumber_le
theorem Iso.chainPartitionNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chainPartitionNumber = H.chainPartitionNumber := by
  simp only [chainPartitionNumber_def, e.hasChainPartitionLE_iff]
@[simp] theorem chainPartitionNumber_compl (G : SimpleGraph V) :
    Gᶜ.chainPartitionNumber = G.chainPartitionNumber := by
  simp only [chainPartitionNumber_def, hasChainPartitionLE_compl_iff]

private lemma cliqueOrIndepClass_induce_of_isCliqueOrIndepSet {U : Type} {G : SimpleGraph U}
    {S : Set U} (h : G.IsCliqueOrIndepSet S) : GraphClass.cliqueOrIndepClass (G.induce S) := by
  rw [GraphClass.cliqueOrIndepClass_apply]; rcases h with hcl | hind
  · left; ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, top_adj]
    exact ⟨fun hxy ↦ Subtype.ext_iff.not.mpr (G.ne_of_adj hxy),
      fun hxy ↦ hcl x.property y.property (Subtype.val_injective.ne hxy)⟩
  · right; ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    exact fun hxy ↦ hind x.property y.property (G.ne_of_adj hxy) hxy

/-- Every graph class of bounded chain partition number admits an implicit representation. -/
theorem admitsImplicitRepresentation_of_hasChainPartitionLE (k : ℕ) :
    AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦ G.HasChainPartitionLE k) :=
  admitsImplicitRepresentation_of_partition_covering
    isHereditaryGraphClass_cliqueOrIndepClass.isGraphClass
    ((isGraphClass_def _).mpr fun _ _ _ _ e hG ↦ e.isChainGraph_iff.mp hG)
    admitsImplicitRepresentation_cliqueOrIndepClass
    admitsImplicitRepresentation_chainGraphClass k fun _ _ G ⟨P, hdisj, hcov, hdiag, hcross⟩ ↦
      ⟨P, hdisj, hcov, fun i ↦ cliqueOrIndepClass_induce_of_isCliqueOrIndepSet (hdiag i),
        fun i j hij ↦ (isChainGraph_inducedBipartite_iff G (hdisj hij.ne)).mpr (hcross i j hij.ne)⟩

end ChainAndDoubleStarPartitions

/-! ### 3. Star-Forest Templates and the 6 / 10 Minimal Hereditary Classes -/

section MinimalClasses

/-- Split graph from `starForest n p` ($n K_{1,p}$) by adding a clique on centers `(i, none)`. -/
def starForestCenterClique (n p : ℕ) : SimpleGraph (Fin n × Option (Fin p)) where
  Adj u v := u ≠ v ∧ ((starForest n p).Adj u v ∨ (u.2 = none ∧ v.2 = none))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun h' ↦ Or.inl h'.symm) fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelAdjStarForestCenterClique (n p : ℕ) :
    DecidableRel (starForestCenterClique n p).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((starForest n p).Adj u v ∨ (u.2 = none ∧ v.2 = none))))
@[simp, grind =] lemma starForestCenterClique_adj (n p : ℕ) (u v : Fin n × Option (Fin p)) :
    (starForestCenterClique n p).Adj u v ↔
      u ≠ v ∧ ((starForest n p).Adj u v ∨ (u.2 = none ∧ v.2 = none)) := by rfl

/-- Split graph from `starForest n p` ($n K_{1,p}$) by adding a clique on leaves `(i, some j)`. -/
def starForestLeafClique (n p : ℕ) : SimpleGraph (Fin n × Option (Fin p)) where
  Adj u v := u ≠ v ∧ ((starForest n p).Adj u v ∨ (u.2.isSome ∧ v.2.isSome))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun h' ↦ Or.inl h'.symm) fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelAdjStarForestLeafClique (n p : ℕ) :
    DecidableRel (starForestLeafClique n p).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((starForest n p).Adj u v ∨ (u.2.isSome ∧ v.2.isSome))))
@[simp, grind =] lemma starForestLeafClique_adj (n p : ℕ) (u v : Fin n × Option (Fin p)) :
    (starForestLeafClique n p).Adj u v ↔
      u ≠ v ∧ ((starForest n p).Adj u v ∨ (u.2.isSome ∧ v.2.isSome)) := by rfl

/-- Graph from `starForest n p` ($n K_{1,p}$) by adding cliques on both centers and leaves; its
graph complement `(starForestBipartiteComplCompl n p)ᶜ` is $\widetilde{n K_{1,p}}$. -/
def starForestBipartiteComplCompl (n p : ℕ) : SimpleGraph (Fin n × Option (Fin p)) where
  Adj u v := u ≠ v ∧
    ((starForest n p).Adj u v ∨ (u.2 = none ∧ v.2 = none) ∨ (u.2.isSome ∧ v.2.isSome))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h' ↦ Or.inl h'.symm)
    fun h' ↦ Or.inr (h'.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelAdjStarForestBipartiteComplCompl (n p : ℕ) :
    DecidableRel (starForestBipartiteComplCompl n p).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    ((starForest n p).Adj u v ∨ (u.2 = none ∧ v.2 = none) ∨ (u.2.isSome ∧ v.2.isSome))))
@[simp, grind =] lemma starForestBipartiteComplCompl_adj (n p : ℕ)
    (u v : Fin n × Option (Fin p)) :
    (starForestBipartiteComplCompl n p).Adj u v ↔
      u ≠ v ∧ ((starForest n p).Adj u v ∨
        (u.2 = none ∧ v.2 = none) ∨ (u.2.isSome ∧ v.2.isSome)) := by rfl

/-- Adjacency in `(starForestBipartiteComplCompl n p)ᶜ` ($\widetilde{n K_{1,p}}$): edges hold
exclusively between centers `(i, none)` and leaves `(i', some j)` from distinct stars (`i ≠ i'`). -/
theorem compl_starForestBipartiteComplCompl_adj (n p : ℕ) (u v : Fin n × Option (Fin p)) :
    (starForestBipartiteComplCompl n p)ᶜ.Adj u v ↔
      u.1 ≠ v.1 ∧ ((u.2 = none ∧ v.2.isSome) ∨ (u.2.isSome ∧ v.2 = none)) := by
  rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩ <;>
    simp [compl_adj, starForestBipartiteComplCompl_adj, starForest_adj, optionStarGraph_adj,
      Prod.ext_iff]

/-- Canonical graph isomorphism `cycleGraph 6 ≃g (starForestBipartiteComplCompl 3 1)ᶜ`. -/
def cycleGraphSixIsoComplStarForestBipartiteComplCompl :
    cycleGraph 6 ≃g (starForestBipartiteComplCompl 3 1)ᶜ where
  toFun
    | 0 => (0, none) | 1 => (1, some 0) | 2 => (2, none)
    | 3 => (0, some 0) | 4 => (1, none) | 5 => (2, some 0)
  invFun
    | (0, none) => 0 | (1, some _) => 1 | (2, none) => 2
    | (0, some _) => 3 | (1, none) => 4 | (2, some _) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨i, x⟩ ↦ by
    fin_cases i <;> rcases x with _ | j
    all_goals first | rfl | exact Prod.ext rfl (congrArg some (Subsingleton.elim 0 j))
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private def starForestVertEmbedding {n₁ n₂ p₁ p₂ : ℕ} (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) :
    (Fin n₁ × Option (Fin p₁)) ↪ (Fin n₂ × Option (Fin p₂)) :=
  ⟨fun u ↦ (Fin.castLE hn u.1, u.2.map (Fin.castLE hp)), fun _ _ h ↦
    Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h))
      (Option.map_injective (Fin.castLE_injective hp) (congrArg Prod.snd h))⟩
@[simp] private lemma starForestVertEmbedding_apply {n₁ n₂ p₁ p₂ : ℕ} (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂)
    (u : Fin n₁ × Option (Fin p₁)) :
    starForestVertEmbedding hn hp u = (Fin.castLE hn u.1, u.2.map (Fin.castLE hp)) := rfl

theorem starForestCenterClique_isIndContained_of_le {n₁ n₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) :
    starForestCenterClique n₁ p₁ ⊴ starForestCenterClique n₂ p₂ :=
  ⟨⟨starForestVertEmbedding hn hp, by
    rintro ⟨i₁, _ | j₁⟩ ⟨i₂, _ | j₂⟩ <;>
      simp [starForestCenterClique_adj, starForest_adj, optionStarGraph_adj, Prod.ext_iff,
        Fin.ext_iff]⟩⟩
theorem starForestLeafClique_isIndContained_of_le {n₁ n₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) :
    starForestLeafClique n₁ p₁ ⊴ starForestLeafClique n₂ p₂ :=
  ⟨⟨starForestVertEmbedding hn hp, by
    rintro ⟨i₁, _ | j₁⟩ ⟨i₂, _ | j₂⟩ <;>
      simp [starForestLeafClique_adj, starForest_adj, optionStarGraph_adj, Prod.ext_iff,
        Fin.ext_iff]⟩⟩
theorem starForestBipartiteComplCompl_isIndContained_of_le {n₁ n₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂) :
    starForestBipartiteComplCompl n₁ p₁ ⊴ starForestBipartiteComplCompl n₂ p₂ :=
  ⟨⟨starForestVertEmbedding hn hp, by
    rintro ⟨i₁, _ | j₁⟩ ⟨i₂, _ | j₂⟩ <;>
      simp [starForestBipartiteComplCompl_adj, starForest_adj, optionStarGraph_adj, Prod.ext_iff,
        Fin.ext_iff]⟩⟩

private def embeddingCompl {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (f : G ↪g H) : Gᶜ ↪g Hᶜ := ⟨f.toEmbedding, fun {_ _} ↦ by simp [compl_adj]⟩
private def embeddingOfComplLeft {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (f : Gᶜ ↪g H) : G ↪g Hᶜ :=
  ⟨f.toEmbedding, fun {a b} ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · have h := f.map_rel_iff' (a := a) (b := b)
      simp only [compl_adj, ne_eq, hab, EmbeddingLike.apply_eq_iff_eq, not_false_eq_true,
        true_and] at h ⊢
      exact not_iff_comm.mp h.symm⟩
private lemma isIndContained_compl {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (h : G ⊴ H) : Gᶜ ⊴ Hᶜ := let ⟨f⟩ := h; ⟨embeddingCompl f⟩
private lemma isHereditaryGraphClass_of_family {ι : Type*} {W : ι → Type}
    (T : ∀ i : ι, SimpleGraph (W i)) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ ∃ i : ι, Nonempty (G ↪g T i)) :=
  (isHereditaryGraphClass_def _).mpr
    ⟨(isGraphClass_def _).mpr fun _ _ _ _ e ⟨i, ⟨f⟩⟩ ↦ ⟨i, ⟨f.comp e.symm.toEmbedding⟩⟩,
     fun _ _ s ⟨i, ⟨f⟩⟩ ↦ ⟨i, ⟨f.comp (Embedding.induce s)⟩⟩⟩
private lemma isHereditaryGraphClass_of_family2 {W : ℕ → ℕ → Type}
    (T : ∀ n p : ℕ, SimpleGraph (W n p)) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g T n p)) :=
  (isHereditaryGraphClass_def _).mpr
    ⟨(isGraphClass_def _).mpr fun _ _ _ _ e ⟨n, p, ⟨f⟩⟩ ↦ ⟨n, p, ⟨f.comp e.symm.toEmbedding⟩⟩,
     fun _ _ s ⟨n, p, ⟨f⟩⟩ ↦ ⟨n, p, ⟨f.comp (Embedding.induce s)⟩⟩⟩
private lemma not_subset_family_iff_exists_free {W : ℕ → Type} (T : ∀ n : ℕ, SimpleGraph (W n))
    {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    ¬ (GraphClass.Subset (fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g T n)) X) ↔
      ∃ n : ℕ, ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsInducedSubgraphFree (T n) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨n, hfree⟩ hsub ↦ ((isInducedSubgraphFree_iff _ _).mp (hfree (T n)
    ((GraphClass.subset_def _ _).mp hsub (T n) ⟨n, ⟨Embedding.refl⟩⟩))).false Embedding.refl⟩
  rw [GraphClass.subset_def] at hnot; push Not at hnot; obtain ⟨_, _, ⟨n, ⟨f⟩⟩, hnotX⟩ := hnot
  exact ⟨n, fun _ H hH ↦ (isInducedSubgraphFree_iff _ _).mpr ⟨fun g ↦
    hnotX (hX.of_embedding (g.comp f) hH)⟩⟩

/-- Minimal class 1 of unbounded chain partition number: matchings (`starForest n 1`). -/
def matchingDegOneClass : GraphClass := fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g starForest n 1)
lemma matchingDegOneClass_def :
    matchingDegOneClass = fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g starForest n 1) := by rfl
@[grind =] theorem matchingDegOneClass_apply {V : Type} (G : SimpleGraph V) :
    matchingDegOneClass G ↔ ∃ n : ℕ, Nonempty (G ↪g starForest n 1) := by rfl
theorem isHereditaryGraphClass_matchingDegOneClass : IsHereditaryGraphClass matchingDegOneClass :=
  isHereditaryGraphClass_of_family fun n ↦ starForest n 1
/-- Minimal class 2 of unbounded chain partition number: `(starForestBipartiteComplCompl n 1)ᶜ`. -/
def bipartiteComplMatchingClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g (starForestBipartiteComplCompl n 1)ᶜ)
lemma bipartiteComplMatchingClass_def :
    bipartiteComplMatchingClass =
      fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g (starForestBipartiteComplCompl n 1)ᶜ) := by rfl
@[grind =] theorem bipartiteComplMatchingClass_apply {V : Type} (G : SimpleGraph V) :
    bipartiteComplMatchingClass G ↔
      ∃ n : ℕ, Nonempty (G ↪g (starForestBipartiteComplCompl n 1)ᶜ) := by rfl
theorem isHereditaryGraphClass_bipartiteComplMatchingClass :
    IsHereditaryGraphClass bipartiteComplMatchingClass :=
  isHereditaryGraphClass_of_family fun n ↦ (starForestBipartiteComplCompl n 1)ᶜ
/-- Minimal class 3 of unbounded chain partition number: `(starForest n 1)ᶜ`. -/
def complMatchingClass : GraphClass := fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g (starForest n 1)ᶜ)
lemma complMatchingClass_def :
    complMatchingClass = fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g (starForest n 1)ᶜ) := by rfl
@[grind =] theorem complMatchingClass_apply {V : Type} (G : SimpleGraph V) :
    complMatchingClass G ↔ ∃ n : ℕ, Nonempty (G ↪g (starForest n 1)ᶜ) := by rfl
theorem isHereditaryGraphClass_complMatchingClass : IsHereditaryGraphClass complMatchingClass :=
  isHereditaryGraphClass_of_family fun n ↦ (starForest n 1)ᶜ
/-- Minimal class 4 of unbounded chain partition number: `starForestBipartiteComplCompl n 1`. -/
def complBipartiteComplMatchingClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g starForestBipartiteComplCompl n 1)
lemma complBipartiteComplMatchingClass_def :
    complBipartiteComplMatchingClass =
      fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g starForestBipartiteComplCompl n 1) := by rfl
@[grind =] theorem complBipartiteComplMatchingClass_apply {V : Type} (G : SimpleGraph V) :
    complBipartiteComplMatchingClass G ↔
      ∃ n : ℕ, Nonempty (G ↪g starForestBipartiteComplCompl n 1) := by rfl
theorem isHereditaryGraphClass_complBipartiteComplMatchingClass :
    IsHereditaryGraphClass complBipartiteComplMatchingClass :=
  isHereditaryGraphClass_of_family fun n ↦ starForestBipartiteComplCompl n 1
/-- Minimal class 5 of unbounded chain partition number: `starForestCenterClique n 1`. -/
def splitMatchingClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g starForestCenterClique n 1)
lemma splitMatchingClass_def :
    splitMatchingClass = fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g starForestCenterClique n 1) := by rfl
@[grind =] theorem splitMatchingClass_apply {V : Type} (G : SimpleGraph V) :
    splitMatchingClass G ↔ ∃ n : ℕ, Nonempty (G ↪g starForestCenterClique n 1) := by rfl
theorem isHereditaryGraphClass_splitMatchingClass : IsHereditaryGraphClass splitMatchingClass :=
  isHereditaryGraphClass_of_family fun n ↦ starForestCenterClique n 1
/-- Minimal class 6 of unbounded chain partition number: `(starForestCenterClique n 1)ᶜ`. -/
def splitBipartiteComplMatchingClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g (starForestCenterClique n 1)ᶜ)
lemma splitBipartiteComplMatchingClass_def :
    splitBipartiteComplMatchingClass =
      fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g (starForestCenterClique n 1)ᶜ) := by rfl
@[grind =] theorem splitBipartiteComplMatchingClass_apply {V : Type} (G : SimpleGraph V) :
    splitBipartiteComplMatchingClass G ↔
      ∃ n : ℕ, Nonempty (G ↪g (starForestCenterClique n 1)ᶜ) := by rfl
theorem isHereditaryGraphClass_splitBipartiteComplMatchingClass :
    IsHereditaryGraphClass splitBipartiteComplMatchingClass :=
  isHereditaryGraphClass_of_family fun n ↦ (starForestCenterClique n 1)ᶜ

/-- A graph class `X` avoids all six minimal hereditary classes of unbounded chain partition number
if none of those six classes is a subclass of `X`. -/
def AvoidsMinimalChainClasses (X : GraphClass) : Prop :=
  ¬ matchingDegOneClass.Subset X ∧ ¬ bipartiteComplMatchingClass.Subset X ∧
    ¬ complMatchingClass.Subset X ∧ ¬ complBipartiteComplMatchingClass.Subset X ∧
    ¬ splitMatchingClass.Subset X ∧ ¬ splitBipartiteComplMatchingClass.Subset X
lemma avoidsMinimalChainClasses_def (X : GraphClass) :
    AvoidsMinimalChainClasses X =
      (¬ matchingDegOneClass.Subset X ∧ ¬ bipartiteComplMatchingClass.Subset X ∧
        ¬ complMatchingClass.Subset X ∧ ¬ complBipartiteComplMatchingClass.Subset X ∧
        ¬ splitMatchingClass.Subset X ∧ ¬ splitBipartiteComplMatchingClass.Subset X) := by rfl
@[grind =] theorem avoidsMinimalChainClasses_iff {X : GraphClass} :
    AvoidsMinimalChainClasses X ↔
      ¬ matchingDegOneClass.Subset X ∧ ¬ bipartiteComplMatchingClass.Subset X ∧
        ¬ complMatchingClass.Subset X ∧ ¬ complBipartiteComplMatchingClass.Subset X ∧
        ¬ splitMatchingClass.Subset X ∧ ¬ splitBipartiteComplMatchingClass.Subset X := by rfl

private lemma le_foldr_max {L : List ℕ} {m : ℕ} (hm : m ∈ L) : m ≤ L.foldr max 0 := by
  induction L with
  | nil => nomatch hm
  | cons _ _ ih =>
    rcases List.mem_cons.mp hm with rfl | ht; exacts [le_max_left _ _, le_max_of_le_right (ih ht)]

/-- For a hereditary graph class `X`, avoiding all six minimal chain-partition classes is equivalent
to the existence of a uniform threshold `n : ℕ` forbidding all six matching-related templates. -/
theorem avoidsMinimalChainClasses_iff_exists_isInducedSubgraphFree {X : GraphClass}
    (hX : IsHereditaryGraphClass X) :
    AvoidsMinimalChainClasses X ↔
      ∃ n : ℕ, ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G →
        G.IsInducedSubgraphFree (starForest n 1) ∧
          G.IsInducedSubgraphFree (starForestBipartiteComplCompl n 1)ᶜ ∧
          G.IsInducedSubgraphFree (starForest n 1)ᶜ ∧
          G.IsInducedSubgraphFree (starForestBipartiteComplCompl n 1) ∧
          G.IsInducedSubgraphFree (starForestCenterClique n 1) ∧
          G.IsInducedSubgraphFree (starForestCenterClique n 1)ᶜ := by
  rw [avoidsMinimalChainClasses_iff, matchingDegOneClass_def, bipartiteComplMatchingClass_def,
    complMatchingClass_def, complBipartiteComplMatchingClass_def, splitMatchingClass_def,
    splitBipartiteComplMatchingClass_def]
  repeat rw [not_subset_family_iff_exists_free _ hX]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨⟨n, fun _ G hG ↦ (hn G hG).1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.2⟩⟩⟩
  rintro ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ⟨n₃, h₃⟩, ⟨n₄, h₄⟩, ⟨n₅, h₅⟩, ⟨n₆, h₆⟩⟩
  let L : List ℕ := [n₁, n₂, n₃, n₄, n₅, n₆]
  exact ⟨L.foldr max 0, fun _ G hG ↦
    ⟨(h₁ G hG).mono_right (starForest_isIndContained_of_le (le_foldr_max (by simp [L])) le_rfl),
     (h₂ G hG).mono_right (isIndContained_compl
       (starForestBipartiteComplCompl_isIndContained_of_le (le_foldr_max (by simp [L])) le_rfl)),
     (h₃ G hG).mono_right (isIndContained_compl
       (starForest_isIndContained_of_le (le_foldr_max (by simp [L])) le_rfl)),
     (h₄ G hG).mono_right
       (starForestBipartiteComplCompl_isIndContained_of_le (le_foldr_max (by simp [L])) le_rfl),
     (h₅ G hG).mono_right
       (starForestCenterClique_isIndContained_of_le (le_foldr_max (by simp [L])) le_rfl),
     (h₆ G hG).mono_right (isIndContained_compl
       (starForestCenterClique_isIndContained_of_le (le_foldr_max (by simp [L])) le_rfl))⟩⟩

/-- Every graph class whose finite members are bipartite, `starForest p 1`-free, and `cycleGraph 6`-
free avoids all six minimal hereditary classes of unbounded chain partition number. -/
theorem avoidsMinimalChainClasses_of_bipartite_matching_free_cycleSix_free {X : GraphClass}
    (p : ℕ) (hX : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.IsBipartite ∧ G.IsInducedSubgraphFree (starForest p 1) ∧
        G.IsInducedSubgraphFree (cycleGraph 6)) : AvoidsMinimalChainClasses X := by
  have tri {U : Type} [Finite U] {T : SimpleGraph U} (hT : X T) {a b c : U}
      (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c) : False :=
    (hX T hT).1.isC3C5Free.not_triangle hab hbc hac.symm
  rw [avoidsMinimalChainClasses_iff]
  exact ⟨fun h ↦ ((isInducedSubgraphFree_iff _ _).mp (hX (starForest p 1)
      ((GraphClass.subset_def _ _).mp h _ ⟨p, ⟨Embedding.refl⟩⟩)).2.1).false Embedding.refl,
    fun h ↦ ((isInducedSubgraphFree_iff _ _).mp (hX _
      ((GraphClass.subset_def _ _).mp h _ ⟨3, ⟨Embedding.refl⟩⟩)).2.2).false
      cycleGraphSixIsoComplStarForestBipartiteComplCompl.toEmbedding,
    fun h ↦ tri ((GraphClass.subset_def _ _).mp h (starForest 3 1)ᶜ ⟨3, ⟨Embedding.refl⟩⟩)
      (a := (0, none)) (b := (1, none)) (c := (2, none)) (by decide) (by decide) (by decide),
    fun h ↦ tri ((GraphClass.subset_def _ _).mp h _ ⟨3, ⟨Embedding.refl⟩⟩)
      (a := (0, none)) (b := (1, none)) (c := (2, none)) (by decide) (by decide) (by decide),
    fun h ↦ tri ((GraphClass.subset_def _ _).mp h _ ⟨3, ⟨Embedding.refl⟩⟩)
      (a := (0, none)) (b := (1, none)) (c := (2, none)) (by decide) (by decide) (by decide),
    fun h ↦ tri ((GraphClass.subset_def _ _).mp h (starForestCenterClique 3 1)ᶜ
      ⟨3, ⟨Embedding.refl⟩⟩)
      (a := (0, some 0)) (b := (1, some 0)) (c := (2, some 0)) (by decide) (by decide) (by decide)⟩

/-- Minimal class 1 of unbounded double-star partition number: `disjCliques n l`. -/
def disjCliquesClass : GraphClass := fun ⦃_⦄ G ↦ ∃ n l : ℕ, Nonempty (G ↪g disjCliques n l)
lemma disjCliquesClass_def :
    disjCliquesClass = fun ⦃_⦄ G ↦ ∃ n l : ℕ, Nonempty (G ↪g disjCliques n l) := by rfl
@[grind =] theorem disjCliquesClass_apply {V : Type} (G : SimpleGraph V) :
    disjCliquesClass G ↔ ∃ n l : ℕ, Nonempty (G ↪g disjCliques n l) := by rfl
theorem isHereditaryGraphClass_disjCliquesClass : IsHereditaryGraphClass disjCliquesClass :=
  isHereditaryGraphClass_of_family2 disjCliques
/-- Minimal class 2 of unbounded double-star partition number: `(disjCliques n l)ᶜ`. -/
def complDisjCliquesClass : GraphClass := fun ⦃_⦄ G ↦ ∃ n l : ℕ, Nonempty (G ↪g (disjCliques n l)ᶜ)
lemma complDisjCliquesClass_def :
    complDisjCliquesClass = fun ⦃_⦄ G ↦ ∃ n l : ℕ, Nonempty (G ↪g (disjCliques n l)ᶜ) := by rfl
@[grind =] theorem complDisjCliquesClass_apply {V : Type} (G : SimpleGraph V) :
    complDisjCliquesClass G ↔ ∃ n l : ℕ, Nonempty (G ↪g (disjCliques n l)ᶜ) := by rfl
theorem isHereditaryGraphClass_complDisjCliquesClass :
    IsHereditaryGraphClass complDisjCliquesClass :=
  isHereditaryGraphClass_of_family2 fun n l ↦ (disjCliques n l)ᶜ
/-- Minimal class 3 of unbounded double-star partition number: star forests (`starForest n p`). -/
def starForestClass : GraphClass := fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForest n p)
lemma starForestClass_def :
    starForestClass = fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForest n p) := by rfl
@[grind =] theorem starForestClass_apply {V : Type} (G : SimpleGraph V) :
    starForestClass G ↔ ∃ n p : ℕ, Nonempty (G ↪g starForest n p) := by rfl
theorem isHereditaryGraphClass_starForestClass : IsHereditaryGraphClass starForestClass :=
  isHereditaryGraphClass_of_family2 starForest
/-- Minimal class 4 of unbounded double-star partition: `(starForestBipartiteComplCompl n p)ᶜ`. -/
def bipartiteComplStarForestClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForestBipartiteComplCompl n p)ᶜ)
lemma bipartiteComplStarForestClass_def :
    bipartiteComplStarForestClass =
      fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForestBipartiteComplCompl n p)ᶜ) := by rfl
@[grind =] theorem bipartiteComplStarForestClass_apply {V : Type} (G : SimpleGraph V) :
    bipartiteComplStarForestClass G ↔
      ∃ n p : ℕ, Nonempty (G ↪g (starForestBipartiteComplCompl n p)ᶜ) := by rfl
theorem isHereditaryGraphClass_bipartiteComplStarForestClass :
    IsHereditaryGraphClass bipartiteComplStarForestClass :=
  isHereditaryGraphClass_of_family2 fun n p ↦ (starForestBipartiteComplCompl n p)ᶜ
/-- Minimal class 5 of unbounded double-star partition number: `(starForest n p)ᶜ`. -/
def complStarForestClass : GraphClass := fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForest n p)ᶜ)
lemma complStarForestClass_def :
    complStarForestClass = fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForest n p)ᶜ) := by rfl
@[grind =] theorem complStarForestClass_apply {V : Type} (G : SimpleGraph V) :
    complStarForestClass G ↔ ∃ n p : ℕ, Nonempty (G ↪g (starForest n p)ᶜ) := by rfl
theorem isHereditaryGraphClass_complStarForestClass :
    IsHereditaryGraphClass complStarForestClass :=
  isHereditaryGraphClass_of_family2 fun n p ↦ (starForest n p)ᶜ
/-- Minimal class 6 of unbounded double-star partition: `starForestBipartiteComplCompl n p`. -/
def complBipartiteComplStarForestClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForestBipartiteComplCompl n p)
lemma complBipartiteComplStarForestClass_def :
    complBipartiteComplStarForestClass =
      fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForestBipartiteComplCompl n p) := by rfl
@[grind =] theorem complBipartiteComplStarForestClass_apply {V : Type} (G : SimpleGraph V) :
    complBipartiteComplStarForestClass G ↔
      ∃ n p : ℕ, Nonempty (G ↪g starForestBipartiteComplCompl n p) := by rfl
theorem isHereditaryGraphClass_complBipartiteComplStarForestClass :
    IsHereditaryGraphClass complBipartiteComplStarForestClass :=
  isHereditaryGraphClass_of_family2 starForestBipartiteComplCompl
/-- Minimal class 7 of unbounded double-star partition number: `starForestCenterClique n p`. -/
def starForestCenterCliqueClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForestCenterClique n p)
lemma starForestCenterCliqueClass_def :
    starForestCenterCliqueClass =
      fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForestCenterClique n p) := by rfl
@[grind =] theorem starForestCenterCliqueClass_apply {V : Type} (G : SimpleGraph V) :
    starForestCenterCliqueClass G ↔
      ∃ n p : ℕ, Nonempty (G ↪g starForestCenterClique n p) := by rfl
theorem isHereditaryGraphClass_starForestCenterCliqueClass :
    IsHereditaryGraphClass starForestCenterCliqueClass :=
  isHereditaryGraphClass_of_family2 starForestCenterClique
/-- Minimal class 8 of unbounded double-star partition number: `(starForestCenterClique n p)ᶜ`. -/
def complStarForestCenterCliqueClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForestCenterClique n p)ᶜ)
lemma complStarForestCenterCliqueClass_def :
    complStarForestCenterCliqueClass =
      fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForestCenterClique n p)ᶜ) := by rfl
@[grind =] theorem complStarForestCenterCliqueClass_apply {V : Type} (G : SimpleGraph V) :
    complStarForestCenterCliqueClass G ↔
      ∃ n p : ℕ, Nonempty (G ↪g (starForestCenterClique n p)ᶜ) := by rfl
theorem isHereditaryGraphClass_complStarForestCenterCliqueClass :
    IsHereditaryGraphClass complStarForestCenterCliqueClass :=
  isHereditaryGraphClass_of_family2 fun n p ↦ (starForestCenterClique n p)ᶜ
/-- Minimal class 9 of unbounded double-star partition number: `starForestLeafClique n p`. -/
def starForestLeafCliqueClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForestLeafClique n p)
lemma starForestLeafCliqueClass_def :
    starForestLeafCliqueClass =
      fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g starForestLeafClique n p) := by rfl
@[grind =] theorem starForestLeafCliqueClass_apply {V : Type} (G : SimpleGraph V) :
    starForestLeafCliqueClass G ↔
      ∃ n p : ℕ, Nonempty (G ↪g starForestLeafClique n p) := by rfl
theorem isHereditaryGraphClass_starForestLeafCliqueClass :
    IsHereditaryGraphClass starForestLeafCliqueClass :=
  isHereditaryGraphClass_of_family2 starForestLeafClique
/-- Minimal class 10 of unbounded double-star partition number: `(starForestLeafClique n p)ᶜ`. -/
def complStarForestLeafCliqueClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForestLeafClique n p)ᶜ)
lemma complStarForestLeafCliqueClass_def :
    complStarForestLeafCliqueClass =
      fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g (starForestLeafClique n p)ᶜ) := by rfl
@[grind =] theorem complStarForestLeafCliqueClass_apply {V : Type} (G : SimpleGraph V) :
    complStarForestLeafCliqueClass G ↔
      ∃ n p : ℕ, Nonempty (G ↪g (starForestLeafClique n p)ᶜ) := by rfl
theorem isHereditaryGraphClass_complStarForestLeafCliqueClass :
    IsHereditaryGraphClass complStarForestLeafCliqueClass :=
  isHereditaryGraphClass_of_family2 fun n p ↦ (starForestLeafClique n p)ᶜ

private lemma adj_of_reachable_of_p3_free {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 3)) {u v : V} (hr : G.Reachable u v) :
    u = v ∨ G.Adj u v := by
  obtain ⟨w⟩ := hr; induction w with
  | nil => exact Or.inl rfl
  | @cons a b c hab _ ih =>
    rcases ih with rfl | hbc
    · exact Or.inr hab
    · by_cases hac : a = c
      · exact Or.inl hac
      · refine Or.inr (by_contra fun hnot ↦ ?_)
        have hab_ne : a ≠ b := G.ne_of_adj hab; have hbc_ne : b ≠ c := G.ne_of_adj hbc
        have hnot' : ¬ G.Adj c a := fun h ↦ hnot h.symm
        let g : Fin 3 → V := ![a, b, c]
        have hginj : Function.Injective g := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [g, hab_ne, hab_ne.symm, hbc_ne, hbc_ne.symm, hac, Ne.symm hac] at hij ⊢
        refine ((isInducedSubgraphFree_iff _ _).mp hfree).false ⟨⟨g, hginj⟩, fun {i j} ↦ ?_⟩
        fin_cases i <;> fin_cases j <;>
          simp [g, pathGraph_adj, hab, hab.symm, hbc, hbc.symm, hnot, hnot']

/-- On finite vertex types, `disjCliquesClass G` holds if and only if `G` is `pathGraph 3`-free. -/
theorem disjCliquesClass_iff_isInducedSubgraphFree_pathGraph_three {V : Type} [Finite V]
    (G : SimpleGraph V) : disjCliquesClass G ↔ G.IsInducedSubgraphFree (pathGraph 3) := by
  constructor
  · rintro ⟨n, l, ⟨f⟩⟩
    refine ((isInducedSubgraphFree_iff _ _).mpr ⟨fun g ↦ ?_⟩).of_embedding f
    have h01 : (g 0).1 = (g 1).1 := (g.map_rel_iff'.mpr (by decide : (pathGraph 3).Adj 0 1)).1
    have h12 : (g 1).1 = (g 2).1 := (g.map_rel_iff'.mpr (by decide : (pathGraph 3).Adj 1 2)).1
    have h02 : (g 0).1 = (g 2).1 := h01.trans h12
    exact absurd (g.map_rel_iff'.mp
      ⟨h02, fun hs ↦ g.injective.ne (by decide) (Prod.ext h02 hs)⟩) (by decide)
  · intro hfree
    have : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩
    let eC : G.ConnectedComponent ≃ Fin (Nat.card G.ConnectedComponent) := Finite.equivFin _
    let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
    refine ⟨Nat.card G.ConnectedComponent, Nat.card V, ⟨⟨⟨fun v ↦ (eC (G.connectedComponentMk v),
        eV v), fun _ _ h ↦ eV.injective (congrArg Prod.snd h)⟩, fun {u v} ↦ ?_⟩⟩⟩
    change (disjCliques _ _).Adj (eC (G.connectedComponentMk u), eV u)
        (eC (G.connectedComponentMk v), eV v) ↔ G.Adj u v
    rw [disjCliques_adj, EmbeddingLike.apply_eq_iff_eq, ConnectedComponent.eq,
      ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun ⟨hr, hne⟩ ↦ (adj_of_reachable_of_p3_free hfree hr).resolve_left hne,
      fun hadj ↦ ⟨hadj.reachable, G.ne_of_adj hadj⟩⟩

/-- On finite vertex types, `complDisjCliquesClass G` holds iff `G` is `(pathGraph 3)ᶜ`-free. -/
theorem complDisjCliquesClass_iff_isInducedSubgraphFree_compl_pathGraph_three {V : Type}
    [Finite V] (G : SimpleGraph V) :
    complDisjCliquesClass G ↔ G.IsInducedSubgraphFree (pathGraph 3)ᶜ := by
  rw [← isInducedSubgraphFree_compl_iff G (pathGraph 3)ᶜ, compl_compl,
    ← disjCliquesClass_iff_isInducedSubgraphFree_pathGraph_three Gᶜ,
    complDisjCliquesClass_apply, disjCliquesClass_apply]
  exact exists₂_congr fun n l ↦ ⟨fun ⟨f⟩ ↦ ⟨compl_compl (disjCliques n l) ▸ embeddingCompl f⟩,
    fun ⟨f⟩ ↦ ⟨embeddingOfComplLeft f⟩⟩

/-- A graph class `X` avoids all ten minimal hereditary classes of unbounded double-star partition
number if none of those ten classes is a subclass of `X`. -/
def AvoidsMinimalDoubleStarClasses (X : GraphClass) : Prop :=
  ¬ disjCliquesClass.Subset X ∧ ¬ complDisjCliquesClass.Subset X ∧
    ¬ starForestClass.Subset X ∧ ¬ bipartiteComplStarForestClass.Subset X ∧
    ¬ complStarForestClass.Subset X ∧ ¬ complBipartiteComplStarForestClass.Subset X ∧
    ¬ starForestCenterCliqueClass.Subset X ∧ ¬ complStarForestCenterCliqueClass.Subset X ∧
    ¬ starForestLeafCliqueClass.Subset X ∧ ¬ complStarForestLeafCliqueClass.Subset X
lemma avoidsMinimalDoubleStarClasses_def (X : GraphClass) :
    AvoidsMinimalDoubleStarClasses X =
      (¬ disjCliquesClass.Subset X ∧ ¬ complDisjCliquesClass.Subset X ∧
        ¬ starForestClass.Subset X ∧ ¬ bipartiteComplStarForestClass.Subset X ∧
        ¬ complStarForestClass.Subset X ∧ ¬ complBipartiteComplStarForestClass.Subset X ∧
        ¬ starForestCenterCliqueClass.Subset X ∧ ¬ complStarForestCenterCliqueClass.Subset X ∧
        ¬ starForestLeafCliqueClass.Subset X ∧ ¬ complStarForestLeafCliqueClass.Subset X) := by rfl
@[grind =] theorem avoidsMinimalDoubleStarClasses_iff {X : GraphClass} :
    AvoidsMinimalDoubleStarClasses X ↔
      ¬ disjCliquesClass.Subset X ∧ ¬ complDisjCliquesClass.Subset X ∧
        ¬ starForestClass.Subset X ∧ ¬ bipartiteComplStarForestClass.Subset X ∧
        ¬ complStarForestClass.Subset X ∧ ¬ complBipartiteComplStarForestClass.Subset X ∧
        ¬ starForestCenterCliqueClass.Subset X ∧ ¬ complStarForestCenterCliqueClass.Subset X ∧
        ¬ starForestLeafCliqueClass.Subset X ∧
        ¬ complStarForestLeafCliqueClass.Subset X := by rfl

private lemma not_subset_family2_iff_exists_free {W : ℕ → ℕ → Type}
    {T : ∀ n p : ℕ, SimpleGraph (W n p)}
    (hmono : ∀ ⦃a b c d : ℕ⦄, a ≤ b → c ≤ d → T a c ⊴ T b d)
    {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    ¬ (GraphClass.Subset (fun ⦃_⦄ G ↦ ∃ n p : ℕ, Nonempty (G ↪g T n p)) X) ↔
      ∃ n : ℕ, ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsInducedSubgraphFree (T n n) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨n, hfree⟩ hsub ↦ ((isInducedSubgraphFree_iff _ _).mp (hfree (T n n)
    ((GraphClass.subset_def _ _).mp hsub (T n n) ⟨n, n, ⟨Embedding.refl⟩⟩))).false Embedding.refl⟩
  rw [GraphClass.subset_def] at hnot; push Not at hnot; obtain ⟨_, _, ⟨n, p, ⟨f⟩⟩, hnotX⟩ := hnot
  exact ⟨max n p, fun _ H hH ↦ ((isInducedSubgraphFree_iff _ _).mpr
    ⟨fun g ↦ hnotX (hX.of_embedding (g.comp f) hH)⟩).mono_right
    (hmono (le_max_left n p) (le_max_right n p))⟩

private lemma disjCliques_isIndContained_of_le {n₁ n₂ l₁ l₂ : ℕ}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) : disjCliques n₁ l₁ ⊴ disjCliques n₂ l₂ :=
  ⟨disjCliquesEmbeddingOfLe hn hl⟩

/-- For a hereditary graph class `X`, avoiding all ten minimal double-star classes is equivalent to
the existence of a uniform threshold `n : ℕ` forbidding all ten diagonal template graphs. -/
theorem avoidsMinimalDoubleStarClasses_iff_exists_isInducedSubgraphFree {X : GraphClass}
    (hX : IsHereditaryGraphClass X) :
    AvoidsMinimalDoubleStarClasses X ↔
      ∃ n : ℕ, ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G →
        G.IsInducedSubgraphFree (disjCliques n n) ∧ G.IsInducedSubgraphFree (disjCliques n n)ᶜ ∧
          G.IsInducedSubgraphFree (starForest n n) ∧
          G.IsInducedSubgraphFree (starForestBipartiteComplCompl n n)ᶜ ∧
          G.IsInducedSubgraphFree (starForest n n)ᶜ ∧
          G.IsInducedSubgraphFree (starForestBipartiteComplCompl n n) ∧
          G.IsInducedSubgraphFree (starForestCenterClique n n) ∧
          G.IsInducedSubgraphFree (starForestCenterClique n n)ᶜ ∧
          G.IsInducedSubgraphFree (starForestLeafClique n n) ∧
          G.IsInducedSubgraphFree (starForestLeafClique n n)ᶜ := by
  have cm {W : ℕ → ℕ → Type} {T : ∀ n p : ℕ, SimpleGraph (W n p)}
      (hm : ∀ ⦃a b c d : ℕ⦄, a ≤ b → c ≤ d → T a c ⊴ T b d) :
      ∀ ⦃a b c d : ℕ⦄, a ≤ b → c ≤ d → (T a c)ᶜ ⊴ (T b d)ᶜ :=
    fun _ _ _ _ x y ↦ isIndContained_compl (hm x y)
  rw [avoidsMinimalDoubleStarClasses_iff, disjCliquesClass_def, complDisjCliquesClass_def,
    starForestClass_def, bipartiteComplStarForestClass_def, complStarForestClass_def,
    complBipartiteComplStarForestClass_def, starForestCenterCliqueClass_def,
    complStarForestCenterCliqueClass_def, starForestLeafCliqueClass_def,
    complStarForestLeafCliqueClass_def,
    not_subset_family2_iff_exists_free @disjCliques_isIndContained_of_le hX,
    not_subset_family2_iff_exists_free (cm @disjCliques_isIndContained_of_le) hX,
    not_subset_family2_iff_exists_free @starForest_isIndContained_of_le hX,
    not_subset_family2_iff_exists_free (cm @starForestBipartiteComplCompl_isIndContained_of_le) hX,
    not_subset_family2_iff_exists_free (cm @starForest_isIndContained_of_le) hX,
    not_subset_family2_iff_exists_free @starForestBipartiteComplCompl_isIndContained_of_le hX,
    not_subset_family2_iff_exists_free @starForestCenterClique_isIndContained_of_le hX,
    not_subset_family2_iff_exists_free (cm @starForestCenterClique_isIndContained_of_le) hX,
    not_subset_family2_iff_exists_free @starForestLeafClique_isIndContained_of_le hX,
    not_subset_family2_iff_exists_free (cm @starForestLeafClique_isIndContained_of_le) hX]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨⟨n, fun _ G hG ↦ (hn G hG).1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.2.2.1⟩, ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.2.2.2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.2.2.2.2.1⟩,
    ⟨n, fun _ G hG ↦ (hn G hG).2.2.2.2.2.2.2.2.2⟩⟩⟩
  rintro ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ⟨n₃, h₃⟩, ⟨n₄, h₄⟩, ⟨n₅, h₅⟩, ⟨n₆, h₆⟩, ⟨n₇, h₇⟩, ⟨n₈, h₈⟩,
    ⟨n₉, h₉⟩, ⟨n₁₀, h₁₀⟩⟩
  let L : List ℕ := [n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀]
  have dg {W : ℕ → ℕ → Type} {T : ∀ n p : ℕ, SimpleGraph (W n p)}
      (hm : ∀ ⦃a b c d : ℕ⦄, a ≤ b → c ≤ d → T a c ⊴ T b d) {m : ℕ} (hmem : m ∈ L) :
      T m m ⊴ T (L.foldr max 0) (L.foldr max 0) :=
    hm (le_foldr_max hmem) (le_foldr_max hmem)
  exact ⟨L.foldr max 0, fun _ G hG ↦
    ⟨(h₁ G hG).mono_right (dg @disjCliques_isIndContained_of_le (by simp [L])),
     (h₂ G hG).mono_right (dg (cm @disjCliques_isIndContained_of_le) (by simp [L])),
     (h₃ G hG).mono_right (dg @starForest_isIndContained_of_le (by simp [L])),
     (h₄ G hG).mono_right (dg (cm @starForestBipartiteComplCompl_isIndContained_of_le)
       (by simp [L])),
     (h₅ G hG).mono_right (dg (cm @starForest_isIndContained_of_le) (by simp [L])),
     (h₆ G hG).mono_right (dg @starForestBipartiteComplCompl_isIndContained_of_le (by simp [L])),
     (h₇ G hG).mono_right (dg @starForestCenterClique_isIndContained_of_le (by simp [L])),
     (h₈ G hG).mono_right (dg (cm @starForestCenterClique_isIndContained_of_le) (by simp [L])),
     (h₉ G hG).mono_right (dg @starForestLeafClique_isIndContained_of_le (by simp [L])),
     (h₁₀ G hG).mono_right (dg (cm @starForestLeafClique_isIndContained_of_le) (by simp [L]))⟩⟩

end MinimalClasses

/-! ### 4. Necessity, Sufficiency, and Atminas's Characterizations -/

section NecessityAndSufficiency

/-- **Unconditional positive base case:** every matching `starForest n 1` ($n K_2$) admits a
`(2, 2)`-double-star partition, separating bounded double-star partition number from bounded chain
partition number. -/
theorem hasDoubleStarPartitionLE_two_two_starForest_one (n : ℕ) :
    (starForest n 1).HasDoubleStarPartitionLE 2 2 := by
  let P : Fin 2 → Set (Fin n × Option (Fin 1)) := fun i ↦
    if i = 0 then {u | u.2 = none} else {u | u.2.isSome}
  refine ⟨P, fun i j hij ↦ Set.disjoint_left.mpr fun u h1 h2 ↦ ?_, ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [P]
  · ext ⟨_, x⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x with _ | _; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · fin_cases i
    · exact Or.inr fun u hu v hv _ hadj ↦ by
        simp [P] at hu hv; simp [starForest_adj, hu, hv] at hadj
    · exact Or.inr fun u hu v hv _ hadj ↦ by
        simp [P] at hu hv; rcases u with ⟨_, _ | _⟩; · simp at hu
        rcases v with ⟨_, _ | _⟩; · simp at hv
        simp [starForest_adj, optionStarGraph_adj] at hadj
  · have h01 : (BipartiteGraph.betweenParts (starForest n 1) (P 0) (P 1))
        |>.IsUnbalancedDoubleStarFree 2 := by
      rw [BipartiteGraph.isUnbalancedDoubleStarFree_iff]
      refine ⟨(BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩,
        (BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
      · have h0 : (f.topEmbedding (0, ())).val.1 = (f.botEmbedding (0, 0)).val.1 :=
          (f.map_rel_iff.mpr (by simp [BipartiteGraph.nLambda_adj])).1
        have h1 : (f.topEmbedding (0, ())).val.1 = (f.botEmbedding (0, 1)).val.1 :=
          (f.map_rel_iff.mpr (by simp [BipartiteGraph.nLambda_adj])).1
        have hb : ∀ t : Fin 2, (f.botEmbedding (0, t)).val.2 = some 0 := fun t ↦ by
          have hm : (f.botEmbedding (0, t)).val.2.isSome = true := (f.botEmbedding (0, t)).property
          rcases h : (f.botEmbedding (0, t)).val.2 with _ | j; · simp [h] at hm
          exact congrArg some (Subsingleton.elim j 0)
        exact absurd (f.botEmbedding.injective (Subtype.ext
          (Prod.ext (h0.symm.trans h1) ((hb 0).trans (hb 1).symm)))) (by decide)
      · have h0 : (f.topEmbedding (0, 0)).val.1 = (f.botEmbedding (0, ())).val.1 :=
          (f.map_rel_iff.mpr (by simp [BipartiteGraph.nUpsilon_adj])).1
        have h1 : (f.topEmbedding (0, 1)).val.1 = (f.botEmbedding (0, ())).val.1 :=
          (f.map_rel_iff.mpr (by simp [BipartiteGraph.nUpsilon_adj])).1
        exact absurd (f.topEmbedding.injective (Subtype.ext (Prod.ext (h0.trans h1.symm)
          (((f.topEmbedding (0, 0)).property : _ = none).trans
            ((f.topEmbedding (0, 1)).property : _ = none).symm)))) (by decide)
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01, by
      change BipartiteGraph.IsUnbalancedDoubleStarFree 2
        (BipartiteGraph.betweenParts (starForest n 1) (P 1) (P 0))
      rw [← BipartiteGraph.betweenParts_swap]; exact h01.swap, absurd rfl hij]

private lemma not_isCliqueOrIndepSet_of_adj_and_not_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : G.Adj a b) (hcd_ne : c ≠ d) (hcd_not : ¬ G.Adj c d) :
    ¬ G.IsCliqueOrIndepSet S := by
  rintro (hcl | hind); exacts [hcd_not (hcl hc hd hcd_ne), hind ha hb (G.ne_of_adj hab) hab]

private def mkStarTopEmbedding {n q : ℕ} {A : Set (Fin n × Option (Fin q))}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (hc₁ : (i₁, none) ∈ A) (hc₂ : (i₂, none) ∈ A) :
    (Fin 2 × Unit) ↪ A :=
  ⟨fun a ↦ if a.1 = 0 then ⟨(i₁, none), hc₁⟩ else ⟨(i₂, none), hc₂⟩, by
    rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ hab; fin_cases a <;> fin_cases b
    exacts [rfl, False.elim (hne (congrArg (Prod.fst ∘ Subtype.val) hab)),
      False.elim (hne (congrArg (Prod.fst ∘ Subtype.val) hab.symm)), rfl]⟩
@[simp] private lemma mkStarTopEmbedding_coe {n q : ℕ} {A : Set (Fin n × Option (Fin q))}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (hc₁ : (i₁, none) ∈ A) (hc₂ : (i₂, none) ∈ A)
    (a : Fin 2 × Unit) : (mkStarTopEmbedding hne hc₁ hc₂ a : Fin n × Option (Fin q)) =
      if a.1 = 0 then (i₁, none) else (i₂, none) := by rcases a with ⟨a, ⟨⟩⟩; fin_cases a <;> rfl

private def mkStarBotEmbedding {n q p : ℕ} {B : Set (Fin n × Option (Fin q))}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {L₁ L₂ : Fin p ↪ Fin q}
    (hl₁ : ∀ t, (i₁, some (L₁ t)) ∈ B) (hl₂ : ∀ t, (i₂, some (L₂ t)) ∈ B) :
    (Fin 2 × Fin p) ↪ B :=
  ⟨fun b ↦ if b.1 = 0 then ⟨(i₁, some (L₁ b.2)), hl₁ b.2⟩ else ⟨(i₂, some (L₂ b.2)), hl₂ b.2⟩, by
    rintro ⟨a, _⟩ ⟨b, _⟩ hab; fin_cases a <;> fin_cases b
    exacts [congrArg (Prod.mk 0)
        (L₁.injective (Option.some.inj (congrArg (Prod.snd ∘ Subtype.val) hab))),
      False.elim (hne (congrArg (Prod.fst ∘ Subtype.val) hab)),
      False.elim (hne (congrArg (Prod.fst ∘ Subtype.val) hab.symm)),
      congrArg (Prod.mk 1)
        (L₂.injective (Option.some.inj (congrArg (Prod.snd ∘ Subtype.val) hab)))]⟩
@[simp] private lemma mkStarBotEmbedding_coe {n q p : ℕ} {B : Set (Fin n × Option (Fin q))}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {L₁ L₂ : Fin p ↪ Fin q}
    (hl₁ : ∀ t, (i₁, some (L₁ t)) ∈ B) (hl₂ : ∀ t, (i₂, some (L₂ t)) ∈ B) (b : Fin 2 × Fin p) :
    (mkStarBotEmbedding hne hl₁ hl₂ b : Fin n × Option (Fin q)) =
      if b.1 = 0 then (i₁, some (L₁ b.2)) else (i₂, some (L₂ b.2)) := by
  rcases b with ⟨b, _⟩; fin_cases b <;> rfl

private lemma not_hasDoubleStarPartitionLE_of_leaf_choice {k p q : ℕ} (hp : 1 ≤ p)
    {G : SimpleGraph (Fin (k * k + 1) × Option (Fin q))}
    (hleaf_choice : ∀ (P : Fin k → Set (Fin (k * k + 1) × Option (Fin q))),
      (⋃ s, P s) = Set.univ → ∀ i : Fin (k * k + 1),
        ∃ (s : Fin k) (L : Fin p ↪ Fin q), ∀ t : Fin p, (i, some (L t)) ∈ P s)
    (hdiag_bad : ∀ {S : Set (Fin (k * k + 1) × Option (Fin q))}
      {i₁ i₂ : Fin (k * k + 1)} {j₁ j₂ : Fin q},
      i₁ ≠ i₂ → (i₁, none) ∈ S → (i₂, none) ∈ S → (i₁, some j₁) ∈ S → (i₂, some j₂) ∈ S →
        ¬ G.IsCliqueOrIndepSet S)
    (hcross_bad : ∀ {A B : Set (Fin (k * k + 1) × Option (Fin q))}
      {i₁ i₂ : Fin (k * k + 1)} {L₁ L₂ : Fin p ↪ Fin q},
      i₁ ≠ i₂ → (i₁, none) ∈ A → (i₂, none) ∈ A →
      (∀ t, (i₁, some (L₁ t)) ∈ B) → (∀ t, (i₂, some (L₂ t)) ∈ B) →
        Nonempty ((BipartiteGraph.nLambda 2 p).Embedding (BipartiteGraph.betweenParts G A B))) :
    ¬ G.HasDoubleStarPartitionLE k p := by
  classical
  rintro ⟨P, _, hcov, hdiag, hcross⟩
  have hleaf := hleaf_choice P hcov
  let sOf := fun i ↦ (hleaf i).choose; let LOf := fun i ↦ (hleaf i).choose_spec.choose
  have hLOf : ∀ i t, (i, some (LOf i t)) ∈ P (sOf i) := fun i ↦ (hleaf i).choose_spec.choose_spec
  have hcenter : ∀ i : Fin (k * k + 1), ∃ r : Fin k, (i, none) ∈ P r :=
    fun i ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (i, none))
  let rOf := fun i ↦ (hcenter i).choose
  have hrOf : ∀ i, (i, none) ∈ P (rOf i) := fun i ↦ (hcenter i).choose_spec
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ (rOf i, sOf i))
    (by simp [Fintype.card_prod, Fintype.card_fin])
  have hc₁ : (i₁, none) ∈ P (rOf i₁) := hrOf i₁
  have hc₂ : (i₂, none) ∈ P (rOf i₁) := (Prod.mk.inj heq).1 ▸ hrOf i₂
  have hl₁ : ∀ t, (i₁, some (LOf i₁ t)) ∈ P (sOf i₁) := hLOf i₁
  have hl₂ : ∀ t, (i₂, some (LOf i₂ t)) ∈ P (sOf i₁) := fun t ↦ (Prod.mk.inj heq).2 ▸ hLOf i₂ t
  by_cases hrs : rOf i₁ = sOf i₁
  · rw [hrs] at hc₁ hc₂; exact hdiag_bad hne hc₁ hc₂ (hl₁ ⟨0, hp⟩) (hl₂ ⟨0, hp⟩) (hdiag (sOf i₁))
  · obtain ⟨f⟩ := hcross_bad hne hc₁ hc₂ hl₁ hl₂
    exact ((BipartiteGraph.isUnbalancedDoubleStarFree_iff.mp (hcross _ _ hrs)).1).elim f

private lemma not_hasDoubleStarPartitionLE_cross_eq {k p q : ℕ} (hp : 1 ≤ p)
    {G : SimpleGraph (Fin (k * k + 1) × Option (Fin q))}
    (hleaf_choice : ∀ (P : Fin k → Set (Fin (k * k + 1) × Option (Fin q))),
      (⋃ s, P s) = Set.univ → ∀ i : Fin (k * k + 1),
        ∃ (s : Fin k) (L : Fin p ↪ Fin q), ∀ t : Fin p, (i, some (L t)) ∈ P s)
    (hcross_adj : ∀ (i₁ i₂ : Fin (k * k + 1)) (j : Fin q),
      G.Adj (i₁, none) (i₂, some j) ↔ i₁ = i₂) : ¬ G.HasDoubleStarPartitionLE k p :=
  not_hasDoubleStarPartitionLE_of_leaf_choice hp hleaf_choice
    (fun {S i₁ i₂ j₁ j₂} hne hc₁ _ hl₁ hl₂ ↦
      not_isCliqueOrIndepSet_of_adj_and_not_adj hc₁ hl₁ hc₁ hl₂
        ((hcross_adj i₁ i₁ j₁).mpr rfl) (by simp) (mt (hcross_adj i₁ i₂ j₂).mp hne))
    (fun {A B i₁ i₂ L₁ L₂} hne hc₁ hc₂ hl₁ hl₂ ↦
      ⟨⟨mkStarTopEmbedding hne hc₁ hc₂, mkStarBotEmbedding hne hl₁ hl₂, by
        rintro ⟨a, ⟨⟩⟩ ⟨b, _⟩; rw [BipartiteGraph.betweenParts_adj, BipartiteGraph.nLambda_adj]
        fin_cases a <;> fin_cases b <;> simp [hcross_adj, hne, hne.symm]⟩⟩)

private lemma not_hasDoubleStarPartitionLE_bipartiteCompl {k p q : ℕ} (hp : 1 ≤ p)
    (hleaf_choice : ∀ (P : Fin k → Set (Fin (k * k + 1) × Option (Fin q))),
      (⋃ s, P s) = Set.univ → ∀ i : Fin (k * k + 1),
        ∃ (s : Fin k) (L : Fin p ↪ Fin q), ∀ t : Fin p, (i, some (L t)) ∈ P s) :
    ¬ (starForestBipartiteComplCompl (k * k + 1) q)ᶜ.HasDoubleStarPartitionLE k p :=
  not_hasDoubleStarPartitionLE_of_leaf_choice hp hleaf_choice
    (fun {S i₁ i₂ j₁ j₂} hne hc₁ _ hl₁ hl₂ ↦
      not_isCliqueOrIndepSet_of_adj_and_not_adj hc₁ hl₂ hc₁ hl₁
        (by rw [compl_starForestBipartiteComplCompl_adj]; simp [hne]) (by simp)
        (by rw [compl_starForestBipartiteComplCompl_adj]; simp))
    (fun {A B i₁ i₂ L₁ L₂} hne hc₁ hc₂ hl₁ hl₂ ↦
      ⟨⟨mkStarTopEmbedding hne hc₁ hc₂, mkStarBotEmbedding hne.symm hl₂ hl₁, by
        rintro ⟨a, ⟨⟩⟩ ⟨b, _⟩
        rw [BipartiteGraph.betweenParts_adj, compl_starForestBipartiteComplCompl_adj,
          BipartiteGraph.nLambda_adj]
        fin_cases a <;> fin_cases b <;> simp [hne, hne.symm]⟩⟩)

private lemma leaf_choice_one {k : ℕ}
    (P : Fin k → Set (Fin (k * k + 1) × Option (Fin 1))) (hcov : (⋃ s, P s) = Set.univ)
    (i : Fin (k * k + 1)) :
    ∃ (s : Fin k) (L : Fin 1 ↪ Fin 1), ∀ t : Fin 1, (i, some (L t)) ∈ P s :=
  let ⟨s, hs⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (i, some 0))
  ⟨s, Function.Embedding.refl _, fun t ↦ Subsingleton.elim t 0 ▸ hs⟩
private lemma not_hasChainPartitionLE_starForest_one (k : ℕ) :
    ¬ (starForest (k * k + 1) 1).HasChainPartitionLE k := by
  rw [← hasDoubleStarPartitionLE_one_iff]
  exact not_hasDoubleStarPartitionLE_cross_eq le_rfl leaf_choice_one
    fun _ _ _ ↦ by simp [starForest_adj, optionStarGraph_adj]
private lemma not_hasChainPartitionLE_compl_bipartiteCompl_one (k : ℕ) :
    ¬ (starForestBipartiteComplCompl (k * k + 1) 1)ᶜ.HasChainPartitionLE k := by
  rw [← hasDoubleStarPartitionLE_one_iff]
  exact not_hasDoubleStarPartitionLE_bipartiteCompl le_rfl leaf_choice_one
private lemma not_hasChainPartitionLE_starForestCenterClique_one (k : ℕ) :
    ¬ (starForestCenterClique (k * k + 1) 1).HasChainPartitionLE k := by
  rw [← hasDoubleStarPartitionLE_one_iff]
  exact not_hasDoubleStarPartitionLE_cross_eq le_rfl leaf_choice_one
    fun _ _ _ ↦ by simp [starForestCenterClique_adj, starForest_adj, optionStarGraph_adj]

/-- **Necessity of avoiding the six minimal classes for bounded chain partition number (under
standard Lean axioms).** If a graph class `X` fails to avoid all six minimal matching-related
classes, then `X` has unbounded chain partition number on finite graphs. -/
theorem not_exists_hasChainPartitionLE_of_not_avoidsMinimalChainClasses {X : GraphClass}
    (hnot : ¬ AvoidsMinimalChainClasses X) :
    ¬ ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasChainPartitionLE k := by
  rintro ⟨k, hk⟩; let n := k * k + 1
  refine hnot (avoidsMinimalChainClasses_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)
  exacts [fun h ↦ not_hasChainPartitionLE_starForest_one k
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasChainPartitionLE_compl_bipartiteCompl_one k
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasChainPartitionLE_starForest_one k ((hasChainPartitionLE_compl_iff _ k).mp
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, ⟨Embedding.refl⟩⟩))),
    fun h ↦ not_hasChainPartitionLE_compl_bipartiteCompl_one k
      ((hasChainPartitionLE_compl_iff _ k).mpr
        (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, ⟨Embedding.refl⟩⟩))),
    fun h ↦ not_hasChainPartitionLE_starForestCenterClique_one k
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasChainPartitionLE_starForestCenterClique_one k
      ((hasChainPartitionLE_compl_iff _ k).mp
        (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, ⟨Embedding.refl⟩⟩)))]

private lemma finset_card_le_of_injOn_fin {α : Type*} {F : Finset α} {m : ℕ}
    (f : α → Fin m) (hinj : Set.InjOn f F) : F.card ≤ m := by
  classical
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin m))

private lemma not_hasCochromaticNumberLE_disjCliques_succ (k : ℕ) :
    ¬ (disjCliques (k + 1) (k + 1)).HasCochromaticNumberLE k := by
  classical
  rintro ⟨P, hcov, hdiag⟩
  have hle : ∀ r : Fin k, (Set.toFinite (P r)).toFinset.card ≤ k + 1 := fun r ↦ by
    rcases hdiag r with hcl | hind
    · exact finset_card_le_of_injOn_fin Prod.snd fun x hx y hy hxy ↦ by_contra fun hne ↦
        (hcl ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy) hne).2 hxy
    · exact finset_card_le_of_injOn_fin Prod.fst fun x hx y hy hxy ↦ by_contra fun hne ↦
        hind ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy) hne
          ⟨hxy, fun hs ↦ hne (Prod.ext hxy hs)⟩
  have huniv : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))) ⊆
      Finset.univ.biUnion (fun r : Fin k ↦ (Set.toFinite (P r)).toFinset) := fun x _ ↦
    let ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, (Set.Finite.mem_toFinset _).mpr hr⟩
  have htot : (k + 1) * (k + 1) ≤ k * (k + 1) := calc
    (k + 1) * (k + 1) = (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).card := by simp
    _ ≤ ∑ r : Fin k, (Set.toFinite (P r)).toFinset.card :=
        (Finset.card_le_card huniv).trans Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, (k + 1) := Finset.sum_le_sum fun r _ ↦ hle r
    _ = k * (k + 1) := by simp
  exact absurd htot (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k)
    (Nat.succ_pos k)))

private lemma exists_heavy_leaf_part {V : Type*} {k p : ℕ}
    {P : Fin k → Set V} (hcov : (⋃ s, P s) = Set.univ) (leaf : Fin (k * p + 1) → V) :
    ∃ (s : Fin k) (L : Fin p ↪ Fin (k * p + 1)), ∀ t : Fin p, leaf (L t) ∈ P s := by
  classical
  have hS : ∃ s : Fin k,
      p ≤ (Finset.univ.filter (fun j : Fin (k * p + 1) ↦ leaf j ∈ P s)).card := by
    by_contra! hlt
    have huniv : (Finset.univ : Finset (Fin (k * p + 1))) ⊆
        Finset.univ.biUnion (fun s : Fin k ↦ Finset.univ.filter (fun j ↦ leaf j ∈ P s)) :=
      fun j _ ↦ let ⟨s, hs⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (leaf j))
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs⟩⟩
    have hsum : k * p + 1 ≤ k * (p - 1) := calc
      k * p + 1 = (Finset.univ : Finset (Fin (k * p + 1))).card := by simp
      _ ≤ ∑ s : Fin k, (Finset.univ.filter (fun j ↦ leaf j ∈ P s)).card :=
          (Finset.card_le_card huniv).trans Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin k, (p - 1) := Finset.sum_le_sum fun s _ ↦ Nat.le_sub_one_of_lt (hlt s)
      _ = k * (p - 1) := by simp
    have := Nat.mul_le_mul_left k (Nat.sub_le p 1); omega
  obtain ⟨s, hs⟩ := hS
  let F : Finset (Fin (k * p + 1)) := Finset.univ.filter fun j ↦ leaf j ∈ P s
  obtain ⟨e⟩ := Fintype.truncEquivFin F
  exact ⟨s, ⟨fun t ↦ (e.symm (Fin.castLE ((Fintype.card_coe F).symm ▸ hs) t)).val,
    fun _ _ h ↦ Fin.castLE_injective _ (e.symm.injective (Subtype.ext h))⟩,
    fun _ ↦ (Finset.mem_filter.mp (e.symm _).property).2⟩

private lemma leaf_choice_heavy {k p : ℕ}
    (P : Fin k → Set (Fin (k * k + 1) × Option (Fin (k * p + 1))))
    (hcov : (⋃ s, P s) = Set.univ) (i : Fin (k * k + 1)) :
    ∃ (s : Fin k) (L : Fin p ↪ Fin (k * p + 1)), ∀ t : Fin p, (i, some (L t)) ∈ P s :=
  exists_heavy_leaf_part hcov fun j ↦ (i, some j)

/-- **Necessity of avoiding the ten minimal classes for bounded double-star partition number
(under standard Lean axioms).** If a graph class `X` fails to avoid all ten minimal star-forest and
cluster classes, then `X` has unbounded double-star partition number on finite graphs. -/
theorem not_exists_hasDoubleStarPartitionLE_of_not_avoidsMinimalDoubleStarClasses
    {X : GraphClass} (hnot : ¬ AvoidsMinimalDoubleStarClasses X) :
    ¬ ∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.HasDoubleStarPartitionLE k p := by
  rintro ⟨k, p, hkp⟩; let q := max p 1; have hq : 1 ≤ q := le_max_right p 1
  have hk : ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasDoubleStarPartitionLE k q :=
    fun _ _ G hG ↦ (hkp G hG).mono_right (le_max_left p 1)
  let n := k * k + 1; let m := k * q + 1
  refine hnot (avoidsMinimalDoubleStarClasses_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  exacts [fun h ↦ not_hasCochromaticNumberLE_disjCliques_succ k
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨k + 1, k + 1, ⟨Embedding.refl⟩⟩)
        |>.hasCochromaticNumberLE),
    fun h ↦ not_hasCochromaticNumberLE_disjCliques_succ k ((hasCochromaticNumberLE_compl_iff _ k).mp
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨k + 1, k + 1, ⟨Embedding.refl⟩⟩)
        |>.hasCochromaticNumberLE)),
    fun h ↦ not_hasDoubleStarPartitionLE_cross_eq hq leaf_choice_heavy
      (fun _ _ _ ↦ by simp [starForest_adj, optionStarGraph_adj])
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasDoubleStarPartitionLE_bipartiteCompl hq leaf_choice_heavy
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasDoubleStarPartitionLE_cross_eq hq leaf_choice_heavy
      (fun _ _ _ ↦ by simp [starForest_adj, optionStarGraph_adj])
      ((hasDoubleStarPartitionLE_compl_iff _ k q).mp
        (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩))),
    fun h ↦ not_hasDoubleStarPartitionLE_bipartiteCompl hq leaf_choice_heavy
      ((hasDoubleStarPartitionLE_compl_iff _ k q).mpr
        (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩))),
    fun h ↦ not_hasDoubleStarPartitionLE_cross_eq hq leaf_choice_heavy
      (fun _ _ _ ↦ by simp [starForestCenterClique_adj, starForest_adj, optionStarGraph_adj])
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasDoubleStarPartitionLE_cross_eq hq leaf_choice_heavy
      (fun _ _ _ ↦ by simp [starForestCenterClique_adj, starForest_adj, optionStarGraph_adj])
      ((hasDoubleStarPartitionLE_compl_iff _ k q).mp
        (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩))),
    fun h ↦ not_hasDoubleStarPartitionLE_cross_eq hq leaf_choice_heavy
      (fun _ _ _ ↦ by simp [starForestLeafClique_adj, starForest_adj, optionStarGraph_adj])
      (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩)),
    fun h ↦ not_hasDoubleStarPartitionLE_cross_eq hq leaf_choice_heavy
      (fun _ _ _ ↦ by simp [starForestLeafClique_adj, starForest_adj, optionStarGraph_adj])
      ((hasDoubleStarPartitionLE_compl_iff _ k q).mp
        (hk _ ((GraphClass.subset_def _ _).mp h _ ⟨n, m, ⟨Embedding.refl⟩⟩)))]

/-- **Hypothesis-sharpness witness for `IsHereditaryGraphClass`:** the non-hereditary isomorphism-
closed class consisting solely of nonempty matchings `starForest (n + 1) 1` avoids containing any
of the six minimal hereditary classes yet has unbounded chain partition number. -/
theorem exists_not_hereditary_avoidsMinimalChainClasses_unbounded :
    ∃ X : GraphClass, IsGraphClass X ∧ ¬ IsHereditaryGraphClass X ∧
      AvoidsMinimalChainClasses X ∧
      ¬ ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasChainPartitionLE k := by
  let X : GraphClass := fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ≃g starForest (n + 1) 1)
  have hnot_empty : ¬ X (⊥ : SimpleGraph Empty) := fun ⟨_, ⟨e⟩⟩ ↦ isEmptyElim (e.symm (0, none))
  have hem : ∀ {W : Type} (H : SimpleGraph W), Nonempty ((⊥ : SimpleGraph Empty) ↪g H) :=
    fun _ ↦ ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩⟩
  refine ⟨X, (isGraphClass_def _).mpr fun _ _ _ _ e ⟨n, ⟨e₀⟩⟩ ↦ ⟨n, ⟨e₀.comp e.symm⟩⟩, ?_, ?_, ?_⟩
  · intro hher
    obtain ⟨_, ⟨e⟩⟩ := hher.induce (starForest 1 1) ∅ ⟨0, ⟨Iso.refl⟩⟩
    exact (Set.notMem_empty _) (e.symm (0, none)).property
  · exact avoidsMinimalChainClasses_iff.mpr (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦
        hnot_empty ((GraphClass.subset_def _ _).mp h _ ⟨0, hem _⟩))
  · exact fun ⟨k, hk⟩ ↦ not_hasChainPartitionLE_starForest_one k
      (hk (starForest (k * k + 1) 1) ⟨k * k, ⟨Iso.refl⟩⟩)

/-- Sufficiency direction of Atminas's chain-partition characterization (Atminas, *Discrete
Mathematics* 345 (2022), 113089, Theorem 1.2), proved unconditionally under standard Lean
axioms: every hereditary graph class avoiding all six minimal matching-related classes has bounded
chain partition number on finite graphs. -/
theorem exists_chainPartition_of_avoidsMinimalChainClasses {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (h : AvoidsMinimalChainClasses X) :
    ∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasChainPartitionLE k := by
  obtain ⟨n, hn⟩ := (avoidsMinimalChainClasses_iff_exists_isInducedSubgraphFree hX).mp h
  exact PaperLib.SimpleGraph.exists_homogeneous_matching_two_partition_of_templates
    (starForestCenterClique n 1) (starForestBipartiteComplCompl n 1)
    (fun u v ↦ by simp [starForestCenterClique_adj])
    (fun u v ↦ by simp [starForestBipartiteComplCompl_adj])
    fun _ _ G hG ↦ let ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hn G hG; ⟨h₁, h₃, h₅, h₆, h₄, h₂⟩

/-- Sufficiency direction of Atminas's double-star-partition characterization (Atminas, *Discrete
Mathematics* 345 (2022), 113089, Theorem 1.1), proved unconditionally under standard Lean axioms:
every hereditary graph class avoiding all ten minimal star-forest and cluster classes has bounded
double-star partition number on finite graphs. -/
theorem exists_doubleStarPartition_of_avoidsMinimalDoubleStarClasses {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (h : AvoidsMinimalDoubleStarClasses X) :
    ∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.HasDoubleStarPartitionLE k p := by
  obtain ⟨n, hn⟩ := (avoidsMinimalDoubleStarClasses_iff_exists_isInducedSubgraphFree hX).mp h
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, 0, fun _ _ G hG ↦ absurd (hn G hG).1 (not_isInducedSubgraphFree_of_isEmpty G _)⟩
  · let T : Bool → Bool → SimpleGraph (Fin n × Option (Fin n))
      | false, false => starForest n n | true, false => starForestCenterClique n n
      | false, true => starForestLeafClique n n | true, true => starForestBipartiteComplCompl n n
    obtain ⟨k, hk⟩ :=
      PaperLib.SimpleGraph.exists_homogeneous_nLambda_nUpsilon_two_partition_of_templates
      (l := n) hn_pos T (by
        rintro ⟨⟩ ⟨⟩ u v
        · simp only [T, Bool.false_eq_true, false_and, or_self, or_false]
          exact ⟨fun h ↦ ⟨(starForest n n).ne_of_adj h, h⟩, And.right⟩
        all_goals simp [T])
      fun _ _ G hG ↦ let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hn G hG
        ⟨h₃, h₅, h₁, h₂, by rintro ⟨⟩ ⟨⟩ <;> exact ⟨‹_›, ‹_›⟩⟩
    exact ⟨k, 2 * n - 1, fun _ _ G hG ↦ let ⟨P, hd, hu, hci, hcr⟩ := hk G hG
      ⟨P, hd, hu, hci, fun i j hij ↦
        BipartiteGraph.isUnbalancedDoubleStarFree_iff.mpr (hcr i j hij)⟩⟩

/-- **Atminas's characterization of bounded chain partition number** (Atminas, *Discrete
Mathematics* 345 (2022), 113089, Theorem 1.2). -/
theorem exists_hasChainPartitionLE_iff_avoidsMinimalChainClasses {X : GraphClass}
    (hX : IsHereditaryGraphClass X) :
    (∃ k : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasChainPartitionLE k) ↔
      AvoidsMinimalChainClasses X :=
  ⟨fun h ↦ by_contra fun hn ↦ not_exists_hasChainPartitionLE_of_not_avoidsMinimalChainClasses hn h,
   exists_chainPartition_of_avoidsMinimalChainClasses hX⟩
/-- Contrapositive characterization of unbounded chain partition number on a hereditary class. -/
theorem unbounded_chainPartition_iff {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    (∀ k : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), X G ∧ ¬ G.HasChainPartitionLE k) ↔
      ¬ AvoidsMinimalChainClasses X := by
  have h := (exists_hasChainPartitionLE_iff_avoidsMinimalChainClasses hX).not
  push Not at h; simpa only [exists_prop] using h

/-- **Atminas's characterization of bounded double-star partition number** (Atminas, *Discrete
Mathematics* 345 (2022), 113089, Theorem 1.1). -/
theorem exists_hasDoubleStarPartitionLE_iff_avoidsMinimalDoubleStarClasses {X : GraphClass}
    (hX : IsHereditaryGraphClass X) :
    (∃ k p : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G →
      G.HasDoubleStarPartitionLE k p) ↔ AvoidsMinimalDoubleStarClasses X :=
  ⟨fun h ↦ by_contra fun hn ↦
      not_exists_hasDoubleStarPartitionLE_of_not_avoidsMinimalDoubleStarClasses hn h,
   exists_doubleStarPartition_of_avoidsMinimalDoubleStarClasses hX⟩
/-- Contrapositive characterization of unbounded double-star partition number on a hereditary
class. -/
theorem unbounded_doubleStarPartition_iff {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    (∀ k p : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      X G ∧ ¬ G.HasDoubleStarPartitionLE k p) ↔ ¬ AvoidsMinimalDoubleStarClasses X := by
  have h := (exists_hasDoubleStarPartitionLE_iff_avoidsMinimalDoubleStarClasses hX).not
  push Not at h; simpa only [exists_prop] using h

/-- Every hereditary graph class avoiding all six minimal chain-partition classes admits an
implicit representation. -/
theorem admitsImplicitRepresentation_of_avoidsMinimalChainClasses {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (h : AvoidsMinimalChainClasses X) :
    AdmitsImplicitRepresentation X :=
  let ⟨k, hk⟩ := exists_chainPartition_of_avoidsMinimalChainClasses hX h
  admitsImplicitRepresentation_of_finite_imp
    (admitsImplicitRepresentation_of_hasChainPartitionLE k) hk

/-- Every hereditary class of `(p K_2, C_6)`-free bipartite graphs admits an implicit
representation. -/
theorem admitsImplicitRepresentation_bipartite_matching_free_cycleSix_free (p : ℕ) :
    AdmitsImplicitRepresentation (fun ⦃_⦄ G ↦
      G.IsBipartite ∧ G.IsInducedSubgraphFree (starForest p 1) ∧
        G.IsInducedSubgraphFree (cycleGraph 6)) :=
  admitsImplicitRepresentation_of_avoidsMinimalChainClasses ((isHereditaryGraphClass_def _).mpr
    ⟨(isGraphClass_def _).mpr fun _ _ _ _ e ⟨⟨c⟩, hm, hc⟩ ↦
        ⟨⟨c.comp e.symm.toEmbedding.toHom⟩, (Iso.isInducedSubgraphFree_iff_left e _).mp hm,
          (Iso.isInducedSubgraphFree_iff_left e _).mp hc⟩,
      fun _ _ s ⟨⟨c⟩, hm, hc⟩ ↦ ⟨⟨c.comp (Embedding.induce s).toHom⟩, hm.induce s, hc.induce s⟩⟩)
    (avoidsMinimalChainClasses_of_bipartite_matching_free_cycleSix_free p fun _ _ _ h ↦ h)

end NecessityAndSufficiency
end SimpleGraph
