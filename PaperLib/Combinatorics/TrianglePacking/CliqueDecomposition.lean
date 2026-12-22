module

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Tactic.Linarith

/-!
# Edge-Disjoint Clique Decompositions, Turán Bounds, and Non-Augmentable Matchings

This module develops edge-disjoint clique decompositions of simple graphs, the
Győri--Kostochka--Chung weight `p(G)` and Erdős--Győri weight `p*(G)`, their exact duality with
the triangle packing number `t_e(G)` on `K₄`-free graphs, colorability-to-clique-freeness bounds,
the Mantel and `K₄`-free Turán edge inequalities, and the inductive edge bound along
non-augmentable matchings in triangle-free graphs.

## Main declarations

* **Edge-disjoint clique decompositions**:
  `SimpleGraph.IsEdgeDisjointCliqueDecomp`,
  `SimpleGraph.instDecidableIsEdgeDisjointCliqueDecomp`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_def`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_iff_mem_edgeFinset`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_bot_iff`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.isClique`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.two_le_card`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.card_inter_le_one`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.unique_mem_of_adj`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.card_edgeFinset_eq_sum_choose_two`,
  `SimpleGraph.singleEdgeCliqueDecomp`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp`,
  `SimpleGraph.card_singleEdgeCliqueDecomp`,
  `SimpleGraph.sum_card_singleEdgeCliqueDecomp`,
  `SimpleGraph.sum_card_sub_one_singleEdgeCliqueDecomp`.
* **Decomposition weights `p(G)` and `p*(G)`**:
  `SimpleGraph.edgeDisjointCliqueDecomps`,
  `SimpleGraph.mem_edgeDisjointCliqueDecomps_iff`,
  `SimpleGraph.edgeDisjointCliqueDecomps_nonempty`,
  `SimpleGraph.cliqueDecompWeightP`, `SimpleGraph.cliqueDecompWeightP_def`,
  `SimpleGraph.cliqueDecompWeightP_le_sum`, `SimpleGraph.exists_cliqueDecompWeightP_eq`,
  `SimpleGraph.cliqueDecompWeightPStar`, `SimpleGraph.cliqueDecompWeightPStar_def`,
  `SimpleGraph.cliqueDecompWeightPStar_le_sum`, `SimpleGraph.exists_cliqueDecompWeightPStar_eq`,
  `SimpleGraph.cliqueDecompWeightP_bot`, `SimpleGraph.cliqueDecompWeightPStar_bot`,
  `SimpleGraph.cliqueDecompWeightPStar_le_card_edgeFinset`,
  `SimpleGraph.cliqueDecompWeightP_le_two_mul_card_edgeFinset`,
  `SimpleGraph.cliqueDecompWeightPStar_le_cliqueDecompWeightP`.
* **`K₄`-free duality**:
  `SimpleGraph.extendTriangleFamily`,
  `SimpleGraph.isEdgeDisjointCliqueDecomp_extendTriangleFamily`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.isEdgeDisjointTriangleFamily_filter_three`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp.card_filter_three_le_maxEdgeDisjointTriangles`,
  `SimpleGraph.cliqueDecompWeightPStar_add_maxEdgeDisjointTriangles_of_cliqueFree_four`,
  `SimpleGraph.cliqueDecompWeightPStar_eq_of_cliqueFree_four`,
  `SimpleGraph.cliqueDecompWeightP_add_three_mul_maxEdgeDisjointTriangles_of_cliqueFree_four`,
  `SimpleGraph.cliqueDecompWeightP_eq_of_cliqueFree_four`,
  `SimpleGraph.cliqueDecompWeightPStar_le_turanNumber_two_iff_card_edgeFinset_le`,
  `SimpleGraph.cliqueDecompWeightPStar_le_turanNumber_two_iff_le_maxEdgeDisjointTriangles`.
* **Turán, Mantel, and non-augmentable matching bounds**:
  `SimpleGraph.four_mul_card_edgeFinset_le_sq_of_cliqueFree_three`,
  `SimpleGraph.three_mul_card_edgeFinset_le_sq_of_cliqueFree_four`,
  `SimpleGraph.card_edgeFinset_sub_div_four_le_div_twelve_of_cliqueFree_four`,
  `SimpleGraph.IsNonAugmentableMatching.card_edgeFinset_le_of_cliqueFree_three`,
  `SimpleGraph.IsNonAugmentableMatching.card_edgeFinset_le_mul_sub_of_cliqueFree_three`.
* **Non-vacuity and sharpness witnesses**:
  `SimpleGraph.cliqueDecomp_top_fin_three_witness`,
  `SimpleGraph.not_isEdgeDisjointCliqueDecomp_top_fin_three_empty_witness`,
  `SimpleGraph.cliqueDecomp_turanGraph_four_two_witness`,
  `SimpleGraph.cliqueDecomp_top_fin_four_sharpness_witness`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Edge-disjoint clique decompositions -/

section CliqueDecomp

/-- A finite family `C` of vertex sets is an *edge-disjoint clique decomposition* of `G` if every
member of `C` is a clique of `G` of cardinality at least `2`, any two distinct members share at
most one vertex, and every edge of `G` is contained in some member of `C`. -/
def IsEdgeDisjointCliqueDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : Finset (Finset V)) : Prop :=
  (∀ K ∈ C, G.IsClique (K : Set V) ∧ 2 ≤ K.card) ∧
    ((C : Set (Finset V)).Pairwise fun K₁ K₂ ↦ #(K₁ ∩ K₂) ≤ 1) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K

/-- Decidability instance for `SimpleGraph.IsEdgeDisjointCliqueDecomp`. -/
instance instDecidableIsEdgeDisjointCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Finset V)) :
    Decidable (G.IsEdgeDisjointCliqueDecomp C) := by
  have hd1 : Decidable (∀ K ∈ C, G.IsClique (K : Set V) ∧ 2 ≤ K.card) :=
    Finset.decidableDforallFinset
  have hd2 : Decidable ((C : Set (Finset V)).Pairwise fun K₁ K₂ ↦ #(K₁ ∩ K₂) ≤ 1) :=
    decidable_of_iff (∀ K₁ ∈ C, ∀ K₂ ∈ C, K₁ ≠ K₂ → #(K₁ ∩ K₂) ≤ 1) Iff.rfl
  have hd3 : Decidable (∀ ⦃u v : V⦄, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K) :=
    decidable_of_iff (∀ u : V, ∀ v : V, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K)
      ⟨fun h {u v} huv ↦ h u v huv, fun h u v huv ↦ h huv⟩
  exact @instDecidableAnd _ _ hd1 (@instDecidableAnd _ _ hd2 hd3)

/-- Unfolding lemma for `SimpleGraph.IsEdgeDisjointCliqueDecomp`. -/
theorem isEdgeDisjointCliqueDecomp_def {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset (Finset V)} :
    G.IsEdgeDisjointCliqueDecomp C ↔
      (∀ K ∈ C, G.IsClique (K : Set V) ∧ 2 ≤ K.card) ∧
      ((C : Set (Finset V)).Pairwise fun K₁ K₂ ↦ #(K₁ ∩ K₂) ≤ 1) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → ∃ K ∈ C, u ∈ K ∧ v ∈ K :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsEdgeDisjointCliqueDecomp` expressing edge coverage via
membership in `G.edgeFinset` and `K.sym2`. -/
theorem isEdgeDisjointCliqueDecomp_iff_mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)} :
    G.IsEdgeDisjointCliqueDecomp C ↔
      (∀ K ∈ C, G.IsClique (K : Set V) ∧ 2 ≤ K.card) ∧
      ((C : Set (Finset V)).Pairwise fun K₁ K₂ ↦ #(K₁ ∩ K₂) ≤ 1) ∧
      ∀ e ∈ G.edgeFinset, ∃ K ∈ C, e ∈ K.sym2 := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h {u v} huv ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
    obtain ⟨K, hKC, hu, hv⟩ := h (mem_edgeFinset.mp he)
    exact ⟨K, hKC, Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩⟩
  · obtain ⟨K, hKC, he⟩ := h s(u, v) (mem_edgeFinset.mpr huv)
    exact ⟨K, hKC, Finset.mk_mem_sym2_iff.mp he⟩

/-- The empty family is the unique edge-disjoint clique decomposition of the edgeless graph `⊥`. -/
@[simp, grind =]
theorem isEdgeDisjointCliqueDecomp_bot_iff {V : Type*} [DecidableEq V] {C : Finset (Finset V)} :
    (⊥ : SimpleGraph V).IsEdgeDisjointCliqueDecomp C ↔ C = ∅ := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun ⟨hcl, _, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_, ?_⟩
  · have h2 : 2 ≤ K.card := (hcl K hK).2
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    exact (hcl K hK).1 hu hv hne
  · rintro rfl
    exact ⟨fun _ h ↦ by simp at h, by simp, fun {_ _} h ↦ by simp at h⟩

/-- Every member of an edge-disjoint clique decomposition of `G` is a clique of `G`. -/
theorem IsEdgeDisjointCliqueDecomp.isClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C) {K : Finset V} (hK : K ∈ C) :
    G.IsClique (K : Set V) :=
  (hC.1 K hK).1

/-- Every member of an edge-disjoint clique decomposition has at least `2` vertices. -/
theorem IsEdgeDisjointCliqueDecomp.two_le_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C) {K : Finset V} (hK : K ∈ C) :
    2 ≤ K.card :=
  (hC.1 K hK).2

/-- Any two distinct cliques in an edge-disjoint clique decomposition share at most one vertex. -/
theorem IsEdgeDisjointCliqueDecomp.card_inter_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C)
    {K₁ K₂ : Finset V} (h₁ : K₁ ∈ C) (h₂ : K₂ ∈ C) (hne : K₁ ≠ K₂) :
    #(K₁ ∩ K₂) ≤ 1 :=
  hC.2.1 h₁ h₂ hne

private lemma pair_subset_inter_of_mem_sym2 {V : Type*} [DecidableEq V] {u v : V}
    {K₁ K₂ : Finset V} (hu₁ : u ∈ K₁) (hv₁ : v ∈ K₁) (hu₂ : u ∈ K₂) (hv₂ : v ∈ K₂) :
    ({u, v} : Finset V) ⊆ K₁ ∩ K₂ := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
  · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩

/-- Every edge `G.Adj u v` belongs to a unique clique in an edge-disjoint clique decomposition. -/
theorem IsEdgeDisjointCliqueDecomp.unique_mem_of_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C)
    {u v : V} (huv : G.Adj u v) :
    ∃! K, K ∈ C ∧ u ∈ K ∧ v ∈ K := by
  obtain ⟨K, hKC, hu, hv⟩ := hC.2.2 huv
  refine ⟨K, ⟨hKC, hu, hv⟩, fun K' ⟨hK'C, hu', hv'⟩ ↦ ?_⟩
  by_contra hne
  have hle := hC.card_inter_le_one hK'C hKC hne
  have h2 : 2 ≤ #(K' ∩ K) := (Finset.card_pair huv.ne).symm ▸
    Finset.card_le_card (pair_subset_inter_of_mem_sym2 hu' hv' hu hv)
  omega

private lemma card_filter_edgeFinset_mem_sym2_of_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} (hK : G.IsClique (K : Set V)) :
    #{e ∈ G.edgeFinset | e ∈ K.sym2} = K.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 K]
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    obtain ⟨heG, heK⟩ := Finset.mem_filter.mp he
    refine Finset.mem_powersetCard.mpr ⟨fun w hw ↦ ?_, G.card_toFinset_mem_edgeFinset ⟨e, heG⟩⟩
    exact (Finset.mem_sym2_iff.mp heK) w (Sym2.mem_toFinset.mp hw)
  · intro e₁ _ e₂ _ hEq
    ext w; rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq]
  · intro s hs
    obtain ⟨hsK, hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    have hu : u ∈ K := hsK (Finset.mem_insert_self u {v})
    have hv : v ∈ K := hsK (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    refine ⟨s(u, v), Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr (hK hu hv huv), Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩⟩,
      Sym2.toFinset_mk_eq⟩

/-- Edge-counting identity for an edge-disjoint clique decomposition: `#G.edgeFinset` equals the
sum of `K.card.choose 2` over all cliques `K ∈ C`. -/
theorem IsEdgeDisjointCliqueDecomp.card_edgeFinset_eq_sum_choose_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)}
    (hC : G.IsEdgeDisjointCliqueDecomp C) :
    #G.edgeFinset = ∑ K ∈ C, K.card.choose 2 := by
  have hunion : G.edgeFinset = C.biUnion fun K ↦ G.edgeFinset.filter (· ∈ K.sym2) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    obtain ⟨K, hKC, heK⟩ := (isEdgeDisjointCliqueDecomp_iff_mem_edgeFinset.mp hC).2.2 e he
    exact ⟨K, hKC, he, heK⟩
  have hdisj : (C : Set (Finset V)).PairwiseDisjoint fun K ↦ G.edgeFinset.filter (· ∈ K.sym2) := by
    intro K₁ h₁ K₂ h₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heG, heK₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, heK₂⟩ := Finset.mem_filter.mp he₂
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp heG
    obtain ⟨hu₁, hv₁⟩ := Finset.mk_mem_sym2_iff.mp heK₁
    obtain ⟨hu₂, hv₂⟩ := Finset.mk_mem_sym2_iff.mp heK₂
    have hle := hC.card_inter_le_one h₁ h₂ hne
    have h2 : 2 ≤ #(K₁ ∩ K₂) := (Finset.card_pair huv.ne).symm ▸
      Finset.card_le_card (pair_subset_inter_of_mem_sym2 hu₁ hv₁ hu₂ hv₂)
    omega
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun K hK ↦
    card_filter_edgeFinset_mem_sym2_of_isClique (hC.isClique hK)

/-- The canonical single-edge clique decomposition of a finite simple graph `G`, viewing each
edge `{u, v} ∈ G.edgeFinset` as a `2`-clique. -/
def singleEdgeCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  G.edgeFinset.image Sym2.toFinset

/-- Unfolding lemma for `SimpleGraph.singleEdgeCliqueDecomp`. -/
theorem singleEdgeCliqueDecomp_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.singleEdgeCliqueDecomp = G.edgeFinset.image Sym2.toFinset :=
  rfl

/-- Membership characterization for `SimpleGraph.singleEdgeCliqueDecomp`. -/
@[simp, grind =]
theorem mem_singleEdgeCliqueDecomp_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} :
    K ∈ G.singleEdgeCliqueDecomp ↔ ∃ e ∈ G.edgeFinset, e.toFinset = K :=
  Finset.mem_image

private lemma sym2_toFinset_injective {V : Type*} [DecidableEq V] :
    Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := fun e₁ e₂ hEq ↦ by
  ext w; rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq]

/-- The single-edge family `G.singleEdgeCliqueDecomp` is an edge-disjoint clique decomposition of
every finite simple graph `G`. -/
theorem isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeDisjointCliqueDecomp G.singleEdgeCliqueDecomp := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun K hK ↦ ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp hK
    refine ⟨?_, (G.card_toFinset_mem_edgeFinset ⟨e, he⟩).ge⟩
    induction e using Sym2.ind with | _ u v =>
    rw [Sym2.toFinset_mk_eq, Finset.coe_insert, Finset.coe_singleton, isClique_pair]
    exact fun _ ↦ mem_edgeFinset.mp he
  · obtain ⟨e₁, he₁, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp h₁
    obtain ⟨e₂, he₂, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp h₂
    have hcard₁ : #e₁.toFinset = 2 := G.card_toFinset_mem_edgeFinset ⟨e₁, he₁⟩
    have hcard₂ : #e₂.toFinset = 2 := G.card_toFinset_mem_edgeFinset ⟨e₂, he₂⟩
    by_contra! hgt
    have hsub₁ : e₁.toFinset ∩ e₂.toFinset = e₁.toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hne (Finset.eq_of_subset_of_card_le (hsub₁ ▸ Finset.inter_subset_right) (by omega))
  · refine ⟨s(u, v).toFinset, mem_singleEdgeCliqueDecomp_iff.mpr
      ⟨s(u, v), mem_edgeFinset.mpr huv, rfl⟩, ?_, ?_⟩
    · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)
    · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)

/-- The cardinality of `G.singleEdgeCliqueDecomp` equals `#G.edgeFinset`. -/
theorem card_singleEdgeCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #G.singleEdgeCliqueDecomp = #G.edgeFinset :=
  Finset.card_image_of_injective G.edgeFinset sym2_toFinset_injective

/-- Summing `K.card` over `G.singleEdgeCliqueDecomp` yields `2 * #G.edgeFinset`. -/
theorem sum_card_singleEdgeCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ K ∈ G.singleEdgeCliqueDecomp, K.card = 2 * #G.edgeFinset := by
  have hterm : ∀ K ∈ G.singleEdgeCliqueDecomp, K.card = 2 := fun K hK ↦ by
    obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp hK
    exact G.card_toFinset_mem_edgeFinset ⟨e, he⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_singleEdgeCliqueDecomp,
    mul_comm]

/-- Summing `K.card - 1` over `G.singleEdgeCliqueDecomp` yields `#G.edgeFinset`. -/
theorem sum_card_sub_one_singleEdgeCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ K ∈ G.singleEdgeCliqueDecomp, (K.card - 1) = #G.edgeFinset := by
  have hterm : ∀ K ∈ G.singleEdgeCliqueDecomp, K.card - 1 = 1 := fun K hK ↦ by
    obtain ⟨e, he, rfl⟩ := mem_singleEdgeCliqueDecomp_iff.mp hK
    rw [G.card_toFinset_mem_edgeFinset ⟨e, he⟩]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
    card_singleEdgeCliqueDecomp]

end CliqueDecomp

/-! ### Clique-decomposition weights `p(G)` and `p*(G)` -/

section Weights

/-- The finset of all edge-disjoint clique decompositions of a finite simple graph `G`. -/
def edgeDisjointCliqueDecomps {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset (Finset V)) :=
  (Finset.univ : Finset (Finset V)).powerset.filter (G.IsEdgeDisjointCliqueDecomp ·)

/-- Membership in `G.edgeDisjointCliqueDecomps` characterizes edge-disjoint clique
decompositions of `G`. -/
@[simp, grind =]
theorem mem_edgeDisjointCliqueDecomps_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)} :
    C ∈ G.edgeDisjointCliqueDecomps ↔ G.IsEdgeDisjointCliqueDecomp C := by
  simp [edgeDisjointCliqueDecomps]

/-- Every finite simple graph admits at least one edge-disjoint clique decomposition (namely
`G.singleEdgeCliqueDecomp`). -/
theorem edgeDisjointCliqueDecomps_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeDisjointCliqueDecomps.Nonempty :=
  ⟨G.singleEdgeCliqueDecomp,
    G.mem_edgeDisjointCliqueDecomps_iff.mpr G.isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp⟩

/-- The Győri--Kostochka--Chung clique-decomposition weight `p(G)`: the minimum of
`∑ K ∈ C, K.card` over all edge-disjoint clique decompositions `C` of `G`. -/
def cliqueDecompWeightP {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  (G.edgeDisjointCliqueDecomps.image fun C ↦ ∑ K ∈ C, K.card).min'
    (G.edgeDisjointCliqueDecomps_nonempty.image _)

/-- Unfolding lemma for `SimpleGraph.cliqueDecompWeightP`. -/
theorem cliqueDecompWeightP_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.cliqueDecompWeightP =
      (G.edgeDisjointCliqueDecomps.image fun C ↦ ∑ K ∈ C, K.card).min'
        (G.edgeDisjointCliqueDecomps_nonempty.image _) :=
  rfl

/-- `G.cliqueDecompWeightP` is at most `∑ K ∈ C, K.card` for any edge-disjoint clique
decomposition `C` of `G`. -/
theorem cliqueDecompWeightP_le_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C) :
    G.cliqueDecompWeightP ≤ ∑ K ∈ C, K.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (G.mem_edgeDisjointCliqueDecomps_iff.mpr hC))

/-- There exists an edge-disjoint clique decomposition of `G` attaining `G.cliqueDecompWeightP`. -/
theorem exists_cliqueDecompWeightP_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ C : Finset (Finset V),
      G.IsEdgeDisjointCliqueDecomp C ∧ ∑ K ∈ C, K.card = G.cliqueDecompWeightP := by
  have hmem := Finset.min'_mem (G.edgeDisjointCliqueDecomps.image fun C ↦ ∑ K ∈ C, K.card)
    (G.edgeDisjointCliqueDecomps_nonempty.image _)
  obtain ⟨C, hCmem, hCeq⟩ := Finset.mem_image.mp hmem
  exact ⟨C, G.mem_edgeDisjointCliqueDecomps_iff.mp hCmem, hCeq⟩

/-- The Erdős--Győri clique-decomposition weight `p*(G)`: the minimum of
`∑ K ∈ C, (K.card - 1)` over all edge-disjoint clique decompositions `C` of `G`. -/
def cliqueDecompWeightPStar {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  (G.edgeDisjointCliqueDecomps.image fun C ↦ ∑ K ∈ C, (K.card - 1)).min'
    (G.edgeDisjointCliqueDecomps_nonempty.image _)

/-- Unfolding lemma for `SimpleGraph.cliqueDecompWeightPStar`. -/
theorem cliqueDecompWeightPStar_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.cliqueDecompWeightPStar =
      (G.edgeDisjointCliqueDecomps.image fun C ↦ ∑ K ∈ C, (K.card - 1)).min'
        (G.edgeDisjointCliqueDecomps_nonempty.image _) :=
  rfl

/-- `G.cliqueDecompWeightPStar` is at most `∑ K ∈ C, (K.card - 1)` for any edge-disjoint clique
decomposition `C` of `G`. -/
theorem cliqueDecompWeightPStar_le_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C) :
    G.cliqueDecompWeightPStar ≤ ∑ K ∈ C, (K.card - 1) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (G.mem_edgeDisjointCliqueDecomps_iff.mpr hC))

/-- There exists an edge-disjoint clique decomposition of `G` attaining
`G.cliqueDecompWeightPStar`. -/
theorem exists_cliqueDecompWeightPStar_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ C : Finset (Finset V),
      G.IsEdgeDisjointCliqueDecomp C ∧ ∑ K ∈ C, (K.card - 1) = G.cliqueDecompWeightPStar := by
  have hmem := Finset.min'_mem (G.edgeDisjointCliqueDecomps.image fun C ↦ ∑ K ∈ C, (K.card - 1))
    (G.edgeDisjointCliqueDecomps_nonempty.image _)
  obtain ⟨C, hCmem, hCeq⟩ := Finset.mem_image.mp hmem
  exact ⟨C, G.mem_edgeDisjointCliqueDecomps_iff.mp hCmem, hCeq⟩

/-- The edgeless graph has clique-decomposition weight `p(⊥) = 0`. -/
@[simp, grind =]
theorem cliqueDecompWeightP_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).cliqueDecompWeightP = 0 :=
  Nat.le_zero.mp (by
    simpa using cliqueDecompWeightP_le_sum (isEdgeDisjointCliqueDecomp_bot_iff.mpr rfl))

/-- The edgeless graph has Erdős--Győri weight `p*(⊥) = 0`. -/
@[simp, grind =]
theorem cliqueDecompWeightPStar_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).cliqueDecompWeightPStar = 0 :=
  Nat.le_zero.mp (by
    simpa using cliqueDecompWeightPStar_le_sum (isEdgeDisjointCliqueDecomp_bot_iff.mpr rfl))

/-- Every finite simple graph satisfies `p*(G) ≤ #G.edgeFinset`. -/
theorem cliqueDecompWeightPStar_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueDecompWeightPStar ≤ #G.edgeFinset :=
  (cliqueDecompWeightPStar_le_sum G.isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp).trans_eq
    G.sum_card_sub_one_singleEdgeCliqueDecomp

/-- Every finite simple graph satisfies `p(G) ≤ 2 * #G.edgeFinset`. -/
theorem cliqueDecompWeightP_le_two_mul_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueDecompWeightP ≤ 2 * #G.edgeFinset :=
  (cliqueDecompWeightP_le_sum G.isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp).trans_eq
    G.sum_card_singleEdgeCliqueDecomp

/-- Every finite simple graph satisfies `p*(G) ≤ p(G)`. -/
theorem cliqueDecompWeightPStar_le_cliqueDecompWeightP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueDecompWeightPStar ≤ G.cliqueDecompWeightP := by
  obtain ⟨C, hC, hCeq⟩ := G.exists_cliqueDecompWeightP_eq
  calc G.cliqueDecompWeightPStar
      ≤ ∑ K ∈ C, (K.card - 1) := cliqueDecompWeightPStar_le_sum hC
    _ ≤ ∑ K ∈ C, K.card := Finset.sum_le_sum fun K _ ↦ Nat.sub_le _ _
    _ = G.cliqueDecompWeightP := hCeq

end Weights

/-! ### `K₄`-free clique-decomposition duality -/

section K4FreeDuality

/-- Extending a family `𝒯` of vertex sets in `G` by adding each edge of `G` not covered by any
member of `𝒯` as a `2`-element vertex set. -/
def extendTriangleFamily {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (𝒯 : Finset (Finset V)) : Finset (Finset V) :=
  𝒯 ∪ (G.edgeFinset.filter fun e ↦ ∀ T ∈ 𝒯, e ∉ T.sym2).image Sym2.toFinset

/-- Unfolding lemma for `SimpleGraph.extendTriangleFamily`. -/
theorem extendTriangleFamily_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (𝒯 : Finset (Finset V)) :
    G.extendTriangleFamily 𝒯 =
      𝒯 ∪ (G.edgeFinset.filter fun e ↦ ∀ T ∈ 𝒯, e ∉ T.sym2).image Sym2.toFinset :=
  rfl

/-- Extending any edge-disjoint triangle family `𝒯` in `G` by all uncovered edges yields an
edge-disjoint clique decomposition of `G`. -/
theorem isEdgeDisjointCliqueDecomp_extendTriangleFamily {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) :
    G.IsEdgeDisjointCliqueDecomp (G.extendTriangleFamily 𝒯) := by
  let U : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ T ∈ 𝒯, e ∉ T.sym2
  have hmemU : ∀ K ∈ U.image Sym2.toFinset, ∃ e ∈ U, e.toFinset = K := fun _ h ↦
    Finset.mem_image.mp h
  rw [extendTriangleFamily_def, isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun K hK ↦ ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
  · rcases Finset.mem_union.mp hK with hK𝒯 | hKU
    · have h3 := h𝒯.isNClique hK𝒯
      have hcard : K.card = 3 := h3.card_eq
      exact ⟨h3.isClique, by omega⟩
    · obtain ⟨e, heU, rfl⟩ := hmemU K hKU
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp heU).1
      refine ⟨?_, (G.card_toFinset_mem_edgeFinset ⟨e, heG⟩).ge⟩
      induction e using Sym2.ind with | _ u v =>
      rw [Sym2.toFinset_mk_eq, Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      exact fun _ ↦ mem_edgeFinset.mp heG
  · rcases Finset.mem_union.mp h₁ with h₁𝒯 | h₁U <;> rcases Finset.mem_union.mp h₂ with h₂𝒯 | h₂U
    · exact h𝒯.card_inter_le_one h₁𝒯 h₂𝒯 hne
    · obtain ⟨e, heU, rfl⟩ := hmemU K₂ h₂U
      have heNot : e ∉ K₁.sym2 := (Finset.mem_filter.mp heU).2 K₁ h₁𝒯
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp heU).1
      have hcard : #e.toFinset = 2 := G.card_toFinset_mem_edgeFinset ⟨e, heG⟩
      by_contra! hgt
      have hsub : K₁ ∩ e.toFinset = e.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact heNot (Finset.mem_sym2_iff.mpr fun w hw ↦
        (Finset.mem_inter.mp (hsub.symm ▸ Sym2.mem_toFinset.mpr hw)).1)
    · obtain ⟨e, heU, rfl⟩ := hmemU K₁ h₁U
      have heNot : e ∉ K₂.sym2 := (Finset.mem_filter.mp heU).2 K₂ h₂𝒯
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp heU).1
      have hcard : #e.toFinset = 2 := G.card_toFinset_mem_edgeFinset ⟨e, heG⟩
      by_contra! hgt
      have hsub : e.toFinset ∩ K₂ = e.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact heNot (Finset.mem_sym2_iff.mpr fun w hw ↦
        (Finset.mem_inter.mp (hsub.symm ▸ Sym2.mem_toFinset.mpr hw)).2)
    · obtain ⟨e₁, he₁U, rfl⟩ := hmemU K₁ h₁U
      obtain ⟨e₂, he₂U, rfl⟩ := hmemU K₂ h₂U
      have hcard₁ : #e₁.toFinset = 2 :=
        G.card_toFinset_mem_edgeFinset ⟨e₁, (Finset.mem_filter.mp he₁U).1⟩
      have hcard₂ : #e₂.toFinset = 2 :=
        G.card_toFinset_mem_edgeFinset ⟨e₂, (Finset.mem_filter.mp he₂U).1⟩
      by_contra! hgt
      have hsub₁ : e₁.toFinset ∩ e₂.toFinset = e₁.toFinset :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact hne (Finset.eq_of_subset_of_card_le (hsub₁ ▸ Finset.inter_subset_right) (by omega))
  · by_cases hcov : ∃ T ∈ 𝒯, s(u, v) ∈ T.sym2
    · obtain ⟨T, hT𝒯, hTe⟩ := hcov
      exact ⟨T, Finset.mem_union_left _ hT𝒯, Finset.mk_mem_sym2_iff.mp hTe⟩
    · push Not at hcov
      refine ⟨s(u, v).toFinset, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr huv, hcov⟩)), ?_, ?_⟩
      · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)
      · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)

/-- The `3`-cliques in any edge-disjoint clique decomposition of `G` form an edge-disjoint
triangle family in `G`. -/
theorem IsEdgeDisjointCliqueDecomp.isEdgeDisjointTriangleFamily_filter_three {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {C : Finset (Finset V)}
    (hC : G.IsEdgeDisjointCliqueDecomp C) :
    G.IsEdgeDisjointTriangleFamily (C.filter fun K ↦ K.card = 3) := by
  rw [isEdgeDisjointTriangleFamily_def]
  refine ⟨fun K hK ↦ ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_⟩
  · obtain ⟨hKC, hcard⟩ := Finset.mem_filter.mp hK
    exact ⟨hC.isClique hKC, hcard⟩
  · exact hC.card_inter_le_one (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne

/-- The number of `3`-cliques in any edge-disjoint clique decomposition of `G` is at most the
triangle packing number `G.maxEdgeDisjointTriangles`. -/
theorem IsEdgeDisjointCliqueDecomp.card_filter_three_le_maxEdgeDisjointTriangles {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)}
    (hC : G.IsEdgeDisjointCliqueDecomp C) :
    #(C.filter fun K ↦ K.card = 3) ≤ G.maxEdgeDisjointTriangles :=
  hC.isEdgeDisjointTriangleFamily_filter_three.card_le_maxEdgeDisjointTriangles

private lemma IsEdgeDisjointCliqueDecomp.sum_weights_of_card_two_or_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)}
    (hC : G.IsEdgeDisjointCliqueDecomp C) (hC23 : ∀ K ∈ C, K.card = 2 ∨ K.card = 3) :
    (∑ K ∈ C, (K.card - 1)) + #(C.filter fun K ↦ K.card = 3) = #G.edgeFinset ∧
      (∑ K ∈ C, K.card) + 3 * #(C.filter fun K ↦ K.card = 3) = 2 * #G.edgeFinset := by
  have hedge := hC.card_edgeFinset_eq_sum_choose_two
  have h3 : #(C.filter fun K ↦ K.card = 3) = ∑ K ∈ C, if K.card = 3 then 1 else 0 := by
    rw [Finset.card_filter]
  have h1 : (∑ K ∈ C, (K.card - 1)) + ∑ K ∈ C, (if K.card = 3 then 1 else 0) =
      ∑ K ∈ C, K.card.choose 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rcases hC23 K hK with hc | hc <;> simp [hc]
  have h2 : (∑ K ∈ C, K.card) + 3 * ∑ K ∈ C, (if K.card = 3 then 1 else 0) =
      2 * ∑ K ∈ C, K.card.choose 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rcases hC23 K hK with hc | hc <;> simp [hc]
  exact ⟨by rw [h3, h1, hedge], by rw [h3, h2, hedge]⟩

private lemma IsEdgeDisjointCliqueDecomp.sum_weights_of_cliqueFree_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Finset V)}
    (hC : G.IsEdgeDisjointCliqueDecomp C) (hfree : G.CliqueFree 4) :
    (∑ K ∈ C, (K.card - 1)) + #(C.filter fun K ↦ K.card = 3) = #G.edgeFinset ∧
      (∑ K ∈ C, K.card) + 3 * #(C.filter fun K ↦ K.card = 3) = 2 * #G.edgeFinset := by
  refine hC.sum_weights_of_card_two_or_three fun K hK ↦ ?_
  have hge : 2 ≤ K.card := hC.two_le_card hK
  have hlt : K.card < 4 := by
    by_contra! h4
    obtain ⟨s, hsK, hscard⟩ := Finset.exists_subset_card_eq h4
    exact hfree s ⟨(hC.isClique hK).subset hsK, hscard⟩
  omega

private lemma extendTriangleFamily_weights {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 : Finset (Finset V)}
    (h𝒯 : G.IsEdgeDisjointTriangleFamily 𝒯) :
    (∑ K ∈ G.extendTriangleFamily 𝒯, (K.card - 1)) + #𝒯 = #G.edgeFinset ∧
      (∑ K ∈ G.extendTriangleFamily 𝒯, K.card) + 3 * #𝒯 = 2 * #G.edgeFinset := by
  have hC := isEdgeDisjointCliqueDecomp_extendTriangleFamily h𝒯
  have hC23 : ∀ K ∈ G.extendTriangleFamily 𝒯, K.card = 2 ∨ K.card = 3 := fun K hK ↦ by
    rcases Finset.mem_union.mp hK with hK𝒯 | hKU
    · exact Or.inr (h𝒯.isNClique hK𝒯).card_eq
    · obtain ⟨e, heU, rfl⟩ := Finset.mem_image.mp hKU
      exact Or.inl (G.card_toFinset_mem_edgeFinset ⟨e, (Finset.mem_filter.mp heU).1⟩)
  have hfilt : (G.extendTriangleFamily 𝒯).filter (fun K ↦ K.card = 3) = 𝒯 := by
    ext K
    simp only [extendTriangleFamily_def, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hKU, h3⟩ ↦ ?_, fun hK𝒯 ↦ ⟨Or.inl hK𝒯, (h𝒯.isNClique hK𝒯).card_eq⟩⟩
    rcases hKU with hK𝒯 | hKe
    · exact hK𝒯
    · obtain ⟨e, heU, rfl⟩ := Finset.mem_image.mp hKe
      have h2 : #e.toFinset = 2 :=
        G.card_toFinset_mem_edgeFinset ⟨e, (Finset.mem_filter.mp heU).1⟩
      omega
  simpa only [hfilt] using hC.sum_weights_of_card_two_or_three hC23

/-- **`K₄`-free clique-decomposition duality for `p*(G)`**: in any finite `K₄`-free graph `G`,
`p*(G) + t_e(G) = #G.edgeFinset`. -/
theorem cliqueDecompWeightPStar_add_maxEdgeDisjointTriangles_of_cliqueFree_four {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.CliqueFree 4) :
    G.cliqueDecompWeightPStar + G.maxEdgeDisjointTriangles = #G.edgeFinset := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    have hle := cliqueDecompWeightPStar_le_sum (isEdgeDisjointCliqueDecomp_extendTriangleFamily h𝒯)
    have hsum := (extendTriangleFamily_weights h𝒯).1
    omega
  · obtain ⟨C, hC, hCeq⟩ := G.exists_cliqueDecompWeightPStar_eq
    have hsum := (hC.sum_weights_of_cliqueFree_four hfree).1
    have hle := hC.card_filter_three_le_maxEdgeDisjointTriangles
    omega

/-- Subtraction form of `K₄`-free duality for `p*(G)`:
`p*(G) = #G.edgeFinset - G.maxEdgeDisjointTriangles`. -/
theorem cliqueDecompWeightPStar_eq_of_cliqueFree_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4) :
    G.cliqueDecompWeightPStar = #G.edgeFinset - G.maxEdgeDisjointTriangles :=
  Nat.eq_sub_of_add_eq (cliqueDecompWeightPStar_add_maxEdgeDisjointTriangles_of_cliqueFree_four
    hfree)

/-- Subtraction-free `K₄`-free duality for `p(G)`:
`p(G) + 3 * t_e(G) = 2 * #G.edgeFinset`. -/
theorem cliqueDecompWeightP_add_three_mul_maxEdgeDisjointTriangles_of_cliqueFree_four {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.CliqueFree 4) :
    G.cliqueDecompWeightP + 3 * G.maxEdgeDisjointTriangles = 2 * #G.edgeFinset := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒯, h𝒯, hcard⟩ := G.exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    have hle := cliqueDecompWeightP_le_sum (isEdgeDisjointCliqueDecomp_extendTriangleFamily h𝒯)
    have hsum := (extendTriangleFamily_weights h𝒯).2
    omega
  · obtain ⟨C, hC, hCeq⟩ := G.exists_cliqueDecompWeightP_eq
    have hsum := (hC.sum_weights_of_cliqueFree_four hfree).2
    have hle := hC.card_filter_three_le_maxEdgeDisjointTriangles
    omega

/-- **`K₄`-free clique-decomposition duality for `p(G)`**: in any finite `K₄`-free graph `G`,
`p(G) = 2 * #G.edgeFinset - 3 * G.maxEdgeDisjointTriangles`. -/
theorem cliqueDecompWeightP_eq_of_cliqueFree_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4) :
    G.cliqueDecompWeightP = 2 * #G.edgeFinset - 3 * G.maxEdgeDisjointTriangles :=
  Nat.eq_sub_of_add_eq
    (cliqueDecompWeightP_add_three_mul_maxEdgeDisjointTriangles_of_cliqueFree_four hfree)

/-- For a finite `K₄`-free graph `G`, `p*(G) ≤ turanNumber (Fintype.card V) 2` holds iff
`#G.edgeFinset ≤ turanNumber (Fintype.card V) 2 + G.maxEdgeDisjointTriangles`. -/
theorem cliqueDecompWeightPStar_le_turanNumber_two_iff_card_edgeFinset_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4) :
    G.cliqueDecompWeightPStar ≤ turanNumber (Fintype.card V) 2 ↔
      #G.edgeFinset ≤ turanNumber (Fintype.card V) 2 + G.maxEdgeDisjointTriangles := by
  have h := cliqueDecompWeightPStar_add_maxEdgeDisjointTriangles_of_cliqueFree_four hfree
  omega

/-- For a finite `K₄`-free graph `G` with `#G.edgeFinset = turanNumber (Fintype.card V) 2 + m`,
`p*(G) ≤ turanNumber (Fintype.card V) 2` holds iff `m ≤ G.maxEdgeDisjointTriangles`. -/
theorem cliqueDecompWeightPStar_le_turanNumber_two_iff_le_maxEdgeDisjointTriangles {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4)
    {m : ℕ} (he : #G.edgeFinset = turanNumber (Fintype.card V) 2 + m) :
    G.cliqueDecompWeightPStar ≤ turanNumber (Fintype.card V) 2 ↔
      m ≤ G.maxEdgeDisjointTriangles := by
  rw [cliqueDecompWeightPStar_le_turanNumber_two_iff_card_edgeFinset_le hfree, he]
  omega

end K4FreeDuality

/-! ### Mantel and Turán edge bounds -/

section TuranBounds

/-- **Mantel's theorem** (multiplicative form): every finite triangle-free graph satisfies
`4 * #G.edgeFinset ≤ Fintype.card V ^ 2`. -/
theorem four_mul_card_edgeFinset_le_sq_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 3) :
    4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  have h1 : #G.edgeFinset ≤ turanNumber (Fintype.card V) 2 := hfree.card_edgeFinset_le
  have h2 : 2 * 2 * turanNumber (Fintype.card V) 2 ≤ (2 - 1) * Fintype.card V ^ 2 :=
    mul_turanNumber_le
  omega

/-- **Turán's `K₄`-free edge bound**: every finite `K₄`-free graph satisfies
`3 * #G.edgeFinset ≤ Fintype.card V ^ 2`. -/
theorem three_mul_card_edgeFinset_le_sq_of_cliqueFree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : G.CliqueFree 4) :
    3 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  have h1 : #G.edgeFinset ≤ turanNumber (Fintype.card V) 3 := hfree.card_edgeFinset_le
  have h2 : 2 * 3 * turanNumber (Fintype.card V) 3 ≤ (3 - 1) * Fintype.card V ^ 2 :=
    mul_turanNumber_le
  omega

/-- Excess edge bound above `n² / 4` for `K₄`-free graphs over any ordered field `𝕜`:
`#G.edgeFinset - (Fintype.card V)² / 4 ≤ (Fintype.card V)² / 12`. -/
theorem card_edgeFinset_sub_div_four_le_div_twelve_of_cliqueFree_four {V 𝕜 : Type*} [Fintype V]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.CliqueFree 4) :
    (#G.edgeFinset : 𝕜) - (Fintype.card V : 𝕜) ^ 2 / 4 ≤ (Fintype.card V : 𝕜) ^ 2 / 12 := by
  have hnat : (3 * #G.edgeFinset : ℕ) ≤ Fintype.card V ^ 2 :=
    three_mul_card_edgeFinset_le_sq_of_cliqueFree_four hfree
  have hcast : (3 : 𝕜) * (#G.edgeFinset : 𝕜) ≤ (Fintype.card V : 𝕜) ^ 2 := by
    exact_mod_cast hnat
  linarith

end TuranBounds

/-! ### Non-augmentable matching edge bound in triangle-free graphs -/

section NonAugmentableMatchingBound

private lemma card_edgeFinset_le_of_isNonAugmentableMatching_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {M : Subgraph G} [Fintype M.edgeSet],
      G.IsNonAugmentableMatching M → G.CliqueFree 3 → #M.edgeSet.toFinset = k →
      #G.edgeFinset ≤ (#(G.unmatchedVertices M) + k) * k
  | 0, V, _, G, _, M, _, hM, _, hk => by
    have hempty : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have hM0 : M.edgeSet.toFinset = ∅ := Finset.card_eq_zero.mp hk
      have hnot_sup : ∀ w : V, w ∉ M.support := fun w hw ↦ by
        obtain ⟨x, hwx⟩ := (Subgraph.mem_support M).mp hw
        have hmem : s(w, x) ∈ M.edgeSet.toFinset := Set.mem_toFinset.mpr hwx
        rw [hM0] at hmem
        exact Finset.notMem_empty _ hmem
      exact hM.not_adj (hnot_sup u) (hnot_sup v) (mem_edgeFinset.mp he)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  | k + 1, V, _, G, _, M, _, hM, hfree, hk => by
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #M.edgeSet.toFinset)
    induction e using Sym2.ind with | _ u v =>
    have huvM : M.Adj u v := Set.mem_toFinset.mp he
    have huvG : G.Adj u v := M.adj_sub huvM
    let S : Set V := ({u, v}ᶜ : Set V)
    let G' : SimpleGraph S := G.induce S
    let M' : Subgraph G' := {
      verts := {x : S | (x : V) ∈ M.verts}
      Adj := fun x y ↦ M.Adj x.val y.val
      adj_sub := fun h ↦ M.adj_sub h
      edge_vert := fun h ↦ M.edge_vert h
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
    have hM'_match : M'.IsMatching := by
      intro x hx
      obtain ⟨w, hxw, huniq⟩ := hM.isMatching hx
      have hwS : w ∈ S := by
        intro hwuv
        rcases hwuv with rfl | rfl
        · exact x.property (Or.inr (hM.isMatching.eq_of_adj_right hxw huvM.symm))
        · exact x.property (Or.inl (hM.isMatching.eq_of_adj_right hxw huvM))
      exact ⟨⟨w, hwS⟩, hxw, fun y hy ↦ Subtype.ext (huniq y.val hy)⟩
    have hM'_sup : ∀ x : S, x ∈ M'.support ↔ (x : V) ∈ M.support := fun x ↦ by
      rw [hM'_match.support_eq_verts, hM.isMatching.support_eq_verts]; rfl
    have hM'_na : G'.IsNonAugmentableMatching M' := by
      rw [isNonAugmentableMatching_def]
      refine ⟨hM'_match, fun {x y} hx hy hadj ↦ ?_⟩
      exact hM.not_adj (fun h ↦ hx ((hM'_sup x).mpr h)) (fun h ↦ hy ((hM'_sup y).mpr h)) hadj
    have hfree' : G'.CliqueFree 3 := by
      intro t ht
      refine hfree (t.map (Function.Embedding.subtype _)) ⟨?_, by rw [Finset.card_map, ht.card_eq]⟩
      intro a ha b hb hab
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact ht.isClique hx hy (fun h ↦ hab (congrArg Subtype.val h))
    have hunm : #(G'.unmatchedVertices M') = #(G.unmatchedVertices M) := by
      refine Finset.card_bij (fun x _ ↦ (x : V)) ?_ ?_ ?_
      · intro x hx
        rw [mem_unmatchedVertices_iff] at hx ⊢
        exact fun h ↦ hx ((hM'_sup x).mpr h)
      · intro x _ y _ hEq; exact Subtype.ext hEq
      · intro w hw
        have hwn : w ∉ M.support := mem_unmatchedVertices_iff.mp hw
        have hwS : w ∈ S := fun hwuv ↦ by
          rcases hwuv with rfl | rfl
          · exact hwn ⟨v, huvM⟩
          · exact hwn ⟨u, huvM.symm⟩
        exact ⟨⟨w, hwS⟩, mem_unmatchedVertices_iff.mpr fun h ↦ hwn ((hM'_sup ⟨w, hwS⟩).mp h), rfl⟩
    have hM'_card : #M'.edgeSet.toFinset = k := by
      have hbij : #M'.edgeSet.toFinset = #(M.edgeSet.toFinset.erase s(u, v)) := by
        refine Finset.card_bij (fun e' _ ↦ Sym2.map Subtype.val e') ?_ ?_ ?_
        · intro e' he'
          induction e' using Sym2.ind with | _ x y =>
          have hxy : M.Adj x.val y.val := Set.mem_toFinset.mp he'
          refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Set.mem_toFinset.mpr hxy⟩
          rw [Sym2.map_mk, Sym2.eq_iff] at hEq
          rcases hEq with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact x.property (Or.inl hx)
          · exact x.property (Or.inr hx)
        · intro e₁ _ e₂ _ hEq
          exact Sym2.map.injective Subtype.val_injective hEq
        · intro e₀ he₀
          induction e₀ using Sym2.ind with | _ a b =>
          obtain ⟨hne, he₀M⟩ := Finset.mem_erase.mp he₀
          have habM : M.Adj a b := Set.mem_toFinset.mp he₀M
          have haS : a ∈ S := fun hauv ↦ by
            rcases hauv with rfl | rfl
            · exact hne (by rw [hM.isMatching.eq_of_adj_left habM huvM])
            · exact hne (by rw [hM.isMatching.eq_of_adj_left habM huvM.symm, Sym2.eq_swap])
          have hbS : b ∈ S := fun hbuv ↦ by
            rcases hbuv with rfl | rfl
            · exact hne (by rw [hM.isMatching.eq_of_adj_right habM huvM.symm, Sym2.eq_swap])
            · exact hne (by rw [hM.isMatching.eq_of_adj_right habM huvM])
          exact ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), Set.mem_toFinset.mpr habM, rfl⟩
      rw [hbij, Finset.card_erase_of_mem he, hk]
      omega
    have hIH := card_edgeFinset_le_of_isNonAugmentableMatching_aux k hM'_na hfree' hM'_card
    have hstep := card_edgeFinset_le_card_sub_one_add_induce_sdiff_of_cliqueFree_three hfree huvG
    have hverts := hM.isMatching.card_unmatchedVertices_add_two_mul_card_edgeSet
    have hstep' : #G.edgeFinset ≤ (Fintype.card V - 1) + #G'.edgeFinset := by
      convert hstep using 2
    rw [hunm] at hIH
    rw [hk] at hverts
    have h1 : 1 ≤ Fintype.card V := by omega
    have halg : Fintype.card V - 1 + (#(G.unmatchedVertices M) + k) * k =
        (#(G.unmatchedVertices M) + (k + 1)) * (k + 1) := by
      zify [h1]
      have hvertsZ : (#(G.unmatchedVertices M) : ℤ) + 2 * (k + 1) = (Fintype.card V : ℤ) := by
        exact_mod_cast hverts
      nlinarith
    omega

/-- **Non-augmentable matching edge bound in triangle-free graphs**: if `G` is triangle-free and
`M` is a non-augmentable matching in `G`, then
`#G.edgeFinset ≤ (#(G.unmatchedVertices M) + #M.edgeSet.toFinset) * #M.edgeSet.toFinset`. -/
theorem IsNonAugmentableMatching.card_edgeFinset_le_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Subgraph G} [Fintype M.edgeSet]
    (hM : G.IsNonAugmentableMatching M) (hfree : G.CliqueFree 3) :
    #G.edgeFinset ≤ (#(G.unmatchedVertices M) + #M.edgeSet.toFinset) * #M.edgeSet.toFinset :=
  card_edgeFinset_le_of_isNonAugmentableMatching_aux #M.edgeSet.toFinset hM hfree rfl

/-- Product form of the non-augmentable matching edge bound in triangle-free graphs: setting
`r = #(G.unmatchedVertices M) + #M.edgeSet.toFinset`, one has
`#G.edgeFinset ≤ r * (Fintype.card V - r)`. -/
theorem IsNonAugmentableMatching.card_edgeFinset_le_mul_sub_of_cliqueFree_three {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : Subgraph G} [Fintype M.edgeSet]
    (hM : G.IsNonAugmentableMatching M) (hfree : G.CliqueFree 3) :
    #G.edgeFinset ≤
      (#(G.unmatchedVertices M) + #M.edgeSet.toFinset) *
        (Fintype.card V - (#(G.unmatchedVertices M) + #M.edgeSet.toFinset)) := by
  have hverts := hM.isMatching.card_unmatchedVertices_add_two_mul_card_edgeSet
  have hsub : Fintype.card V - (#(G.unmatchedVertices M) + #M.edgeSet.toFinset) =
      #M.edgeSet.toFinset := by omega
  rw [hsub]
  exact hM.card_edgeFinset_le_of_cliqueFree_three hfree

end NonAugmentableMatchingBound

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isEdgeDisjointCliqueDecomp_top_singleton_univ {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeDisjointCliqueDecomp {(Finset.univ : Finset (Fin n))} := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun K hK ↦ ?_, by simp, fun {u v} _ ↦
    ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ u, Finset.mem_univ v⟩⟩
  rw [Finset.mem_singleton.mp hK]
  exact ⟨IsClique.top _, by simpa using hn⟩

/-- Positive duality witness on `K₃` (`Fin 3`): `K₃` is `K₄`-free, `{Finset.univ}` is an
edge-disjoint clique decomposition, and `t_e(K₃) = 1`, `p*(K₃) = 2`, `p(K₃) = 3`,
`p*(K₃) + t_e(K₃) = e(K₃) = 3`. -/
theorem cliqueDecomp_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 ∧
      (⊤ : SimpleGraph (Fin 3)).IsEdgeDisjointCliqueDecomp {(Finset.univ : Finset (Fin 3))} ∧
      (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).cliqueDecompWeightPStar = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).cliqueDecompWeightP = 3 ∧
      #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
  have hfree : (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 := cliqueFree_of_card_lt (by decide)
  have hedge : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hdecomp := isEdgeDisjointCliqueDecomp_top_singleton_univ (n := 3) (by decide)
  have hte_ge : 1 ≤ (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles := by
    have hfam :
        (⊤ : SimpleGraph (Fin 3)).IsEdgeDisjointTriangleFamily {(Finset.univ : Finset (Fin 3))} :=
      (isEdgeDisjointTriangleFamily_singleton_iff _ _).mpr ⟨IsClique.top _, Finset.card_fin 3⟩
    simpa using hfam.card_le_maxEdgeDisjointTriangles
  have hte_le : 3 * (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles ≤ 3 :=
    hedge ▸ three_mul_maxEdgeDisjointTriangles_le_card_edgeFinset _
  have hte : (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles = 1 := by omega
  have hpStar := cliqueDecompWeightPStar_add_maxEdgeDisjointTriangles_of_cliqueFree_four hfree
  have hp := cliqueDecompWeightP_add_three_mul_maxEdgeDisjointTriangles_of_cliqueFree_four hfree
  exact ⟨hfree, hdecomp, hte, by omega, by omega, hedge⟩

/-- Negative predicate witness on `K₃` (`Fin 3`): the empty family fails edge coverage and is not
an edge-disjoint clique decomposition of `⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isEdgeDisjointCliqueDecomp_top_fin_three_empty_witness :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsEdgeDisjointCliqueDecomp ∅ := by
  intro h
  obtain ⟨K, hK, _, _⟩ := h.2.2 (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  exact Finset.notMem_empty K hK

/-- Positive Turán-extremal witness on `C₄ = turanGraph 4 2` (`Fin 4`): `turanGraph 4 2` is
triangle-free (hence `K₄`-free) and satisfies `p*(C₄) = turanNumber 4 2 = 4`. -/
theorem cliqueDecomp_turanGraph_four_two_witness :
    (turanGraph 4 2).CliqueFree 3 ∧
      (turanGraph 4 2).cliqueDecompWeightPStar = turanNumber 4 2 ∧
      turanNumber 4 2 = 4 := by
  have hfree3 : (turanGraph 4 2).CliqueFree 3 := turanGraph_cliqueFree (by decide)
  have hfree4 : (turanGraph 4 2).CliqueFree 4 := hfree3.mono (by decide)
  have hte : (turanGraph 4 2).maxEdgeDisjointTriangles = 0 :=
    (maxEdgeDisjointTriangles_eq_zero_iff _).mpr hfree3
  have hdual := cliqueDecompWeightPStar_add_maxEdgeDisjointTriangles_of_cliqueFree_four hfree4
  have ht42 : turanNumber 4 2 = 4 := by rw [turanNumber_two]; decide
  refine ⟨hfree3, ?_, ht42⟩
  change (turanGraph 4 2).cliqueDecompWeightPStar = #(turanGraph 4 2).edgeFinset
  omega

/-- Negative sharpness witness for `K₄`-free duality on `K₄` (`Fin 4`): `CliqueFree 4` fails,
`t_e(K₄) = 1`, `p*(K₄) ≤ 3`, `#(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6`, and
`p*(K₄) + t_e(K₄) < #E(K₄)`. -/
theorem cliqueDecomp_top_fin_four_sharpness_witness :
    ¬ (⊤ : SimpleGraph (Fin 4)).CliqueFree 4 ∧
      (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles = 1 ∧
      (⊤ : SimpleGraph (Fin 4)).cliqueDecompWeightPStar ≤ 3 ∧
      #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 ∧
      (⊤ : SimpleGraph (Fin 4)).cliqueDecompWeightPStar +
        (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles <
          #(⊤ : SimpleGraph (Fin 4)).edgeFinset := by
  have hnotfree : ¬ (⊤ : SimpleGraph (Fin 4)).CliqueFree 4 := fun hfree ↦
    hfree Finset.univ ⟨IsClique.top _, Finset.card_fin 4⟩
  have hedge : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hpStar_le : (⊤ : SimpleGraph (Fin 4)).cliqueDecompWeightPStar ≤ 3 := by
    simpa using cliqueDecompWeightPStar_le_sum
      (isEdgeDisjointCliqueDecomp_top_singleton_univ (n := 4) (by decide))
  have hte_ge : 1 ≤ (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles := by
    have hfam : (⊤ : SimpleGraph (Fin 4)).IsEdgeDisjointTriangleFamily
        {({0, 1, 2} : Finset (Fin 4))} :=
      (isEdgeDisjointTriangleFamily_singleton_iff _ _).mpr ⟨IsClique.top _, by decide⟩
    simpa using hfam.card_le_maxEdgeDisjointTriangles
  have hte_le : (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles ≤ 1 := by
    obtain ⟨𝒯, h𝒯, hcard⟩ :=
      (⊤ : SimpleGraph (Fin 4)).exists_isEdgeDisjointTriangleFamily_card_eq_maxEdgeDisjointTriangles
    rw [← hcard]
    refine Finset.card_le_one.mpr fun s hs t ht ↦ ?_
    by_contra hne
    have hs3 : s.card = 3 := (h𝒯.isNClique hs).card_eq
    have ht3 : t.card = 3 := (h𝒯.isNClique ht).card_eq
    have hunion : #(s ∪ t) ≤ 4 := by simpa using Finset.card_le_univ (s ∪ t)
    have hiu := Finset.card_union_add_card_inter s t
    have hle := h𝒯.card_inter_le_one hs ht hne
    omega
  have hte : (⊤ : SimpleGraph (Fin 4)).maxEdgeDisjointTriangles = 1 := by omega
  exact ⟨hnotfree, hte, hpStar_le, hedge, by omega⟩

end Witnesses

end SimpleGraph
