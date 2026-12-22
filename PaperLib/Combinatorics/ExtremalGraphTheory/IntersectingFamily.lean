module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.InformationTheory.Entropy.Polymatroid
import Mathlib.Combinatorics.SetFamily.Intersecting

/-!
# `H`-Intersecting Graph Families, Star-Forests, and Triangle-Intersecting Bounds

Extremal theory of `H`-intersecting families of simple graphs, the `{K_3, P_4}` forbidden-subgraph
characterization of star-forests, the Chung–Graham–Frankl–Shearer entropic upper bound for
triangle-intersecting families, and the six-vertex Christofides host construction with its
associated extremal conjectures.

## Main declarations
- `SimpleGraph.IsSubgraphIntersecting`, `SimpleGraph.hostSupergraphFamily`,
  `SimpleGraph.card_hostSupergraphFamily`, `SimpleGraph.card_hostSupergraphFamily_real`,
  `SimpleGraph.exists_isSubgraphIntersecting_card_eq_two_pow_sub`,
  `SimpleGraph.card_hostSupergraphFamily_top_div_two_pow`.
- `SimpleGraph.IsStarForest`, `SimpleGraph.isStarForest_iff_free_top_fin_three_and_pathGraph_four`,
  `SimpleGraph.card_le_of_isSubgraphIntersecting_top_fin_three`,
  `SimpleGraph.card_le_quarter_two_pow_of_isSubgraphIntersecting_top_fin_three`.
- `SimpleGraph.christofidesHostGraph`, `SimpleGraph.christofidesHostFamily`,
  `SimpleGraph.SimonovitsSosPathFourConjecture`,
  `SimpleGraph.PathFourIntersectingOptimalityConjecture`,
  `SimpleGraph.AlonSpencerIntersectingConjecture`.

## References
- F. R. K. Chung, R. L. Graham, P. Frankl, and J. B. Shearer, *J. Combin. Theory Ser. A* **43**
  (1986), no. 1, 23–37; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley,
  2016; D. Christofides, *Intersecting families of graphs*, 2012.
* Paul Hamrick, Gary Hu, *Lower Bounds on Intersection Families for Certain Graphs*,
  arXiv:2510.18064 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. `H`-Intersecting Graph Families -/
section SubgraphIntersecting

/-- A family `ℱ : Set (SimpleGraph V)` of simple graphs on `V` is `H`-*intersecting* if for all
`F₁, F₂ ∈ ℱ`, the edge-intersection graph `F₁ ⊓ F₂` contains a copy of `H` (`H ⊑ F₁ ⊓ F₂`). -/
def IsSubgraphIntersecting {W V : Type*} (H : SimpleGraph W) (ℱ : Set (SimpleGraph V)) : Prop :=
  ∀ ⦃F₁ : SimpleGraph V⦄, F₁ ∈ ℱ → ∀ ⦃F₂ : SimpleGraph V⦄, F₂ ∈ ℱ → H ⊑ F₁ ⊓ F₂

/-- Definitional unfolding of `SimpleGraph.IsSubgraphIntersecting`. -/
lemma isSubgraphIntersecting_def {W V : Type*} (H : SimpleGraph W) (ℱ : Set (SimpleGraph V)) :
    H.IsSubgraphIntersecting ℱ =
      (∀ ⦃F₁ : SimpleGraph V⦄, F₁ ∈ ℱ → ∀ ⦃F₂ : SimpleGraph V⦄, F₂ ∈ ℱ → H ⊑ F₁ ⊓ F₂) := by rfl

/-- Logical characterization of `SimpleGraph.IsSubgraphIntersecting`. -/
@[grind =] theorem isSubgraphIntersecting_iff {W V : Type*} {H : SimpleGraph W}
    {ℱ : Set (SimpleGraph V)} : H.IsSubgraphIntersecting ℱ ↔
      ∀ ⦃F₁ : SimpleGraph V⦄, F₁ ∈ ℱ → ∀ ⦃F₂ : SimpleGraph V⦄, F₂ ∈ ℱ → H ⊑ F₁ ⊓ F₂ := by rfl

/-- The empty family of graphs is vacuously `H`-intersecting. -/
@[simp] theorem isSubgraphIntersecting_empty {W V : Type*} (H : SimpleGraph W) :
    H.IsSubgraphIntersecting (∅ : Set (SimpleGraph V)) := fun _ h ↦ False.elim h

/-- A singleton family `{G}` is `H`-intersecting if and only if `H ⊑ G`. -/
@[simp, grind =] theorem isSubgraphIntersecting_singleton {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} : H.IsSubgraphIntersecting ({G} : Set (SimpleGraph V)) ↔ H ⊑ G := by
  simp [IsSubgraphIntersecting]

/-- Subsets of an `H`-intersecting graph family are `H`-intersecting. -/
theorem IsSubgraphIntersecting.mono {W V : Type*} {H : SimpleGraph W} {ℱ₁ ℱ₂ : Set (SimpleGraph V)}
    (hsub : ℱ₁ ⊆ ℱ₂) (h₂ : H.IsSubgraphIntersecting ℱ₂) : H.IsSubgraphIntersecting ℱ₁ :=
  fun _ hA _ hB ↦ h₂ (hsub hA) (hsub hB)

/-- If `H₁ ⊑ H₂`, every `H₂`-intersecting graph family is also `H₁`-intersecting. -/
theorem IsSubgraphIntersecting.of_isContained_left {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {ℱ : Set (SimpleGraph V)} (hH : H₁ ⊑ H₂)
    (hℱ : H₂.IsSubgraphIntersecting ℱ) : H₁.IsSubgraphIntersecting ℱ :=
  fun _ hA _ hB ↦ hH.trans (hℱ hA hB)

/-- Every member `F` of an `H`-intersecting graph family contains a copy of `H`. -/
theorem IsSubgraphIntersecting.isContained_of_mem {W V : Type*} {H : SimpleGraph W}
    {ℱ : Set (SimpleGraph V)} {F : SimpleGraph V} (hℱ : H.IsSubgraphIntersecting ℱ) (hF : F ∈ ℱ) :
    H ⊑ F := by simpa using hℱ hF hF

/-- Isomorphic pattern graphs define the same `H`-intersecting graph families. -/
theorem Iso.isSubgraphIntersecting_iff {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {ℱ : Set (SimpleGraph V)} (e : H₁ ≃g H₂) :
    H₁.IsSubgraphIntersecting ℱ ↔ H₂.IsSubgraphIntersecting ℱ :=
  ⟨.of_isContained_left ⟨e.symm.toCopy⟩, .of_isContained_left ⟨e.toCopy⟩⟩

private def equivSimpleGraphInfIso {V₁ V₂ : Type*} (σ : V₁ ≃ V₂) (F₁ F₂ : SimpleGraph V₁) :
    F₁ ⊓ F₂ ≃g Equiv.simpleGraph σ F₁ ⊓ Equiv.simpleGraph σ F₂ :=
  { toEquiv := σ, map_rel_iff' := by simp [Equiv.simpleGraph] }

/-- Relabeling vertices along `σ : V₁ ≃ V₂` preserves and reflects `H`-intersection. -/
theorem isSubgraphIntersecting_image_equiv_iff {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {ℱ : Set (SimpleGraph V₁)} (σ : V₁ ≃ V₂) :
    H.IsSubgraphIntersecting (Equiv.simpleGraph σ '' ℱ) ↔ H.IsSubgraphIntersecting ℱ := by
  refine ⟨fun h F₁ h₁ F₂ h₂ ↦ (isContained_congr_right (equivSimpleGraphInfIso σ F₁ F₂)).mpr
    (h (Set.mem_image_of_mem _ h₁) (Set.mem_image_of_mem _ h₂)), ?_⟩
  rintro h _ ⟨F₁, h₁, rfl⟩ _ ⟨F₂, h₂, rfl⟩
  exact (isContained_congr_right (equivSimpleGraphInfIso σ F₁ F₂)).mp (h h₁ h₂)

/-- If `¬ H ⊑ (⊤ : SimpleGraph V)`, every `H`-intersecting family on `V` is empty. -/
theorem IsSubgraphIntersecting.eq_empty_of_not_isContained_top {W V : Type*} {H : SimpleGraph W}
    {ℱ : Set (SimpleGraph V)} (htop : ¬ H ⊑ (⊤ : SimpleGraph V))
    (hℱ : H.IsSubgraphIntersecting ℱ) : ℱ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hF ↦ htop ((hℱ.isContained_of_mem hF).mono_right le_top)

end SubgraphIntersecting

/-! ### 2. Host-Graph Supergraph Extension & Trivial Baseline Construction -/

section HostSupergraphFamily

/-- Given `G : SimpleGraph U`, `ι : U ↪ V`, and `𝒢 : Finset (SimpleGraph U)`, the family of all
graphs `F : SimpleGraph V` satisfying `F ⊓ G.map ι = F₀.map ι` for some `F₀ ∈ 𝒢`. -/
noncomputable def hostSupergraphFamily {U V : Type*} [Fintype V] (G : SimpleGraph U) (ι : U ↪ V)
    (𝒢 : Finset (SimpleGraph U)) : Finset (SimpleGraph V) := by
  classical exact Finset.univ.filter fun F : SimpleGraph V ↦ ∃ F₀ ∈ 𝒢, F ⊓ G.map ι = F₀.map ι

/-- Definitional unfolding of `SimpleGraph.hostSupergraphFamily`. -/
lemma hostSupergraphFamily_def {U V : Type*} [Fintype V] (G : SimpleGraph U) (ι : U ↪ V)
    (𝒢 : Finset (SimpleGraph U)) : hostSupergraphFamily G ι 𝒢 =
      by classical exact Finset.univ.filter fun F : SimpleGraph V ↦
        ∃ F₀ ∈ 𝒢, F ⊓ G.map ι = F₀.map ι := by rfl

/-- Membership characterization for `SimpleGraph.hostSupergraphFamily`. -/
@[simp, grind =] theorem mem_hostSupergraphFamily {U V : Type*} [Fintype V] {G : SimpleGraph U}
    {ι : U ↪ V} {𝒢 : Finset (SimpleGraph U)} {F : SimpleGraph V} :
    F ∈ hostSupergraphFamily G ι 𝒢 ↔ ∃ F₀ ∈ 𝒢, F ⊓ G.map ι = F₀.map ι := by
  classical simp [hostSupergraphFamily_def]

/-- When `𝒢` consists of subgraphs of `G` and is upward closed in `G`, membership in
`hostSupergraphFamily G ι 𝒢` is equivalent to containing `F₀.map ι` for some `F₀ ∈ 𝒢`. -/
theorem mem_hostSupergraphFamily_iff_exists_map_le {U V : Type*} [Fintype V] {G : SimpleGraph U}
    {ι : U ↪ V} {𝒢 : Finset (SimpleGraph U)} {F : SimpleGraph V}
    (hsub : ∀ ⦃A⦄, A ∈ 𝒢 → A ≤ G) (hup : ∀ ⦃A B⦄, A ∈ 𝒢 → A ≤ B → B ≤ G → B ∈ 𝒢) :
    F ∈ hostSupergraphFamily G ι 𝒢 ↔ ∃ F₀ ∈ 𝒢, F₀.map ι ≤ F := by
  rw [mem_hostSupergraphFamily]
  refine ⟨fun ⟨F₀, hF₀, hEq⟩ ↦ ⟨F₀, hF₀, hEq ▸ inf_le_left⟩, fun ⟨F₀, hF₀, hle⟩ ↦ ?_⟩
  refine ⟨F.comap ι ⊓ G, hup hF₀ (le_inf (map_le_iff_le_comap.mp hle) (hsub hF₀)) inf_le_right, ?_⟩
  ext x y; simp only [inf_adj, map_adj, comap_adj]
  constructor
  · rintro ⟨hF, u, v, hG, rfl, rfl⟩; exact ⟨u, v, ⟨hF, hG⟩, rfl, rfl⟩
  · rintro ⟨u, v, ⟨hF, hG⟩, rfl, rfl⟩; exact ⟨hF, u, v, hG, rfl, rfl⟩

/-- Extending an `H`-intersecting family `𝒢` along `(G, ι)` preserves `H`-intersection. -/
theorem IsSubgraphIntersecting.hostSupergraphFamily {W U V : Type*} [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph U} {ι : U ↪ V} {𝒢 : Finset (SimpleGraph U)}
    (h𝒢 : H.IsSubgraphIntersecting (𝒢 : Set (SimpleGraph U))) :
    H.IsSubgraphIntersecting (SimpleGraph.hostSupergraphFamily G ι 𝒢 : Set (SimpleGraph V)) := by
  intro F₁ h₁ F₂ h₂
  obtain ⟨A₁, hA₁, hEq₁⟩ := mem_hostSupergraphFamily.mp (mem_coe.mp h₁)
  obtain ⟨A₂, hA₂, hEq₂⟩ := mem_hostSupergraphFamily.mp (mem_coe.mp h₂)
  have hEmb : A₁ ⊓ A₂ ⊑ (A₁ ⊓ A₂).map ι := ⟨(Embedding.map ι (A₁ ⊓ A₂)).toCopy⟩
  have hMapLe : (A₁ ⊓ A₂).map ι ≤ F₁ ⊓ F₂ :=
    (le_inf (map_monotone ι inf_le_left) (map_monotone ι inf_le_right)).trans
      (by rw [← hEq₁, ← hEq₂]; exact inf_le_inf inf_le_left inf_le_left)
  exact (h𝒢 hA₁ hA₂).trans (hEmb.mono_right hMapLe)

private lemma card_edgeFinset_map_eq {U V : Type*} (G : SimpleGraph U) [Fintype G.edgeSet]
    {ι : U ↪ V} [Fintype (G.map ι).edgeSet] : #(G.map ι).edgeFinset = #G.edgeFinset := by
  rw [← Finset.card_map ι.sym2Map]; congr 1; ext e; simp [edgeSet_map]

/-- If every graph in `𝒢` is a subgraph of `G`, the extension `hostSupergraphFamily G ι 𝒢` has
cardinality `#𝒢 * 2 ^ ((Fintype.card V).choose 2 - #G.edgeFinset)`. -/
theorem card_hostSupergraphFamily {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} [DecidableRel G.Adj] {ι : U ↪ V} {𝒢 : Finset (SimpleGraph U)}
    (hsub : ∀ ⦃F₀⦄, F₀ ∈ 𝒢 → F₀ ≤ G) :
    #(hostSupergraphFamily G ι 𝒢) = #𝒢 * 2 ^ ((Fintype.card V).choose 2 - #G.edgeFinset) := by
  classical
  let E_G : Finset (Sym2 V) := (G.map ι).edgeFinset
  let E_compl : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset \ E_G
  have hCompl_card : #E_compl = (Fintype.card V).choose 2 - #G.edgeFinset := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (edgeFinset_mono le_top),
      card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_map_eq G]
  have hInf : ∀ {F₀ : SimpleGraph U} {S : Finset (Sym2 V)}, F₀ ∈ 𝒢 → S ⊆ E_compl →
      (F₀.map ι ⊔ fromEdgeSet (S : Set (Sym2 V))) ⊓ G.map ι = F₀.map ι := by
    intro F₀ S hF₀ hS
    have hDisj : fromEdgeSet (S : Set (Sym2 V)) ⊓ G.map ι = ⊥ := by
      rw [← edgeSet_inj]; ext e
      simp only [edgeSet_inf, edgeSet_fromEdgeSet, edgeSet_bot, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun ⟨heS, _⟩ heG ↦ (Finset.mem_sdiff.mp (hS heS)).2 (mem_edgeFinset.mpr heG)
    rw [inf_sup_right, inf_eq_left.mpr (map_monotone ι (hsub hF₀)), hDisj, sup_bot_eq]
  rw [← hCompl_card, ← Finset.card_powerset, ← Finset.card_product]; symm
  refine Finset.card_bij (fun p _ ↦ p.1.map ι ⊔ fromEdgeSet (p.2 : Set (Sym2 V))) ?_ ?_ ?_
  · rintro ⟨F₀, S⟩ hp; rw [Finset.mem_product, Finset.mem_powerset] at hp
    exact mem_hostSupergraphFamily.mpr ⟨F₀, hp.1, hInf hp.1 hp.2⟩
  · rintro ⟨F₁, S₁⟩ hp₁ ⟨F₂, S₂⟩ hp₂ hEq
    rw [Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
    have hF12 : F₁ = F₂ := map_injective ι (by rw [← hInf hp₁.1 hp₁.2, hEq, hInf hp₂.1 hp₂.2])
    subst hF12
    have hSdiff : ∀ {S : Finset (Sym2 V)}, S ⊆ E_compl →
        ((F₁.map ι ⊔ fromEdgeSet (S : Set (Sym2 V))).edgeSet \ (G.map ι).edgeSet) =
          (S : Set (Sym2 V)) := by
      intro S hS; ext e
      simp only [edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_union, mem_coe]
      have hSubG := edgeSet_mono (map_monotone ι (hsub hp₁.1))
      refine ⟨fun h ↦ h.1.elim (fun heF ↦ False.elim (h.2 (hSubG heF))) And.left, fun heS ↦ ?_⟩
      have heC := Finset.mem_sdiff.mp (hS heS)
      exact ⟨Or.inr ⟨heS, not_isDiag_of_mem_edgeFinset heC.1⟩,
        fun heG ↦ heC.2 (mem_edgeFinset.mpr heG)⟩
    exact Prod.ext rfl (Finset.coe_inj.mp (by rw [← hSdiff hp₁.2, hEq, hSdiff hp₂.2]))
  · intro F hF; obtain ⟨F₀, hF₀, hFG⟩ := mem_hostSupergraphFamily.mp hF
    refine ⟨(F₀, F.edgeFinset \ E_G), Finset.mem_product.mpr ⟨hF₀, Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (edgeFinset_mono le_top) Finset.Subset.rfl)⟩, ?_⟩
    rw [← edgeSet_inj]; ext e
    simp only [edgeSet_sup, edgeSet_fromEdgeSet, Finset.coe_sdiff, coe_edgeFinset, E_G, ← hFG,
      edgeSet_inf, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    refine ⟨fun h ↦ h.elim And.left (And.left ∘ And.left), fun heF ↦ ?_⟩
    exact if heG : e ∈ (G.map ι).edgeSet then Or.inl ⟨heF, heG⟩
      else Or.inr ⟨⟨heF, heG⟩, not_isDiag_of_mem_edgeSet F heF⟩

/-- Real-valued cardinality identity for `SimpleGraph.hostSupergraphFamily`. -/
theorem card_hostSupergraphFamily_real {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} [DecidableRel G.Adj] {ι : U ↪ V} {𝒢 : Finset (SimpleGraph U)}
    (hsub : ∀ ⦃F₀⦄, F₀ ∈ 𝒢 → F₀ ≤ G) :
    (#(hostSupergraphFamily G ι 𝒢) : ℝ) =
      (#𝒢 : ℝ) / 2 ^ #G.edgeFinset * 2 ^ (Fintype.card V).choose 2 := by
  have hle : #G.edgeFinset ≤ (Fintype.card V).choose 2 := by
    classical
    exact (card_edgeFinset_map_eq (ι := ι) G).symm.trans_le card_edgeFinset_le_card_choose_two
  rw [card_hostSupergraphFamily hsub, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ ((Fintype.card V).choose 2 - #G.edgeFinset) * (2 : ℝ) ^ #G.edgeFinset =
      (2 : ℝ) ^ (Fintype.card V).choose 2 := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, hpow]

/-- Baseline lower-bound construction: whenever `ι : W ↪ V` embeds `W` into `V`, there exists an
`H`-intersecting family on `V` of cardinality `2 ^ ((Fintype.card V).choose 2 - #H.edgeFinset)`. -/
theorem exists_isSubgraphIntersecting_card_eq_two_pow_sub {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) [DecidableRel H.Adj] (ι : W ↪ V) :
    ∃ ℱ : Finset (SimpleGraph V), H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph V)) ∧
      #ℱ = 2 ^ ((Fintype.card V).choose 2 - #H.edgeFinset) := by
  classical
  refine ⟨hostSupergraphFamily H ι {H}, IsSubgraphIntersecting.hostSupergraphFamily ?_, ?_⟩
  · rw [coe_singleton, isSubgraphIntersecting_singleton]; exact .rfl
  · simpa using card_hostSupergraphFamily (G := H) (ι := ι) (𝒢 := {H})
      (fun _ hA ↦ (Finset.mem_singleton.mp hA).le)

/-- Density invariance when `G = ⊤`: extending `𝒢 : Finset (SimpleGraph U)` along `ι : U ↪ V`
preserves normalized edge-cube density `#𝒢 / 2 ^ (Fintype.card U).choose 2`. -/
theorem card_hostSupergraphFamily_top_div_two_pow {U V : Type*} [Fintype U] [Fintype V]
    (ι : U ↪ V) (𝒢 : Finset (SimpleGraph U)) :
    (#(hostSupergraphFamily (⊤ : SimpleGraph U) ι 𝒢) : ℝ) / 2 ^ (Fintype.card V).choose 2 =
      (#𝒢 : ℝ) / 2 ^ (Fintype.card U).choose 2 := by
  classical
  rw [card_hostSupergraphFamily_real (G := (⊤ : SimpleGraph U)) (ι := ι) (𝒢 := 𝒢)
      (fun _ _ ↦ le_top),
    card_edgeFinset_top_eq_card_choose_two, mul_div_cancel_right₀ _ (by positivity)]

end HostSupergraphFamily

/-! ### 3. Star-Forests (`IsStarForest`) & Forbidden-Subgraph Characterization -/

section StarForest

/-- A simple graph `G` is a *star-forest* if every connected component `C` of `G` induces a star
graph `starGraph r` centered at some vertex `r : C`. -/
def IsStarForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ∃ r : C, C.toSimpleGraph = starGraph r

/-- Definitional unfolding of `SimpleGraph.IsStarForest`. -/
lemma isStarForest_def {V : Type*} (G : SimpleGraph V) :
    G.IsStarForest = (∀ C : G.ConnectedComponent, ∃ r : C, C.toSimpleGraph = starGraph r) := by rfl

/-- Logical characterization of `SimpleGraph.IsStarForest`. -/
@[grind =] theorem isStarForest_iff {V : Type*} {G : SimpleGraph V} :
    G.IsStarForest ↔ ∀ C : G.ConnectedComponent, ∃ r : C, C.toSimpleGraph = starGraph r := by rfl

private lemma bot_reachable_eq {V : Type*} {u v : V} (h : (⊥ : SimpleGraph V).Reachable u v) :
    u = v := by obtain ⟨p⟩ := h; cases p with | nil => rfl | cons hadj _ => exact False.elim hadj

/-- The empty graph `⊥` on any vertex type is a star-forest. -/
@[simp] theorem isStarForest_bot {V : Type*} : (⊥ : SimpleGraph V).IsStarForest := by
  intro C; obtain ⟨v, hv⟩ := C.nonempty_supp; refine ⟨⟨v, hv⟩, ?_⟩
  have _ : Subsingleton C :=
    ⟨fun x y ↦ Subtype.ext (bot_reachable_eq (C.reachable_of_mem_supp x.property y.property))⟩
  ext x y; simp [Subsingleton.elim x y]

/-- Every star graph `starGraph r` is a star-forest. -/
theorem isStarForest_starGraph {V : Type*} (r : V) : (starGraph r).IsStarForest := by
  intro C; have _ := (connected_starGraph r).preconnected.subsingleton_connectedComponent
  refine ⟨⟨r, Subsingleton.elim ((starGraph r).connectedComponentMk r) C⟩, ?_⟩
  ext x y
  simp only [ConnectedComponent.toSimpleGraph, induce_adj, starGraph_adj, ne_eq, ← Subtype.coe_inj]

private lemma isStarForest_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (h₁ : G₁.IsStarForest) : G₂.IsStarForest := by
  intro C₂; let C₁ : G₁.ConnectedComponent := φ.symm.connectedComponentEquiv C₂
  obtain ⟨r₁, hr₁⟩ := h₁ C₁
  let ψ : C₁.supp ≃ (φ.connectedComponentEquiv C₁).supp := C₁.isoEquivSupp φ
  have hC : φ.connectedComponentEquiv C₁ = C₂ := by simp [C₁]
  let r₂ : C₂ := ⟨(ψ r₁).val, hC ▸ (ψ r₁).property⟩
  refine ⟨r₂, ?_⟩; ext x y
  let x₁ : C₁ := ψ.symm ⟨x.val, hC.symm ▸ x.property⟩; let y₁ : C₁ :=
      ψ.symm ⟨y.val, hC.symm ▸ y.property⟩
  have hx : φ x₁.val = x.val := by simp [x₁, ψ, ConnectedComponent.isoEquivSupp]
  have hy : φ y₁.val = y.val := by simp [y₁, ψ, ConnectedComponent.isoEquivSupp]
  have hadj : C₂.toSimpleGraph.Adj x y ↔ C₁.toSimpleGraph.Adj x₁ y₁ := by
    simp only [ConnectedComponent.toSimpleGraph, induce_adj, ← hx, ← hy, φ.map_adj_iff]
  have hxy : x₁ ≠ y₁ ↔ x ≠ y := by
    rw [ne_eq, ne_eq, ← Subtype.coe_inj, ← Subtype.coe_inj, ← hx, ← hy, φ.injective.eq_iff]
  have hxr : x₁ = r₁ ↔ x = r₂ := by
    rw [← Subtype.coe_inj, ← Subtype.coe_inj, ← hx, ← φ.injective.eq_iff]; rfl
  have hyr : y₁ = r₁ ↔ y = r₂ := by
    rw [← Subtype.coe_inj, ← Subtype.coe_inj, ← hy, ← φ.injective.eq_iff]; rfl
  rw [hadj, hr₁, starGraph_adj, starGraph_adj, hxy, hxr, hyr]

/-- Being a star-forest is invariant under graph isomorphism. -/
theorem Iso.isStarForest_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.IsStarForest ↔ G₂.IsStarForest :=
  ⟨isStarForest_of_iso e, isStarForest_of_iso e.symm⟩

private lemma isContained_connectedComponent_of_connected {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hconn : H.Connected) (hHG : H ⊑ G) :
    ∃ C : G.ConnectedComponent, H ⊑ C.toSimpleGraph := by
  obtain ⟨f⟩ := hHG; obtain ⟨w₀⟩ := hconn.nonempty
  exact ⟨G.connectedComponentMk (f w₀), ⟨⟨⟨fun w ↦ ⟨f w, ConnectedComponent.eq.mpr
    ((hconn.preconnected w₀ w).map f.toHom).symm⟩, fun hadj ↦ f.toHom.map_adj hadj⟩,
    fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩⟩⟩

private lemma cliqueFree_three_of_not_top_fin_three_isContained {U : Type*} {H : SimpleGraph U}
    (hK3 : ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ H) : H.CliqueFree 3 := by
  classical
  intro s hs; obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let f : Fin 3 → U := ![a, b, c]
  have hf_adj : ∀ {i j : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj i j → H.Adj (f i) (f j) := by
    intro i j _; fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm, hac.symm, hbc.symm]
  exact hK3 ⟨⟨⟨f, hf_adj⟩, Hom.injective_of_top_hom ⟨f, hf_adj⟩⟩⟩

private lemma pathGraph_four_isContained_of_chain {U : Type*} {H : SimpleGraph U} {a b c d : U}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hac : a ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) : pathGraph 4 ⊑ H := by
  let f : Fin 4 → U := ![a, b, c, d]
  have hf_adj : ∀ {i j : Fin 4}, (pathGraph 4).Adj i j → H.Adj (f i) (f j) := fun {i j} _ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, f, hab.symm, hbc.symm, hcd.symm]
  have hf_inj : Function.Injective f := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hab.ne', hbc.ne, hbc.ne', hcd.ne, hcd.ne', hac.symm, had.symm, hbd.symm]
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-- On a finite vertex type, a simple graph `G` is a star-forest if and only if it contains neither
a triangle `⊤ : SimpleGraph (Fin 3)` nor a 4-vertex path `pathGraph 4`. -/
theorem isStarForest_iff_free_top_fin_three_and_pathGraph_four {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsStarForest ↔ ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ G ∧ ¬ pathGraph 4 ⊑ G := by
  refine ⟨fun hG ↦ ⟨fun hK3 ↦ ?_, fun hP4 ↦ ?_⟩, fun ⟨hK3, hP4⟩ C ↦ ?_⟩
  · have hconn : (⊤ : SimpleGraph (Fin 3)).Connected :=
      Connected.of_isUniversal (v := 0) fun u hu ↦ by simp [hu]
    obtain ⟨C, hCK3⟩ := isContained_connectedComponent_of_connected hconn hK3
    obtain ⟨r, hr⟩ := hG C; rw [hr] at hCK3; obtain ⟨g⟩ := hCK3
    classical
    exact cliqueFree_starGraph_three r {g 0, g 1, g 2} (is3Clique_triple_iff.mpr
      ⟨g.toHom.map_adj (by decide), g.toHom.map_adj (by decide), g.toHom.map_adj (by decide)⟩)
  · obtain ⟨C, hCP4⟩ :=
      isContained_connectedComponent_of_connected (connected_pathGraph_add_one 3) hP4
    obtain ⟨r, hr⟩ := hG C; rw [hr] at hCP4; obtain ⟨g⟩ := hCP4
    have h01 := starGraph_adj.mp (g.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1))
    have h23 := starGraph_adj.mp (g.toHom.map_adj (by decide : (pathGraph 4).Adj 2 3))
    rcases h01.2 with hr | hr <;> rcases h23.2 with hr' | hr' <;>
      exact absurd (g.injective (hr.trans hr'.symm)) (by decide)
  · let H : SimpleGraph C := C.toSimpleGraph
    have hH_sub : H ⊑ G := ⟨⟨C.toSimpleGraph_hom, Subtype.val_injective⟩⟩
    have hCF : H.CliqueFree 3 :=
      cliqueFree_three_of_not_top_fin_three_isContained fun h ↦ hK3 (h.trans hH_sub)
    have hHP4 : ¬ pathGraph 4 ⊑ H := fun h ↦ hP4 (h.trans hH_sub)
    have hConn : H.Connected := C.connected_toSimpleGraph
    have _ : Nonempty C := hConn.nonempty; let _ : Fintype C := Fintype.ofFinite C
    classical
    obtain ⟨r, -, hr_max⟩ :=
      Finset.exists_max_image Finset.univ (fun x : C ↦ H.degree x) Finset.univ_nonempty
    refine ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun z hzr ↦ ?_) hCF⟩
    by_contra hnot_adj; obtain ⟨p, hp⟩ := (hConn.preconnected r z).exists_isPath
    cases p with
    | nil => exact hzr rfl
    | @cons _ u _ hadj_ru p₁ =>
      have hr_not_p₁ : r ∉ p₁.support := (List.nodup_cons.mp hp.support_nodup).1
      cases p₁ with
      | nil => exact hnot_adj hadj_ru
      | @cons _ w _ hadj_uw p₂ =>
        have hwr : w ≠ r := fun h ↦ hr_not_p₁ (h ▸ List.mem_cons_of_mem u p₂.start_mem_support)
        have hnot_rw : ¬ H.Adj r w := fun hadj_rw ↦
          hCF {r, u, w} (is3Clique_triple_iff.mpr ⟨hadj_ru, hadj_rw, hadj_uw⟩)
        have hdeg_u : 2 ≤ H.degree u := by
          rw [← card_neighborFinset_eq_degree]
          have hpair : ({r, w} : Finset C) ⊆ H.neighborFinset u := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with hxr | hx
            · exact hxr ▸ (mem_neighborFinset H u r).mpr hadj_ru.symm
            · exact Finset.mem_singleton.mp hx ▸ (mem_neighborFinset H u w).mpr hadj_uw
          exact (Finset.card_pair hwr.symm).symm.trans_le (Finset.card_le_card hpair)
        have hdeg_r : 2 ≤ #(H.neighborFinset r) := by
          rw [card_neighborFinset_eq_degree]; exact hdeg_u.trans (hr_max u (Finset.mem_univ u))
        have herase_pos : 0 < #((H.neighborFinset r).erase u) := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset H r u).mpr hadj_ru)]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp herase_pos
        rw [Finset.mem_erase, mem_neighborFinset] at hv
        exact hHP4 (pathGraph_four_isContained_of_chain hv.2.symm hadj_ru hadj_uw
          hv.1 (fun h ↦ hnot_rw (h ▸ hv.2)) hwr.symm)

end StarForest

/-! ### 4. Chung–Graham–Frankl–Shearer (1986) Triangle-Intersecting Bound -/

section TriangleIntersecting

private def monoCutEdge {V : Type*} [DecidableEq V] (A : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (u ∈ A ↔ v ∈ A), fun u v ↦ by simp [iff_comm]⟩

@[simp] private lemma monoCutEdge_mk {V : Type*} [DecidableEq V] (A : Finset V) (u v : V) :
    monoCutEdge A s(u, v) = decide (u ∈ A ↔ v ∈ A) := rfl

private lemma two_mul_card_filter_monoCutEdge {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    2 * #(Finset.univ.filter fun A : Finset V ↦ (u ∈ A ↔ v ∈ A)) = 2 ^ Fintype.card V := by
  let S₁ : Finset (Finset V) := Finset.univ.filter fun A ↦ u ∈ A ↔ v ∈ A
  let S₂ : Finset (Finset V) := Finset.univ.filter fun A ↦ ¬ (u ∈ A ↔ v ∈ A)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]; tauto
  let toggle : Finset V → Finset V := fun A ↦ if u ∈ A then A.erase u else insert u A
  have hinv : ∀ B : Finset V, toggle (toggle B) = B := fun B ↦ by
    by_cases hu : u ∈ B
    · simp [toggle, hu, Finset.insert_erase hu]
    · simp [toggle, hu, Finset.erase_insert hu]
  have hbij : #S₁ = #S₂ := by
    refine Finset.card_bij (fun A _ ↦ toggle A) ?_
      (fun A₁ _ A₂ _ hEq ↦ by rw [← hinv A₁, hEq, hinv A₂]) ?_
    · intro A hA; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, toggle] at hA ⊢
      by_cases hu : u ∈ A
      · simp [hu, huv.symm, hA.mp hu]
      · simp [hu, huv.symm, show v ∉ A from fun h ↦ hu (hA.mpr h)]
    · intro B hB; refine ⟨toggle B, ?_, hinv B⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, toggle] at hB ⊢
      by_cases hu : u ∈ B
      · simp [hu, huv.symm, show v ∉ B from fun h ↦ hB ⟨fun _ ↦ h, fun _ ↦ hu⟩]
      · have hv : v ∈ B := by
          by_contra hv; exact hB ⟨fun h ↦ False.elim (hu h), fun h ↦ False.elim (hv h)⟩
        simp [hu, huv.symm, hv]
  have hsum : #S₁ + #S₂ = 2 ^ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset]
  change 2 * #S₁ = 2 ^ Fintype.card V; omega

/-- **Chung–Graham–Frankl–Shearer Triangle-Intersecting Theorem** (`n ≥ 3`): every
`K_3`-intersecting family `ℱ` of simple graphs on `V` (`3 ≤ Fintype.card V`) satisfies
`#ℱ ≤ 2 ^ ((Fintype.card V).choose 2 - 2)`. -/
theorem card_le_of_isSubgraphIntersecting_top_fin_three {V : Type*} [Fintype V]
    {ℱ : Finset (SimpleGraph V)} (hV : 3 ≤ Fintype.card V)
    (hℱ : (⊤ : SimpleGraph (Fin 3)).IsSubgraphIntersecting (ℱ : Set (SimpleGraph V))) :
    #ℱ ≤ 2 ^ ((Fintype.card V).choose 2 - 2) := by
  classical
  set n := Fintype.card V with hn_def
  let E : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset; let I := ↥E
  have hI_card : Fintype.card I = n.choose 2 := by
    rw [Fintype.card_coe, card_edgeFinset_top_eq_card_choose_two]
  let enc : SimpleGraph V → (I → Bool) := fun F e ↦ decide (e.val ∈ F.edgeSet)
  have henc_inj : Function.Injective enc := fun F₁ F₂ h ↦ by
    ext u v; by_cases huv : u = v
    · subst huv; simp
    · simpa [enc] using congrFun h ⟨s(u, v), by simp [E, huv]⟩
  let 𝒜 : Finset (I → Bool) := ℱ.image enc
  have h𝒜_card : #𝒜 = #ℱ := Finset.card_image_of_injective ℱ henc_inj
  let s : Finset (Finset V) := Finset.univ
  let S : Finset V → Finset I := fun A ↦ Finset.univ.filter fun e : I ↦ monoCutEdge A e.val = true
  have hcov_nat : ∀ e : I, #(s.filter fun A ↦ e ∈ S A) = 2 ^ (n - 1) := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [E] using he
    have hfilt : (s.filter fun A : Finset V ↦ (⟨s(u, v), he⟩ : I) ∈ S A) =
        Finset.univ.filter fun A : Finset V ↦ u ∈ A ↔ v ∈ A := by ext A; simp [s, S]
    rw [hfilt]; have h2 := two_mul_card_filter_monoCutEdge huv; rw [← hn_def] at h2
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    omega
  have hSA_pos : ∀ A : Finset V, 1 ≤ #(S A) := fun A ↦ by
    have hcompl : #A + #Aᶜ = n := Finset.card_add_card_compl A
    rcases (by omega : 2 ≤ #A ∨ 2 ≤ #Aᶜ) with hA2 | hAc2
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
      exact Finset.card_pos.mpr ⟨⟨s(u, v), by simp [E, huv]⟩, by simp [S, hu, hv]⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #Aᶜ)
      rw [Finset.mem_compl] at hu hv
      exact Finset.card_pos.mpr ⟨⟨s(u, v), by simp [E, huv]⟩, by simp [S, hu, hv]⟩
  have hproj_le : ∀ A : Finset V, #(𝒜.image (S A).restrict) ≤ 2 ^ (#(S A) - 1) := fun A ↦ by
    let toSet : (∀ e : S A, Bool) → Finset ↥(S A) := fun g ↦ Finset.univ.filter (g · = true)
    have htoSet_inj : Function.Injective toSet := fun g₁ g₂ h ↦ funext fun e ↦ by
      have hm : (e ∈ toSet g₁) ↔ (e ∈ toSet g₂) := by rw [h]
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Bool.eq_iff_iff.mpr hm
    let P : Finset (Finset ↥(S A)) := (𝒜.image (S A).restrict).image toSet
    have hP_card : #(𝒜.image (S A).restrict) = #P :=
      (Finset.card_image_of_injective _ htoSet_inj).symm
    have hP_int : (P : Set (Finset ↥(S A))).Intersecting := by
      intro X₁ hX₁ X₂ hX₂
      obtain ⟨_, hY₁, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hX₁)
      obtain ⟨_, hZ₁, rfl⟩ := Finset.mem_image.mp hY₁
      obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hZ₁
      obtain ⟨_, hY₂, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hX₂)
      obtain ⟨_, hZ₂, rfl⟩ := Finset.mem_image.mp hY₂
      obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hZ₂
      obtain ⟨c⟩ := hℱ (mem_coe.mpr hF₁) (mem_coe.mpr hF₂)
      have hpig : ∃ i j : Fin 3, i ≠ j ∧ (c i ∈ A ↔ c j ∈ A) :=
        if h01 : (c 0 ∈ A ↔ c 1 ∈ A) then ⟨0, 1, by decide, h01⟩
        else if h02 : (c 0 ∈ A ↔ c 2 ∈ A) then ⟨0, 2, by decide, h02⟩
        else ⟨1, 2, by decide, by tauto⟩
      obtain ⟨i, j, hij, hcij⟩ := hpig
      have hadj : (F₁ ⊓ F₂).Adj (c i) (c j) := c.toHom.map_adj (by simp [hij])
      rw [Finset.disjoint_left, not_forall]
      exact ⟨⟨⟨s(c i, c j), by simp [E, hadj.ne]⟩, by simp [S, hcij]⟩,
        by simp [toSet, enc, hadj.1, hadj.2]⟩
    have hle := hP_int.card_le; rw [Fintype.card_finset, Fintype.card_coe] at hle
    have hpowS : 2 ^ #(S A) = 2 * 2 ^ (#(S A) - 1) := by
      have := hSA_pos A
      conv_lhs => rw [show #(S A) = 1 + (#(S A) - 1) by omega, pow_add, pow_one]
    rw [hP_card]; omega
  set k := 2 ^ (n - 1); have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcov_real : ∀ e : I, (k : ℝ) ≤ ∑ A ∈ s with e ∈ S A, (1 : ℝ) := fun e ↦ by
    rw [Finset.sum_const, hcov_nat e, nsmul_eq_mul, mul_one]
  have hLW := InformationTheory.card_rpow_le_prod_card_image_restrict_rpow 𝒜 s S
    (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hk_pos hcov_real
  simp only [Real.rpow_natCast, Real.rpow_one] at hLW
  have hLW_nat : (#ℱ) ^ k ≤ ∏ A ∈ s, #(𝒜.image (S A).restrict) := by
    rw [← h𝒜_card]; exact_mod_cast hLW
  have hsum_SA : ∑ A ∈ s, #(S A) = n.choose 2 * k := by
    calc
      ∑ A ∈ s, #(S A) = ∑ A ∈ s, ∑ e : I, if e ∈ S A then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by simp
      _ = ∑ e : I, ∑ A ∈ s, if e ∈ S A then 1 else 0 := Finset.sum_comm
      _ = ∑ e : I, #(s.filter fun A ↦ e ∈ S A) := by simp
      _ = ∑ _e : I, k := Finset.sum_congr rfl fun e _ ↦ hcov_nat e
      _ = n.choose 2 * k := by rw [Finset.sum_const, Finset.card_univ, hI_card, smul_eq_mul]
  have hsum_sub : ∑ A ∈ s, (#(S A) - 1) = (n.choose 2 - 2) * k := by
    have hadd : (∑ A ∈ s, (#(S A) - 1)) + ∑ _A ∈ s, 1 = ∑ A ∈ s, #(S A) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ by have := hSA_pos A; omega
    have hs_card : ∑ _A ∈ s, 1 = 2 * k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, ← hn_def, smul_eq_mul, mul_one]
      dsimp only [k]; conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hsum_SA, hs_card] at hadd
    have hch_ge : 2 ≤ n.choose 2 :=
      le_trans (by decide : 2 ≤ (3 : ℕ).choose 2) (Nat.choose_le_choose 2 hV)
    have hsub_mul : (n.choose 2 - 2) * k + 2 * k = n.choose 2 * k := by
      rw [← add_mul, Nat.sub_add_cancel hch_ge]
    omega
  have hpow_le : (#ℱ) ^ k ≤ (2 ^ (n.choose 2 - 2)) ^ k := by
    calc
      (#ℱ) ^ k ≤ ∏ A ∈ s, #(𝒜.image (S A).restrict) := hLW_nat
      _ ≤ ∏ A ∈ s, 2 ^ (#(S A) - 1) := by gcongr with A; exact hproj_le A
      _ = 2 ^ ((n.choose 2 - 2) * k) := by rw [Finset.prod_pow_eq_pow_sum, hsum_sub]
      _ = (2 ^ (n.choose 2 - 2)) ^ k := pow_mul 2 _ k
  exact (Nat.pow_le_pow_iff_left (by positivity : k ≠ 0)).mp hpow_le

/-- **Unconditional Chung–Graham–Frankl–Shearer Bound**: for every finite vertex type `V`, every
`K_3`-intersecting family `ℱ` on `V` satisfies `(#ℱ : ℝ) ≤ (1 / 4 : ℝ) * 2 ^ (card V).choose 2`. -/
theorem card_le_quarter_two_pow_of_isSubgraphIntersecting_top_fin_three {V : Type*} [Fintype V]
    {ℱ : Finset (SimpleGraph V)}
    (hℱ : (⊤ : SimpleGraph (Fin 3)).IsSubgraphIntersecting (ℱ : Set (SimpleGraph V))) :
    (#ℱ : ℝ) ≤ (1 / 4 : ℝ) * 2 ^ (Fintype.card V).choose 2 := by
  by_cases hV : 3 ≤ Fintype.card V
  · have hcard : (#ℱ : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V).choose 2 - 2) := by
      exact_mod_cast card_le_of_isSubgraphIntersecting_top_fin_three hV hℱ
    have hch : 2 ≤ (Fintype.card V).choose 2 :=
      le_trans (by decide : 2 ≤ (3 : ℕ).choose 2) (Nat.choose_le_choose 2 hV)
    have hpow : (2 : ℝ) ^ (Fintype.card V).choose 2 =
        4 * (2 : ℝ) ^ ((Fintype.card V).choose 2 - 2) := by
      conv_lhs =>
        rw [show (Fintype.card V).choose 2 = 2 + ((Fintype.card V).choose 2 - 2) by omega, pow_add]
      norm_num
    rw [hpow]; linarith
  · have hnot : ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ (⊤ : SimpleGraph V) := fun ⟨f⟩ ↦ by
      have hle := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin] at hle; omega
    rw [Finset.coe_eq_empty.mp (hℱ.eq_empty_of_not_isContained_top hnot), card_empty, Nat.cast_zero]
    positivity

end TriangleIntersecting

/-! ### 5. Canonical Christofides Host Graph & Open Conjectures -/

section ChristofidesAndConjectures

/-- The 6-vertex, 7-edge Christofides host graph on `Fin 6`, formed by the complete bipartite graph
between `{1, 2}` and `{3, 4, 5}` together with the pendant edge `{0, 1}`. -/
def christofidesHostGraph : SimpleGraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    ((u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ ((v = 1 ∨ v = 2) ∧ (u = 3 ∨ u = 4 ∨ u = 5))
  symm.symm _ _ h := by tauto
  loopless.irrefl u h := by fin_cases u <;> simp at h

/-- Simp characterization of adjacency in `SimpleGraph.christofidesHostGraph`. -/
@[simp, grind =] theorem christofidesHostGraph_adj (u v : Fin 6) :
    christofidesHostGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      ((u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
        ((v = 1 ∨ v = 2) ∧ (u = 3 ∨ u = 4 ∨ u = 5)) := Iff.rfl

/-- Computable decidability of adjacency in `SimpleGraph.christofidesHostGraph`. -/
instance instDecidableRelChristofidesHostGraphAdj : DecidableRel christofidesHostGraph.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <| (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    ((u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ ((v = 1 ∨ v = 2) ∧ (u = 3 ∨ u = 4 ∨ u = 5))

/-- The Christofides host graph has `7` edges (`1` pendant edge plus `6` bipartite edges). -/
theorem card_edgeFinset_christofidesHostGraph : #christofidesHostGraph.edgeFinset = 7 := by decide

/-- The Christofides host graph on `Fin 6` is connected. -/
theorem connected_christofidesHostGraph : christofidesHostGraph.Connected where
  preconnected u v := by
    have h1 : ∀ x : Fin 6, christofidesHostGraph.Reachable 1 x := fun x ↦ by
      fin_cases x <;> first
      | exact Reachable.refl 1
      | exact Adj.reachable (by decide)
      | exact (Adj.reachable (v := 3) (by decide)).trans (Adj.reachable (by decide))
    exact (h1 u).symm.trans (h1 v)
  nonempty := ⟨0⟩

private def isChristofidesEdgeSet (E : Finset (Sym2 (Fin 6))) : Bool :=
  decide <| 5 ≤ #(E.erase s(0, 1)) ∨ (s(0, 1) ∈ E ∧ ∃ w : Fin 6, (w = 3 ∨ w = 4 ∨ w = 5) ∧
    ∀ u : Fin 6, (u = 1 ∨ u = 2) → ∀ v : Fin 6, (v = 3 ∨ v = 4 ∨ v = 5) → v ≠ w → s(u, v) ∈ E)

private def christofidesFilteredSubsets : Finset (Finset (Sym2 (Fin 6))) :=
  christofidesHostGraph.edgeFinset.powerset.filter fun E ↦ isChristofidesEdgeSet E = true

private def christofidesFromEdgeSetEmb :
    {E // E ∈ christofidesFilteredSubsets} ↪ SimpleGraph (Fin 6) where
  toFun E := fromEdgeSet (E.val : Set (Sym2 (Fin 6)))
  inj' E₁ E₂ h := by
    have hdiag : ∀ {E : Finset (Sym2 (Fin 6))}, E ∈ christofidesFilteredSubsets →
        ((E : Set (Sym2 (Fin 6))) \ Sym2.diagSet) = (E : Set (Sym2 (Fin 6))) := fun hE ↦ by
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      ext e; simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      exact fun he ↦ not_isDiag_of_mem_edgeFinset (hsub he)
    have heq := congrArg edgeSet h
    rw [edgeSet_fromEdgeSet, edgeSet_fromEdgeSet, hdiag E₁.property, hdiag E₂.property] at heq
    exact Subtype.ext (Finset.coe_inj.mp heq)

/-- The 17-element Christofides host family of subgraphs of `christofidesHostGraph`. -/
def christofidesHostFamily : Finset (SimpleGraph (Fin 6)) :=
  christofidesFilteredSubsets.attach.map christofidesFromEdgeSetEmb

/-- Membership characterization for `SimpleGraph.christofidesHostFamily` without requiring
decidability of `F.Adj`. -/
@[simp, grind =] theorem mem_christofidesHostFamily {F : SimpleGraph (Fin 6)} :
    F ∈ christofidesHostFamily ↔ F ≤ christofidesHostGraph ∧
      (5 ≤ (F.edgeSet \ {s(0, 1)}).ncard ∨ (F.Adj 0 1 ∧ ∃ w : Fin 6, (w = 3 ∨ w = 4 ∨ w = 5) ∧
        ∀ u : Fin 6, (u = 1 ∨ u = 2) →
          ∀ v : Fin 6, (v = 3 ∨ v = 4 ∨ v = 5) → v ≠ w → F.Adj u v)) := by
  simp only [christofidesHostFamily, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    christofidesFilteredSubsets, Finset.mem_filter, Finset.mem_powerset, isChristofidesEdgeSet,
    decide_eq_true_eq, christofidesFromEdgeSetEmb, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨E, ⟨hEsub, hEcond⟩, rfl⟩
    have hE_eq : (fromEdgeSet (E : Set (Sym2 (Fin 6)))).edgeSet = (E : Set (Sym2 (Fin 6))) := by
      rw [edgeSet_fromEdgeSet]; ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      exact fun he ↦ not_isDiag_of_mem_edgeFinset (hEsub he)
    refine ⟨by rw [← edgeSet_subset_edgeSet, hE_eq, ← coe_edgeFinset]; exact coe_subset.mpr hEsub,
      ?_⟩
    rcases hEcond with h5 | ⟨h01, w, hw, hall⟩
    · left; rwa [hE_eq, ← Finset.coe_singleton, ← Finset.coe_sdiff, Set.ncard_coe_finset,
        Finset.sdiff_singleton_eq_erase]
    · right; refine ⟨⟨h01, by decide⟩, w, hw, fun u hu v hv hvw ↦ ⟨hall u hu v hv hvw, ?_⟩⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  · rintro ⟨hle, hcond⟩
    classical
    let E : Finset (Sym2 (Fin 6)) := F.edgeFinset
    refine ⟨E, ⟨fun _ he ↦ mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp he)), ?_⟩,
      by simp [E]⟩
    rcases hcond with h5 | ⟨h01, w, hw, hall⟩
    · have hcoe : ((E.erase s(0, 1) : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) =
          F.edgeSet \ {s(0, 1)} := by simp [E, Finset.coe_erase]
      exact Or.inl (by rwa [← Set.ncard_coe_finset, hcoe])
    · exact Or.inr ⟨mem_edgeFinset.mpr h01, w, hw,
        fun u hu v hv hvw ↦ mem_edgeFinset.mpr (hall u hu v hv hvw)⟩

/-- Decidable `edgeFinset` membership characterization for `SimpleGraph.christofidesHostFamily`. -/
theorem mem_christofidesHostFamily_edgeFinset {F : SimpleGraph (Fin 6)} [DecidableRel F.Adj] :
    F ∈ christofidesHostFamily ↔ F ≤ christofidesHostGraph ∧
      (5 ≤ #(F.edgeFinset.erase s(0, 1)) ∨ (F.Adj 0 1 ∧ ∃ w : Fin 6, (w = 3 ∨ w = 4 ∨ w = 5) ∧
        ∀ u : Fin 6, (u = 1 ∨ u = 2) →
          ∀ v : Fin 6, (v = 3 ∨ v = 4 ∨ v = 5) → v ≠ w → F.Adj u v)) := by
  rw [mem_christofidesHostFamily, ← Set.ncard_coe_finset (F.edgeFinset.erase s(0, 1))]
  simp [Finset.coe_erase]

/-- The Christofides host family contains `17` subgraphs of `christofidesHostGraph`. -/
theorem card_christofidesHostFamily : #christofidesHostFamily = 17 := by
  rw [christofidesHostFamily, Finset.card_map, Finset.card_attach]; decide

/-- Historical **Simonovits–Sós `P_4`-Intersection Conjecture** (1976). -/
def SimonovitsSosPathFourConjecture : Prop :=
  ∀ (n : ℕ) (ℱ : Finset (SimpleGraph (Fin n))),
    (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
      (#ℱ : ℝ) ≤ (1 / 8 : ℝ) * 2 ^ n.choose 2

/-- Definitional unfolding of `SimpleGraph.SimonovitsSosPathFourConjecture`. -/
lemma simonovitsSosPathFourConjecture_def : SimonovitsSosPathFourConjecture =
    (∀ (n : ℕ) (ℱ : Finset (SimpleGraph (Fin n))),
      (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
        (#ℱ : ℝ) ≤ (1 / 8 : ℝ) * 2 ^ n.choose 2) := by rfl

/-- Simp characterization of `SimpleGraph.SimonovitsSosPathFourConjecture`. -/
@[simp, grind =] theorem simonovitsSosPathFourConjecture_iff : SimonovitsSosPathFourConjecture ↔
    ∀ (n : ℕ) (ℱ : Finset (SimpleGraph (Fin n))),
      (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
        (#ℱ : ℝ) ≤ (1 / 8 : ℝ) * 2 ^ n.choose 2 := by rfl

/-- **Christofides `P_4`-Intersection Optimality Conjecture** (`n ≥ 6`). -/
def PathFourIntersectingOptimalityConjecture : Prop :=
  ∀ n : ℕ, (hn : 6 ≤ n) →
    (∀ ℱ : Finset (SimpleGraph (Fin n)),
      (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
        (#ℱ : ℝ) ≤ (17 / 128 : ℝ) * 2 ^ n.choose 2) ∧
    ∀ ℱ : Finset (SimpleGraph (Fin n)),
      (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
        (#ℱ : ℝ) = (17 / 128 : ℝ) * 2 ^ n.choose 2 → ∃ σ : Equiv.Perm (Fin n),
          ℱ = (hostSupergraphFamily christofidesHostGraph (Fin.castLEEmb hn)
            christofidesHostFamily).map (Equiv.simpleGraph σ).toEmbedding

/-- Definitional unfolding of `SimpleGraph.PathFourIntersectingOptimalityConjecture`. -/
lemma pathFourIntersectingOptimalityConjecture_def : PathFourIntersectingOptimalityConjecture =
    (∀ n : ℕ, (hn : 6 ≤ n) →
      (∀ ℱ : Finset (SimpleGraph (Fin n)),
        (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
          (#ℱ : ℝ) ≤ (17 / 128 : ℝ) * 2 ^ n.choose 2) ∧
      ∀ ℱ : Finset (SimpleGraph (Fin n)),
        (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
          (#ℱ : ℝ) = (17 / 128 : ℝ) * 2 ^ n.choose 2 → ∃ σ : Equiv.Perm (Fin n),
            ℱ = (hostSupergraphFamily christofidesHostGraph (Fin.castLEEmb hn)
              christofidesHostFamily).map (Equiv.simpleGraph σ).toEmbedding) := by rfl

/-- Simp characterization of `SimpleGraph.PathFourIntersectingOptimalityConjecture`. -/
@[simp, grind =] theorem pathFourIntersectingOptimalityConjecture_iff :
    PathFourIntersectingOptimalityConjecture ↔ ∀ n : ℕ, (hn : 6 ≤ n) →
      (∀ ℱ : Finset (SimpleGraph (Fin n)),
        (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
          (#ℱ : ℝ) ≤ (17 / 128 : ℝ) * 2 ^ n.choose 2) ∧
      ∀ ℱ : Finset (SimpleGraph (Fin n)),
        (pathGraph 4).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) →
          (#ℱ : ℝ) = (17 / 128 : ℝ) * 2 ^ n.choose 2 → ∃ σ : Equiv.Perm (Fin n),
            ℱ = (hostSupergraphFamily christofidesHostGraph (Fin.castLEEmb hn)
              christofidesHostFamily).map (Equiv.simpleGraph σ).toEmbedding := by rfl

/-- **Alon–Spencer Subgraph-Intersecting Density Conjecture**. -/
def AlonSpencerIntersectingConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ¬ H.IsStarForest →
    ∀ (t : ℕ) (ℱ : Finset (SimpleGraph (Fin t))),
      H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin t))) →
        (#ℱ : ℝ) < (1 / 2 - ε) * 2 ^ t.choose 2

/-- Definitional unfolding of `SimpleGraph.AlonSpencerIntersectingConjecture`. -/
lemma alonSpencerIntersectingConjecture_def : AlonSpencerIntersectingConjecture =
    (∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ¬ H.IsStarForest →
      ∀ (t : ℕ) (ℱ : Finset (SimpleGraph (Fin t))),
        H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin t))) →
          (#ℱ : ℝ) < (1 / 2 - ε) * 2 ^ t.choose 2) := by rfl

/-- Simp characterization of `SimpleGraph.AlonSpencerIntersectingConjecture`. -/
@[simp, grind =] theorem alonSpencerIntersectingConjecture_iff :
    AlonSpencerIntersectingConjecture ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)), ¬ H.IsStarForest →
        ∀ (t : ℕ) (ℱ : Finset (SimpleGraph (Fin t))),
          H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin t))) →
            (#ℱ : ℝ) < (1 / 2 - ε) * 2 ^ t.choose 2 := by rfl

end ChristofidesAndConjectures
end SimpleGraph
end
