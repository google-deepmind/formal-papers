module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.TightTree
public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Codegree Turán Numbers, Positive Codegree, Shadows, and Proper Colorability

This module extends `TauCeti.UniformHypergraph` with codimension-`1` neighborhoods, minimum codegree
and minimum positive codegree, the `(r - 1)`-shadow hypergraph, finite proper `c`-colorability, and
codegree Turán numbers for hypergraph families and single hypergraphs:

1. **Vertex-subset neighborhoods (`neighborhood`)**: `neighborhood`, `neighborhood_def`,
   `mem_neighborhood_iff`, `mem_neighborhood_iff_insert`, `card_neighborhood_eq_codegree`,
   `disjoint_neighborhood`, `card_neighborhood_le`, `neighborhood_induce`.
2. **Minimum codegree and minimum positive codegree (`minCodegree`, `minPosCodegree`)**:
   monotonicity `minCodegree_le_minPosCodegree`, nonemptiness characterization
   `minPosCodegree_eq_zero_iff`, `minPosCodegree_pos_iff`, cardinality upper bounds, and
   pushforward/isomorphism invariance (`minCodegree_mapEquiv`, `minPosCodegree_mapEquiv`,
   `Iso.minCodegree_eq`, `Iso.minPosCodegree_eq`).
3. **Shadow hypergraph (`shadowHypergraph`)**: `shadowHypergraph`, `shadowHypergraph_def`,
   `edges_shadowHypergraph`, embedding transfer `Embeds.shadowHypergraph`, and the shadow minimum
   positive codegree monotonicity inequality `minPosCodegree_le_minPosCodegree_shadowHypergraph`
   for uniformity `r ≥ 2`.
4. **Finite proper colorability (`IsColorable`)**: `IsColorable`, `isColorable_def`,
   `isColorable_iff`, color-count monotonicity, embedding transfer (`IsColorable.of_embeds`), and
   isomorphism invariance.
5. **Codegree Turán numbers (`minCodegreeTuranNumber`, `minPosCodegreeTuranNumber`,
   `singleMinCodegreeTuranNumber`, `singleMinPosCodegreeTuranNumber`)**: attainment, family
   antitonicity, embedding monotonicity, isomorphism invariance, and `Fin 3` / `Fin 4`
   non-vacuity and separation witnesses.

## Main declarations

- `TauCeti.UniformHypergraph.neighborhood`, `mem_neighborhood_iff_insert`,
  `card_neighborhood_eq_codegree`, `neighborhood_induce`
- `TauCeti.UniformHypergraph.minCodegree`, `minPosCodegree`, `minCodegree_le_minPosCodegree`,
  `minPosCodegree_eq_zero_iff`, `minCodegree_mapEquiv`, `minPosCodegree_mapEquiv`
- `TauCeti.UniformHypergraph.shadowHypergraph`, `Embeds.shadowHypergraph`,
  `minPosCodegree_le_minPosCodegree_shadowHypergraph`
- `TauCeti.UniformHypergraph.IsColorable`, `isColorable_iff`, `IsColorable.of_embeds`,
  `IsColorable.mono_colors`
- `TauCeti.UniformHypergraph.minCodegreeTuranNumber`, `minPosCodegreeTuranNumber`,
  `singleMinCodegreeTuranNumber`, `singleMinPosCodegreeTuranNumber`,
  `minCodegreeTuranNumber_le_minPosCodegreeTuranNumber`, `isFree_pair_iff`

## References

* Levente Bodnár, Jun Gao, Oleg Pikhurko, Mingyuan Rong, Shumin Sun, *Strong non-principality of
  positive codegree Turán density*, arXiv:2606.20494 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Embedding and freeness transfer helpers -/

section Transfer

variable {r : ℕ} {U V W : Type*}

/-- Transitivity of hypergraph embeddings across arbitrary vertex types. -/
theorem Embeds.trans [DecidableEq V] [DecidableEq W] {F : UniformHypergraph r U}
    {G : UniformHypergraph r V} {H : UniformHypergraph r W} (h₁ : F.Embeds G)
    (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

/-- Pulling back `ℱ`-freeness along a hypergraph embedding. -/
theorem isFree_of_embeds [DecidableEq V] [DecidableEq W]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H₁ : UniformHypergraph r V} {H₂ : UniformHypergraph r W}
    (h : H₂.IsFree ℱ) (hemb : H₁.Embeds H₂) : H₁.IsFree ℱ :=
  isFree_iff.mpr fun F hF hF₁ ↦ (isFree_iff.mp h) F hF (hF₁.trans hemb)

/-- Composing a hypergraph isomorphism on the left preserves embeddability into `H`. -/
theorem isIso_comp_embeds [DecidableEq W] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} {H : UniformHypergraph r W} (hiso : F₁.IsIso F₂)
    (hemb : F₂.Embeds H) : F₁.Embeds H := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr ⟨hfinj.comp (EquivLike.injective φ),
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have himg : e.image (f ∘ φ) = (e.map φ.toEquiv.toEmbedding).image f := by
    ext w
    simp only [mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      Iso.coe_toEquiv]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, hw⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u, hu, hw⟩⟩
  rw [himg]
  exact (isHom_iff.mp hfhom) _ (φ.map_mem_edges_iff.mpr he)

end Transfer

/-! ### Vertex-subset neighborhoods -/

section Neighborhood

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The codimension-`1` neighborhood `N_H(S)` of a vertex subset `S : Finset V`, consisting of all
vertices `v ∉ S` such that `S ∪ {v}` lies inside some hyperedge of `H`. For `1 ≤ r` and
`#S = r - 1`, this is precisely `{v ∉ S | insert v S ∈ H.edges}`. -/
def neighborhood (H : UniformHypergraph r V) (S : Finset V) : Finset V :=
  (H.edges.filter (S ⊆ ·)).biUnion (· \ S)

/-- Definitional unfolding of `H.neighborhood S`. -/
lemma neighborhood_def (H : UniformHypergraph r V) (S : Finset V) :
    H.neighborhood S = (H.edges.filter (S ⊆ ·)).biUnion (· \ S) := by rfl

/-- General membership characterization of `H.neighborhood S`. -/
lemma mem_neighborhood_iff {H : UniformHypergraph r V} {S : Finset V} {v : V} :
    v ∈ H.neighborhood S ↔ ∃ e ∈ H.edges, S ⊆ e ∧ v ∈ e ∧ v ∉ S := by
  simp only [neighborhood_def, mem_biUnion, mem_filter, mem_sdiff, and_assoc]

/-- The empty `r`-uniform hypergraph has empty neighborhood at every subset `S`. -/
@[simp, grind =] lemma neighborhood_empty (S : Finset V) :
    (empty r V).neighborhood S = ∅ := by
  simp [neighborhood_def]

/-- No element of `S` belongs to `H.neighborhood S`. -/
lemma notMem_neighborhood_self (H : UniformHypergraph r V) {S : Finset V} {v : V} (hv : v ∈ S) :
    v ∉ H.neighborhood S := by
  intro hmem
  rcases mem_neighborhood_iff.mp hmem with ⟨_, _, _, _, hvS⟩
  exact hvS hv

/-- The neighborhood `H.neighborhood S` is disjoint from `S`. -/
lemma disjoint_neighborhood (H : UniformHypergraph r V) (S : Finset V) :
    Disjoint (H.neighborhood S) S :=
  disjoint_left.mpr fun _ hv hS ↦ H.notMem_neighborhood_self hS hv

/-- Hyperedge inclusion implies neighborhood inclusion. -/
lemma neighborhood_mono {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges)
    (S : Finset V) : H₁.neighborhood S ⊆ H₂.neighborhood S := by
  intro v hv
  rcases mem_neighborhood_iff.mp hv with ⟨e, he, hSe, hve, hvS⟩
  exact mem_neighborhood_iff.mpr ⟨e, h he, hSe, hve, hvS⟩

/-- When `1 ≤ r` and `#S = r - 1`, `v ∈ H.neighborhood S` iff `v ∉ S` and `insert v S ∈ H.edges`.
-/
lemma mem_neighborhood_iff_insert {H : UniformHypergraph r V} (hr : 1 ≤ r) {S : Finset V}
    (hS : #S = r - 1) {v : V} :
    v ∈ H.neighborhood S ↔ v ∉ S ∧ insert v S ∈ H.edges := by
  rw [mem_neighborhood_iff]
  refine ⟨fun ⟨e, he, hSe, hve, hvS⟩ ↦ ⟨hvS, ?_⟩,
    fun ⟨hvS, he⟩ ↦ ⟨insert v S, he, subset_insert v S, mem_insert_self v S, hvS⟩⟩
  have hsub : insert v S ⊆ e := insert_subset hve hSe
  have hcard : #e ≤ #(insert v S) := by
    rw [H.edge_card e he, card_insert_of_notMem hvS, hS]; omega
  rwa [eq_of_subset_of_card_le hsub hcard]

/-- When `1 ≤ r` and `#S = r - 1`, `#(H.neighborhood S) = H.codegree S`. -/
theorem card_neighborhood_eq_codegree {H : UniformHypergraph r V} (hr : 1 ≤ r) {S : Finset V}
    (hS : #S = r - 1) : #(H.neighborhood S) = H.codegree S := by
  rw [codegree_def]
  refine card_bij (fun v _ ↦ insert v S) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ _ hEq ↦ ?_)
    (fun e he ↦ ?_)
  · have hmem := (mem_neighborhood_iff_insert hr hS).mp hv
    exact mem_filter.mpr ⟨hmem.2, subset_insert v S⟩
  · have hv₁S := ((mem_neighborhood_iff_insert hr hS).mp hv₁).1
    have hmem : v₁ ∈ insert v₂ S := hEq ▸ mem_insert_self v₁ S
    exact (mem_insert.mp hmem).resolve_right hv₁S
  · rcases mem_filter.mp he with ⟨heH, hSe⟩
    have hdiff_card : #(e \ S) = 1 := by
      rw [card_sdiff_of_subset hSe, H.edge_card e heH, hS]; omega
    rcases card_eq_one.mp hdiff_card with ⟨v, hv⟩
    have hv_diff : v ∈ e \ S := hv ▸ mem_singleton_self v
    rcases mem_sdiff.mp hv_diff with ⟨hve, hvS⟩
    have hsub : insert v S ⊆ e := insert_subset hve hSe
    have hcard : #e ≤ #(insert v S) := by
      rw [H.edge_card e heH, card_insert_of_notMem hvS, hS]; omega
    have hEq : insert v S = e := eq_of_subset_of_card_le hsub hcard
    exact ⟨v, (mem_neighborhood_iff_insert hr hS).mpr ⟨hvS, hEq.symm ▸ heH⟩, hEq⟩

/-- On a finite vertex type `V`, `#(H.neighborhood S) + #S ≤ Fintype.card V`. -/
theorem card_neighborhood_add_card_le [Fintype V] (H : UniformHypergraph r V) (S : Finset V) :
    #(H.neighborhood S) + #S ≤ Fintype.card V := by
  have hunion := card_union_of_disjoint (H.disjoint_neighborhood S)
  rw [← hunion, ← card_univ]
  exact card_le_card (subset_univ _)

/-- Upper bound `#(H.neighborhood S) ≤ Fintype.card V - #S` on a finite vertex type. -/
theorem card_neighborhood_le [Fintype V] (H : UniformHypergraph r V) (S : Finset V) :
    #(H.neighborhood S) ≤ Fintype.card V - #S := by
  have h := H.card_neighborhood_add_card_le S
  omega

/-- When `1 ≤ r`, `#S = r - 1`, and `S ⊆ U`, inducing on `U` restricts `H.neighborhood S` by
intersecting with `U`. -/
theorem neighborhood_induce {H : UniformHypergraph r V} (hr : 1 ≤ r) {S U : Finset V}
    (hS : #S = r - 1) (hSU : S ⊆ U) :
    (H.induce U).neighborhood S = H.neighborhood S ∩ U := by
  ext v
  simp only [mem_neighborhood_iff_insert hr hS, mem_inter, mem_induce_edges_iff,
    insert_subset_iff]
  constructor
  · rintro ⟨hvS, heH, hvU, _⟩
    exact ⟨⟨hvS, heH⟩, hvU⟩
  · rintro ⟨⟨hvS, heH⟩, hvU⟩
    exact ⟨hvS, heH, hvU, hSU⟩

/-- If `¬ S ⊆ U`, then `(H.induce U).neighborhood S = ∅`. -/
lemma neighborhood_induce_eq_empty_of_not_subset (H : UniformHypergraph r V) {S U : Finset V}
    (hnot : ¬ S ⊆ U) : (H.induce U).neighborhood S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  rcases mem_neighborhood_iff.mp hv with ⟨e, he, hSe, _, _⟩
  exact hnot (hSe.trans (mem_induce_edges_iff.mp he).2)

end Neighborhood

/-! ### Minimum codegree and minimum positive codegree -/

section MinCodegree

variable {r : ℕ} {U V : Type*}

/-- The **minimum `(r - 1)`-codegree** `δ_{r-1}(H)`: the minimum of `H.codegree S` over all
`(r - 1)`-element vertex subsets `S ⊆ V`, defaulting to `0` when `Fintype.card V < r - 1`. -/
def minCodegree [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  if h : ((univ : Finset V).powersetCard (r - 1)).Nonempty then
    (((univ : Finset V).powersetCard (r - 1)).image H.codegree).min' (h.image H.codegree)
  else 0

/-- Definitional unfolding of `H.minCodegree`. -/
lemma minCodegree_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.minCodegree =
      if h : ((univ : Finset V).powersetCard (r - 1)).Nonempty then
        (((univ : Finset V).powersetCard (r - 1)).image H.codegree).min' (h.image H.codegree)
      else 0 := by rfl

/-- The empty hypergraph has minimum codegree `0`. -/
@[simp] lemma minCodegree_empty [Fintype V] [DecidableEq V] :
    (empty r V).minCodegree = 0 := by
  rw [minCodegree_def]
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    have h0 : 0 ∈ ((univ : Finset V).powersetCard (r - 1)).image (empty r V).codegree :=
      mem_image.mpr ⟨S, hS, by simp [codegree_def]⟩
    exact Nat.eq_zero_of_le_zero (min'_le _ 0 h0)
  · rfl

/-- If `Fintype.card V < r - 1`, there are no `(r - 1)`-sets and `H.minCodegree = 0`. -/
lemma minCodegree_eq_zero_of_card_lt [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hlt : Fintype.card V < r - 1) : H.minCodegree = 0 := by
  rw [minCodegree_def]
  split_ifs with h
  · rcases h with ⟨S, hS⟩
    have hle : #S ≤ Fintype.card V := card_le_univ S
    rw [(mem_powersetCard.mp hS).2] at hle
    omega
  · rfl

/-- Every `(r - 1)`-subset `S` satisfies `H.minCodegree ≤ H.codegree S`. -/
lemma minCodegree_le_codegree [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    {S : Finset V} (hS : #S = r - 1) : H.minCodegree ≤ H.codegree S := by
  have hmem : S ∈ (univ : Finset V).powersetCard (r - 1) :=
    mem_powersetCard.mpr ⟨subset_univ S, hS⟩
  rw [minCodegree_def]
  split_ifs with hne
  · exact min'_le _ _ (mem_image_of_mem H.codegree hmem)
  · exact absurd ⟨S, hmem⟩ hne

/-- Lower bound criterion for `H.minCodegree` when `r - 1 ≤ Fintype.card V`. -/
lemma le_minCodegree_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    (hle : r - 1 ≤ Fintype.card V) {k : ℕ} :
    k ≤ H.minCodegree ↔ ∀ S : Finset V, #S = r - 1 → k ≤ H.codegree S := by
  obtain ⟨S₀, hS₀⟩ := exists_subset_card_eq (show r - 1 ≤ #(univ : Finset V) by simpa using hle)
  have hne : ((univ : Finset V).powersetCard (r - 1)).Nonempty :=
    ⟨S₀, mem_powersetCard.mpr ⟨hS₀.1, hS₀.2⟩⟩
  rw [minCodegree_def]
  split_ifs
  refine ⟨fun hk S hS ↦ hk.trans (min'_le _ _ (mem_image_of_mem H.codegree
    (mem_powersetCard.mpr ⟨subset_univ S, hS⟩))), fun h ↦ ?_⟩
  refine le_min' _ _ _ fun d hd ↦ ?_
  rcases mem_image.mp hd with ⟨S, hS, rfl⟩
  exact h S (mem_powersetCard.mp hS).2

/-- When `r - 1 ≤ Fintype.card V`, some `(r - 1)`-subset attains `H.minCodegree`. -/
lemma exists_codegree_eq_minCodegree [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hle : r - 1 ≤ Fintype.card V) :
    ∃ S : Finset V, #S = r - 1 ∧ H.codegree S = H.minCodegree := by
  obtain ⟨S₀, hS₀⟩ := exists_subset_card_eq (show r - 1 ≤ #(univ : Finset V) by simpa using hle)
  have hne : ((univ : Finset V).powersetCard (r - 1)).Nonempty :=
    ⟨S₀, mem_powersetCard.mpr ⟨hS₀.1, hS₀.2⟩⟩
  have hmem := min'_mem (((univ : Finset V).powersetCard (r - 1)).image H.codegree)
    (hne.image H.codegree)
  rcases mem_image.mp hmem with ⟨S, hS, hEq⟩
  refine ⟨S, (mem_powersetCard.mp hS).2, ?_⟩
  rw [minCodegree_def]
  split_ifs
  exact hEq

/-- The **minimum positive `(r - 1)`-codegree** `δ⁺_{r-1}(H)`: the minimum of `H.codegree S` over
all `(r - 1)`-element vertex subsets `S` contained in at least one hyperedge of `H`, defaulting to
`0` when `H.edges = ∅`. -/
def minPosCodegree [DecidableEq V] (H : UniformHypergraph r V) : ℕ :=
  if h : (H.edges.biUnion (·.powersetCard (r - 1))).Nonempty then
    ((H.edges.biUnion (·.powersetCard (r - 1))).image H.codegree).min' (h.image H.codegree)
  else 0

/-- Definitional unfolding of `H.minPosCodegree`. -/
lemma minPosCodegree_def [DecidableEq V] (H : UniformHypergraph r V) :
    H.minPosCodegree =
      if h : (H.edges.biUnion (·.powersetCard (r - 1))).Nonempty then
        ((H.edges.biUnion (·.powersetCard (r - 1))).image H.codegree).min' (h.image H.codegree)
      else 0 := by rfl

/-- The empty hypergraph has minimum positive codegree `0`. -/
@[simp] lemma minPosCodegree_empty [DecidableEq V] : (empty r V).minPosCodegree = 0 := by
  simp [minPosCodegree_def]

private lemma shadow_powersetCard_nonempty_iff [DecidableEq V] (H : UniformHypergraph r V) :
    (H.edges.biUnion (·.powersetCard (r - 1))).Nonempty ↔ H.edges.Nonempty := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases mem_biUnion.mp hS with ⟨e, he, _⟩
    exact ⟨e, he⟩
  · have hcard : r - 1 ≤ #e := by rw [H.edge_card e he]; omega
    obtain ⟨S, hSe, hScard⟩ := exists_subset_card_eq hcard
    exact ⟨S, mem_biUnion.mpr ⟨e, he, mem_powersetCard.mpr ⟨hSe, hScard⟩⟩⟩

private lemma mem_shadow_powersetCard_iff [DecidableEq V] {H : UniformHypergraph r V}
    {S : Finset V} :
    S ∈ H.edges.biUnion (·.powersetCard (r - 1)) ↔ #S = r - 1 ∧ 1 ≤ H.codegree S := by
  simp only [mem_biUnion, mem_powersetCard, codegree_def, Nat.succ_le_iff, Finset.card_pos]
  constructor
  · rintro ⟨e, he, hSe, hSc⟩
    exact ⟨hSc, e, mem_filter.mpr ⟨he, hSe⟩⟩
  · rintro ⟨hSc, e, he⟩
    rcases mem_filter.mp he with ⟨heH, hSe⟩
    exact ⟨e, heH, hSe, hSc⟩

/-- Any `(r - 1)`-subset `S` with positive codegree satisfies `H.minPosCodegree ≤ H.codegree S`. -/
lemma minPosCodegree_le_codegree [DecidableEq V] {H : UniformHypergraph r V} {S : Finset V}
    (hS : #S = r - 1) (hpos : 1 ≤ H.codegree S) : H.minPosCodegree ≤ H.codegree S := by
  have hmem : S ∈ H.edges.biUnion (·.powersetCard (r - 1)) :=
    mem_shadow_powersetCard_iff.mpr ⟨hS, hpos⟩
  rw [minPosCodegree_def]
  split_ifs with hne
  · exact min'_le _ _ (mem_image_of_mem H.codegree hmem)
  · exact absurd ⟨S, hmem⟩ hne

/-- `H.minPosCodegree` is positive if and only if `H.edges` is nonempty. -/
@[simp] lemma minPosCodegree_pos_iff [DecidableEq V] {H : UniformHypergraph r V} :
    0 < H.minPosCodegree ↔ H.edges.Nonempty := by
  rw [minPosCodegree_def]
  split_ifs with h
  · refine ⟨fun _ ↦ (shadow_powersetCard_nonempty_iff H).mp h, fun _ ↦ ?_⟩
    have hmem := min'_mem ((H.edges.biUnion (·.powersetCard (r - 1))).image H.codegree)
      (h.image H.codegree)
    rcases mem_image.mp hmem with ⟨S, hS, hEq⟩
    rw [← hEq]
    exact (mem_shadow_powersetCard_iff.mp hS).2
  · simp [(shadow_powersetCard_nonempty_iff H).not.mp h]

/-- `H.minPosCodegree = 0` if and only if `H.edges = ∅`. -/
@[simp] lemma minPosCodegree_eq_zero_iff [DecidableEq V] {H : UniformHypergraph r V} :
    H.minPosCodegree = 0 ↔ H.edges = ∅ := by
  have h := minPosCodegree_pos_iff (H := H)
  rw [Nat.pos_iff_ne_zero, ← Finset.ne_empty_iff_nonempty] at h
  exact not_iff_not.mp h

/-- When `H.edges.Nonempty`, `k ≤ H.minPosCodegree` iff every `(r - 1)`-subset of positive
codegree has codegree at least `k`. -/
lemma le_minPosCodegree_iff_of_nonempty [DecidableEq V] {H : UniformHypergraph r V}
    (hne : H.edges.Nonempty) {k : ℕ} :
    k ≤ H.minPosCodegree ↔ ∀ S : Finset V, #S = r - 1 → 1 ≤ H.codegree S → k ≤ H.codegree S := by
  have hne' : (H.edges.biUnion (·.powersetCard (r - 1))).Nonempty :=
    (shadow_powersetCard_nonempty_iff H).mpr hne
  rw [minPosCodegree_def]
  split_ifs
  refine ⟨fun hk S hS hpos ↦ hk.trans (min'_le _ _ (mem_image_of_mem H.codegree
    (mem_shadow_powersetCard_iff.mpr ⟨hS, hpos⟩))), fun h ↦ ?_⟩
  refine le_min' _ _ _ fun d hd ↦ ?_
  rcases mem_image.mp hd with ⟨S, hS, rfl⟩
  rcases mem_shadow_powersetCard_iff.mp hS with ⟨hSc, hpos⟩
  exact h S hSc hpos

/-- When `H.edges.Nonempty`, some `(r - 1)`-subset with positive codegree attains
`H.minPosCodegree`. -/
lemma exists_codegree_eq_minPosCodegree [DecidableEq V] {H : UniformHypergraph r V}
    (hne : H.edges.Nonempty) :
    ∃ S : Finset V, #S = r - 1 ∧ 1 ≤ H.codegree S ∧ H.codegree S = H.minPosCodegree := by
  have hne' : (H.edges.biUnion (·.powersetCard (r - 1))).Nonempty :=
    (shadow_powersetCard_nonempty_iff H).mpr hne
  have hmem := min'_mem ((H.edges.biUnion (·.powersetCard (r - 1))).image H.codegree)
    (hne'.image H.codegree)
  rcases mem_image.mp hmem with ⟨S, hS, hEq⟩
  rcases mem_shadow_powersetCard_iff.mp hS with ⟨hSc, hpos⟩
  refine ⟨S, hSc, hpos, ?_⟩
  rw [minPosCodegree_def]
  split_ifs
  exact hEq

/-- The minimum codegree never exceeds the minimum positive codegree:
`H.minCodegree ≤ H.minPosCodegree`. -/
theorem minCodegree_le_minPosCodegree [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.minCodegree ≤ H.minPosCodegree := by
  by_cases hne : H.edges.Nonempty
  · obtain ⟨S, hS, _, hEq⟩ := exists_codegree_eq_minPosCodegree hne
    rw [← hEq]
    exact H.minCodegree_le_codegree hS
  · have hemp : H.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : H.minCodegree = 0 := by
      rw [minCodegree_def]
      split_ifs with h
      · obtain ⟨S, hS⟩ := h
        have h0 : 0 ∈ ((univ : Finset V).powersetCard (r - 1)).image H.codegree :=
          mem_image.mpr ⟨S, hS, by simp [codegree_def, hemp]⟩
        exact Nat.eq_zero_of_le_zero (min'_le _ 0 h0)
      · rfl
    rw [hzero]; exact Nat.zero_le _

/-- For `1 ≤ r` on a finite vertex type `V`, `H.minPosCodegree ≤ Fintype.card V - (r - 1)`. -/
theorem minPosCodegree_le_card [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : H.minPosCodegree ≤ Fintype.card V - (r - 1) := by
  by_cases hne : H.edges.Nonempty
  · obtain ⟨S, hS, _, hEq⟩ := exists_codegree_eq_minPosCodegree hne
    rw [← hEq, ← H.card_neighborhood_eq_codegree hr hS]
    have hsub := H.card_neighborhood_le S
    rwa [hS] at hsub
  · have hemp : H.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [minPosCodegree_eq_zero_iff.mpr hemp]
    exact Nat.zero_le _

/-- Pushing forward along a vertex bijection preserves `minCodegree`. -/
theorem minCodegree_mapEquiv [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (φ : U ≃ V) (H : UniformHypergraph r U) :
    (H.mapEquiv φ).minCodegree = H.minCodegree := by
  have himg : ((univ : Finset V).powersetCard (r - 1)).image (H.mapEquiv φ).codegree =
      ((univ : Finset U).powersetCard (r - 1)).image H.codegree := by
    ext d
    simp only [mem_image, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨T.map φ.symm.toEmbedding, by simpa using hT, ?_⟩
      have hback : (T.map φ.symm.toEmbedding).map φ.toEmbedding = T := by ext v; simp
      simpa [hback] using (codegree_mapEquiv φ H (T.map φ.symm.toEmbedding)).symm
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S.map φ.toEmbedding, by simpa using hS, codegree_mapEquiv φ H S⟩
  have hne_iff : ((univ : Finset V).powersetCard (r - 1)).Nonempty ↔
      ((univ : Finset U).powersetCard (r - 1)).Nonempty := by
    constructor
    · rintro ⟨T, hT⟩
      exact ⟨T.map φ.symm.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by
        simpa using (mem_powersetCard.mp hT).2⟩⟩
    · rintro ⟨S, hS⟩
      exact ⟨S.map φ.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by
        simpa using (mem_powersetCard.mp hS).2⟩⟩
  rw [minCodegree_def, minCodegree_def]
  split_ifs with h₁ h₂ h₂
  · congr 1
  · exact absurd (hne_iff.mp h₁) h₂
  · exact absurd (hne_iff.mpr h₂) h₁
  · rfl

/-- Isomorphic hypergraphs have equal minimum codegrees. -/
theorem Iso.minCodegree_eq [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.minCodegree = H.minCodegree := by
  rw [← φ.mapEquiv_eq, minCodegree_mapEquiv]

/-- Pushing forward along a vertex bijection preserves `minPosCodegree`. -/
theorem minPosCodegree_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) :
    (H.mapEquiv φ).minPosCodegree = H.minPosCodegree := by
  have himg : ((H.mapEquiv φ).edges.biUnion (·.powersetCard (r - 1))).image
      (H.mapEquiv φ).codegree =
      (H.edges.biUnion (·.powersetCard (r - 1))).image H.codegree := by
    ext d
    simp only [mem_image, mem_shadow_powersetCard_iff]
    constructor
    · rintro ⟨T, ⟨hT, hpos⟩, rfl⟩
      refine ⟨T.map φ.symm.toEmbedding, ⟨by simpa using hT, ?_⟩, ?_⟩
      · have hback : (T.map φ.symm.toEmbedding).map φ.toEmbedding = T := by ext v; simp
        rwa [← codegree_mapEquiv φ H (T.map φ.symm.toEmbedding), hback]
      · have hback : (T.map φ.symm.toEmbedding).map φ.toEmbedding = T := by ext v; simp
        simpa [hback] using (codegree_mapEquiv φ H (T.map φ.symm.toEmbedding)).symm
    · rintro ⟨S, ⟨hS, hpos⟩, rfl⟩
      refine ⟨S.map φ.toEmbedding, ⟨by simpa using hS, ?_⟩, codegree_mapEquiv φ H S⟩
      rwa [codegree_mapEquiv]
  have hne_iff : ((H.mapEquiv φ).edges.biUnion (·.powersetCard (r - 1))).Nonempty ↔
      (H.edges.biUnion (·.powersetCard (r - 1))).Nonempty := by
    rw [shadow_powersetCard_nonempty_iff, shadow_powersetCard_nonempty_iff, edges_mapEquiv]
    simp
  rw [minPosCodegree_def, minPosCodegree_def]
  split_ifs with h₁ h₂ h₂
  · congr 1
  · exact absurd (hne_iff.mp h₁) h₂
  · exact absurd (hne_iff.mpr h₂) h₁
  · rfl

/-- Isomorphic hypergraphs have equal minimum positive codegrees. -/
theorem Iso.minPosCodegree_eq [DecidableEq U] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.minPosCodegree = H.minPosCodegree := by
  rw [← φ.mapEquiv_eq, minPosCodegree_mapEquiv]

end MinCodegree

/-! ### The `(r - 1)`-shadow hypergraph and proper colorability -/

section ShadowAndColoring

variable {r : ℕ} {U V : Type*}

/-- The **`(r - 1)`-shadow hypergraph** `∂H` as a `(r - 1)`-uniform hypergraph on `V`. -/
def shadowHypergraph [DecidableEq V] (H : UniformHypergraph r V) :
    UniformHypergraph (r - 1) V where
  edges := H.shadow
  edge_card _ he := card_eq_of_mem_shadow he

/-- Definitional unfolding of `H.shadowHypergraph`. -/
lemma shadowHypergraph_def [DecidableEq V] (H : UniformHypergraph r V) :
    H.shadowHypergraph = ⟨H.shadow, fun _ he ↦ card_eq_of_mem_shadow he⟩ := by rfl

/-- The hyperedges of `H.shadowHypergraph` are `H.shadow`. -/
@[simp, grind =] lemma edges_shadowHypergraph [DecidableEq V] (H : UniformHypergraph r V) :
    H.shadowHypergraph.edges = H.shadow := by rfl

/-- The shadow hypergraph of `empty r V` is `empty (r - 1) V`. -/
@[simp] lemma shadowHypergraph_empty [DecidableEq V] :
    (empty r V).shadowHypergraph = empty (r - 1) V := by
  ext e; simp

/-- For `1 ≤ r`, `A ∈ H.shadowHypergraph.edges` iff `#A = r - 1` and `A` lies in some edge of
`H`. -/
lemma mem_shadowHypergraph_edges_iff [DecidableEq V] {H : UniformHypergraph r V} (hr : 1 ≤ r)
    {A : Finset V} :
    A ∈ H.shadowHypergraph.edges ↔ #A = r - 1 ∧ ∃ e ∈ H.edges, A ⊆ e :=
  mem_shadow_iff hr

/-- Pushing forward along a bijection commutes with taking the `(r - 1)`-shadow hypergraph. -/
lemma shadowHypergraph_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) :
    (H.mapEquiv φ).shadowHypergraph = H.shadowHypergraph.mapEquiv φ := by
  ext A
  simp only [edges_shadowHypergraph, edges_mapEquiv, shadow_mapEquiv]

/-- Every embedding `F.Embeds H` restricts to an embedding of the `(r - 1)`-shadow hypergraphs
`F.shadowHypergraph.Embeds H.shadowHypergraph`. -/
theorem Embeds.shadowHypergraph [DecidableEq U] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (h : F.Embeds H) :
    F.shadowHypergraph.Embeds H.shadowHypergraph := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun A hA ↦ ?_⟩⟩
  rw [edges_shadowHypergraph] at hA ⊢
  rcases mem_shadow_iff_exists_erase.mp hA with ⟨e, heF, x, hxe, rfl⟩
  have heH : e.image f ∈ H.edges := (isHom_iff.mp hfhom) e heF
  have himg : (e.erase x).image f = (e.image f).erase (f x) := by
    ext w
    simp only [mem_image, mem_erase, ne_eq]
    constructor
    · rintro ⟨u, ⟨hux, hue⟩, rfl⟩
      exact ⟨fun hEq ↦ hux (hfinj hEq), u, hue, rfl⟩
    · rintro ⟨hwfx, u, hue, rfl⟩
      exact ⟨u, ⟨fun hux ↦ hwfx (congrArg f hux), hue⟩, rfl⟩
  rw [himg]
  exact erase_mem_shadow heH (mem_image_of_mem f hxe)

/-- For `2 ≤ r`, the minimum positive `(r - 2)`-codegree of the `(r - 1)`-shadow hypergraph
`G.shadowHypergraph` is at least `G.minPosCodegree`. -/
theorem minPosCodegree_le_minPosCodegree_shadowHypergraph [DecidableEq V]
    {G : UniformHypergraph r V} (hr : 2 ≤ r) :
    G.minPosCodegree ≤ G.shadowHypergraph.minPosCodegree := by
  by_cases hne : G.edges.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have he₀_card : 1 ≤ #e₀ := by rw [G.edge_card e₀ he₀]; omega
    rcases Finset.card_pos.mp he₀_card with ⟨x₀, hx₀⟩
    have hsh_ne : G.shadowHypergraph.edges.Nonempty := ⟨e₀.erase x₀, erase_mem_shadow he₀ hx₀⟩
    refine (le_minPosCodegree_iff_of_nonempty hsh_ne).mpr fun T hT hpos ↦ ?_
    obtain ⟨A, hA_sh, hTA⟩ : ∃ A ∈ G.shadow, T ⊆ A := by
      rw [codegree_def, edges_shadowHypergraph, Nat.succ_le_iff, Finset.card_pos] at hpos
      rcases hpos with ⟨A, hA⟩
      exact ⟨A, (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
    rcases (mem_shadow_iff (by omega)).mp hA_sh with ⟨hA_card, e, heG, hAe⟩
    have hdiff_pos : 0 < #(e \ A) := by
      rw [card_sdiff_of_subset hAe, G.edge_card e heG, hA_card]; omega
    rcases Finset.card_pos.mp hdiff_pos with ⟨y, hy⟩
    rcases mem_sdiff.mp hy with ⟨hye, hyA⟩
    have hyT : y ∉ T := fun h ↦ hyA (hTA h)
    let S : Finset V := insert y T
    have hS_card : #S = r - 1 := by rw [card_insert_of_notMem hyT, hT]; omega
    have hS_sub : S ⊆ e := insert_subset hye (hTA.trans hAe)
    have hS_pos : 1 ≤ G.codegree S := by
      rw [codegree_def]
      exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heG, hS_sub⟩⟩
    have hmin_le : G.minPosCodegree ≤ G.codegree S := G.minPosCodegree_le_codegree hS_card hS_pos
    have hcodeg_le : G.codegree S ≤ G.shadowHypergraph.codegree T := by
      rw [codegree_def, codegree_def]
      refine Finset.card_le_card_of_injOn (fun f ↦ f.erase y) ?_ ?_
      · intro f hf
        rcases mem_filter.mp (mem_coe.mp hf) with ⟨hfG, hSf⟩
        have hyf : y ∈ f := hSf (mem_insert_self y T)
        refine mem_coe.mpr (mem_filter.mpr ⟨erase_mem_shadow hfG hyf, ?_⟩)
        exact subset_erase.mpr ⟨(subset_insert y T).trans hSf, hyT⟩
      · intro f₁ hf₁ f₂ hf₂ hEq
        have hy₁ : y ∈ f₁ := (mem_filter.mp (mem_coe.mp hf₁)).2 (mem_insert_self y T)
        have hy₂ : y ∈ f₂ := (mem_filter.mp (mem_coe.mp hf₂)).2 (mem_insert_self y T)
        rw [← insert_erase hy₁, ← insert_erase hy₂]
        exact congrArg (insert y) hEq
    exact hmin_le.trans hcodeg_le
  · have hemp : G.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [minPosCodegree_eq_zero_iff.mpr hemp]
    exact Nat.zero_le _

/-- `H` is **`c`-colorable** (`H.IsColorable c`) if there exists a vertex coloring `f : V → Fin c`
rendering no hyperedge of `H` monochromatic (`H.toHypergraph.IsProperColoring f`). -/
def IsColorable (H : UniformHypergraph r V) (c : ℕ) : Prop :=
  ∃ f : V → Fin c, H.toHypergraph.IsProperColoring f

/-- Definitional unfolding of `H.IsColorable c`. -/
lemma isColorable_def (H : UniformHypergraph r V) (c : ℕ) :
    H.IsColorable c = ∃ f : V → Fin c, H.toHypergraph.IsProperColoring f := by rfl

/-- Explicit hyperedge-finset characterization of `H.IsColorable c`. -/
lemma isColorable_iff {H : UniformHypergraph r V} {c : ℕ} :
    H.IsColorable c ↔ ∃ f : V → Fin c, ∀ e ∈ H.edges, ∃ u ∈ e, ∃ v ∈ e, f u ≠ f v := by
  simp only [isColorable_def, Hypergraph.isProperColoring_def, toHypergraph_edgeSet,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun e he ↦ ?_⟩
    rcases hf (e : Set V) ⟨e, he, rfl⟩ with ⟨u, hu, v, hv, hne⟩
    exact ⟨u, hu, v, hv, hne⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact hf e he

/-- The empty hypergraph is properly `(c + 1)`-colorable for every `c : ℕ`. -/
@[simp] lemma isColorable_empty_succ (c : ℕ) : (empty r V).IsColorable (c + 1) :=
  isColorable_iff.mpr ⟨fun _ ↦ 0, fun _ he ↦ absurd he (by simp)⟩

/-- Enlarging the number of colors preserves proper colorability. -/
lemma IsColorable.mono_colors {H : UniformHypergraph r V} {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    (hc : H.IsColorable c₁) : H.IsColorable c₂ := by
  rcases isColorable_iff.mp hc with ⟨f, hf⟩
  refine isColorable_iff.mpr ⟨fun v ↦ Fin.castLE hle (f v), fun e he ↦ ?_⟩
  rcases hf e he with ⟨u, hu, v, hv, hne⟩
  exact ⟨u, hu, v, hv, fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))⟩

/-- Proper `c`-colorability pulls back along hypergraph embeddings. -/
theorem IsColorable.of_embeds [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (hemb : F.Embeds H) {c : ℕ} (hc : H.IsColorable c) :
    F.IsColorable c := by
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  rcases isEmbed_iff.mp hg with ⟨_, hghom⟩
  rcases isColorable_iff.mp hc with ⟨f, hf⟩
  refine isColorable_iff.mpr ⟨f ∘ g, fun e he ↦ ?_⟩
  rcases hf (e.image g) ((isHom_iff.mp hghom) e he) with ⟨x, hx, y, hy, hne⟩
  rcases mem_image.mp hx with ⟨u, hu, rfl⟩
  rcases mem_image.mp hy with ⟨v, hv, rfl⟩
  exact ⟨u, hu, v, hv, hne⟩

/-- Isomorphic hypergraphs are simultaneously `c`-colorable or not `c`-colorable. -/
theorem IsColorable.congr {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (hiso : F.IsIso H) (c : ℕ) :
    F.IsColorable c ↔ H.IsColorable c := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact ⟨fun hc ↦ hc.of_embeds φ.symm.isInducedEmbed.isEmbed.embeds,
    fun hc ↦ hc.of_embeds φ.isInducedEmbed.isEmbed.embeds⟩

end ShadowAndColoring

/-! ### Codegree Turán numbers -/

section CodegreeTuranNumbers

variable {r : ℕ} {U V : Type*}

/-- Freeness for a singleton family `{⟨m, F⟩}` reduces to non-embeddability of `F`. -/
@[grind =] lemma isFree_singleton_iff [DecidableEq V] {m : ℕ} {F : UniformHypergraph r (Fin m)}
    {H : UniformHypergraph r V} : H.IsFree {⟨m, F⟩} ↔ ¬ F.Embeds H := by
  rw [isFree_iff]
  exact ⟨fun h ↦ h ⟨m, F⟩ rfl, fun h G hG ↦ by subst hG; exact h⟩

/-- Freeness for a pair family `{⟨m₁, F₁⟩, ⟨m₂, F₂⟩}` reduces to non-embeddability of both
`F₁` and `F₂`. -/
@[grind =] lemma isFree_pair_iff [DecidableEq V] {m₁ m₂ : ℕ} {F₁ : UniformHypergraph r (Fin m₁)}
    {F₂ : UniformHypergraph r (Fin m₂)} {H : UniformHypergraph r V} :
    H.IsFree {⟨m₁, F₁⟩, ⟨m₂, F₂⟩} ↔ ¬ F₁.Embeds H ∧ ¬ F₂.Embeds H := by
  rw [isFree_iff]
  refine ⟨fun h ↦ ⟨h ⟨m₁, F₁⟩ (Or.inl rfl), h ⟨m₂, F₂⟩ (Or.inr rfl)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ G (rfl | rfl)
  · exact h₁
  · exact h₂

/-- The **codegree Turán number** `ex_{r-1}(n, ℱ)`: the maximum minimum `(r - 1)`-codegree among
all `ℱ`-free `r`-uniform hypergraphs on `Fin n` (defaulting to `0` when none exist). -/
noncomputable def minCodegreeTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) : ℕ :=
  (freeHypergraphs r ℱ n).sup minCodegree

/-- Definitional unfolding of `minCodegreeTuranNumber`. -/
lemma minCodegreeTuranNumber_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (n : ℕ) :
    minCodegreeTuranNumber r ℱ n = (freeHypergraphs r ℱ n).sup minCodegree := by rfl

/-- The **positive codegree Turán number** `ex^+_{r-1}(n, ℱ)`: the maximum minimum positive
`(r - 1)`-codegree among all `ℱ`-free `r`-uniform hypergraphs on `Fin n` (defaulting to `0` when
none exist). -/
noncomputable def minPosCodegreeTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) : ℕ :=
  (freeHypergraphs r ℱ n).sup minPosCodegree

/-- Definitional unfolding of `minPosCodegreeTuranNumber`. -/
lemma minPosCodegreeTuranNumber_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (n : ℕ) :
    minPosCodegreeTuranNumber r ℱ n = (freeHypergraphs r ℱ n).sup minPosCodegree := by rfl

/-- Any `ℱ`-free `r`-uniform hypergraph on `Fin n` has `H.minCodegree ≤ minCodegreeTuranNumber`.
-/
theorem minCodegree_le_minCodegreeTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r (Fin n)}
    (hH : H.IsFree ℱ) : H.minCodegree ≤ minCodegreeTuranNumber r ℱ n :=
  minCodegreeTuranNumber_def r ℱ n ▸ Finset.le_sup (f := minCodegree)
    (mem_freeHypergraphs_iff.mpr hH)

/-- Any `ℱ`-free `r`-uniform hypergraph on `Fin n` has
`H.minPosCodegree ≤ minPosCodegreeTuranNumber`. -/
theorem minPosCodegree_le_minPosCodegreeTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r (Fin n)}
    (hH : H.IsFree ℱ) : H.minPosCodegree ≤ minPosCodegreeTuranNumber r ℱ n :=
  minPosCodegreeTuranNumber_def r ℱ n ▸ Finset.le_sup (f := minPosCodegree)
    (mem_freeHypergraphs_iff.mpr hH)

/-- Any `ℱ`-free `r`-uniform hypergraph on a finite vertex type `V` satisfies
`H.minCodegree ≤ minCodegreeTuranNumber r ℱ |V|`. -/
theorem minCodegree_le_minCodegreeTuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r V}
    (hH : H.IsFree ℱ) : H.minCodegree ≤ minCodegreeTuranNumber r ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← minCodegree_mapEquiv φ H]
  exact minCodegree_le_minCodegreeTuranNumber
    (isFree_of_embeds hH (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- Any `ℱ`-free `r`-uniform hypergraph on a finite vertex type `V` satisfies
`H.minPosCodegree ≤ minPosCodegreeTuranNumber r ℱ |V|`. -/
theorem minPosCodegree_le_minPosCodegreeTuranNumber_of_fintype [Fintype V] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {H : UniformHypergraph r V}
    (hH : H.IsFree ℱ) : H.minPosCodegree ≤ minPosCodegreeTuranNumber r ℱ (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← minPosCodegree_mapEquiv φ H]
  exact minPosCodegree_le_minPosCodegreeTuranNumber
    (isFree_of_embeds hH (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)

/-- If `(empty r (Fin n)).IsFree ℱ`, some `ℱ`-free `H` on `Fin n` attains
`minCodegreeTuranNumber r ℱ n`. -/
theorem exists_isFree_minCodegree_eq_minCodegreeTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hempty : (empty r (Fin n)).IsFree ℱ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsFree ℱ ∧ H.minCodegree = minCodegreeTuranNumber r ℱ n := by
  rcases Finset.exists_mem_eq_sup (freeHypergraphs r ℱ n)
    ⟨empty r (Fin n), mem_freeHypergraphs_iff.mpr hempty⟩ minCodegree with ⟨H, hH, hEq⟩
  exact ⟨H, mem_freeHypergraphs_iff.mp hH, by rw [minCodegreeTuranNumber_def, hEq]⟩

/-- If `(empty r (Fin n)).IsFree ℱ`, some `ℱ`-free `H` on `Fin n` attains
`minPosCodegreeTuranNumber r ℱ n`. -/
theorem exists_isFree_minPosCodegree_eq_minPosCodegreeTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hempty : (empty r (Fin n)).IsFree ℱ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsFree ℱ ∧ H.minPosCodegree = minPosCodegreeTuranNumber r ℱ n := by
  rcases Finset.exists_mem_eq_sup (freeHypergraphs r ℱ n)
    ⟨empty r (Fin n), mem_freeHypergraphs_iff.mpr hempty⟩ minPosCodegree with ⟨H, hH, hEq⟩
  exact ⟨H, mem_freeHypergraphs_iff.mp hH, by rw [minPosCodegreeTuranNumber_def, hEq]⟩

/-- `minCodegreeTuranNumber r ℱ n ≤ minPosCodegreeTuranNumber r ℱ n`. -/
theorem minCodegreeTuranNumber_le_minPosCodegreeTuranNumber (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    minCodegreeTuranNumber r ℱ n ≤ minPosCodegreeTuranNumber r ℱ n := by
  rw [minCodegreeTuranNumber_def, minPosCodegreeTuranNumber_def]
  exact Finset.sup_le fun H hH ↦
    (H.minCodegree_le_minPosCodegree).trans (Finset.le_sup hH)

/-- For `1 ≤ r`, `minPosCodegreeTuranNumber r ℱ n ≤ n - (r - 1)`. -/
theorem minPosCodegreeTuranNumber_le_sub {r : ℕ} (hr : 1 ≤ r)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    minPosCodegreeTuranNumber r ℱ n ≤ n - (r - 1) := by
  rw [minPosCodegreeTuranNumber_def]
  exact Finset.sup_le fun H _ ↦ by simpa using H.minPosCodegree_le_card hr

/-- Enlarging the forbidden family does not increase `minCodegreeTuranNumber`. -/
theorem minCodegreeTuranNumber_mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) (n : ℕ) :
    minCodegreeTuranNumber r ℱ₂ n ≤ minCodegreeTuranNumber r ℱ₁ n := by
  rw [minCodegreeTuranNumber_def, minCodegreeTuranNumber_def]
  exact Finset.sup_mono fun _ hG ↦ mem_freeHypergraphs_iff.mpr <|
    isFree_iff.mpr fun F hF ↦ (isFree_iff.mp (mem_freeHypergraphs_iff.mp hG)) F (hsub hF)

/-- Enlarging the forbidden family does not increase `minPosCodegreeTuranNumber`. -/
theorem minPosCodegreeTuranNumber_mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) (n : ℕ) :
    minPosCodegreeTuranNumber r ℱ₂ n ≤ minPosCodegreeTuranNumber r ℱ₁ n := by
  rw [minPosCodegreeTuranNumber_def, minPosCodegreeTuranNumber_def]
  exact Finset.sup_mono fun _ hG ↦ mem_freeHypergraphs_iff.mpr <|
    isFree_iff.mpr fun F hF ↦ (isFree_iff.mp (mem_freeHypergraphs_iff.mp hG)) F (hsub hF)

/-- The single-hypergraph codegree Turán number `ex_{r-1}(n, F)`. -/
noncomputable def singleMinCodegreeTuranNumber [Fintype V] (F : UniformHypergraph r V) (n : ℕ) :
    ℕ :=
  minCodegreeTuranNumber r (singletonFamily F) n

/-- Definitional unfolding of `singleMinCodegreeTuranNumber F n`. -/
lemma singleMinCodegreeTuranNumber_def [Fintype V] (F : UniformHypergraph r V) (n : ℕ) :
    singleMinCodegreeTuranNumber F n = minCodegreeTuranNumber r (singletonFamily F) n := by rfl

/-- The single-hypergraph positive codegree Turán number `ex^+_{r-1}(n, F)`. -/
noncomputable def singleMinPosCodegreeTuranNumber [Fintype V] (F : UniformHypergraph r V)
    (n : ℕ) : ℕ :=
  minPosCodegreeTuranNumber r (singletonFamily F) n

/-- Definitional unfolding of `singleMinPosCodegreeTuranNumber F n`. -/
lemma singleMinPosCodegreeTuranNumber_def [Fintype V] (F : UniformHypergraph r V) (n : ℕ) :
    singleMinPosCodegreeTuranNumber F n = minPosCodegreeTuranNumber r (singletonFamily F) n := by
  rfl

/-- Replacing `{⟨m, F⟩}` by `singletonFamily F` leaves `freeHypergraphs` unchanged. -/
lemma freeHypergraphs_singleton_eq_singletonFamily {m : ℕ} (F : UniformHypergraph r (Fin m))
    (n : ℕ) :
    freeHypergraphs r {⟨m, F⟩} n = freeHypergraphs r (singletonFamily F) n := by
  ext G
  rw [mem_freeHypergraphs_iff, mem_freeHypergraphs_iff, isFree_singleton_iff,
    isFree_singletonFamily_iff]

private lemma singletonFamily_eq_of_isIso [Fintype U] [Fintype V] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) :
    singletonFamily F₁ = singletonFamily F₂ := by
  rcases isIso_iff.mp h with ⟨φ⟩
  ext G
  simp only [singletonFamily_def, Set.mem_ofPred_eq, Fintype.card_congr φ.toEquiv]
  exact ⟨fun ⟨hm, hG⟩ ↦ ⟨hm, h.symm.trans hG⟩, fun ⟨hm, hG⟩ ↦ ⟨hm, h.trans hG⟩⟩

/-- If `F₁.Embeds F₂`, then `singleMinCodegreeTuranNumber F₁ n ≤ singleMinCodegreeTuranNumber F₂ n`.
-/
theorem singleMinCodegreeTuranNumber_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) (n : ℕ) :
    singleMinCodegreeTuranNumber F₁ n ≤ singleMinCodegreeTuranNumber F₂ n := by
  rw [singleMinCodegreeTuranNumber_def, singleMinCodegreeTuranNumber_def,
    minCodegreeTuranNumber_def, minCodegreeTuranNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH ⊢
  exact fun h₂ ↦ hH (h.trans h₂)

/-- If `F₁.Embeds F₂`, then
`singleMinPosCodegreeTuranNumber F₁ n ≤ singleMinPosCodegreeTuranNumber F₂ n`. -/
theorem singleMinPosCodegreeTuranNumber_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} (h : F₁.Embeds F₂) (n : ℕ) :
    singleMinPosCodegreeTuranNumber F₁ n ≤ singleMinPosCodegreeTuranNumber F₂ n := by
  rw [singleMinPosCodegreeTuranNumber_def, singleMinPosCodegreeTuranNumber_def,
    minPosCodegreeTuranNumber_def, minPosCodegreeTuranNumber_def]
  refine Finset.sup_mono fun H hH ↦ ?_
  rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH ⊢
  exact fun h₂ ↦ hH (h.trans h₂)

/-- Isomorphic hypergraphs have equal `singleMinCodegreeTuranNumber`. -/
theorem singleMinCodegreeTuranNumber_congr [Fintype U] [Fintype V] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) (n : ℕ) :
    singleMinCodegreeTuranNumber F₁ n = singleMinCodegreeTuranNumber F₂ n := by
  rw [singleMinCodegreeTuranNumber_def, singleMinCodegreeTuranNumber_def,
    singletonFamily_eq_of_isIso h]

/-- Isomorphic hypergraphs have equal `singleMinPosCodegreeTuranNumber`. -/
theorem singleMinPosCodegreeTuranNumber_congr [Fintype U] [Fintype V] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r V} (h : F₁.IsIso F₂) (n : ℕ) :
    singleMinPosCodegreeTuranNumber F₁ n = singleMinPosCodegreeTuranNumber F₂ n := by
  rw [singleMinPosCodegreeTuranNumber_def, singleMinPosCodegreeTuranNumber_def,
    singletonFamily_eq_of_isIso h]

end CodegreeTuranNumbers

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Separation witness on `Fin 4`: `K_3^{(2)}` with one isolated vertex `3` satisfies
`minCodegree = 0 < 2 = minPosCodegree`. -/
theorem exists_minCodegree_lt_minPosCodegree_fin_four :
    ∃ H : UniformHypergraph 2 (Fin 4),
      H.edges.Nonempty ∧ H.minCodegree = 0 ∧ H.minPosCodegree = 2 := by
  let H : UniformHypergraph 2 (Fin 4) :=
    ⟨{{0, 1}, {1, 2}, {0, 2}}, by
      intro e he
      rcases mem_insert.mp he with rfl | he
      · decide
      · rcases mem_insert.mp he with rfl | he
        · decide
        · rw [mem_singleton.mp he]; decide⟩
  refine ⟨H, ⟨{0, 1}, by simp [H]⟩, ?_, ?_⟩
  · refine Nat.eq_zero_of_le_zero ((H.minCodegree_le_codegree (S := {3}) (by decide)).trans ?_)
    have h0 : H.codegree {3} = 0 := by rw [codegree_def]; decide
    omega
  · refine le_antisymm ?_ ?_
    · refine (H.minPosCodegree_le_codegree (S := {0}) (by decide) ?_).trans ?_
      · rw [codegree_def]; decide
      · rw [codegree_def]; decide
    · refine (le_minPosCodegree_iff_of_nonempty ⟨{0, 1}, by simp [H]⟩).mpr fun S hS hpos ↦ ?_
      rcases card_eq_one.mp hS with ⟨v, rfl⟩
      fin_cases v
      · rw [codegree_def]; decide
      · rw [codegree_def]; decide
      · rw [codegree_def]; decide
      · have h0 : H.codegree {3} = 0 := by rw [codegree_def]; decide
        simp [h0] at hpos

/-- Positive and negative witnesses on `Fin 3` for `IsColorable`: the `3`-uniform single edge is
`2`-colorable, while `K_3^{(2)}` is `3`-colorable but not `2`-colorable. -/
theorem exists_isColorable_and_not_isColorable_fin_three :
    (complete 3 (Fin 3)).IsColorable 2 ∧
      (complete 2 (Fin 3)).IsColorable 3 ∧
      ¬ (complete 2 (Fin 3)).IsColorable 2 := by
  refine ⟨isColorable_iff.mpr ⟨![0, 1, 0], fun e he ↦ ⟨0, ?_, 1, ?_, by decide⟩⟩, ?_, ?_⟩
  · rw [Finset.eq_univ_of_card e (by simpa using (complete 3 (Fin 3)).edge_card e he)]
    exact mem_univ 0
  · rw [Finset.eq_univ_of_card e (by simpa using (complete 3 (Fin 3)).edge_card e he)]
    exact mem_univ 1
  · refine isColorable_iff.mpr ⟨id, fun e he ↦ ?_⟩
    rcases card_eq_two.mp ((complete 2 (Fin 3)).edge_card e he) with ⟨u, v, huv, rfl⟩
    exact ⟨u, mem_insert_self u {v}, v, mem_insert_of_mem (mem_singleton_self v), huv⟩
  · intro hc
    rcases isColorable_iff.mp hc with ⟨f, hf⟩
    have h01 : f 0 ≠ f 1 := by
      rcases hf {0, 1} (mem_edges_complete.mpr (by decide)) with ⟨u, hu, v, hv, huv⟩
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact absurd rfl huv
      · rw [mem_singleton.mp hv] at huv; exact huv
      · rw [mem_singleton.mp hu] at huv; exact huv.symm
      · exact absurd (by rw [mem_singleton.mp hu, mem_singleton.mp hv]) huv
    have h12 : f 1 ≠ f 2 := by
      rcases hf {1, 2} (mem_edges_complete.mpr (by decide)) with ⟨u, hu, v, hv, huv⟩
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact absurd rfl huv
      · rw [mem_singleton.mp hv] at huv; exact huv
      · rw [mem_singleton.mp hu] at huv; exact huv.symm
      · exact absurd (by rw [mem_singleton.mp hu, mem_singleton.mp hv]) huv
    have h02 : f 0 ≠ f 2 := by
      rcases hf {0, 2} (mem_edges_complete.mpr (by decide)) with ⟨u, hu, v, hv, huv⟩
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact absurd rfl huv
      · rw [mem_singleton.mp hv] at huv; exact huv
      · rw [mem_singleton.mp hu] at huv; exact huv.symm
      · exact absurd (by rw [mem_singleton.mp hu, mem_singleton.mp hv]) huv
    simp only [ne_eq, Fin.ext_iff] at h01 h12 h02
    have hl0 := (f 0).isLt
    have hl1 := (f 1).isLt
    have hl2 := (f 2).isLt
    omega

end Witnesses

end TauCeti.UniformHypergraph
