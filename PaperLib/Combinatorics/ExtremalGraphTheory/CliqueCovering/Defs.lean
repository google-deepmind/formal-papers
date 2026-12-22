module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Higher-Order Clique Coverings and Cover Numbers

This module develops higher-order $t$-clique coverings of simple graphs, the $t$-clique cover
number $\mathrm{cc}_t(G)$, basic structural and isomorphism-invariance properties, exact
evaluations for $(t+1)$-clique-free graphs and Turán graphs, the vertex-deletion plus
neighborhood inductive bound, and the canonical open Dau–Milenkovic–Puleo conjecture.

## Main definitions

* `PaperLib.SimpleGraph.IsNCliqueCover`: a finite family `𝒞` of cliques in `G` such that every
  `t`-clique of `G` is contained in some clique of `𝒞`.
* `PaperLib.SimpleGraph.nCliqueCoverNum`: the $t$-clique cover number $\mathrm{cc}_t(G)$ of a
  finite simple graph.
* `PaperLib.SimpleGraph.DauMilenkovicPuleoConjecture`: canonical open conjecture that for
  `4 ≤ t ≤ n`, $\mathrm{cc}_t(G) \le \mathrm{cc}_t(T_{n,t})$ with equality iff $G \simeq T_{n,t}$.

## Main results

* `PaperLib.SimpleGraph.isNCliqueCover_cliqueFinset`, `PaperLib.SimpleGraph.exists_isNCliqueCover`,
  `PaperLib.SimpleGraph.IsNCliqueCover.superset`, `PaperLib.SimpleGraph.IsNCliqueCover.map_iso`:
  existence, monotonicity, and isomorphism pushforward of `t`-clique covers.
* `PaperLib.SimpleGraph.nCliqueCoverNum_le_iff`,
  `PaperLib.SimpleGraph.exists_isNCliqueCover_card_eq`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_le_card_cliqueFinset`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_eq_zero_iff_cliqueFree`: fundamental characterizations of
  `nCliqueCoverNum`.
* `PaperLib.SimpleGraph.nCliqueCoverNum_eq_card_cliqueFinset_of_cliqueFree`,
  `PaperLib.SimpleGraph.Iso.nCliqueCoverNum_eq`, `PaperLib.SimpleGraph.nCliqueCoverNum_turanGraph`,
  `PaperLib.SimpleGraph.nCliqueCoverNum_succ_le_induce_erase_add`: exact evaluations for
  $(t+1)$-clique-free graphs and Turán graphs, isomorphism invariance, and the vertex-deletion
  inductive bound.

## References

* P. Erdős, A. W. Goodman, and L. Pósa, *The representation of a graph by set intersections*,
  Canad. J. Math. 18 (1966), 106–112, DOI: 10.4153/CJM-1966-014-3.
* H. Dau, O. Milenkovic, and G. J. Puleo, *On the triangle clique cover and $K_t$ clique cover
  problems*, Discrete Math. 343 (2020), 111773, DOI: 10.1016/j.disc.2019.111773.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI: 10.1007/978-1-4612-0619-4.
* Yihan Chen, Jialin He, Tianying Xie, *On the $4$-clique cover number of graphs*,
  arXiv:2506.10478 (2025) (source licensed under CC BY 4.0).

## Tags

simple graph, clique cover, Turán graph, extremal graph theory
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Higher-Order `t`-Clique Covers (`IsNCliqueCover`) -/

section IsNCliqueCover

variable {V W : Type*}

/-- A finite collection `𝒞` of vertex subsets is a **`t`-clique cover** of `G` if every member of
`𝒞` is a clique in `G` and every `t`-clique of `G` is contained in at least one member of `𝒞`. -/
def IsNCliqueCover (G : SimpleGraph V) (t : ℕ) (𝒞 : Finset (Finset V)) : Prop :=
  (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ ∀ K : Finset V, G.IsNClique t K → ∃ C ∈ 𝒞, K ⊆ C

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNCliqueCover`. -/
lemma isNCliqueCover_def (G : SimpleGraph V) (t : ℕ) (𝒞 : Finset (Finset V)) :
    IsNCliqueCover G t 𝒞 =
      ((∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧
        ∀ K : Finset V, G.IsNClique t K → ∃ C ∈ 𝒞, K ⊆ C) := by
  rw [IsNCliqueCover]

/-- Logical characterization of `PaperLib.SimpleGraph.IsNCliqueCover`. -/
@[grind =]
theorem isNCliqueCover_iff {G : SimpleGraph V} {t : ℕ} {𝒞 : Finset (Finset V)} :
    IsNCliqueCover G t 𝒞 ↔
      (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧
        ∀ K : Finset V, G.IsNClique t K → ∃ C ∈ 𝒞, K ⊆ C := Iff.rfl

/-- Every member of a `t`-clique cover is a clique in `G`. -/
theorem IsNCliqueCover.isClique {G : SimpleGraph V} {t : ℕ} {𝒞 : Finset (Finset V)}
    (h : IsNCliqueCover G t 𝒞) {C : Finset V} (hC : C ∈ 𝒞) : G.IsClique (C : Set V) :=
  h.1 C hC

/-- Every `t`-clique of `G` is contained in some clique of a `t`-clique cover. -/
theorem IsNCliqueCover.exists_subset {G : SimpleGraph V} {t : ℕ} {𝒞 : Finset (Finset V)}
    (h : IsNCliqueCover G t 𝒞) {K : Finset V} (hK : G.IsNClique t K) : ∃ C ∈ 𝒞, K ⊆ C :=
  h.2 K hK

/-- Adding extra cliques to a `t`-clique cover preserves `PaperLib.SimpleGraph.IsNCliqueCover`. -/
theorem IsNCliqueCover.superset {G : SimpleGraph V} {t : ℕ} {𝒞 𝒟 : Finset (Finset V)}
    (h : IsNCliqueCover G t 𝒞) (hsub : 𝒞 ⊆ 𝒟) (hcl : ∀ C ∈ 𝒟, G.IsClique (C : Set V)) :
    IsNCliqueCover G t 𝒟 :=
  ⟨hcl, fun _ hK ↦ let ⟨C, hC, hKC⟩ := h.exists_subset hK; ⟨C, hsub hC, hKC⟩⟩

/-- Graph isomorphisms push forward `t`-clique covers. -/
theorem IsNCliqueCover.map_iso [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {t : ℕ} {𝒞 : Finset (Finset V)}
    (h : IsNCliqueCover G t 𝒞) :
    IsNCliqueCover H t (𝒞.image (Finset.map e.toEquiv.toEmbedding)) := by
  refine ⟨fun D hD ↦ ?_, fun K hK ↦ ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    rw [Finset.coe_map]
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact e.map_rel_iff.mpr (h.isClique hC ha hb (fun hab ↦ hne (congrArg e hab)))
  · let K₀ : Finset V := K.map e.symm.toEquiv.toEmbedding
    have hK₀ : G.IsNClique t K₀ := by
      refine ⟨?_, by simp [K₀, hK.card_eq]⟩
      rw [Finset.coe_map]
      intro x hx y hy hne
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact e.symm.map_rel_iff.mpr (hK.isClique hu hv (fun huv ↦ hne (congrArg e.symm huv)))
    obtain ⟨C, hC, hK₀C⟩ := h.exists_subset hK₀
    refine ⟨C.map e.toEquiv.toEmbedding, Finset.mem_image_of_mem _ hC, fun w hw ↦ ?_⟩
    have hmem : e.symm w ∈ C := hK₀C (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
    exact Finset.mem_map.mpr ⟨e.symm w, hmem, e.apply_symm_apply w⟩

/-- The finset of all `t`-cliques of `G` forms a `t`-clique cover of `G`. -/
theorem isNCliqueCover_cliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    IsNCliqueCover G t (G.cliqueFinset t) :=
  ⟨fun _ hC ↦ (mem_cliqueFinset_iff.mp hC).isClique,
    fun K hK ↦ ⟨K, mem_cliqueFinset_iff.mpr hK, Finset.Subset.rfl⟩⟩

/-- Every finite simple graph admits a `t`-clique cover for every `t : ℕ`. -/
theorem exists_isNCliqueCover [Finite V] (G : SimpleGraph V) (t : ℕ) :
    ∃ 𝒞 : Finset (Finset V), IsNCliqueCover G t 𝒞 := by
  classical
  have := Fintype.ofFinite V
  exact ⟨G.cliqueFinset t, isNCliqueCover_cliqueFinset G t⟩

end IsNCliqueCover

/-! ### 2. The `t`-Clique Cover Number (`nCliqueCoverNum`) -/

section NCliqueCoverNum

variable {V W : Type*}

/-- The **`t`-clique cover number** $\mathrm{cc}_t(G)$ of a finite simple graph `G`: the minimum
cardinality of a `t`-clique cover of `G`. -/
noncomputable def nCliqueCoverNum [Finite V] (G : SimpleGraph V) (t : ℕ) : ℕ :=
  @Nat.find (fun n ↦ ∃ 𝒞 : Finset (Finset V), 𝒞.card = n ∧ IsNCliqueCover G t 𝒞)
    (Classical.decPred _)
    (let ⟨𝒞, h𝒞⟩ := exists_isNCliqueCover G t; ⟨𝒞.card, 𝒞, rfl, h𝒞⟩)

/-- Definitional expansion of `PaperLib.SimpleGraph.nCliqueCoverNum`. -/
lemma nCliqueCoverNum_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    nCliqueCoverNum G t =
      @Nat.find (fun n ↦ ∃ 𝒞 : Finset (Finset V), 𝒞.card = n ∧ IsNCliqueCover G t 𝒞)
        (Classical.decPred _)
        (let ⟨𝒞, h𝒞⟩ := exists_isNCliqueCover G t; ⟨𝒞.card, 𝒞, rfl, h𝒞⟩) := by
  rw [nCliqueCoverNum]

/-- `nCliqueCoverNum G t ≤ k` if and only if `G` admits a `t`-clique cover of size at most `k`. -/
theorem nCliqueCoverNum_le_iff [Finite V] {G : SimpleGraph V} {t k : ℕ} :
    nCliqueCoverNum G t ≤ k ↔ ∃ 𝒞 : Finset (Finset V), 𝒞.card ≤ k ∧ IsNCliqueCover G t 𝒞 := by
  classical
  change @Nat.find (fun n ↦ ∃ 𝒞 : Finset (Finset V), 𝒞.card = n ∧ IsNCliqueCover G t 𝒞)
    (Classical.decPred _) _ ≤ k ↔ _
  rw [Nat.find_le_iff]
  refine ⟨fun ⟨_, hm, 𝒞, hcard, hcov⟩ ↦ ⟨𝒞, hcard ▸ hm, hcov⟩,
    fun ⟨𝒞, hle, hcov⟩ ↦ ⟨𝒞.card, hle, 𝒞, rfl, hcov⟩⟩

/-- Any `t`-clique cover of `G` witnesses an upper bound on `nCliqueCoverNum G t`. -/
theorem IsNCliqueCover.nCliqueCoverNum_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    {𝒞 : Finset (Finset V)} (h : IsNCliqueCover G t 𝒞) : nCliqueCoverNum G t ≤ 𝒞.card :=
  nCliqueCoverNum_le_iff.mpr ⟨𝒞, le_rfl, h⟩

/-- Every finite simple graph admits an optimal `t`-clique cover attaining `nCliqueCoverNum G t`. -/
theorem exists_isNCliqueCover_card_eq [Finite V] (G : SimpleGraph V) (t : ℕ) :
    ∃ 𝒞 : Finset (Finset V), IsNCliqueCover G t 𝒞 ∧ 𝒞.card = nCliqueCoverNum G t := by
  classical
  obtain ⟨𝒞, hcard, hcov⟩ :=
    @Nat.find_spec (fun n ↦ ∃ 𝒞 : Finset (Finset V), 𝒞.card = n ∧ IsNCliqueCover G t 𝒞)
      (Classical.decPred _) _
  exact ⟨𝒞, hcov, hcard⟩

/-- The `t`-clique cover number is at most the number of `t`-cliques of `G`. -/
theorem nCliqueCoverNum_le_card_cliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    nCliqueCoverNum G t ≤ #(G.cliqueFinset t) :=
  (isNCliqueCover_cliqueFinset G t).nCliqueCoverNum_le

/-- `nCliqueCoverNum G t = 0` if and only if `G` is `t`-clique-free. -/
theorem nCliqueCoverNum_eq_zero_iff_cliqueFree [Finite V] {G : SimpleGraph V} {t : ℕ} :
    nCliqueCoverNum G t = 0 ↔ G.CliqueFree t := by
  rw [← Nat.le_zero, nCliqueCoverNum_le_iff]
  refine ⟨fun ⟨𝒞, hcard, hcov⟩ K hK ↦ ?_, fun hcf ↦ ⟨∅, le_rfl, ?_⟩⟩
  · have h𝒞0 : 𝒞 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨C, hC, _⟩ := hcov.exists_subset hK
    simp [h𝒞0] at hC
  · refine ⟨fun _ hC ↦ (Finset.notMem_empty _ hC).elim, fun K hK ↦ (hcf K hK).elim⟩

/-- In a `(t + 1)`-clique-free finite graph, every clique has size at most `t`, so the
`t`-clique cover number equals the total number of `t`-cliques. -/
theorem nCliqueCoverNum_eq_card_cliqueFinset_of_cliqueFree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (hcf : G.CliqueFree (t + 1)) :
    nCliqueCoverNum G t = #(G.cliqueFinset t) := by
  refine le_antisymm (nCliqueCoverNum_le_card_cliqueFinset G t) ?_
  obtain ⟨𝒞, hcov, hcard⟩ := exists_isNCliqueCover_card_eq G t
  rw [← hcard]
  refine Finset.card_le_card fun K hK ↦ ?_
  have hK' : G.IsNClique t K := mem_cliqueFinset_iff.mp hK
  obtain ⟨C, hC, hKC⟩ := hcov.exists_subset hK'
  have hC_le : C.card ≤ t := by
    by_contra! hlt
    obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq hlt
    exact hcf S ⟨(hcov.isClique hC).subset (Finset.coe_subset.mpr hSC), hScard⟩
  have heq : K = C := Finset.eq_of_subset_of_card_le hKC (hK'.card_eq.symm ▸ hC_le)
  exact heq ▸ hC

private lemma nCliqueCoverNum_le_of_iso [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    nCliqueCoverNum H t ≤ nCliqueCoverNum G t := by
  classical
  obtain ⟨𝒞, hcov, hcard⟩ := exists_isNCliqueCover_card_eq G t
  exact ((hcov.map_iso e).nCliqueCoverNum_le.trans Finset.card_image_le).trans_eq hcard

/-- Graph isomorphisms preserve the `t`-clique cover number. -/
theorem Iso.nCliqueCoverNum_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    nCliqueCoverNum G t = nCliqueCoverNum H t :=
  le_antisymm (nCliqueCoverNum_le_of_iso e.symm t) (nCliqueCoverNum_le_of_iso e t)

/-- For `t > 0`, the `t`-clique cover number of `turanGraph n t` equals its number of
`t`-cliques. -/
theorem nCliqueCoverNum_turanGraph (n t : ℕ) (ht : 0 < t) :
    nCliqueCoverNum (turanGraph n t) t = #((turanGraph n t).cliqueFinset t) :=
  nCliqueCoverNum_eq_card_cliqueFinset_of_cliqueFree (turanGraph_cliqueFree ht)

/-- Deleting a vertex `v` and covering `t`-cliques in its neighborhood bounds the
`(t + 1)`-clique cover number:
`nCliqueCoverNum G (t + 1) ≤ nCliqueCoverNum (G.induce {v}ᶜ) (t + 1) +
nCliqueCoverNum (G.induce (G.neighborSet v)) t`. -/
theorem nCliqueCoverNum_succ_le_induce_erase_add [Finite V] (G : SimpleGraph V) (t : ℕ) (v : V) :
    nCliqueCoverNum G (t + 1) ≤
      nCliqueCoverNum (G.induce ({v}ᶜ : Set V)) (t + 1) +
        nCliqueCoverNum (G.induce (G.neighborSet v)) t := by
  classical
  obtain ⟨𝒞₁, hcov₁, hcard₁⟩ :=
    exists_isNCliqueCover_card_eq (G.induce ({v}ᶜ : Set V)) (t + 1)
  obtain ⟨𝒞₂, hcov₂, hcard₂⟩ :=
    exists_isNCliqueCover_card_eq (G.induce (G.neighborSet v)) t
  let 𝒞₁' : Finset (Finset V) := 𝒞₁.image (Finset.map (.subtype (· ∈ ({v}ᶜ : Set V))))
  let 𝒞₂' : Finset (Finset V) :=
    𝒞₂.image (fun C ↦ insert v (C.map (.subtype (· ∈ G.neighborSet v))))
  have hcov : IsNCliqueCover G (t + 1) (𝒞₁' ∪ 𝒞₂') := by
    refine ⟨fun D hD ↦ ?_, fun K hK ↦ ?_⟩
    · rcases Finset.mem_union.mp hD with hD₁ | hD₂
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD₁
        rw [Finset.coe_map, Function.Embedding.coe_subtype]
        exact isClique_induce_iff.mp (hcov₁.isClique hC)
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD₂
        rw [Finset.coe_insert, isClique_insert]
        refine ⟨?_, fun w hw _ ↦ ?_⟩
        · rw [Finset.coe_map, Function.Embedding.coe_subtype]
          exact isClique_induce_iff.mp (hcov₂.isClique hC)
        · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
          exact u.property
    · by_cases hvK : v ∈ K
      · let K₀ : Finset V := K.erase v
        have hK₀ : G.IsNClique t K₀ := hK.erase_of_mem hvK
        have hK₀_sub : ∀ w ∈ K₀, w ∈ G.neighborSet v := fun w hw ↦
          hK.isClique hvK (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
        let K₂ : Finset (G.neighborSet v) := K₀.subtype (· ∈ G.neighborSet v)
        have hK₂_map : K₂.map (.subtype (· ∈ G.neighborSet v)) = K₀ :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hK₀_sub)
        have hK₂ : (G.induce (G.neighborSet v)).IsNClique t K₂ := by
          rw [isNClique_induce_iff, hK₂_map]
          exact hK₀
        obtain ⟨C, hC, hK₂C⟩ := hcov₂.exists_subset hK₂
        refine ⟨insert v (C.map (.subtype (· ∈ G.neighborSet v))),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC), ?_⟩
        rw [← Finset.insert_erase hvK]
        refine Finset.insert_subset_insert v ?_
        change K₀ ⊆ C.map (.subtype (· ∈ G.neighborSet v))
        exact hK₂_map ▸ Finset.map_subset_map.mpr hK₂C
      · have hK_sub : ∀ w ∈ K, w ∈ ({v}ᶜ : Set V) := fun w hw hEq ↦ hvK (hEq ▸ hw)
        let K₁ : Finset ({v}ᶜ : Set V) := K.subtype (· ∈ ({v}ᶜ : Set V))
        have hK₁_map : K₁.map (.subtype (· ∈ ({v}ᶜ : Set V))) = K :=
          (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hK_sub)
        have hK₁ : (G.induce ({v}ᶜ : Set V)).IsNClique (t + 1) K₁ := by
          rw [isNClique_induce_iff, hK₁_map]
          exact hK
        obtain ⟨C, hC, hK₁C⟩ := hcov₁.exists_subset hK₁
        refine ⟨C.map (.subtype (· ∈ ({v}ᶜ : Set V))),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hC), ?_⟩
        exact hK₁_map ▸ Finset.map_subset_map.mpr hK₁C
  calc
    nCliqueCoverNum G (t + 1) ≤ (𝒞₁' ∪ 𝒞₂').card := hcov.nCliqueCoverNum_le
    _ ≤ 𝒞₁'.card + 𝒞₂'.card := Finset.card_union_le _ _
    _ ≤ 𝒞₁.card + 𝒞₂.card := by
      dsimp only [𝒞₁', 𝒞₂']
      exact add_le_add Finset.card_image_le Finset.card_image_le
    _ = nCliqueCoverNum (G.induce ({v}ᶜ : Set V)) (t + 1) +
          nCliqueCoverNum (G.induce (G.neighborSet v)) t := by rw [hcard₁, hcard₂]

end NCliqueCoverNum

/-! ### 3. The Dau–Milenkovic–Puleo Conjecture -/

section DauMilenkovicPuleo

/-- **Dau–Milenkovic–Puleo Conjecture** (H. Dau, O. Milenkovic, and G. J. Puleo,
"On the triangle clique cover and $K_t$ clique cover problems", *Discrete Math.* 343 (2020),
Conjecture 1): for all integers `4 ≤ t ≤ n` and every `n`-vertex simple graph `G`,
`nCliqueCoverNum G t ≤ nCliqueCoverNum (turanGraph n t) t`, with equality if and only if
`G` is isomorphic to `turanGraph n t`. -/
def DauMilenkovicPuleoConjecture : Prop :=
  ∀ ⦃t n : ℕ⦄, 4 ≤ t → t ≤ n → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n →
    nCliqueCoverNum G t ≤ nCliqueCoverNum (turanGraph n t) t ∧
      (nCliqueCoverNum G t = nCliqueCoverNum (turanGraph n t) t ↔
        Nonempty (G ≃g turanGraph n t))

/-- Definitional expansion of `PaperLib.SimpleGraph.DauMilenkovicPuleoConjecture`. -/
lemma dauMilenkovicPuleoConjecture_def :
    DauMilenkovicPuleoConjecture =
      (∀ ⦃t n : ℕ⦄, 4 ≤ t → t ≤ n → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        Fintype.card V = n →
        nCliqueCoverNum G t ≤ nCliqueCoverNum (turanGraph n t) t ∧
          (nCliqueCoverNum G t = nCliqueCoverNum (turanGraph n t) t ↔
            Nonempty (G ≃g turanGraph n t))) := by
  rw [DauMilenkovicPuleoConjecture]

/-- Logical characterization of `PaperLib.SimpleGraph.DauMilenkovicPuleoConjecture`. -/
theorem dauMilenkovicPuleoConjecture_iff :
    DauMilenkovicPuleoConjecture ↔
      ∀ ⦃t n : ℕ⦄, 4 ≤ t → t ≤ n → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        Fintype.card V = n →
        nCliqueCoverNum G t ≤ nCliqueCoverNum (turanGraph n t) t ∧
          (nCliqueCoverNum G t = nCliqueCoverNum (turanGraph n t) t ↔
            Nonempty (G ≃g turanGraph n t)) := Iff.rfl

end DauMilenkovicPuleo

/-! ### 4. Nontrivial Benchmark Witnesses on `Fin 4` and `Fin 5` -/

section Witnesses

private lemma turanGraph_four_three_isNClique_left :
    (turanGraph 4 3).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) := by
  refine ⟨fun a ha b hb hab ↦ ?_, by decide⟩
  fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]

private lemma turanGraph_four_three_isNClique_right :
    (turanGraph 4 3).IsNClique 3 ({1, 2, 3} : Finset (Fin 4)) := by
  refine ⟨fun a ha b hb hab ↦ ?_, by decide⟩
  fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]

/-- Positive `3`-clique-cover witness on `Fin 4`: `{{0, 1, 2}, {1, 2, 3}}` is a `3`-clique cover
of `turanGraph 4 3`. -/
theorem isNCliqueCover_turanGraph_four_three :
    IsNCliqueCover (turanGraph 4 3) 3 ({{0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
  refine ⟨fun C hC ↦ ?_, fun K hK ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact turanGraph_four_three_isNClique_left.isClique
    · exact turanGraph_four_three_isNClique_right.isClique
  · have hnot03 : ¬ ((0 : Fin 4) ∈ K ∧ (3 : Fin 4) ∈ K) := fun ⟨h0, h3⟩ ↦ by
      have hadj : (turanGraph 4 3).Adj 0 3 := hK.isClique h0 h3 (by decide)
      revert hadj; decide
    have hK_eq : K = {0, 1, 2} ∨ K = {1, 2, 3} := by
      by_cases h3 : (3 : Fin 4) ∈ K
      · right
        have h0 : (0 : Fin 4) ∉ K := fun h0 ↦ hnot03 ⟨h0, h3⟩
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hK.card_eq])
        fin_cases x <;> simp_all
      · left
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hK.card_eq])
        fin_cases x <;> simp_all
    rcases hK_eq with rfl | rfl
    · exact ⟨{0, 1, 2}, by simp, Finset.Subset.rfl⟩
    · exact ⟨{1, 2, 3}, by simp, Finset.Subset.rfl⟩

/-- Negative `3`-clique-cover witness on `Fin 4`: `{{0, 1, 2}}` fails to cover the `3`-clique
`{1, 2, 3}` in `turanGraph 4 3`. -/
theorem not_isNCliqueCover_turanGraph_four_three_singleton :
    ¬ IsNCliqueCover (turanGraph 4 3) 3 ({{0, 1, 2}} : Finset (Finset (Fin 4))) := by
  intro hcov
  obtain ⟨C, hC, hsub⟩ := hcov.exists_subset turanGraph_four_three_isNClique_right
  simp only [Finset.mem_singleton] at hC
  subst hC
  have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := hsub (by decide)
  revert h3; decide

/-- Exact `2`-clique and `3`-clique cover numbers on `turanGraph 4 3`:
`nCliqueCoverNum (turanGraph 4 3) 2 = 2` (strictly smaller than its `5` edges) and
`nCliqueCoverNum (turanGraph 4 3) 3 = 2`. -/
theorem nCliqueCoverNum_turanGraph_four_three :
    nCliqueCoverNum (turanGraph 4 3) 2 = 2 ∧ nCliqueCoverNum (turanGraph 4 3) 3 = 2 := by
  have h2cov : IsNCliqueCover (turanGraph 4 3) 2
      ({{0, 1, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
    refine ⟨isNCliqueCover_turanGraph_four_three.1, fun K hK ↦ ?_⟩
    have hnot03 : ¬ ((0 : Fin 4) ∈ K ∧ (3 : Fin 4) ∈ K) := fun ⟨h0, h3⟩ ↦ by
      have hadj : (turanGraph 4 3).Adj 0 3 := hK.isClique h0 h3 (by decide)
      revert hadj; decide
    by_cases h3 : (3 : Fin 4) ∈ K
    · refine ⟨{1, 2, 3}, by simp, fun x hx ↦ ?_⟩
      have h0 : (0 : Fin 4) ∉ K := fun h0 ↦ hnot03 ⟨h0, h3⟩
      fin_cases x <;> simp_all
    · refine ⟨{0, 1, 2}, by simp, fun x hx ↦ ?_⟩
      fin_cases x <;> simp_all
  have h2_le : nCliqueCoverNum (turanGraph 4 3) 2 ≤ 2 := by
    exact h2cov.nCliqueCoverNum_le.trans (by decide)
  have h2_ge : 2 ≤ nCliqueCoverNum (turanGraph 4 3) 2 := by
    by_contra! hlt
    obtain ⟨𝒞, hcard, hcov⟩ := nCliqueCoverNum_le_iff.mp (Nat.lt_succ_iff.mp hlt)
    have he1 : (turanGraph 4 3).IsNClique 2 ({0, 1} : Finset (Fin 4)) := by
      refine ⟨fun a ha b hb hab ↦ ?_, by decide⟩
      fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]
    have he2 : (turanGraph 4 3).IsNClique 2 ({1, 3} : Finset (Fin 4)) := by
      refine ⟨fun a ha b hb hab ↦ ?_, by decide⟩
      fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]
    obtain ⟨C₁, hC₁, hsub₁⟩ := hcov.exists_subset he1
    obtain ⟨C₂, hC₂, hsub₂⟩ := hcov.exists_subset he2
    have hCeq : C₁ = C₂ := Finset.card_le_one.mp hcard C₁ hC₁ C₂ hC₂
    have h0 : (0 : Fin 4) ∈ C₁ := hsub₁ (by decide)
    have h3 : (3 : Fin 4) ∈ C₁ := hCeq ▸ hsub₂ (by decide)
    have hadj : (turanGraph 4 3).Adj 0 3 := hcov.isClique hC₁ h0 h3 (by decide)
    revert hadj; decide
  have h3_eq : nCliqueCoverNum (turanGraph 4 3) 3 = 2 := by
    rw [nCliqueCoverNum_turanGraph 4 3 (by decide)]
    have hfs : (turanGraph 4 3).cliqueFinset 3 = {{0, 1, 2}, {1, 2, 3}} := by
      ext K
      rw [mem_cliqueFinset_iff]
      refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
      · obtain ⟨C, hC, hKC⟩ := isNCliqueCover_turanGraph_four_three.exists_subset hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC ⊢
        rcases hC with rfl | rfl
        · left; exact Finset.eq_of_subset_of_card_le hKC (by simp [hK.card_eq])
        · right; exact Finset.eq_of_subset_of_card_le hKC (by simp [hK.card_eq])
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl
        · exact turanGraph_four_three_isNClique_left
        · exact turanGraph_four_three_isNClique_right
    rw [hfs]
    decide
  exact ⟨le_antisymm h2_le h2_ge, h3_eq⟩

private lemma turanGraph_five_four_isNClique_left :
    (turanGraph 5 4).IsNClique 4 ({0, 1, 2, 3} : Finset (Fin 5)) := by
  refine ⟨fun a ha b hb hab ↦ ?_, by decide⟩
  fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]

private lemma turanGraph_five_four_isNClique_right :
    (turanGraph 5 4).IsNClique 4 ({1, 2, 3, 4} : Finset (Fin 5)) := by
  refine ⟨fun a ha b hb hab ↦ ?_, by decide⟩
  fin_cases a <;> fin_cases b <;> simp_all [turanGraph_adj]

/-- Benchmark witnesses on `Fin 5`: `turanGraph 5 4` has `4`-clique cover number `2`, whereas
`completeGraph (Fin 5)` has `4`-clique cover number `1 < 2`. -/
private theorem nCliqueCoverNum_five_witnesses :
    nCliqueCoverNum (turanGraph 5 4) 4 = 2 ∧
      nCliqueCoverNum (completeGraph (Fin 5)) 4 = 1 := by
  have hturan : nCliqueCoverNum (turanGraph 5 4) 4 = 2 := by
    rw [nCliqueCoverNum_turanGraph 5 4 (by decide)]
    have hfs : (turanGraph 5 4).cliqueFinset 4 = {{0, 1, 2, 3}, {1, 2, 3, 4}} := by
      ext K
      rw [mem_cliqueFinset_iff]
      refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
      · have hnot04 : ¬ ((0 : Fin 5) ∈ K ∧ (4 : Fin 5) ∈ K) := fun ⟨h0, h4⟩ ↦ by
          have hadj : (turanGraph 5 4).Adj 0 4 := hK.isClique h0 h4 (by decide)
          revert hadj; decide
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h4 : (4 : Fin 5) ∈ K
        · right
          have h0 : (0 : Fin 5) ∉ K := fun h0 ↦ hnot04 ⟨h0, h4⟩
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hK.card_eq])
          fin_cases x <;> simp_all
        · left
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hK.card_eq])
          fin_cases x <;> simp_all
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl
        · exact turanGraph_five_four_isNClique_left
        · exact turanGraph_five_four_isNClique_right
    rw [hfs]
    decide
  have hcomp : nCliqueCoverNum (completeGraph (Fin 5)) 4 = 1 := by
    have hcov : IsNCliqueCover (completeGraph (Fin 5)) 4
        ({Finset.univ} : Finset (Finset (Fin 5))) :=
      ⟨fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ IsClique.top _,
        fun K _ ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.subset_univ K⟩⟩
    have hle : nCliqueCoverNum (completeGraph (Fin 5)) 4 ≤ 1 :=
      hcov.nCliqueCoverNum_le.trans (by simp)
    have hne : nCliqueCoverNum (completeGraph (Fin 5)) 4 ≠ 0 := by
      rw [ne_eq, nCliqueCoverNum_eq_zero_iff_cliqueFree]
      exact IsNClique.not_cliqueFree
        ⟨IsClique.top _, (by decide : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4)⟩
    omega
  exact ⟨hturan, hcomp⟩

/-- Negative witness on `Fin 5`: `turanGraph 5 4` is not covered by `{Finset.univ}` since `0` and
`4` are non-adjacent in `turanGraph 5 4`. -/
theorem not_isNCliqueCover_turanGraph_five_four_univ :
    ¬ IsNCliqueCover (turanGraph 5 4) 4 ({Finset.univ} : Finset (Finset (Fin 5))) := by
  intro hcov
  have hcl : (turanGraph 5 4).IsClique ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) :=
    hcov.isClique (Finset.mem_singleton_self _)
  have hadj : (turanGraph 5 4).Adj 0 4 := hcl (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
  revert hadj; decide

end Witnesses

end PaperLib.SimpleGraph
