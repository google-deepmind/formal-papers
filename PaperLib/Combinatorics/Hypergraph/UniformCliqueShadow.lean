module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Hypergraph.DeCaen
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.RingTheory.Binomial

import PaperLib.Combinatorics.SetFamily.LovaszShadow

/-!
# Uniform Hypergraph Cliques, Subset Links, Lovász Clique Bounds, and Design Shadows

This module develops clique families, subset links, Lovász Kruskal–Katona clique bounds, and
combinatorial design shadows on canonical `q`-uniform hypergraphs (`TauCeti.UniformHypergraph`):

1. **Hypergraph `t`-cliques and simple-graph bridges**: `sized_cliqueFinset`,
   `card_cliqueFinset_complete`, and `cliqueFinset_toUniformHypergraph` (extending
   `TauCeti.UniformHypergraph.cliqueFinset` from `DeCaen`).
2. **Subset links**: `subsetLink`
   (`\mathcal{H}_I = \{e \setminus I : I \subseteq e \in E(\mathcal{H})\}`), disjoint-union
   membership (`mem_edges_subsetLink_iff_of_disjoint`), codegree cardinality
   (`card_edges_subsetLink_eq_codegree`), and clique-link injection
   (`card_cliqueFinset_filter_subset_le_subsetLink`).
3. **Lovász Kruskal–Katona clique bounds**: `cliqueFinset_eq_empty_of_lt`,
   `card_cliqueFinset_le_choose`, `card_cliqueFinset_le_ite_choose`, together with sharpness
   witnesses for `1 ≤ q` (`not_forall_card_cliqueFinset_le_choose_zero`) and for the polynomial
   positivity threshold `((t - 1 : ℕ) : ℝ) ≤ x`
   (`not_forall_card_cliqueFinset_le_choose_of_sub_one_le`).
4. **`q`-uniform shadows of `1`-index `i`-designs (Steiner systems)**: `designShadow`, exact
   `i`-codegree (`codegree_designShadow_of_isTDesign_one`), blockwise `t`-clique decomposition
   (`cliqueFinset_designShadow_of_isTDesign_one`), exact `t`-clique count identities
   (`card_cliqueFinset_designShadow_eq_card_mul_choose`,
   `card_cliqueFinset_designShadow_of_isTDesign_one`,
   `cast_card_cliqueFinset_designShadow_of_isTDesign_one`), sharpness of `i < q`
   (`not_forall_card_cliqueFinset_designShadow_of_eq`), and concrete witnesses on `Fin 4` and
   `Fin 6`.

## Main declarations

* Clique cardinality, complete-hypergraph cliques, and graph bridge (`TauCeti.UniformHypergraph`):
  `sized_cliqueFinset`, `card_cliqueFinset_complete`, `cliqueFinset_toUniformHypergraph`.
* Subset links (`TauCeti.UniformHypergraph`): `subsetLink`, `subsetLink_def`, `edges_subsetLink`,
  `mem_edges_subsetLink_iff`, `disjoint_of_mem_edges_subsetLink`,
  `mem_edges_subsetLink_iff_of_disjoint`, `card_edges_subsetLink_eq_codegree`,
  `card_cliqueFinset_filter_subset_le_subsetLink`.
* Lovász Kruskal–Katona clique bounds (`TauCeti.UniformHypergraph`):
  `cliqueFinset_eq_empty_of_lt`, `card_cliqueFinset_le_choose`, `card_cliqueFinset_le_ite_choose`,
  `not_forall_card_cliqueFinset_le_choose_zero`,
  `not_forall_card_cliqueFinset_le_choose_of_sub_one_le`.
* Design shadows and Steiner `t`-clique counts (`TauCeti.UniformHypergraph`): `designShadow`,
  `designShadow_def`, `edges_designShadow`, `mem_edges_designShadow_iff`,
  `codegree_designShadow_of_isTDesign_one`, `cliqueFinset_designShadow_of_isTDesign_one`,
  `card_cliqueFinset_designShadow_eq_card_mul_choose`,
  `card_cliqueFinset_designShadow_of_isTDesign_one`,
  `cast_card_cliqueFinset_designShadow_of_isTDesign_one`,
  `not_forall_card_cliqueFinset_designShadow_of_eq`,
  `card_cliqueFinset_complete_three_fin_four`,
  `exists_isTDesign_one_designShadow_witness_fin_six`.

## References

* Rachel Kirsch, JD Nir, *A Localized Approach to Generalized Turán Problems*, arXiv:2301.05678
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped FinsetFamily

namespace TauCeti.UniformHypergraph

/-! ### 1. Hypergraph Cliques and Simple-Graph Bridges -/

section CliqueFinset

variable {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Every member of `H.cliqueFinset t` has cardinality `t`. -/
theorem sized_cliqueFinset (H : UniformHypergraph q V) (t : ℕ) :
    (H.cliqueFinset t : Set (Finset V)).Sized t :=
  fun _ hS ↦ (mem_cliqueFinset_iff.mp hS).1

/-- In the complete `q`-uniform hypergraph on `V`, every `t`-element subset of `V` is a
`t`-clique, so `#((complete q V).cliqueFinset t) = (Fintype.card V).choose t`. -/
@[simp]
theorem card_cliqueFinset_complete (q t : ℕ) :
    #((complete q V).cliqueFinset t) = (Fintype.card V).choose t := by
  have heq : (complete q V).cliqueFinset t = univ.powersetCard t := by
    ext S
    simp only [mem_cliqueFinset_iff, mem_powersetCard, subset_univ, true_and,
      and_iff_left_iff_imp]
    exact fun _ _ he ↦ mem_edges_complete.mpr he.2
  rw [heq, card_powersetCard, card_univ]

/-- Bridging `2`-uniform hypergraph cliques with simple-graph cliques: for any finite simple graph
`G`, `G.toUniformHypergraph.cliqueFinset t = G.cliqueFinset t`. -/
@[simp]
theorem cliqueFinset_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    G.toUniformHypergraph.cliqueFinset t = G.cliqueFinset t := by
  ext S
  rw [mem_cliqueFinset_iff, SimpleGraph.mem_cliqueFinset_iff, G.isNClique_iff, and_comm]
  refine and_congr_left fun _ ↦ ⟨fun hsub u hu v hv huv ↦ ?_, fun hcl e he ↦ ?_⟩
  · exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp <|
      hsub _ (mem_powersetCard.mpr ⟨insert_subset hu (singleton_subset_iff.mpr hv), card_pair huv⟩)
  · rcases mem_powersetCard.mp he with ⟨heS, he2⟩
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr <|
      hcl (heS (mem_insert_self u {v})) (heS (mem_insert_of_mem (mem_singleton_self v))) huv

end CliqueFinset

/-! ### 2. Subset Links -/

section SubsetLink

variable {q : ℕ} {V : Type*} [DecidableEq V]

/-- The subset link $\mathcal{H}_I = \{e \setminus I : e \in E(\mathcal{H}),\, I \subseteq e\}$ of
a vertex subset `I : Finset V` in a `q`-uniform hypergraph `H`, forming a `(q - #I)`-uniform
hypergraph on `V`. -/
def subsetLink (H : UniformHypergraph q V) (I : Finset V) : UniformHypergraph (q - #I) V where
  edges := (H.edges.filter (I ⊆ ·)).image (· \ I)
  edge_card f hf := by
    rcases mem_image.mp hf with ⟨e, he, rfl⟩
    rcases mem_filter.mp he with ⟨heH, hIe⟩
    rw [card_sdiff_of_subset hIe, H.edge_card e heH]

/-- Definitional unfolding of `TauCeti.UniformHypergraph.subsetLink`. -/
theorem subsetLink_def (H : UniformHypergraph q V) (I : Finset V) :
    H.subsetLink I =
      ⟨(H.edges.filter (I ⊆ ·)).image (· \ I), fun f hf ↦ by
        rcases mem_image.mp hf with ⟨e, he, rfl⟩
        rcases mem_filter.mp he with ⟨heH, hIe⟩
        rw [card_sdiff_of_subset hIe, H.edge_card e heH]⟩ := by rfl

/-- The hyperedge finset of `H.subsetLink I` is `(H.edges.filter (I ⊆ ·)).image (· \ I)`. -/
theorem edges_subsetLink (H : UniformHypergraph q V) (I : Finset V) :
    (H.subsetLink I).edges = (H.edges.filter (I ⊆ ·)).image (· \ I) := by rfl

@[simp, grind =]
theorem mem_edges_subsetLink_iff {H : UniformHypergraph q V} {I f : Finset V} :
    f ∈ (H.subsetLink I).edges ↔ ∃ e ∈ H.edges, I ⊆ e ∧ e \ I = f := by
  simp [edges_subsetLink, and_assoc]

/-- Every hyperedge of `H.subsetLink I` is disjoint from `I`. -/
theorem disjoint_of_mem_edges_subsetLink {H : UniformHypergraph q V} {I f : Finset V}
    (hf : f ∈ (H.subsetLink I).edges) : Disjoint I f := by
  obtain ⟨e, _, _, rfl⟩ := mem_edges_subsetLink_iff.mp hf
  exact disjoint_sdiff_self_right

/-- For `f` disjoint from `I`, `f` belongs to `(H.subsetLink I).edges` if and only if `I ∪ f` is a
hyperedge of `H`. -/
theorem mem_edges_subsetLink_iff_of_disjoint {H : UniformHypergraph q V} {I f : Finset V}
    (hIf : Disjoint I f) : f ∈ (H.subsetLink I).edges ↔ I ∪ f ∈ H.edges := by
  rw [mem_edges_subsetLink_iff]
  refine ⟨fun ⟨e, he, hIe, hef⟩ ↦ ?_, fun huf ↦ ⟨I ∪ f, huf, subset_union_left, ?_⟩⟩
  · have heq : I ∪ f = e := by rw [← hef, union_comm, sdiff_union_of_subset hIe]
    rwa [heq]
  · ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hx, hxI⟩ ↦ hx.resolve_left hxI,
      fun hxf ↦ ⟨Or.inr hxf, disjoint_right.mp hIf hxf⟩⟩

/-- Removing `I` bijects the hyperedges of `H` containing `I` onto `(H.subsetLink I).edges`, so
`#(H.subsetLink I).edges = H.codegree I`. -/
theorem card_edges_subsetLink_eq_codegree (H : UniformHypergraph q V) (I : Finset V) :
    #(H.subsetLink I).edges = H.codegree I := by
  rw [edges_subsetLink, H.codegree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
    ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq]

/-- When `#I ≤ q`, removing `I` injects the `t`-cliques of `H` containing `I` into the
`(t - #I)`-cliques of `H.subsetLink I`:
`#((H.cliqueFinset t).filter (I ⊆ ·)) ≤ #((H.subsetLink I).cliqueFinset (t - #I))`. -/
theorem card_cliqueFinset_filter_subset_le_subsetLink [Fintype V] (H : UniformHypergraph q V)
    {I : Finset V} (hIq : #I ≤ q) (t : ℕ) :
    #((H.cliqueFinset t).filter (I ⊆ ·)) ≤ #((H.subsetLink I).cliqueFinset (t - #I)) := by
  have hsub : ((H.cliqueFinset t).filter (I ⊆ ·)).image (· \ I) ⊆
      (H.subsetLink I).cliqueFinset (t - #I) := by
    intro S hS
    rcases mem_image.mp hS with ⟨T, hT, rfl⟩
    rcases mem_filter.mp hT with ⟨hTcl, hIT⟩
    rcases mem_cliqueFinset_iff.mp hTcl with ⟨hTcard, hTedges⟩
    rw [mem_cliqueFinset_iff]
    refine ⟨by rw [card_sdiff_of_subset hIT, hTcard], fun f hf ↦ ?_⟩
    rcases mem_powersetCard.mp hf with ⟨hfS, hfcard⟩
    have hdisj : Disjoint I f := disjoint_of_subset_right hfS disjoint_sdiff_self_right
    rw [mem_edges_subsetLink_iff_of_disjoint hdisj]
    refine hTedges _ (mem_powersetCard.mpr ⟨union_subset hIT (hfS.trans sdiff_subset), ?_⟩)
    rw [card_union_of_disjoint hdisj, hfcard]
    omega
  have hinj : Set.InjOn (· \ I) ((H.cliqueFinset t).filter (I ⊆ ·)) := fun T₁ hT₁ T₂ hT₂ hEq ↦ by
    dsimp only at hEq
    rw [← sdiff_union_of_subset (mem_filter.mp hT₁).2,
      ← sdiff_union_of_subset (mem_filter.mp hT₂).2, hEq]
  calc #((H.cliqueFinset t).filter (I ⊆ ·))
      = #(((H.cliqueFinset t).filter (I ⊆ ·)).image (· \ I)) := (card_image_of_injOn hinj).symm
    _ ≤ #((H.subsetLink I).cliqueFinset (t - #I)) := card_le_card hsub

end SubsetLink

/-! ### 3. Lovász Kruskal–Katona Clique Bounds -/

section LovaszCliqueBound

private lemma exists_superset_of_mem_shadow_iterate {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) {𝒢 : Finset (Finset V)} {B : Finset V},
      B ∈ (∂^[k] 𝒢) → ∃ S ∈ 𝒢, B ⊆ S
  | 0, _, B, hB => ⟨B, hB, Subset.rfl⟩
  | k + 1, _, _, hB => by
    rw [Function.iterate_succ_apply'] at hB
    obtain ⟨C, hC, a, _, rfl⟩ := mem_shadow_iff.mp hB
    obtain ⟨S, hS, hCS⟩ := exists_superset_of_mem_shadow_iterate k hC
    exact ⟨S, hS, (erase_subset a C).trans hCS⟩

private lemma le_and_card_cliqueFinset_le_choose_of_nonempty {q : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph q V) {t : ℕ} {x : ℝ}
    (hq : 1 ≤ q) (hqt : q ≤ t) (hx : ((q - 1 : ℕ) : ℝ) ≤ x)
    (hm : (#H.edges : ℝ) ≤ Ring.choose x q) (hne : (H.cliqueFinset t).Nonempty) :
    (t : ℝ) ≤ x ∧ (#(H.cliqueFinset t) : ℝ) ≤ Ring.choose x t := by
  have ht1 : 1 ≤ t := hq.trans hqt
  obtain ⟨y, hy_ge, hy_eq⟩ := Ring.exists_choose_real_eq ht1
    (Nat.cast_nonneg #(H.cliqueFinset t))
  have ht_le_y : (t : ℝ) ≤ y := by
    have h1 : Ring.choose (t : ℝ) t ≤ Ring.choose y t := by
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, hy_eq]
      exact_mod_cast card_pos.mpr hne
    exact (Ring.strictMonoOn_choose_real ht1).le_iff_le
      (Set.mem_Ici.mpr (by exact_mod_cast Nat.sub_le t 1)) (Set.mem_Ici.mpr hy_ge) |>.mp h1
  have hshad_le : Ring.choose y q ≤ (#(∂^[t - q] (H.cliqueFinset t)) : ℝ) := by
    have hstep := Finset.choose_sub_le_card_shadow_iterate (Nat.sub_le t q) ht_le_y
      (H.sized_cliqueFinset t) hy_eq.le
    rwa [show t - (t - q) = q by omega] at hstep
  have hshad_sub : ∂^[t - q] (H.cliqueFinset t) ⊆ H.edges := fun e he ↦ by
    have hcard_e : #e = q := by
      have hsz := (H.sized_cliqueFinset t).shadow_iterate (k := t - q) he
      omega
    obtain ⟨S, hS, heS⟩ := exists_superset_of_mem_shadow_iterate (t - q) he
    exact (mem_cliqueFinset_iff.mp hS).2 _ (mem_powersetCard.mpr ⟨heS, hcard_e⟩)
  have hy_q_ge : ((q - 1 : ℕ) : ℝ) ≤ y :=
    (by exact_mod_cast (by omega : q - 1 ≤ t) : ((q - 1 : ℕ) : ℝ) ≤ (t : ℝ)).trans ht_le_y
  have hchoose_le : Ring.choose y q ≤ Ring.choose x q :=
    (hshad_le.trans (by exact_mod_cast card_le_card hshad_sub)).trans hm
  have hyx : y ≤ x := (Ring.strictMonoOn_choose_real hq).le_iff_le
    (Set.mem_Ici.mpr hy_q_ge) (Set.mem_Ici.mpr hx) |>.mp hchoose_le
  refine ⟨ht_le_y.trans hyx, ?_⟩
  rw [← hy_eq]
  exact (Ring.strictMonoOn_choose_real ht1).monotoneOn
    (Set.mem_Ici.mpr hy_ge) (Set.mem_Ici.mpr (hy_ge.trans hyx)) hyx

/-- If `1 ≤ q ≤ t`, `((q - 1 : ℕ) : ℝ) ≤ x < t`, and `(#H.edges : ℝ) ≤ Ring.choose x q`, then `H`
contains no `t`-cliques (`H.cliqueFinset t = ∅`). -/
theorem cliqueFinset_eq_empty_of_lt {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) {t : ℕ} {x : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t)
    (hx : ((q - 1 : ℕ) : ℝ) ≤ x) (hxt : x < (t : ℝ)) (hm : (#H.edges : ℝ) ≤ Ring.choose x q) :
    H.cliqueFinset t = ∅ := by
  by_contra hne
  exact not_le_of_gt hxt
    (le_and_card_cliqueFinset_le_choose_of_nonempty H hq hqt hx hm
      (ne_empty_iff_nonempty.mp hne)).1

/-- **Lovász Kruskal–Katona Clique Bound (`Ring.choose` form)**: for integers `1 ≤ q ≤ t`, any
`q`-uniform hypergraph `H` on a finite vertex type `V`, and any real number
`((t - 1 : ℕ) : ℝ) ≤ x` with `(#H.edges : ℝ) ≤ Ring.choose x q`, the number of `t`-cliques
satisfies `(#(H.cliqueFinset t) : ℝ) ≤ Ring.choose x t`. -/
theorem card_cliqueFinset_le_choose {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) {t : ℕ} {x : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t)
    (hx : ((t - 1 : ℕ) : ℝ) ≤ x) (hm : (#H.edges : ℝ) ≤ Ring.choose x q) :
    (#(H.cliqueFinset t) : ℝ) ≤ Ring.choose x t := by
  by_cases hne : (H.cliqueFinset t).Nonempty
  · have hxq : ((q - 1 : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.sub_le_sub_right hqt 1 :
        ((q - 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ)).trans hx
    exact (le_and_card_cliqueFinset_le_choose_of_nonempty H hq hqt hxq hm hne).2
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    exact Ring.choose_real_nonneg_of_sub_one_le hx

/-- **Truncated Lovász Kruskal–Katona Clique Bound**: for integers `1 ≤ q ≤ t`, any `q`-uniform
hypergraph `H` on a finite vertex type `V`, and any real number `((q - 1 : ℕ) : ℝ) ≤ x` with
`(#H.edges : ℝ) ≤ Ring.choose x q`,
`(#(H.cliqueFinset t) : ℝ) ≤ if ((t - 1 : ℕ) : ℝ) ≤ x then Ring.choose x t else 0`. -/
theorem card_cliqueFinset_le_ite_choose {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) {t : ℕ} {x : ℝ} (hq : 1 ≤ q) (hqt : q ≤ t)
    (hx : ((q - 1 : ℕ) : ℝ) ≤ x) (hm : (#H.edges : ℝ) ≤ Ring.choose x q) :
    (#(H.cliqueFinset t) : ℝ) ≤ if ((t - 1 : ℕ) : ℝ) ≤ x then Ring.choose x t else 0 := by
  split_ifs with hxt
  · exact H.card_cliqueFinset_le_choose hq hqt hxt hm
  · push Not at hxt
    have hlt : x < (t : ℝ) := hxt.trans_le (by exact_mod_cast Nat.sub_le t 1)
    rw [H.cliqueFinset_eq_empty_of_lt hq hqt hx hlt hm, card_empty, Nat.cast_zero]

/-- Sharpness of the `1 ≤ q` hypothesis in `card_cliqueFinset_le_choose`: at `q = 0`, `t = 1`,
`x = 0`, and `H = complete 0 (Fin 1)`, both `((t - 1 : ℕ) : ℝ) ≤ x` and
`(#H.edges : ℝ) ≤ Ring.choose x 0` hold (`1 ≤ 1`), while
`(#(H.cliqueFinset 1) : ℝ) = 1 > 0 = Ring.choose 0 1`. -/
theorem not_forall_card_cliqueFinset_le_choose_zero :
    ¬ ∀ (t : ℕ) (x : ℝ) (H : UniformHypergraph 0 (Fin 1)),
      0 ≤ t → ((t - 1 : ℕ) : ℝ) ≤ x → (#H.edges : ℝ) ≤ Ring.choose x 0 →
        (#(H.cliqueFinset t) : ℝ) ≤ Ring.choose x t := by
  intro h
  have hspec := h 1 0 (complete 0 (Fin 1)) (by omega) (by norm_num)
    (by rw [card_edges_complete, Fintype.card_fin, Ring.choose_zero_right]; norm_num)
  have h01 : Ring.choose (0 : ℝ) 1 = 0 := by rw [Ring.choose_one_right]
  rw [card_cliqueFinset_complete, Fintype.card_fin, Nat.choose_self, Nat.cast_one, h01] at hspec
  linarith

/-- Sharpness of the threshold `((t - 1 : ℕ) : ℝ) ≤ x` in `card_cliqueFinset_le_choose`
(explaining the `0` branch of `card_cliqueFinset_le_ite_choose`): at `q = 2`, `t = 3`,
`x = 3 / 2`, and `H = empty 2 (Fin 3)`, `((q - 1 : ℕ) : ℝ) ≤ x` and
`(#H.edges : ℝ) ≤ Ring.choose x 2` hold (`0 ≤ 3 / 8`), while
`Ring.choose (3 / 2) 3 = -1 / 16 < 0 = (#(H.cliqueFinset 3) : ℝ)`. -/
theorem not_forall_card_cliqueFinset_le_choose_of_sub_one_le :
    ¬ ∀ (q t : ℕ) (x : ℝ) (H : UniformHypergraph q (Fin 3)),
      1 ≤ q → q ≤ t → ((q - 1 : ℕ) : ℝ) ≤ x → (#H.edges : ℝ) ≤ Ring.choose x q →
        (#(H.cliqueFinset t) : ℝ) ≤ Ring.choose x t := by
  intro h
  have h2 : Ring.choose (3 / 2 : ℝ) 2 = 3 / 8 := by
    rw [Ring.choose_real_eq_prod]
    simp [Finset.prod_range_succ, Nat.factorial]
    norm_num
  have h3 : Ring.choose (3 / 2 : ℝ) 3 = -1 / 16 := by
    rw [Ring.choose_real_eq_prod]
    simp [Finset.prod_range_succ, Nat.factorial]
    norm_num
  have hspec := h 2 3 (3 / 2) (empty 2 (Fin 3)) (by omega) (by omega) (by norm_num)
    (by rw [edges_empty, card_empty, Nat.cast_zero, h2]; norm_num)
  have hempty : ((empty 2 (Fin 3)).cliqueFinset 3) = ∅ := by
    refine eq_empty_of_forall_notMem fun S hS ↦ ?_
    rcases mem_cliqueFinset_iff.mp hS with ⟨hSc, hSsub⟩
    obtain ⟨e, heS, hec⟩ := exists_subset_card_eq (by omega : 2 ≤ #S)
    have hmem := hSsub _ (mem_powersetCard.mpr ⟨heS, hec⟩)
    simp [edges_empty] at hmem
  rw [hempty, card_empty, Nat.cast_zero, h3] at hspec
  linarith

end LovaszCliqueBound

/-! ### 4. Design Shadows and Clique Counts of Steiner Systems -/

section DesignShadow

variable {V : Type*}

/-- The `q`-uniform shadow hypergraph of a finite block family `B : Finset (Finset V)`, whose
hyperedges are all `q`-element subsets contained in at least one block `β ∈ B`. -/
def designShadow [DecidableEq V] (q : ℕ) (B : Finset (Finset V)) : UniformHypergraph q V where
  edges := B.biUnion (·.powersetCard q)
  edge_card _ he := by
    rcases mem_biUnion.mp he with ⟨_, _, heβ⟩
    exact (mem_powersetCard.mp heβ).2

/-- Definitional unfolding of `TauCeti.UniformHypergraph.designShadow`. -/
theorem designShadow_def [DecidableEq V] (q : ℕ) (B : Finset (Finset V)) :
    designShadow q B =
      ⟨B.biUnion (·.powersetCard q), fun _ he ↦ by
        rcases mem_biUnion.mp he with ⟨_, _, heβ⟩
        exact (mem_powersetCard.mp heβ).2⟩ := by rfl

/-- The hyperedge finset of `designShadow q B` is `B.biUnion (·.powersetCard q)`. -/
theorem edges_designShadow [DecidableEq V] (q : ℕ) (B : Finset (Finset V)) :
    (designShadow q B).edges = B.biUnion (·.powersetCard q) := by rfl

@[simp, grind =]
theorem mem_edges_designShadow_iff [DecidableEq V] {q : ℕ} {B : Finset (Finset V)}
    {e : Finset V} :
    e ∈ (designShadow q B).edges ↔ #e = q ∧ ∃ β ∈ B, e ⊆ β := by
  rw [edges_designShadow, mem_biUnion]
  refine ⟨fun ⟨β, hβ, he⟩ ↦ ⟨(mem_powersetCard.mp he).2, β, hβ, (mem_powersetCard.mp he).1⟩,
    fun ⟨hec, β, hβ, heβ⟩ ↦ ⟨β, hβ, mem_powersetCard.mpr ⟨heβ, hec⟩⟩⟩

private lemma eq_of_subset_blocks_isTDesign_one [Fintype V]
    {i n r : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign i n r 1)
    {J β₁ β₂ : Finset V} (hJi : i ≤ #J) (hβ₁ : β₁ ∈ B) (hβ₂ : β₂ ∈ B)
    (hJ₁ : J ⊆ β₁) (hJ₂ : J ⊆ β₂) : β₁ = β₂ := by
  classical
  obtain ⟨I, hIJ, hIc⟩ := exists_subset_card_eq hJi
  obtain ⟨β₀, hβ₀⟩ := card_eq_one.mp (hB.card_filter_subset_eq hIc)
  have h1 : β₁ ∈ ({β₀} : Finset (Finset V)) := hβ₀ ▸ mem_filter.mpr ⟨hβ₁, hIJ.trans hJ₁⟩
  have h2 : β₂ ∈ ({β₀} : Finset (Finset V)) := hβ₀ ▸ mem_filter.mpr ⟨hβ₂, hIJ.trans hJ₂⟩
  exact (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm

/-- For an `i`-`(n, r, 1)`-design `B` and `i ≤ q`, every `i`-element subset `I ⊆ V` lies in a
unique block of `B`, so its codegree in `designShadow q B` equals `(r - i).choose (q - i)`. -/
theorem codegree_designShadow_of_isTDesign_one [Fintype V] [DecidableEq V]
    {i n r q : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign i n r 1) (hiq : i ≤ q)
    {I : Finset V} (hI : #I = i) :
    (designShadow q B).codegree I = (r - i).choose (q - i) := by
  obtain ⟨β₀, hβ₀_eq⟩ := card_eq_one.mp (hB.card_filter_subset_eq hI)
  have hβ₀_mem : β₀ ∈ B ∧ I ⊆ β₀ := mem_filter.mp (hβ₀_eq ▸ mem_singleton_self β₀)
  have hfilt : ((designShadow q B).edges).filter (I ⊆ ·) =
      (β₀.powersetCard q).filter (I ⊆ ·) := by
    ext e
    simp only [mem_filter, mem_edges_designShadow_iff, mem_powersetCard]
    refine ⟨fun ⟨⟨hec, β, hβ, heβ⟩, hIe⟩ ↦ ?_,
      fun ⟨⟨heβ₀, hec⟩, hIe⟩ ↦ ⟨⟨hec, β₀, hβ₀_mem.1, heβ₀⟩, hIe⟩⟩
    have hβ_eq : β = β₀ := mem_singleton.mp (hβ₀_eq ▸ mem_filter.mpr ⟨hβ, hIe.trans heβ⟩)
    exact ⟨⟨hβ_eq ▸ heβ, hec⟩, hIe⟩
  rw [(designShadow q B).codegree_def, hfilt,
    card_filter_powersetCard_subset I β₀ q hβ₀_mem.2 (hI ▸ hiq),
    hB.card_block hβ₀_mem.1, hI]

/-- For an `i`-`(n, r, 1)`-design `B` and integers `i < q ≤ t`, the `t`-cliques of
`designShadow q B` are precisely the `t`-element subsets contained in individual blocks of `B`:
`(designShadow q B).cliqueFinset t = B.biUnion (·.powersetCard t)`. -/
theorem cliqueFinset_designShadow_of_isTDesign_one [Fintype V] [DecidableEq V]
    {i n r q t : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign i n r 1)
    (hiq : i < q) (hqt : q ≤ t) :
    (designShadow q B).cliqueFinset t = B.biUnion (·.powersetCard t) := by
  ext T
  rw [mem_cliqueFinset_iff, mem_biUnion]
  refine ⟨fun ⟨hTc, hTsub⟩ ↦ ?_, fun ⟨β, hβ, hTβ⟩ ↦ ?_⟩
  · obtain ⟨e₀, he₀T, he₀c⟩ := exists_subset_card_eq (hTc ▸ hqt)
    obtain ⟨_, β₀, hβ₀, he₀β₀⟩ := mem_edges_designShadow_iff.mp
      (hTsub _ (mem_powersetCard.mpr ⟨he₀T, he₀c⟩))
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #e₀)
    let J := e₀.erase y
    have hJc : #J = q - 1 := by rw [card_erase_of_mem hy, he₀c]
    have hJβ₀ : J ⊆ β₀ := (erase_subset y e₀).trans he₀β₀
    refine ⟨β₀, hβ₀, mem_powersetCard.mpr ⟨fun x hxT ↦ ?_, hTc⟩⟩
    by_cases hxe₀ : x ∈ e₀
    · exact he₀β₀ hxe₀
    · have hxJ : x ∉ J := fun hxJ ↦ hxe₀ (erase_subset y e₀ hxJ)
      let e₁ := insert x J
      have he₁T : e₁ ⊆ T := insert_subset hxT ((erase_subset y e₀).trans he₀T)
      have he₁c : #e₁ = q := by rw [card_insert_of_notMem hxJ, hJc]; omega
      obtain ⟨_, β₁, hβ₁, he₁β₁⟩ := mem_edges_designShadow_iff.mp
        (hTsub _ (mem_powersetCard.mpr ⟨he₁T, he₁c⟩))
      have hβ_eq : β₁ = β₀ := eq_of_subset_blocks_isTDesign_one hB (by omega : i ≤ #J)
        hβ₁ hβ₀ ((subset_insert x J).trans he₁β₁) hJβ₀
      exact hβ_eq ▸ he₁β₁ (mem_insert_self x J)
  · rcases mem_powersetCard.mp hTβ with ⟨hTsub, hTc⟩
    refine ⟨hTc, fun e he ↦ ?_⟩
    rcases mem_powersetCard.mp he with ⟨heT, hec⟩
    exact mem_edges_designShadow_iff.mpr ⟨hec, β, hβ, heT.trans hTsub⟩

/-- For an `i`-`(n, r, 1)`-design `B` and `i < q ≤ t`, distinct blocks share fewer than `i` points
and hence share no `t`-element subsets, so
`#((designShadow q B).cliqueFinset t) = #B * r.choose t`. -/
theorem card_cliqueFinset_designShadow_eq_card_mul_choose [Fintype V] [DecidableEq V]
    {i n r q t : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign i n r 1)
    (hiq : i < q) (hqt : q ≤ t) :
    #((designShadow q B).cliqueFinset t) = #B * r.choose t := by
  rw [cliqueFinset_designShadow_of_isTDesign_one hB hiq hqt]
  have hdisj : (B : Set (Finset V)).PairwiseDisjoint (·.powersetCard t) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    refine disjoint_left.mpr fun T hT₁ hT₂ ↦ hne ?_
    rcases mem_powersetCard.mp hT₁ with ⟨hsub₁, hTc⟩
    exact eq_of_subset_blocks_isTDesign_one hB (by omega : i ≤ #T) hβ₁ hβ₂
      hsub₁ (mem_powersetCard.mp hT₂).1
  rw [card_biUnion hdisj]
  have hsum : ∑ β ∈ B, #(β.powersetCard t) = ∑ _β ∈ B, r.choose t :=
    sum_congr rfl fun β hβ ↦ by rw [card_powersetCard, hB.card_block hβ]
  rw [hsum, sum_const, smul_eq_mul]

/-- Exact `t`-clique count identity for the `q`-uniform shadow of an `i`-`(n, r, 1)`-design when
`i < q ≤ t`:
`#((designShadow q B).cliqueFinset t) * r.choose i = n.choose i * r.choose t`. -/
theorem card_cliqueFinset_designShadow_of_isTDesign_one [Fintype V] [DecidableEq V]
    {i n r q t : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign i n r 1)
    (hiq : i < q) (hqt : q ≤ t) :
    #((designShadow q B).cliqueFinset t) * r.choose i = n.choose i * r.choose t := by
  have hblocks := hB.card_mul_choose_eq
  rw [one_mul] at hblocks
  calc #((designShadow q B).cliqueFinset t) * r.choose i
      = (#B * r.choose t) * r.choose i := by
        rw [card_cliqueFinset_designShadow_eq_card_mul_choose hB hiq hqt]
    _ = (#B * r.choose i) * r.choose t := by ring
    _ = n.choose i * r.choose t := by rw [hblocks]

/-- Real division form of `card_cliqueFinset_designShadow_of_isTDesign_one`: for an
`i`-`(n, r, 1)`-design `B` with `i < q ≤ t` and `i ≤ r`,
`(#((designShadow q B).cliqueFinset t) : ℝ)` equals
`(n.choose i : ℝ) / (r.choose i : ℝ) * (r.choose t : ℝ)`. -/
theorem cast_card_cliqueFinset_designShadow_of_isTDesign_one [Fintype V] [DecidableEq V]
    {i n r q t : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign i n r 1)
    (hiq : i < q) (hqt : q ≤ t) (hir : i ≤ r) :
    (#((designShadow q B).cliqueFinset t) : ℝ) =
      (n.choose i : ℝ) / (r.choose i : ℝ) * (r.choose t : ℝ) := by
  have hmul : (#((designShadow q B).cliqueFinset t) : ℝ) * (r.choose i : ℝ) =
      (n.choose i : ℝ) * (r.choose t : ℝ) := by
    exact_mod_cast card_cliqueFinset_designShadow_of_isTDesign_one hB hiq hqt
  have hne : (r.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hir).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  exact hmul

/-- Sharpness of the strict inequality `i < q` in
`card_cliqueFinset_designShadow_of_isTDesign_one`: on `Fin 3`, the complete `2`-uniform block
family `B = univ.powersetCard 2` forms a `2`-`(3, 2, 1)`-design, yet at `q = i = 2` and `t = 3`,
`designShadow 2 B` has `1` `3`-clique (`Fin 3` itself, formed across three blocks) while
`3.choose 2 * 2.choose 3 = 0`. -/
theorem not_forall_card_cliqueFinset_designShadow_of_eq :
    ¬ ∀ (B : Finset (Finset (Fin 3))), B.IsTDesign 2 3 2 1 →
      #((designShadow 2 B).cliqueFinset 3) * Nat.choose 2 2 =
        Nat.choose 3 2 * Nat.choose 2 3 := by
  intro h
  let B : Finset (Finset (Fin 3)) := univ.powersetCard 2
  have hB : B.IsTDesign 2 3 2 1 := by
    simpa [B] using Finset.isTDesign_powersetCard_univ (V := Fin 3) (t := 2) (k := 2)
      le_rfl (by simp)
  have hmem : (univ : Finset (Fin 3)) ∈ (designShadow 2 B).cliqueFinset 3 := by
    rw [mem_cliqueFinset_iff]
    refine ⟨by simp, fun e he ↦ ?_⟩
    rcases mem_powersetCard.mp he with ⟨_, he2⟩
    exact mem_edges_designShadow_iff.mpr ⟨he2, e, mem_powersetCard.mpr ⟨subset_univ e, he2⟩,
      Subset.rfl⟩
  have hpos : 1 ≤ #((designShadow 2 B).cliqueFinset 3) := card_pos.mpr ⟨univ, hmem⟩
  have hspec := h B hB
  have hzero : Nat.choose 3 2 * Nat.choose 2 3 = 0 := by decide
  have hone : Nat.choose 2 2 = 1 := by decide
  rw [hone, mul_one, hzero] at hspec
  omega

end DesignShadow

/-! ### 5. Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- Concrete clique and subset-link benchmark on `complete 3 (Fin 4)`: the complete `3`-uniform
hypergraph on `Fin 4` has `1` `4`-clique and `3` hyperedges in its `{0}`-subset link. -/
theorem card_cliqueFinset_complete_three_fin_four :
    #((complete 3 (Fin 4)).cliqueFinset 4) = 1 ∧
      #(((complete 3 (Fin 4)).subsetLink ({0} : Finset (Fin 4))).edges) = 3 := by
  refine ⟨by rw [card_cliqueFinset_complete, Fintype.card_fin]; decide, ?_⟩
  rw [card_edges_subsetLink_eq_codegree, (complete 3 (Fin 4)).codegree_def]
  have heq : (complete 3 (Fin 4)).edges = univ.powersetCard 3 := by
    ext e
    simp [mem_edges_complete, mem_powersetCard]
  rw [heq, card_filter_powersetCard_subset ({0} : Finset (Fin 4)) univ 3 (subset_univ _)
    (by decide)]
  decide

/-- Concrete Steiner `1`-design shadow witness on `Fin 6`: the `2`-block partition
`B = {{0, 1, 2}, {3, 4, 5}}` forms a `1`-`(6, 3, 1)`-design whose `2`-uniform shadow has singleton
codegrees equal to `2` and exactly `2` `3`-cliques. -/
theorem exists_isTDesign_one_designShadow_witness_fin_six :
    ∃ B : Finset (Finset (Fin 6)),
      B.IsTDesign 1 6 3 1 ∧
        (designShadow 2 B).codegree ({0} : Finset (Fin 6)) = 2 ∧
        #((designShadow 2 B).cliqueFinset 3) = 2 := by
  let B : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
  have hB : B.IsTDesign 1 6 3 1 := by
    rw [Finset.isTDesign_iff]
    refine ⟨Fintype.card_fin 6, Nat.zero_lt_one, by decide, fun T hT ↦ ?_⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp hT
    fin_cases x <;> decide
  refine ⟨B, hB, ?_, ?_⟩
  · simpa using codegree_designShadow_of_isTDesign_one hB (q := 2) (by omega)
      (I := ({0} : Finset (Fin 6))) (by decide)
  · have hmul := card_cliqueFinset_designShadow_of_isTDesign_one hB (q := 2) (t := 3)
      (by omega) (by omega)
    have hr : Nat.choose 3 1 = 3 := by decide
    have hn : Nat.choose 6 1 * Nat.choose 3 3 = 6 := by decide
    rw [hr, hn] at hmul
    omega

end Witnesses

end TauCeti.UniformHypergraph
