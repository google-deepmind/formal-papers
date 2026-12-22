module

public import PaperLib.Combinatorics.Hypergraph.Linear

import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# `(6, 3)`-Supersaturation, Edge-Disjoint `K_4^{(3)}` Supersaturation, and Brown–Erdős–Sós

This module develops density supersaturation for `3`-uniform hypergraphs and the canonical
Brown–Erdős–Sós conjecture over `TauCeti.UniformHypergraph`:

1. **Canonical `(6, 3)`-configuration (`sixThreeHypergraph`)**: the `3`-uniform linear hypergraph
   on `Fin 6` with hyperedges `{{0, 4, 5}, {1, 3, 5}, {2, 3, 4}}`, its degree profile, embedding
   characterization (`embeds_sixThreeHypergraph_iff`), and forced extraction from any `6`-subset
   spanning at least `3` edges in a linear `3`-uniform hypergraph
   (`exists_sixThreeHypergraph_isEmbed_of_isLinear`).
2. **`(6, 3)`-supersaturation (`exists_six_three_supersaturation`)**: for every `c > 0`,
   there exist `δ > 0` and `N₀ : ℕ` such that every `3`-uniform hypergraph `H` on at least `N₀`
   vertices with at least `c |V| ^ 2` hyperedges has at least `δ |V| ^ 3` vertex subsets of size
   `6` spanning at least `3` hyperedges (and for linear `H`, embedding `sixThreeHypergraph`), proved
   unconditionally from greedy bounded-codegree linear extraction and triangle removal.
3. **edge-disjoint `K_4^{(3)}` supersaturation
   (`exists_tetrahedron3_supersaturation_of_edgeDisjoint`)**: Frankl–Rödl-type supersaturation via
   `simplex_removal`: if `H : UniformHypergraph 3 V` contains a family `𝒯` of `c |V| ^ 3`
   pairwise edge-disjoint `K_4^{(3)}` subhypergraphs (`H.tetrahedraFinset`), then `H` contains at
   least `δ |V| ^ 4` copies of `K_4^{(3)}`.
4. **Canonical Brown–Erdős–Sós conjecture (`BrownErdosSosConjecture`)**: single-parameter
   `BrownErdosSosConjectureAt ℓ`, linear restriction `LinearBrownErdosSosConjectureAt ℓ`, global
   conjecture `BrownErdosSosConjecture`, `Fintype` and `#S ≤ ℓ + 3` equivalences, the
   unconditional Ruzsa–Szemerédi base case `brownErdosSosConjectureAt_three`, and the
   unconditional reduction to linear hypergraphs `brownErdosSosConjectureAt_iff_linear`.
5. **Sharpness and benchmark witnesses**: necessity of the `N₀ ≤ |V|` lower bound in
   `(6, 3)`-supersaturation (`complete 3 (Fin 3)`), necessity of `0 < c`, positive/negative linear
   witnesses for `sixThreeHypergraph`, and `K_4^{(3)}` counts on `complete 3 (Fin 4)` vs.
   `fanoLinearHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.sixThreeHypergraph`, `sixThreeHypergraph_edges_def`,
  `card_edges_sixThreeHypergraph`, `sixThreeHypergraph_edges_nonempty`,
  `isLinear_sixThreeHypergraph`, `degree_sixThreeHypergraph`,
  `embeds_sixThreeHypergraph_iff`, `exists_sixThreeHypergraph_isEmbed_of_isLinear`
- `TauCeti.UniformHypergraph.sixThreeSubsets`, `sixThreeSubsets_def`,
  `mem_sixThreeSubsets_iff`, `sixThreeSubsets_eq_of_isLinear`,
  `exists_six_three_supersaturation`, `exists_six_three_supersaturation_of_isLinear`
- `TauCeti.UniformHypergraph.tetrahedraFinset`, `tetrahedraFinset_def`,
  `mem_tetrahedraFinset_iff`, `tetrahedraFinset_empty`, `tetrahedraFinset_mono`,
  `card_tetrahedraFinset_complete_fin_four`, `tetrahedraFinset_eq_empty_of_isLinear`,
  `disjoint_powersetCard_three_iff_card_inter_le_two`,
  `exists_tetrahedron3_supersaturation_of_edgeDisjoint`
- `TauCeti.UniformHypergraph.BrownErdosSosConjectureAt`, `LinearBrownErdosSosConjectureAt`,
  `BrownErdosSosConjecture`, `brownErdosSosConjectureAt_iff_card_le`,
  `brownErdosSosConjectureAt_iff_forall_fintype`, `brownErdosSosConjectureAt_three`,
  `brownErdosSosConjectureAt_iff_linear`, `brownErdosSosConjecture_iff_forall_linear`
- `TauCeti.UniformHypergraph.not_six_three_supersaturation_all_n`,
  `not_six_three_supersaturation_zero`, `not_tetrahedron3_supersaturation_zero`,
  `embeds_sixThreeHypergraph_fanoLinearHypergraph`, `not_embeds_sixThreeHypergraph_pairLinear`

## References

* Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs*, arXiv:2305.01193 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. The Canonical `(6, 3)`-Configuration -/

section SixThreeConfig

/-- The canonical `(6, 3)`-configuration: the linear `3`-uniform hypergraph on `Fin 6` with
hyperedges `{0, 4, 5}`, `{1, 3, 5}`, and `{2, 3, 4}`. Vertices `0, 1, 2` have degree `1`,
vertices `3, 4, 5` have degree `2`, and `{0, 3}`, `{1, 4}`, `{2, 5}` match the three
transversal parts. -/
def sixThreeHypergraph : UniformHypergraph 3 (Fin 6) where
  edges := {{0, 4, 5}, {1, 3, 5}, {2, 3, 4}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide

/-- Definitional unfolding of the hyperedge set of `sixThreeHypergraph`. -/
lemma sixThreeHypergraph_edges_def :
    sixThreeHypergraph.edges = {{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} := rfl

/-- The canonical `(6, 3)`-configuration has exactly `3` hyperedges. -/
@[simp]
theorem card_edges_sixThreeHypergraph : #sixThreeHypergraph.edges = 3 := by
  rw [sixThreeHypergraph_edges_def]
  decide

/-- The canonical `(6, 3)`-configuration has nonempty hyperedge set. -/
theorem sixThreeHypergraph_edges_nonempty : sixThreeHypergraph.edges.Nonempty := by
  rw [sixThreeHypergraph_edges_def]
  simp

/-- The canonical `(6, 3)`-configuration is linear. -/
theorem isLinear_sixThreeHypergraph : sixThreeHypergraph.IsLinear := by
  rw [isLinear_iff_card_inter_le_one, sixThreeHypergraph_edges_def]
  decide

/-- In `sixThreeHypergraph`, vertices `0, 1, 2` have degree `1` and `3, 4, 5` have degree `2`. -/
@[simp]
theorem degree_sixThreeHypergraph (v : Fin 6) :
    sixThreeHypergraph.degree v = if v.val < 3 then 1 else 2 := by
  rw [degree_def, incEdges_def, sixThreeHypergraph_edges_def]
  fin_cases v <;> decide

/-- Explicit characterization of embedding `sixThreeHypergraph` into a `3`-uniform hypergraph
`H`. -/
theorem embeds_sixThreeHypergraph_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    sixThreeHypergraph.Embeds H ↔
      ∃ u₁ u₂ u₃ w₁ w₂ w₃ : V,
        #{u₁, u₂, u₃, w₁, w₂, w₃} = 6 ∧
        {u₁, w₂, w₃} ∈ H.edges ∧ {w₁, u₂, w₃} ∈ H.edges ∧ {w₁, w₂, u₃} ∈ H.edges := by
  constructor
  · rw [embeds_iff]
    rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    refine ⟨f 0, f 1, f 2, f 3, f 4, f 5, ?_, ?_, ?_, ?_⟩
    · have himg : ({f 0, f 1, f 2, f 3, f 4, f 5} : Finset V) = univ.image f := by
        ext x
        simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
        exact ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩,
          fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
      rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · have h0 := hhom.image_mem (by rw [sixThreeHypergraph_edges_def]; decide :
        ({0, 4, 5} : Finset (Fin 6)) ∈ sixThreeHypergraph.edges)
      simpa using h0
    · have h1 := hhom.image_mem (by rw [sixThreeHypergraph_edges_def]; decide :
        ({1, 3, 5} : Finset (Fin 6)) ∈ sixThreeHypergraph.edges)
      convert h1 using 1; ext x; simp; tauto
    · have h2 := hhom.image_mem (by rw [sixThreeHypergraph_edges_def]; decide :
        ({2, 3, 4} : Finset (Fin 6)) ∈ sixThreeHypergraph.edges)
      convert h2 using 1; ext x; simp; tauto
  · rintro ⟨u₁, u₂, u₃, w₁, w₂, w₃, hcard, he₁, he₂, he₃⟩
    let f : Fin 6 → V := ![u₁, u₂, u₃, w₁, w₂, w₃]
    have himg : univ.image f = {u₁, u₂, u₃, w₁, w₂, w₃} := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [f, ← hi],
        by rintro (rfl | rfl | rfl | rfl | rfl | rfl)
           · exact ⟨0, rfl⟩
           · exact ⟨1, rfl⟩
           · exact ⟨2, rfl⟩
           · exact ⟨3, rfl⟩
           · exact ⟨4, rfl⟩
           · exact ⟨5, rfl⟩⟩
    have hinj : Function.Injective f := by
      have hcard_img : #((univ : Finset (Fin 6)).image f) = #(univ : Finset (Fin 6)) := by
        rw [himg, hcard, card_univ, Fintype.card_fin]
      exact (card_image_iff (s := (univ : Finset (Fin 6))) (f := f)).mp hcard_img |> fun h ↦ by
        intro a b hab; exact h (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [sixThreeHypergraph_edges_def] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · convert he₁ using 1; ext x; simp [f]
    · convert he₂ using 1; ext x; simp [f]; tauto
    · convert he₃ using 1; ext x; simp [f]; tauto

private lemma linear_triple_inter_nonempty {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {S : Finset V} (hS : #S ≤ 6)
    {e₁ e₂ e₃ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₃ : e₃ ∈ H.edges)
    (hs₁ : e₁ ⊆ S) (hs₂ : e₂ ⊆ S) (hs₃ : e₃ ⊆ S)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (e₁ ∩ e₂).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hunion_sub : e₁ ∪ e₂ ⊆ S := union_subset hs₁ hs₂
  have hunion_card : #(e₁ ∪ e₂) = 6 := by
    have h := card_union_add_card_inter e₁ e₂
    rw [H.edge_card e₁ he₁, H.edge_card e₂ he₂, hemp, card_empty] at h
    omega
  have hS_eq : S = e₁ ∪ e₂ :=
    (eq_of_subset_of_card_le hunion_sub (by omega)).symm
  have he₃_sub : e₃ ⊆ e₁ ∪ e₂ := hS_eq ▸ hs₃
  have hcard_inter : #((e₁ ∪ e₂) ∩ e₃) = 3 := by
    rw [inter_eq_right.mpr he₃_sub, H.edge_card e₃ he₃]
  have h1 : #(e₁ ∩ e₃) ≤ 1 := isLinear_iff_card_inter_le_one.mp hH he₁ he₃ h13
  have h2 : #(e₂ ∩ e₃) ≤ 1 := isLinear_iff_card_inter_le_one.mp hH he₂ he₃ h23
  have hle : #((e₁ ∪ e₂) ∩ e₃) ≤ #(e₁ ∩ e₃) + #(e₂ ∩ e₃) := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  omega

private lemma card_inter_eq_one_and_disjoint_common {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {S : Finset V} (hS : #S ≤ 6)
    {e₁ e₂ e₃ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (he₃ : e₃ ∈ H.edges)
    (hs₁ : e₁ ⊆ S) (hs₂ : e₂ ⊆ S) (hs₃ : e₃ ⊆ S)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    ∃ z₁ z₂ z₃ : V,
      e₁ ∩ e₂ = {z₃} ∧ e₁ ∩ e₃ = {z₂} ∧ e₂ ∩ e₃ = {z₁} ∧
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ := by
  have hne12 : (e₁ ∩ e₂).Nonempty :=
    linear_triple_inter_nonempty hH hS he₁ he₂ he₃ hs₁ hs₂ hs₃ h13 h23
  have hne13 : (e₁ ∩ e₃).Nonempty :=
    linear_triple_inter_nonempty hH hS he₁ he₃ he₂ hs₁ hs₃ hs₂ h12 h23.symm
  have hne23 : (e₂ ∩ e₃).Nonempty :=
    linear_triple_inter_nonempty hH hS he₂ he₃ he₁ hs₂ hs₃ hs₁ h12.symm h13.symm
  have hc12 : #(e₁ ∩ e₂) = 1 :=
    le_antisymm (isLinear_iff_card_inter_le_one.mp hH he₁ he₂ h12) (card_pos.mpr hne12)
  have hc13 : #(e₁ ∩ e₃) = 1 :=
    le_antisymm (isLinear_iff_card_inter_le_one.mp hH he₁ he₃ h13) (card_pos.mpr hne13)
  have hc23 : #(e₂ ∩ e₃) = 1 :=
    le_antisymm (isLinear_iff_card_inter_le_one.mp hH he₂ he₃ h23) (card_pos.mpr hne23)
  obtain ⟨z₃, hz₃⟩ := card_eq_one.mp hc12
  obtain ⟨z₂, hz₂⟩ := card_eq_one.mp hc13
  obtain ⟨z₁, hz₁⟩ := card_eq_one.mp hc23
  have hcommon : ∀ v : V, v ∈ e₁ → v ∈ e₂ → v ∈ e₃ → False := by
    intro v hv₁ hv₂ hv₃
    have h13_v : e₁ ∩ e₃ = {v} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨hv₁, hv₃⟩, fun x hx ↦ (card_le_one.mp
        (hH.card_inter_le_one he₁ he₃ h13) x hx v (mem_inter.mpr ⟨hv₁, hv₃⟩))⟩
    have h23_v : e₂ ∩ e₃ = {v} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨hv₂, hv₃⟩, fun x hx ↦ (card_le_one.mp
        (hH.card_inter_le_one he₂ he₃ h23) x hx v (mem_inter.mpr ⟨hv₂, hv₃⟩))⟩
    have hunion12 : #(e₁ ∪ e₂) = 5 := by
      have h := card_union_add_card_inter e₁ e₂
      rw [H.edge_card e₁ he₁, H.edge_card e₂ he₂, hc12] at h
      omega
    have hinter12_3 : #((e₁ ∪ e₂) ∩ e₃) = 1 := by
      rw [union_inter_distrib_right, h13_v, h23_v, union_self, card_singleton]
    have h7 : #(e₁ ∪ e₂ ∪ e₃) = 7 := by
      have h := card_union_add_card_inter (e₁ ∪ e₂) e₃
      rw [H.edge_card e₃ he₃, hunion12, hinter12_3] at h
      omega
    have hle : #(e₁ ∪ e₂ ∪ e₃) ≤ #S := card_le_card (union_subset (union_subset hs₁ hs₂) hs₃)
    omega
  refine ⟨z₁, z₂, z₃, hz₃, hz₂, hz₁, ?_, ?_, ?_⟩
  · intro h
    have hv : z₁ ∈ e₁ ∧ z₁ ∈ e₂ ∧ z₁ ∈ e₃ := by
      have h13m : z₂ ∈ e₁ ∩ e₃ := hz₂ ▸ mem_singleton_self z₂
      have h23m : z₁ ∈ e₂ ∩ e₃ := hz₁ ▸ mem_singleton_self z₁
      exact ⟨h ▸ (mem_inter.mp h13m).1, (mem_inter.mp h23m).1, (mem_inter.mp h23m).2⟩
    exact hcommon z₁ hv.1 hv.2.1 hv.2.2
  · intro h
    have h12m : z₃ ∈ e₁ ∩ e₂ := hz₃ ▸ mem_singleton_self z₃
    have h23m : z₁ ∈ e₂ ∩ e₃ := hz₁ ▸ mem_singleton_self z₁
    exact hcommon z₁ (h ▸ (mem_inter.mp h12m).1) (mem_inter.mp h23m).1 (mem_inter.mp h23m).2
  · intro h
    have h12m : z₃ ∈ e₁ ∩ e₂ := hz₃ ▸ mem_singleton_self z₃
    have h13m : z₂ ∈ e₁ ∩ e₃ := hz₂ ▸ mem_singleton_self z₂
    exact hcommon z₂ (mem_inter.mp h13m).1 (h ▸ (mem_inter.mp h12m).2) (mem_inter.mp h13m).2

/-- **Linear `(6, 3)`-Configuration Extraction**: whenever a `6`-subset `S` in a linear
`3`-uniform hypergraph `H` spans at least `3` hyperedges, `#S = 6` and `sixThreeHypergraph`
embeds into `H.induce S` with image `S`. -/
theorem exists_sixThreeHypergraph_isEmbed_of_isLinear {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {S : Finset V} (hS : #S ≤ 6)
    (h3 : 3 ≤ #(H.induce S).edges) :
    #S = 6 ∧ ∃ f : Fin 6 → V, sixThreeHypergraph.IsEmbed (H.induce S) f ∧ univ.image f = S := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  have hTne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨e₁, he₁T⟩ := hTne
  have hT1card : #(T.erase e₁) = 2 := by rw [card_erase_of_mem he₁T, hTcard]
  obtain ⟨e₂, he₂T', e₃, he₃T', h23⟩ := Finset.one_lt_card.mp (by omega : 1 < #(T.erase e₁))
  have he₂T : e₂ ∈ T := (mem_erase.mp he₂T').2
  have he₃T : e₃ ∈ T := (mem_erase.mp he₃T').2
  have h12 : e₁ ≠ e₂ := (mem_erase.mp he₂T').1.symm
  have h13 : e₁ ≠ e₃ := (mem_erase.mp he₃T').1.symm
  rcases mem_induce_edges_iff.mp (hTsub he₁T) with ⟨he₁, hs₁⟩
  rcases mem_induce_edges_iff.mp (hTsub he₂T) with ⟨he₂, hs₂⟩
  rcases mem_induce_edges_iff.mp (hTsub he₃T) with ⟨he₃, hs₃⟩
  obtain ⟨z₁, z₂, z₃, hz12, hz13, hz23, hz12_ne, hz13_ne, hz23_ne⟩ :=
    card_inter_eq_one_and_disjoint_common hH hS he₁ he₂ he₃ hs₁ hs₂ hs₃ h12 h13 h23
  have hz12_mem : z₃ ∈ e₁ ∧ z₃ ∈ e₂ := by
    have : z₃ ∈ e₁ ∩ e₂ := hz12 ▸ mem_singleton_self z₃; exact mem_inter.mp this
  have hz13_mem : z₂ ∈ e₁ ∧ z₂ ∈ e₃ := by
    have : z₂ ∈ e₁ ∩ e₃ := hz13 ▸ mem_singleton_self z₂; exact mem_inter.mp this
  have hz23_mem : z₁ ∈ e₂ ∧ z₁ ∈ e₃ := by
    have : z₁ ∈ e₂ ∩ e₃ := hz23 ▸ mem_singleton_self z₁; exact mem_inter.mp this
  have extract_third : ∀ {e : Finset V} {a b : V}, #e = 3 → a ∈ e → b ∈ e → a ≠ b →
      ∃ c : V, c ∈ e ∧ c ≠ a ∧ c ≠ b ∧ e = {c, a, b} := by
    intro e a b he ha hb hab
    have hcard : #(e \ {a, b}) = 1 := by
      have hsub : {a, b} ⊆ e := insert_subset ha (singleton_subset_iff.mpr hb)
      rw [card_sdiff_of_subset hsub, he, card_pair hab]
    obtain ⟨c, hc⟩ := card_eq_one.mp hcard
    have hc_mem : c ∈ e \ {a, b} := hc ▸ mem_singleton_self c
    rcases mem_sdiff.mp hc_mem with ⟨hce, hcnot⟩
    simp only [mem_insert, mem_singleton, not_or] at hcnot
    refine ⟨c, hce, hcnot.1, hcnot.2, ?_⟩
    exact (eq_of_subset_of_card_le
      (insert_subset hce (insert_subset ha (singleton_subset_iff.mpr hb)))
      (by rw [card_insert_of_notMem, card_pair hab, he]; simp [hcnot.1, hcnot.2])).symm
  obtain ⟨u₁, hu₁_mem, hu₁_z2, hu₁_z3, he₁_eq⟩ :=
    extract_third (H.edge_card e₁ he₁) hz13_mem.1 hz12_mem.1 hz23_ne
  obtain ⟨u₂, hu₂_mem, hu₂_z1, hu₂_z3, he₂_eq⟩ :=
    extract_third (H.edge_card e₂ he₂) hz23_mem.1 hz12_mem.2 hz13_ne
  obtain ⟨u₃, hu₃_mem, hu₃_z1, hu₃_z2, he₃_eq⟩ :=
    extract_third (H.edge_card e₃ he₃) hz23_mem.2 hz13_mem.2 hz12_ne
  have not_in_inter {e a : Finset V} {x z : V} (heq : e ∩ a = {z}) (hx : x ∈ e) (hxz : x ≠ z) :
      x ∉ a := fun hxa ↦ hxz (mem_singleton.mp (heq ▸ mem_inter.mpr ⟨hx, hxa⟩))
  have hu₁_ne_e₂ : u₁ ∉ e₂ := not_in_inter hz12 hu₁_mem hu₁_z3
  have hu₁_ne_e₃ : u₁ ∉ e₃ := not_in_inter hz13 hu₁_mem hu₁_z2
  have hu₂_ne_e₁ : u₂ ∉ e₁ := not_in_inter (by rw [inter_comm]; exact hz12) hu₂_mem hu₂_z3
  have hu₂_ne_e₃ : u₂ ∉ e₃ := not_in_inter hz23 hu₂_mem hu₂_z1
  have hu₃_ne_e₁ : u₃ ∉ e₁ := not_in_inter (by rw [inter_comm]; exact hz13) hu₃_mem hu₃_z2
  have hu₃_ne_e₂ : u₃ ∉ e₂ := not_in_inter (by rw [inter_comm]; exact hz23) hu₃_mem hu₃_z1
  have hu₁_z1 : u₁ ≠ z₁ := fun h ↦ hu₁_ne_e₂ (h ▸ hz23_mem.1)
  have hu₂_z2 : u₂ ≠ z₂ := fun h ↦ hu₂_ne_e₃ (h ▸ hz13_mem.2)
  have hu₃_z3 : u₃ ≠ z₃ := fun h ↦ hu₃_ne_e₂ (h ▸ hz12_mem.2)
  have hu12 : u₁ ≠ u₂ := fun h ↦ hu₁_ne_e₂ (h ▸ hu₂_mem)
  have hu13 : u₁ ≠ u₃ := fun h ↦ hu₁_ne_e₃ (h ▸ hu₃_mem)
  have hu23 : u₂ ≠ u₃ := fun h ↦ hu₂_ne_e₃ (h ▸ hu₃_mem)
  let f : Fin 6 → V := fun i ↦
    match i with
    | ⟨0, _⟩ => u₁
    | ⟨1, _⟩ => u₂
    | ⟨2, _⟩ => u₃
    | ⟨3, _⟩ => z₁
    | ⟨4, _⟩ => z₂
    | ⟨5, _⟩ => z₃
  have himg_eq : univ.image f = {u₁, u₂, u₃, z₁, z₂, z₃} := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [f, ← hi],
      by rintro (rfl | rfl | rfl | rfl | rfl | rfl)
         · exact ⟨0, rfl⟩
         · exact ⟨1, rfl⟩
         · exact ⟨2, rfl⟩
         · exact ⟨3, rfl⟩
         · exact ⟨4, rfl⟩
         · exact ⟨5, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab <;>
      first
      | rfl
      | exact absurd hab hu12 | exact absurd hab hu12.symm
      | exact absurd hab hu13 | exact absurd hab hu13.symm
      | exact absurd hab hu23 | exact absurd hab hu23.symm
      | exact absurd hab hu₁_z1 | exact absurd hab hu₁_z1.symm
      | exact absurd hab hu₁_z2 | exact absurd hab hu₁_z2.symm
      | exact absurd hab hu₁_z3 | exact absurd hab hu₁_z3.symm
      | exact absurd hab hu₂_z1 | exact absurd hab hu₂_z1.symm
      | exact absurd hab hu₂_z2 | exact absurd hab hu₂_z2.symm
      | exact absurd hab hu₂_z3 | exact absurd hab hu₂_z3.symm
      | exact absurd hab hu₃_z1 | exact absurd hab hu₃_z1.symm
      | exact absurd hab hu₃_z2 | exact absurd hab hu₃_z2.symm
      | exact absurd hab hu₃_z3 | exact absurd hab hu₃_z3.symm
      | exact absurd hab hz12_ne | exact absurd hab hz12_ne.symm
      | exact absurd hab hz13_ne | exact absurd hab hz13_ne.symm
      | exact absurd hab hz23_ne | exact absurd hab hz23_ne.symm
  have hf_sub : univ.image f ⊆ S := by
    rw [himg_eq]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs₁ hu₁_mem
    · exact hs₂ hu₂_mem
    · exact hs₃ hu₃_mem
    · exact hs₂ hz23_mem.1
    · exact hs₁ hz13_mem.1
    · exact hs₁ hz12_mem.1
  have hf_card : #(univ.image f) = 6 := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hS_eq : univ.image f = S := eq_of_subset_of_card_le hf_sub (by omega)
  have hS6 : #S = 6 := by rw [← hS_eq, hf_card]
  have hf_embed : sixThreeHypergraph.IsEmbed (H.induce S) f := by
    refine isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩
    rw [sixThreeHypergraph_edges_def] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have : ({0, 4, 5} : Finset (Fin 6)).image f = e₁ := by
        rw [he₁_eq]; ext x; simp [f]
      rw [this]; exact mem_induce_edges_iff.mpr ⟨he₁, hs₁⟩
    · have : ({1, 3, 5} : Finset (Fin 6)).image f = e₂ := by
        rw [he₂_eq]; ext x; simp [f]
      rw [this]; exact mem_induce_edges_iff.mpr ⟨he₂, hs₂⟩
    · have : ({2, 3, 4} : Finset (Fin 6)).image f = e₃ := by
        rw [he₃_eq]; ext x; simp [f]
      rw [this]; exact mem_induce_edges_iff.mpr ⟨he₃, hs₃⟩
  exact ⟨hS6, f, hf_embed, hS_eq⟩

/-- In a linear `3`-uniform hypergraph `H`, any vertex subset `S` with `#S ≤ 6` spanning at least
`3` edges embeds `sixThreeHypergraph`. -/
theorem IsLinear.embeds_sixThreeHypergraph_induce {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {S : Finset V} (hS : #S ≤ 6)
    (h3 : 3 ≤ #(H.induce S).edges) :
    sixThreeHypergraph.Embeds (H.induce S) :=
  let ⟨_, _, hf, _⟩ := exists_sixThreeHypergraph_isEmbed_of_isLinear hH hS h3
  hf.embeds

end SixThreeConfig

/-! ### 2. `(6, 3)`-Supersaturation -/

section SixThreeSupersaturation

private lemma exists_superset_card_eq_of_le {V : Type*} [Fintype V]
    {A : Finset V} {m : ℕ} (hAm : #A ≤ m) (hmV : m ≤ Fintype.card V) :
    ∃ U : Finset V, A ⊆ U ∧ #U = m := by
  classical
  have hm' : m - #A ≤ #(univ \ A) := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hm'
  have hdisj : Disjoint A B := Disjoint.mono_right hBsub disjoint_sdiff_self_right
  refine ⟨A ∪ B, subset_union_left, ?_⟩
  rw [card_union_of_disjoint hdisj, hBcard]
  omega

private lemma six_three_supersat_heavy_case {V : Type*} [Fintype V] [DecidableEq V]
    {H Hlight : UniformHypergraph 3 V} (hn : 10 ≤ Fintype.card V)
    (hheavy : ∀ e ∈ H.edges \ Hlight.edges,
      ∃ p ∈ e.powersetCard 2, 3 ≤ H.codegree p) :
    #(H.edges \ Hlight.edges) * Fintype.card V ≤
      120 * #((univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H.induce S).edges) := by
  let P₅ : Finset (Finset V) :=
    (univ : Finset V).powersetCard 5 |>.filter fun U ↦ 3 ≤ #(H.induce U).edges
  let Bad₆ : Finset (Finset V) :=
    (univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H.induce S).edges
  have hcov : H.edges \ Hlight.edges ⊆ P₅.biUnion fun U ↦ (H.induce U).edges := by
    intro e he
    obtain ⟨p, hp, hcod⟩ := hheavy e he
    have heH : e ∈ H.edges := (mem_sdiff.mp he).1
    rcases mem_powersetCard.mp hp with ⟨hpe, hp2⟩
    let Eₚ := H.edges.filter (p ⊆ ·)
    have heE : e ∈ Eₚ := mem_filter.mpr ⟨heH, hpe⟩
    have hEcard : 2 ≤ #(Eₚ.erase e) := by
      rw [card_erase_of_mem heE, ← codegree_def]; omega
    obtain ⟨e₁, he₁', e₂, he₂', h12⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Eₚ.erase e))
    have hne1 : e ≠ e₁ := (mem_erase.mp he₁').1.symm
    have hne2 : e ≠ e₂ := (mem_erase.mp he₂').1.symm
    rcases mem_filter.mp (mem_erase.mp he₁').2 with ⟨he₁H, hpe₁⟩
    rcases mem_filter.mp (mem_erase.mp he₂').2 with ⟨he₂H, hpe₂⟩
    have hu1 : #(e ∪ e₁) ≤ 4 := by
      have h := card_union_add_card_inter e e₁
      have hcap : 2 ≤ #(e ∩ e₁) := hp2.symm.trans_le (card_le_card (subset_inter hpe hpe₁))
      rw [H.edge_card e heH, H.edge_card e₁ he₁H] at h
      omega
    have hu2 : #(e ∪ e₁ ∪ e₂) ≤ 5 := by
      have h := card_union_add_card_inter (e ∪ e₁) e₂
      have hcap : 2 ≤ #((e ∪ e₁) ∩ e₂) :=
        hp2.symm.trans_le (card_le_card (subset_inter (hpe.trans subset_union_left) hpe₂))
      rw [H.edge_card e₂ he₂H] at h
      omega
    obtain ⟨U, hUsub, hUcard⟩ := exists_superset_card_eq_of_le hu2 (by omega)
    have hTsub : ({e, e₁, e₂} : Finset (Finset V)) ⊆ (H.induce U).edges := by
      intro f hf
      rw [mem_induce_edges_iff]
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨heH, (subset_union_left.trans subset_union_left).trans hUsub⟩
      · exact ⟨he₁H, (subset_union_right.trans subset_union_left).trans hUsub⟩
      · exact ⟨he₂H, subset_union_right.trans hUsub⟩
    have hTcard : #({e, e₁, e₂} : Finset (Finset V)) = 3 := by
      rw [card_insert_of_notMem, card_pair h12]; simp [hne1, hne2]
    have hU3 : 3 ≤ #(H.induce U).edges := hTcard.symm.trans_le (card_le_card hTsub)
    refine mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hUcard⟩, hU3⟩,
      mem_induce_edges_iff.mpr ⟨heH, (subset_union_left.trans subset_union_left).trans hUsub⟩⟩
  have hdiff_le : #(H.edges \ Hlight.edges) ≤ 10 * #P₅ := by
    calc #(H.edges \ Hlight.edges)
        ≤ #(P₅.biUnion fun U ↦ (H.induce U).edges) := card_le_card hcov
      _ ≤ ∑ U ∈ P₅, #(H.induce U).edges := card_biUnion_le
      _ ≤ ∑ _U ∈ P₅, 10 := by
          refine sum_le_sum fun U hU ↦ ?_
          have hU5 : #U = 5 := (mem_powersetCard.mp (mem_filter.mp hU).1).2
          have hsub : (H.induce U).edges ⊆ U.powersetCard 3 :=
            fun e he ↦ mem_powersetCard.mpr
              ⟨(mem_induce_edges_iff.mp he).2, H.edge_card e (mem_induce_edges_iff.mp he).1⟩
          calc #(H.induce U).edges
              ≤ #(U.powersetCard 3) := card_le_card hsub
            _ = 10 := by rw [card_powersetCard, hU5]; decide
      _ = 10 * #P₅ := by rw [sum_const, smul_eq_mul, mul_comm]
  let pairs := P₅.biUnion fun U ↦ (univ \ U).image fun v ↦ (U, v)
  have hpairs_card : #pairs = #P₅ * (Fintype.card V - 5) := by
    have hdisj :
        (P₅ : Set (Finset V)).PairwiseDisjoint fun U ↦ (univ \ U).image fun v ↦ (U, v) := by
      intro U₁ _ U₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨v₁, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨v₂, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
    rw [card_biUnion hdisj]
    have hterm : ∀ U ∈ P₅, #((univ \ U).image fun v : V ↦ (U, v)) = Fintype.card V - 5 := by
      intro U hU
      have hU5 : #U = 5 := (mem_powersetCard.mp (mem_filter.mp hU).1).2
      rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        card_sdiff_of_subset (subset_univ U), card_univ, hU5]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  have hpairs_le : #pairs ≤ 6 * #Bad₆ := by
    have hmap : ∀ x ∈ pairs, insert x.2 x.1 ∈ Bad₆ := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨U, hU, hv⟩
      rcases mem_image.mp hv with ⟨v, hv', rfl⟩
      have hvU : v ∉ U := (mem_sdiff.mp hv').2
      rcases mem_filter.mp hU with ⟨hU_pow, hU3⟩
      have hU5 : #U = 5 := (mem_powersetCard.mp hU_pow).2
      have hsub_ind : (H.induce U).edges ⊆ (H.induce (insert v U)).edges :=
        fun e he ↦ mem_induce_edges_iff.mpr
          ⟨(mem_induce_edges_iff.mp he).1,
            (mem_induce_edges_iff.mp he).2.trans (subset_insert v U)⟩
      exact mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem hvU, hU5]⟩,
          hU3.trans (card_le_card hsub_ind)⟩
    have hfib : ∀ S ∈ Bad₆, #{x ∈ pairs | insert x.2 x.1 = S} ≤ 6 := by
      intro S hS
      have hS6 : #S = 6 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      have hinj : ∀ x ∈ pairs.filter (fun p ↦ insert p.2 p.1 = S),
          ∀ y ∈ pairs.filter (fun p ↦ insert p.2 p.1 = S), x.2 = y.2 → x = y := by
        intro ⟨U₁, v₁⟩ h₁ ⟨U₂, v₂⟩ h₂ hv
        dsimp only at hv
        subst hv
        rcases mem_filter.mp h₁ with ⟨hp₁, hEq₁⟩
        rcases mem_filter.mp h₂ with ⟨hp₂, hEq₂⟩
        rcases mem_biUnion.mp hp₁ with ⟨_, _, himg₁⟩
        rcases mem_image.mp himg₁ with ⟨_, hv₁', hprod₁⟩
        rcases mem_biUnion.mp hp₂ with ⟨_, _, himg₂⟩
        rcases mem_image.mp himg₂ with ⟨_, hv₂', hprod₂⟩
        have hv1U1 : v₁ ∉ (U₁ : Finset V) := by
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hprod₁; exact (mem_sdiff.mp hv₁').2
        have hv1U2 : v₁ ∉ (U₂ : Finset V) := by
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hprod₂; exact (mem_sdiff.mp hv₂').2
        have hUeq : U₁ = U₂ := by
          rw [← erase_insert hv1U1, ← erase_insert hv1U2]
          exact congrArg (·.erase v₁) (hEq₁.trans hEq₂.symm)
        exact Prod.ext hUeq rfl
      calc #{x ∈ pairs | insert x.2 x.1 = S}
          = #((pairs.filter fun p ↦ insert p.2 p.1 = S).image Prod.snd) :=
              (card_image_of_injOn hinj).symm
        _ ≤ #S := card_le_card fun v hv ↦ by
              rcases mem_image.mp hv with ⟨⟨U, v'⟩, hmem, rfl⟩
              rw [← (mem_filter.mp hmem).2]
              exact mem_insert_self _ _
        _ = 6 := hS6
    calc #pairs
        = ∑ S ∈ Bad₆, #{x ∈ pairs | insert x.2 x.1 = S} :=
            card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _S ∈ Bad₆, 6 := sum_le_sum hfib
      _ = 6 * #Bad₆ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hn_le : Fintype.card V ≤ 2 * (Fintype.card V - 5) := by omega
  calc #(H.edges \ Hlight.edges) * Fintype.card V
      ≤ (10 * #P₅) * (2 * (Fintype.card V - 5)) := Nat.mul_le_mul hdiff_le hn_le
    _ = 20 * (#P₅ * (Fintype.card V - 5)) := by ring
    _ = 20 * #pairs := by rw [hpairs_card]
    _ ≤ 20 * (6 * #Bad₆) := Nat.mul_le_mul_left 20 hpairs_le
    _ = 120 * #Bad₆ := by ring

private lemma card_linear_le_card_sdiff_shadow {V : Type*} [Fintype V] [DecidableEq V]
    {H' : UniformHypergraph 3 V} (hH' : H'.IsLinear)
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG : ∀ e ∈ H'.edges, ∀ ⦃u v : V⦄, u ∈ e → v ∈ e → u ≠ v → G.Adj u v)
    (hG'cf : G'.CliqueFree 3) :
    #H'.edges ≤ #(G.edgeFinset \ G'.edgeFinset) := by
  rcases H'.edges.eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · simp [hemp]
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [H'.edge_card e₀ he₀]; omega)
  have hex_del : ∀ e ∈ H'.edges,
      ∃ s ∈ G.edgeFinset \ G'.edgeFinset, #s.toFinset = 2 ∧ s.toFinset ⊆ e := by
    intro e he
    by_contra! hnone
    apply hG'cf e
    refine ⟨fun u hu v hv huv ↦ ?_, H'.edge_card e he⟩
    have hadjG : G.Adj u v := hG e he hu hv huv
    have hmemG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadjG
    by_contra hnotG'
    have hmem_sdiff : s(u, v) ∈ G.edgeFinset \ G'.edgeFinset :=
      mem_sdiff.mpr ⟨hmemG, fun h ↦ hnotG' (SimpleGraph.mem_edgeFinset.mp h)⟩
    have hcard2 : #(s(u, v) : Sym2 V).toFinset = 2 := by
      rw [Sym2.toFinset_mk_eq, card_pair huv]
    have hsub : (s(u, v) : Sym2 V).toFinset ⊆ e := by
      intro x hx
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hnone s(u, v) hmem_sdiff hcard2 hsub
  classical
  let φ (e : Finset V) : Sym2 V :=
    if he : e ∈ H'.edges then (hex_del e he).choose else s(v₀, v₀)
  refine card_le_card_of_injOn φ ?_ ?_
  · intro e he
    have he' : e ∈ H'.edges := mem_coe.mp he
    simp only [φ, he', ↓reduceDIte]
    exact (hex_del e he').choose_spec.1
  · intro e₁ he₁ e₂ he₂ hEq
    have he₁' : e₁ ∈ H'.edges := mem_coe.mp he₁
    have he₂' : e₂ ∈ H'.edges := mem_coe.mp he₂
    have hs₁ := (hex_del e₁ he₁').choose_spec
    have hs₂ := (hex_del e₂ he₂').choose_spec
    set s := (hex_del e₁ he₁').choose
    have hsEq : s = (hex_del e₂ he₂').choose := by
      simpa only [φ, he₁', he₂', ↓reduceDIte] using hEq
    have hcard2 : #s.toFinset = 2 := hs₁.2.1
    have hsub1 : s.toFinset ⊆ e₁ := hs₁.2.2
    have hsub2 : s.toFinset ⊆ e₂ := hsEq ▸ hs₂.2.2
    by_contra hne
    have hlin := isLinear_iff_card_inter_le_one.mp hH' he₁' he₂' hne
    have h2 : 2 ≤ #(e₁ ∩ e₂) := hcard2.symm.trans_le (card_le_card (subset_inter hsub1 hsub2))
    omega

private lemma six_three_supersat_linear_case {V : Type*} [Fintype V] [DecidableEq V]
    {H' : UniformHypergraph 3 V} (hH' : H'.IsLinear) {c δ₁ : ℝ} (hc : 0 < c) (hδ₁ : 0 < δ₁)
    (hn : ⌈(2 : ℝ) / δ₁⌉₊ + 1 ≤ Fintype.card V)
    (hdens : (c / 8) * (Fintype.card V : ℝ) ^ 2 ≤ (#H'.edges : ℝ))
    (htri : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (#(G.cliqueFinset 3) : ℝ) ≤ δ₁ * (Fintype.card V : ℝ) ^ 3 →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ (c / 16) * (Fintype.card V : ℝ) ^ 2 ∧
        G'.CliqueFree 3) :
    (δ₁ / 40) * (Fintype.card V : ℝ) ^ 3 ≤
      (#((univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H'.induce S).edges) : ℝ) := by
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ H'.edges, u ∈ e ∧ v ∈ e
      symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ ↦ ⟨hne.symm, e, he, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG_edges : ∀ e ∈ H'.edges, ∀ ⦃u v : V⦄, u ∈ e → v ∈ e → u ≠ v → G.Adj u v :=
    fun e he u v hu hv huv ↦ ⟨huv, e, he, hu, hv⟩
  have htri_gt : δ₁ * (n : ℝ) ^ 3 < (#(G.cliqueFinset 3) : ℝ) := by
    by_contra! hle
    obtain ⟨G', _, _, hdel, hG'cf⟩ := htri G hle
    have hpack : (#H'.edges : ℝ) ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
      exact_mod_cast card_linear_le_card_sdiff_shadow hH' G G' hG_edges hG'cf
    have hcontra : (c / 8) * (n : ℝ) ^ 2 ≤ (c / 16) * (n : ℝ) ^ 2 :=
      hdens.trans (hpack.trans hdel)
    have hn_sq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    linarith [mul_pos (by positivity : (0 : ℝ) < c / 16) hn_sq_pos]
  have hH'_le_sq : (#H'.edges : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : #H'.edges ≤ n ^ 2 := by
      rw [sq]
      calc #H'.edges
          ≤ 6 * #H'.edges := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ n * (n - 1) := hH'.six_mul_card_edges_le
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact_mod_cast hle
  have h2_le_δn : (2 : ℝ) ≤ δ₁ * (n : ℝ) := by
    have hceil : (2 : ℝ) / δ₁ ≤ (⌈(2 : ℝ) / δ₁⌉₊ : ℝ) := Nat.le_ceil _
    have hN : (⌈(2 : ℝ) / δ₁⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hn
    exact ((div_le_iff₀ hδ₁).mp (hceil.trans hN)).trans_eq (mul_comm _ _)
  have hH'_half : (#H'.edges : ℝ) ≤ (δ₁ / 2) * (n : ℝ) ^ 3 := by
    calc (#H'.edges : ℝ)
        ≤ (n : ℝ) ^ 2 := hH'_le_sq
      _ = ((2 : ℝ) / 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ ((δ₁ * (n : ℝ)) / 2) * (n : ℝ) ^ 2 := by gcongr
      _ = (δ₁ / 2) * (n : ℝ) ^ 3 := by ring
  have hsdiff_gt : (δ₁ / 2) * (n : ℝ) ^ 3 < (#(G.cliqueFinset 3 \ H'.edges) : ℝ) := by
    have hcard : #(G.cliqueFinset 3) ≤ #(G.cliqueFinset 3 \ H'.edges) + #H'.edges := by
      have hsub : G.cliqueFinset 3 ⊆ G.cliqueFinset 3 \ H'.edges ∪ H'.edges := fun t ht ↦
        if h : t ∈ H'.edges then mem_union_right _ h else mem_union_left _ (mem_sdiff.mpr ⟨ht, h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hcardR :
        (#(G.cliqueFinset 3) : ℝ) ≤ (#(G.cliqueFinset 3 \ H'.edges) : ℝ) + (#H'.edges : ℝ) := by
      exact_mod_cast hcard
    linarith
  let Bad₆ : Finset (Finset V) :=
    (univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H'.induce S).edges
  have hcov : G.cliqueFinset 3 \ H'.edges ⊆ Bad₆.biUnion (·.powersetCard 3) := by
    intro t ht
    rcases mem_sdiff.mp ht with ⟨htG, htnot⟩
    rcases SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp htG) with
      ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rcases hxy with ⟨hxy_ne, e₁, he₁, hx₁, hy₁⟩
    rcases hxz with ⟨hxz_ne, e₂, he₂, hx₂, hz₂⟩
    rcases hyz with ⟨hyz_ne, e₃, he₃, hy₃, hz₃⟩
    have hcard_t : #({x, y, z} : Finset V) = 3 := by
      rw [card_insert_of_notMem, card_pair hyz_ne]; simp [hxy_ne, hxz_ne]
    have hcontain : ∀ e ∈ H'.edges, x ∈ e → y ∈ e → z ∈ e → False := fun e he hx hy hz ↦ by
      have hsub : ({x, y, z} : Finset V) ⊆ e :=
        insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      exact htnot ((eq_of_subset_of_card_le hsub (by rw [H'.edge_card e he, hcard_t])) ▸ he)
    have h12 : e₁ ≠ e₂ := fun h ↦ hcontain e₁ he₁ hx₁ hy₁ (h ▸ hz₂)
    have h13 : e₁ ≠ e₃ := fun h ↦ hcontain e₁ he₁ hx₁ hy₁ (h ▸ hz₃)
    have h23 : e₂ ≠ e₃ := fun h ↦ hcontain e₂ he₂ hx₂ (h ▸ hy₃) hz₂
    let S := e₁ ∪ e₂ ∪ e₃
    have h12_inter : 1 ≤ #(e₁ ∩ e₂) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx₁, hx₂⟩⟩
    have hu12 : #(e₁ ∪ e₂) ≤ 5 := by
      have h := card_union_add_card_inter e₁ e₂
      rw [H'.edge_card e₁ he₁, H'.edge_card e₂ he₂] at h
      omega
    have hu3_inter : 2 ≤ #((e₁ ∪ e₂) ∩ e₃) := by
      have hsub : ({y, z} : Finset V) ⊆ (e₁ ∪ e₂) ∩ e₃ :=
        insert_subset (mem_inter.mpr ⟨mem_union_left _ hy₁, hy₃⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ hz₂, hz₃⟩))
      exact (card_pair hyz_ne) ▸ card_le_card hsub
    have hS_le : #S ≤ 6 := by
      have h := card_union_add_card_inter (e₁ ∪ e₂) e₃
      rw [H'.edge_card e₃ he₃] at h
      change #(e₁ ∪ e₂ ∪ e₃) ≤ 6
      omega
    have hS3 : 3 ≤ #(H'.induce S).edges := by
      have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ (H'.induce S).edges := by
        intro f hf
        rw [mem_induce_edges_iff]
        simp only [mem_insert, mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact ⟨he₁, subset_union_left.trans subset_union_left⟩
        · exact ⟨he₂, subset_union_right.trans subset_union_left⟩
        · exact ⟨he₃, subset_union_right⟩
      have hcard3 : #({e₁, e₂, e₃} : Finset (Finset V)) = 3 := by
        rw [card_insert_of_notMem, card_pair h23]; simp [h12, h13]
      exact hcard3.symm.trans_le (card_le_card hsub)
    obtain ⟨hS6, _⟩ := exists_sixThreeHypergraph_isEmbed_of_isLinear hH' hS_le hS3
    have ht_sub : ({x, y, z} : Finset V) ⊆ S :=
      insert_subset (mem_union_left _ (mem_union_left _ hx₁))
        (insert_subset (mem_union_left _ (mem_union_left _ hy₁))
          (singleton_subset_iff.mpr (mem_union_right _ hz₃)))
    exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hS6⟩, hS3⟩,
      mem_powersetCard.mpr ⟨ht_sub, hcard_t⟩⟩
  have hcov_card : #(G.cliqueFinset 3 \ H'.edges) ≤ 20 * #Bad₆ := by
    calc #(G.cliqueFinset 3 \ H'.edges)
        ≤ #(Bad₆.biUnion (·.powersetCard 3)) := card_le_card hcov
      _ ≤ ∑ S ∈ Bad₆, #(S.powersetCard 3) := card_biUnion_le
      _ = ∑ _S ∈ Bad₆, 20 := sum_congr rfl fun S hS ↦ by
          have hS6 : #S = 6 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
          rw [card_powersetCard, hS6]; decide
      _ = 20 * #Bad₆ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcov_real : (#(G.cliqueFinset 3 \ H'.edges) : ℝ) ≤ 20 * (#Bad₆ : ℝ) := by
    exact_mod_cast hcov_card
  linarith

/-- **`(6, 3)`-Supersaturation Theorem**: for every `c > 0`, there exist `δ > 0` and
`N₀ : ℕ` such that every `3`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ |V|`
and at least `c |V| ^ 2` hyperedges has at least `δ |V| ^ 3` vertex subsets of size `6` spanning
at least `3` hyperedges. -/
theorem exists_six_three_supersaturation.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V,
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (Fintype.card V : ℝ) ^ 3 ≤
        (#((univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) := by
  classical
  obtain ⟨δ₁, hδ₁, htri⟩ :=
    SimpleGraph.triangle_removal_of_hypergraph_removal.{u} (div_pos hc (by norm_num : (0 : ℝ) < 16))
  refine ⟨min (c / 240) (δ₁ / 40), by positivity, max 10 (⌈(2 : ℝ) / δ₁⌉₊ + 1), ?_⟩
  intro V _ _ hn H hdens
  let n : ℕ := Fintype.card V
  have hn10 : 10 ≤ n := (le_max_left _ _).trans hn
  have hnδ₁ : ⌈(2 : ℝ) / δ₁⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  let B : Finset (Finset V) := (univ : Finset V).powersetCard 2 |>.filter fun p ↦ 3 ≤ H.codegree p
  let Hlight : UniformHypergraph 3 V :=
    { edges := H.edges.filter fun e ↦ ∀ p ∈ e.powersetCard 2, p ∉ B
      edge_card := fun e he ↦ H.edge_card e (mem_filter.mp he).1 }
  have hlight_sub : Hlight.edges ⊆ H.edges := fun _ he ↦ (mem_filter.mp he).1
  by_cases hcase : (c / 2) * (n : ℝ) ^ 2 ≤ (#(H.edges \ Hlight.edges) : ℝ)
  · have hheavy : ∀ e ∈ H.edges \ Hlight.edges, ∃ p ∈ e.powersetCard 2, 3 ≤ H.codegree p := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heH, heL⟩
      have hnot : ¬ ∀ p ∈ e.powersetCard 2, p ∉ B :=
        fun h ↦ heL (mem_filter.mpr ⟨heH, h⟩)
      push Not at hnot
      obtain ⟨p, hp, hpB⟩ := hnot
      exact ⟨p, hp, (mem_filter.mp hpB).2⟩
    have hNat := six_three_supersat_heavy_case hn10 hheavy
    have hR : (#(H.edges \ Hlight.edges) : ℝ) * (n : ℝ) ≤
        120 * (#((univ : Finset V).powersetCard 6 |>.filter
          fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) := by exact_mod_cast hNat
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul : (c / 2) * (n : ℝ) ^ 3 ≤ (#(H.edges \ Hlight.edges) : ℝ) * (n : ℝ) := by
      calc (c / 2) * (n : ℝ) ^ 3
          = ((c / 2) * (n : ℝ) ^ 2) * (n : ℝ) := by ring
        _ ≤ (#(H.edges \ Hlight.edges) : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hcase hn_nonneg
    have hδ_le : min (c / 240) (δ₁ / 40) ≤ c / 240 := min_le_left _ _
    have hstep : (c / 240) * (n : ℝ) ^ 3 ≤
        (#((univ : Finset V).powersetCard 6 |>.filter
          fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) := by linarith
    calc min (c / 240) (δ₁ / 40) * (n : ℝ) ^ 3
        ≤ (c / 240) * (n : ℝ) ^ 3 := by gcongr
      _ ≤ _ := hstep
  · push Not at hcase
    have hadd : #(H.edges \ Hlight.edges) + #Hlight.edges = #H.edges :=
      card_sdiff_add_card_eq_card hlight_sub
    have hlight_dens : (c / 2) * (n : ℝ) ^ 2 ≤ (#Hlight.edges : ℝ) := by
      have haddR : (#(H.edges \ Hlight.edges) : ℝ) + (#Hlight.edges : ℝ) = (#H.edges : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hcodeg : ∀ p ∈ (univ : Finset V).powersetCard 2, Hlight.codegree p ≤ 2 := by
      intro p hp
      by_cases hpB : p ∈ B
      · have h0 : Hlight.edges.filter (p ⊆ ·) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro e he
          rcases mem_filter.mp he with ⟨heL, hpe⟩
          have hp2 : p ∈ e.powersetCard 2 :=
            mem_powersetCard.mpr ⟨hpe, (mem_powersetCard.mp hp).2⟩
          exact (mem_filter.mp heL).2 p hp2 hpB
        rw [codegree_def, h0, card_empty]
        omega
      · have hlt : H.codegree p < 3 := by
          by_contra! hge
          exact hpB (mem_filter.mpr ⟨hp, hge⟩)
        have hsub : Hlight.edges.filter (p ⊆ ·) ⊆ H.edges.filter (p ⊆ ·) :=
          fun e he ↦ mem_filter.mpr ⟨hlight_sub (mem_filter.mp he).1, (mem_filter.mp he).2⟩
        have hle : Hlight.codegree p ≤ H.codegree p := by
          rw [codegree_def, codegree_def]; exact card_le_card hsub
        omega
    obtain ⟨H', hH'sub, hH'lin, hH'card⟩ :=
      exists_isLinear_subhypergraph_of_maxCodegree_le Hlight (k := 2) hcodeg
    have h4 : 1 + Nat.choose 3 2 * (2 - 1) = 4 := by decide
    rw [h4] at hH'card
    have hH'_dens : (c / 8) * (n : ℝ) ^ 2 ≤ (#H'.edges : ℝ) := by
      have hR : (#Hlight.edges : ℝ) ≤ 4 * (#H'.edges : ℝ) := by exact_mod_cast hH'card
      linarith
    have hBad'_le :
        (#((univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H'.induce S).edges) : ℝ) ≤
        (#((univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) := by
      refine Nat.cast_le.mpr (card_le_card fun S hS ↦ ?_)
      rcases mem_filter.mp hS with ⟨hSpow, hS3⟩
      have hind_sub : (H'.induce S).edges ⊆ (H.induce S).edges :=
        fun e he ↦ mem_induce_edges_iff.mpr
          ⟨hlight_sub (hH'sub (mem_induce_edges_iff.mp he).1), (mem_induce_edges_iff.mp he).2⟩
      exact mem_filter.mpr ⟨hSpow, hS3.trans (card_le_card hind_sub)⟩
    have hlin_bound := six_three_supersat_linear_case hH'lin hc hδ₁ hnδ₁ hH'_dens (htri ·)
    have hδ_le : min (c / 240) (δ₁ / 40) ≤ δ₁ / 40 := min_le_right _ _
    calc min (c / 240) (δ₁ / 40) * (n : ℝ) ^ 3
        ≤ (δ₁ / 40) * (n : ℝ) ^ 3 := by gcongr
      _ ≤ _ := hlin_bound.trans hBad'_le

/-- The finite set of `6`-vertex subsets `S ⊆ V` whose induced subhypergraph embeds
`sixThreeHypergraph`. -/
noncomputable def sixThreeSubsets {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Finset (Finset V) := by
  classical
  exact ((univ : Finset V).powersetCard 6).filter fun S ↦ sixThreeHypergraph.Embeds (H.induce S)

/-- Definitional unfolding of `H.sixThreeSubsets`. -/
lemma sixThreeSubsets_def {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) :
    H.sixThreeSubsets = by
      classical
      exact ((univ : Finset V).powersetCard 6).filter
        fun S ↦ sixThreeHypergraph.Embeds (H.induce S) := rfl

/-- Membership characterization of `H.sixThreeSubsets`. -/
@[simp, grind =]
lemma mem_sixThreeSubsets_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} :
    S ∈ H.sixThreeSubsets ↔ #S = 6 ∧ sixThreeHypergraph.Embeds (H.induce S) := by
  classical
  simp [sixThreeSubsets_def]

/-- For a linear `3`-uniform hypergraph `H`, `H.sixThreeSubsets` coincides with the `6`-element
vertex subsets spanning at least `3` edges. -/
theorem sixThreeSubsets_eq_of_isLinear {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) :
    H.sixThreeSubsets =
      ((univ : Finset V).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H.induce S).edges) := by
  classical
  ext S
  simp only [mem_sixThreeSubsets_iff, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hS6, hemb⟩
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have himg_sub : sixThreeHypergraph.edges.image (Finset.image f) ⊆ (H.induce S).edges := by
      intro e' he'
      rcases mem_image.mp he' with ⟨e, he, rfl⟩
      exact hhom.image_mem he
    have himg_inj : Function.Injective (Finset.image f : Finset (Fin 6) → Finset V) :=
      image_injective hinj
    have hcard : 3 ≤ #(H.induce S).edges := by
      calc 3 = #sixThreeHypergraph.edges := card_edges_sixThreeHypergraph.symm
        _ = #(sixThreeHypergraph.edges.image (Finset.image f)) :=
            (card_image_of_injective _ himg_inj).symm
        _ ≤ #(H.induce S).edges := card_le_card himg_sub
    exact ⟨hS6, hcard⟩
  · rintro ⟨hS6, hS3⟩
    exact ⟨hS6, hH.embeds_sixThreeHypergraph_induce hS6.le hS3⟩

/-- Linear specialization of `exists_six_three_supersaturation`: for a linear `3`-uniform
hypergraph `H`, at least `δ |V| ^ 3` vertex subsets of size `6` embed `sixThreeHypergraph`. -/
theorem exists_six_three_supersaturation_of_isLinear.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (Fintype.card V : ℝ) ^ 3 ≤ (#H.sixThreeSubsets : ℝ) := by
  obtain ⟨δ, hδ, N₀, hsup⟩ := exists_six_three_supersaturation.{u} hc
  refine ⟨δ, hδ, N₀, fun {V} _ _ hN₀ H hH hdens ↦ ?_⟩
  rw [sixThreeSubsets_eq_of_isLinear hH]
  exact hsup hN₀ H hdens

end SixThreeSupersaturation

/-! ### 3. Edge-Disjoint `K_4^{(3)}` Supersaturation -/

section TetrahedronSupersaturation

variable {V : Type*}

/-- The finite set of `4`-vertex subsets `T ⊆ V` spanning all `4` possible `3`-uniform edges
(`K_4^{(3)}` cliques) in `H`. -/
def tetrahedraFinset [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) : Finset (Finset V) :=
  (univ : Finset V).powersetCard 4 |>.filter fun T ↦ T.powersetCard 3 ⊆ H.edges

/-- Definitional unfolding of `H.tetrahedraFinset`. -/
lemma tetrahedraFinset_def [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V) :
    H.tetrahedraFinset =
      ((univ : Finset V).powersetCard 4 |>.filter fun T ↦ T.powersetCard 3 ⊆ H.edges) := rfl

/-- Membership characterization of `H.tetrahedraFinset`. -/
@[simp, grind =]
lemma mem_tetrahedraFinset_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    {T : Finset V} : T ∈ H.tetrahedraFinset ↔ #T = 4 ∧ T.powersetCard 3 ⊆ H.edges := by
  simp [tetrahedraFinset_def]

/-- The empty `3`-uniform hypergraph contains no `K_4^{(3)}` cliques. -/
@[simp]
theorem tetrahedraFinset_empty [Fintype V] [DecidableEq V] :
    (empty 3 V).tetrahedraFinset = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  rcases mem_tetrahedraFinset_iff.mp hT with ⟨hT4, hsub⟩
  obtain ⟨e, he⟩ := Finset.powersetCard_nonempty.mpr (by omega : 3 ≤ #T)
  have hmem := hsub he
  rw [edges_empty] at hmem
  exact Finset.notMem_empty e hmem

/-- Passing to a larger edge set enlarges `tetrahedraFinset`. -/
theorem tetrahedraFinset_mono [Fintype V] [DecidableEq V] {H₁ H₂ : UniformHypergraph 3 V}
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.tetrahedraFinset ⊆ H₂.tetrahedraFinset := fun T hT ↦ by
  rcases mem_tetrahedraFinset_iff.mp hT with ⟨hT4, hTsub⟩
  exact mem_tetrahedraFinset_iff.mpr ⟨hT4, hTsub.trans hsub⟩

/-- The complete `3`-uniform hypergraph on `Fin 4` has exactly one `K_4^{(3)}` clique. -/
@[simp]
theorem card_tetrahedraFinset_complete_fin_four :
    #(complete 3 (Fin 4)).tetrahedraFinset = 1 := by
  have heq : (complete 3 (Fin 4)).tetrahedraFinset = {univ} := by
    ext T
    rw [mem_tetrahedraFinset_iff, mem_singleton]
    constructor
    · intro h
      exact eq_univ_of_card T (by rw [Fintype.card_fin]; exact h.1)
    · rintro rfl
      exact ⟨by rw [card_univ, Fintype.card_fin],
        fun e he ↦ mem_edges_complete.mpr (mem_powersetCard.mp he).2⟩
  rw [heq, card_singleton]

/-- A linear `3`-uniform hypergraph contains no `K_4^{(3)}` cliques. -/
theorem tetrahedraFinset_eq_empty_of_isLinear [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) : H.tetrahedraFinset = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  rcases mem_tetrahedraFinset_iff.mp hT with ⟨hT4, hTsub⟩
  obtain ⟨S, hST, hS3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #T)
  have h1 : S ∈ T.powersetCard 3 := mem_powersetCard.mpr ⟨hST, hS3⟩
  have hdiff_card : #(T \ S) = 1 := by rw [card_sdiff_of_subset hST, hT4, hS3]
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #S)
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(T \ S))
  have hyT : y ∈ T := (mem_sdiff.mp hy).1
  have hyS : y ∉ S := (mem_sdiff.mp hy).2
  let S' := insert y (S.erase x)
  have hS'sub : S' ⊆ T := insert_subset hyT ((erase_subset _ _).trans hST)
  have hS'card : #S' = 3 := by
    rw [card_insert_of_notMem (fun h ↦ hyS (erase_subset _ _ h)), card_erase_of_mem hx, hS3]
  have h2 : S' ∈ T.powersetCard 3 := mem_powersetCard.mpr ⟨hS'sub, hS'card⟩
  have hne : S ≠ S' := fun hEq ↦ hyS (hEq ▸ mem_insert_self y _)
  have hinter : 2 ≤ #(S ∩ S') := by
    have hsub : S.erase x ⊆ S ∩ S' :=
      subset_inter (erase_subset x S) (subset_insert y (S.erase x))
    have hcard_le := card_le_card hsub
    rw [card_erase_of_mem hx, hS3] at hcard_le
    exact hcard_le
  have hlin := isLinear_iff_card_inter_le_one.mp hH (hTsub h1) (hTsub h2) hne
  omega

/-- Two finite sets `T₁, T₂` share no `3`-element subset if and only if `#(T₁ ∩ T₂) ≤ 2`. -/
theorem disjoint_powersetCard_three_iff_card_inter_le_two [DecidableEq V]
    {T₁ T₂ : Finset V} :
    Disjoint (T₁.powersetCard 3) (T₂.powersetCard 3) ↔ #(T₁ ∩ T₂) ≤ 2 := by
  constructor
  · intro hdisj
    by_contra! hge
    obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq hge
    have he1 : e ∈ T₁.powersetCard 3 :=
      mem_powersetCard.mpr ⟨hesub.trans inter_subset_left, hecard⟩
    have he2 : e ∈ T₂.powersetCard 3 :=
      mem_powersetCard.mpr ⟨hesub.trans inter_subset_right, hecard⟩
    exact Finset.disjoint_left.mp hdisj he1 he2
  · intro hle
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_powersetCard.mp he1 with ⟨hs1, he3⟩
    rcases mem_powersetCard.mp he2 with ⟨hs2, _⟩
    have hle' : #e ≤ #(T₁ ∩ T₂) := card_le_card (subset_inter hs1 hs2)
    omega

private lemma injHomCount_complete_three_fin_four_eq [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    (complete 3 (Fin 4)).injHomCount H = 24 * #H.tetrahedraFinset := by
  classical
  have huniv (f : Fin 4 ↪ V) :
      (complete 3 (Fin 4)).IsHom H f ↔ univ.map f ∈ H.tetrahedraFinset := by
    rw [isHom_iff, mem_tetrahedraFinset_iff]
    constructor
    · intro hf
      refine ⟨by rw [card_map, card_univ, Fintype.card_fin], fun e he ↦ ?_⟩
      rcases mem_powersetCard.mp he with ⟨hesub, he3⟩
      have hpre : ∃ e₀ : Finset (Fin 4), e₀.image f = e := by
        refine ⟨univ.filter fun i ↦ f i ∈ e, ?_⟩
        ext v
        simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hfv⟩ ↦ hfv ▸ hi, fun hv ↦ by
          rcases mem_map.mp (hesub hv) with ⟨i, _, hfv⟩
          exact ⟨i, hfv.symm ▸ hv, hfv⟩⟩
      rcases hpre with ⟨e₀, rfl⟩
      have he₀_card : #e₀ = 3 := by rwa [card_image_of_injective _ f.injective] at he3
      exact hf e₀ (mem_edges_complete.mpr he₀_card)
    · intro ⟨_, hTsub⟩ e he
      rw [mem_edges_complete] at he
      refine hTsub (mem_powersetCard.mpr ⟨?_, ?_⟩)
      · intro v hv
        rcases mem_image.mp hv with ⟨i, _, rfl⟩
        exact mem_map_of_mem f (mem_univ i)
      · rwa [card_image_of_injective _ f.injective]
  simp_rw [injHomCount_def, huniv]
  refine (card_eq_sum_card_fiberwise (f := fun f : Fin 4 ↪ V ↦ univ.map f)
    (t := H.tetrahedraFinset) fun f hf ↦ (mem_filter.mp hf).2).trans ?_
  rw [sum_congr rfl fun T hT ↦ ?_, sum_const, smul_eq_mul, mul_comm]
  have hTcard : #T = 4 := (mem_tetrahedraFinset_iff.mp hT).1
  trans #(univ : Finset (Fin 4 ↪ T))
  · refine card_bij (fun f hf ↦ ⟨fun i ↦ ⟨f i, by
        have hm : univ.map f = T := (mem_filter.mp hf).2
        exact hm ▸ mem_map_of_mem f (mem_univ i)⟩,
        fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ hEq; ext i; exact congrArg Subtype.val (DFunLike.congr_fun hEq i)
    · intro g _
      let f : Fin 4 ↪ V := g.trans ⟨Subtype.val, Subtype.val_injective⟩
      have himg : univ.map f = T := by
        refine eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
        · rcases mem_map.mp hv with ⟨i, _, rfl⟩
          exact (g i).property
        · rw [card_map, card_univ, Fintype.card_fin, hTcard]
      exact ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        mem_coe.mpr (by simpa only [himg] using hT)⟩, himg⟩, by ext i; rfl⟩
  · rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hTcard, Fintype.card_fin]
    decide

/-- **Edge-Disjoint `K_4^{(3)}` Supersaturation (Frankl–Rödl Removal Form)**: for every
`c > 0`, there exists `δ > 0` such that if a `3`-uniform hypergraph `H` on `V` contains a family
`𝒯` of at least `c |V| ^ 3` pairwise edge-disjoint `K_4^{(3)}` cliques, then `H` contains at
least `δ |V| ^ 4` cliques `K_4^{(3)}`. -/
theorem exists_tetrahedron3_supersaturation_of_edgeDisjoint.{u} {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
        (𝒯 : Finset (Finset V)), 𝒯 ⊆ H.tetrahedraFinset →
        (𝒯 : Set (Finset V)).PairwiseDisjoint (fun T ↦ T.powersetCard 3) →
        c * (Fintype.card V : ℝ) ^ 3 ≤ (#𝒯 : ℝ) →
        δ * (Fintype.card V : ℝ) ^ 4 ≤ (#H.tetrahedraFinset : ℝ) := by
  classical
  obtain ⟨δ₁, hδ₁, hrem⟩ := simplex_removal.{u} (r := 3) (by omega) (half_pos hc)
  refine ⟨δ₁ / 24, by positivity, fun {V} _ _ H 𝒯 h𝒯_sub h𝒯_disj hdens ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn_pos
  · simp [h0]
  · by_contra! hlt
    have hcount : ((complete 3 (Fin 4)).injHomCount H : ℝ) ≤
        δ₁ * (Fintype.card V : ℝ) ^ (3 + 1) := by
      rw [injHomCount_complete_three_fin_four_eq H, Nat.cast_mul, Nat.cast_ofNat]
      calc (24 : ℝ) * (#H.tetrahedraFinset : ℝ)
          ≤ 24 * (δ₁ / 24 * (Fintype.card V : ℝ) ^ 4) := by gcongr
        _ = δ₁ * (Fintype.card V : ℝ) ^ (3 + 1) := by ring
    obtain ⟨H', hH'sub, hH'del, hH'free⟩ := hrem H hcount
    have hhit : ∀ T ∈ 𝒯, ∃ e ∈ H.edges \ H'.edges, e ∈ T.powersetCard 3 := by
      intro T hT
      have hT4_and := mem_tetrahedraFinset_iff.mp (h𝒯_sub hT)
      by_contra! hnone
      have hsub_H' : T.powersetCard 3 ⊆ H'.edges := fun e he ↦ by
        by_contra hnot
        exact hnone e (mem_sdiff.mpr ⟨hT4_and.2 he, hnot⟩) he
      apply hH'free
      have hTcard_eq : Fintype.card T = 4 := by rw [Fintype.card_coe, hT4_and.1]
      let φ : Fin 4 ≃ T := (Fintype.equivFinOfCardEq hTcard_eq).symm
      let f : Fin 4 → V := fun i ↦ (φ i).val
      have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
      refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      refine hsub_H' (mem_powersetCard.mpr ⟨?_, ?_⟩)
      · intro v hv
        rcases mem_image.mp hv with ⟨i, _, rfl⟩
        exact (φ i).property
      · rw [card_image_of_injective e hfinj]
        exact (complete 3 (Fin 4)).edge_card e he
    let φ (T : Finset V) : Finset V :=
      if hT : T ∈ 𝒯 then (hhit T hT).choose else ∅
    have h𝒯_le : #𝒯 ≤ #(H.edges \ H'.edges) := by
      refine card_le_card_of_injOn φ ?_ ?_
      · intro T hT
        have hT' : T ∈ 𝒯 := mem_coe.mp hT
        simp only [φ, hT', ↓reduceDIte]
        exact (hhit T hT').choose_spec.1
      · intro T₁ hT₁ T₂ hT₂ hEq
        have hT₁' : T₁ ∈ 𝒯 := mem_coe.mp hT₁
        have hT₂' : T₂ ∈ 𝒯 := mem_coe.mp hT₂
        have he1 := (hhit T₁ hT₁').choose_spec.2
        have he2 := (hhit T₂ hT₂').choose_spec.2
        have heEq : (hhit T₁ hT₁').choose = (hhit T₂ hT₂').choose := by
          simpa only [φ, hT₁', hT₂', ↓reduceDIte] using hEq
        by_contra hne
        exact Finset.disjoint_left.mp (h𝒯_disj hT₁ hT₂ hne) he1 (heEq ▸ he2)
    have h𝒯_leR : (#𝒯 : ℝ) ≤ (#(H.edges \ H'.edges) : ℝ) := by exact_mod_cast h𝒯_le
    have hpos3 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 := pow_pos (by exact_mod_cast hn_pos) 3
    linarith [mul_pos hc hpos3]

end TetrahedronSupersaturation

/-! ### 4. Canonical Brown–Erdős–Sós Conjecture -/

section BrownErdosSos

/-- The **Brown–Erdős–Sós conjecture at parameter `ℓ`**: for every `c > 0`, there exists `n₀ : ℕ`
such that every `3`-uniform hypergraph `H` on `Fin n` with `n > n₀` and `#H.edges ≥ c * n ^ 2`
contains an `(ℓ + 3)`-element vertex subset spanning at least `ℓ` hyperedges. -/
def BrownErdosSosConjectureAt (ℓ : ℕ) : Prop :=
  ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
    ∀ H : UniformHypergraph 3 (Fin n),
      c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      ∃ S : Finset (Fin n), #S = ℓ + 3 ∧ ℓ ≤ #(H.induce S).edges

/-- Definitional unfolding of `BrownErdosSosConjectureAt ℓ`. -/
lemma brownErdosSosConjectureAt_def (ℓ : ℕ) :
    BrownErdosSosConjectureAt ℓ =
      (∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
        ∀ H : UniformHypergraph 3 (Fin n),
          c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
          ∃ S : Finset (Fin n), #S = ℓ + 3 ∧ ℓ ≤ #(H.induce S).edges) := rfl

/-- Linear-hypergraph restriction of `BrownErdosSosConjectureAt ℓ`. -/
def LinearBrownErdosSosConjectureAt (ℓ : ℕ) : Prop :=
  ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
    ∀ H : UniformHypergraph 3 (Fin n), H.IsLinear →
      c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      ∃ S : Finset (Fin n), #S = ℓ + 3 ∧ ℓ ≤ #(H.induce S).edges

/-- Definitional unfolding of `LinearBrownErdosSosConjectureAt ℓ`. -/
lemma linearBrownErdosSosConjectureAt_def (ℓ : ℕ) :
    LinearBrownErdosSosConjectureAt ℓ =
      (∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
        ∀ H : UniformHypergraph 3 (Fin n), H.IsLinear →
          c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
          ∃ S : Finset (Fin n), #S = ℓ + 3 ∧ ℓ ≤ #(H.induce S).edges) := rfl

/-- The global **Brown–Erdős–Sós conjecture**: `BrownErdosSosConjectureAt ℓ` holds for every
`ℓ ≥ 3`. -/
def BrownErdosSosConjecture : Prop :=
  ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → BrownErdosSosConjectureAt ℓ

/-- Definitional unfolding of `BrownErdosSosConjecture`. -/
lemma brownErdosSosConjecture_def :
    BrownErdosSosConjecture = (∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → BrownErdosSosConjectureAt ℓ) := rfl

/-- Allowing `#S ≤ ℓ + 3` in `BrownErdosSosConjectureAt ℓ` yields an equivalent predicate. -/
theorem brownErdosSosConjectureAt_iff_card_le {ℓ : ℕ} :
    BrownErdosSosConjectureAt ℓ ↔
      ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ < n →
        ∀ H : UniformHypergraph 3 (Fin n),
          c * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
          ∃ S : Finset (Fin n), #S ≤ ℓ + 3 ∧ ℓ ≤ #(H.induce S).edges := by
  constructor
  · intro h c hc
    obtain ⟨n₀, hn₀⟩ := h hc
    refine ⟨n₀, fun hn H hdens ↦ ?_⟩
    obtain ⟨S, hS, hle⟩ := hn₀ hn H hdens
    exact ⟨S, hS.le, hle⟩
  · intro h c hc
    obtain ⟨n₀, hn₀⟩ := h hc
    refine ⟨max n₀ (ℓ + 3), fun {n} hn H hdens ↦ ?_⟩
    obtain ⟨S₀, hS₀_le, hS₀_edges⟩ := hn₀ (lt_of_le_of_lt (le_max_left _ _) hn) H hdens
    have hmV : ℓ + 3 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact (le_max_right n₀ (ℓ + 3)).trans hn.le
    obtain ⟨S, hS_sup, hS_card⟩ := exists_superset_card_eq_of_le hS₀_le hmV
    refine ⟨S, hS_card, hS₀_edges.trans (card_le_card fun e he ↦ ?_)⟩
    rcases mem_induce_edges_iff.mp he with ⟨heH, heS₀⟩
    exact mem_induce_edges_iff.mpr ⟨heH, heS₀.trans hS_sup⟩

/-- Universe-polymorphic `Fintype` transfer of `BrownErdosSosConjectureAt ℓ`. -/
theorem brownErdosSosConjectureAt_iff_forall_fintype.{u} {ℓ : ℕ} :
    BrownErdosSosConjectureAt ℓ ↔
      ∀ {c : ℝ}, 0 < c → ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
        n₀ < Fintype.card V → ∀ H : UniformHypergraph 3 V,
          c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
          ∃ S : Finset V, #S = ℓ + 3 ∧ ℓ ≤ #(H.induce S).edges := by
  constructor
  · intro h c hc
    obtain ⟨n₀, hn₀⟩ := h hc
    refine ⟨n₀, fun {V} _ _ hn H hdens ↦ ?_⟩
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hdens' : c * (Fintype.card V : ℝ) ^ 2 ≤ (#(H.mapEquiv φ).edges : ℝ) := by
      rwa [card_edges_mapEquiv]
    obtain ⟨S', hS'card, hS'edges⟩ := hn₀ hn (H.mapEquiv φ) hdens'
    let S : Finset V := S'.map φ.symm.toEmbedding
    have hcard_ind : #((H.induce S).edges) = #(((H.mapEquiv φ).induce S').edges) := by
      refine card_bij (fun e _ ↦ e.map φ.toEmbedding) ?_ ?_ ?_
      · intro e he
        rcases mem_induce_edges_iff.mp he with ⟨heH, heS⟩
        refine mem_induce_edges_iff.mpr ⟨map_mem_mapEquiv_edges_iff.mpr heH, fun y hy ↦ ?_⟩
        rcases mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases mem_map.mp (heS hx) with ⟨y', hy', hEq⟩
        simpa [← hEq] using hy'
      · intro _ _ _ _ hEq; exact Finset.map_injective φ.toEmbedding hEq
      · intro e he
        rcases mem_induce_edges_iff.mp he with ⟨heH, heS'⟩
        have heH' : e.map φ.symm.toEmbedding ∈ H.edges := mem_mapEquiv_edges_iff.mp heH
        have heS : e.map φ.symm.toEmbedding ⊆ S := Finset.map_subset_map.mpr heS'
        refine ⟨e.map φ.symm.toEmbedding, mem_induce_edges_iff.mpr ⟨heH', heS⟩, ?_⟩
        ext y; simp
    refine ⟨S, by rw [card_map, hS'card], by rw [hcard_ind]; exact hS'edges⟩
  · intro h c hc
    obtain ⟨n₀, hn₀⟩ := h hc
    refine ⟨n₀, fun {n} hn H hdens ↦ ?_⟩
    let ψ : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    have hcardU : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hdensU :
        c * (Fintype.card (ULift.{u} (Fin n)) : ℝ) ^ 2 ≤ (#(H.mapEquiv ψ).edges : ℝ) := by
      simpa [hcardU] using hdens
    obtain ⟨S', hS'card, hS'edges⟩ := hn₀ (hcardU.symm ▸ hn) (H.mapEquiv ψ) hdensU
    let S : Finset (Fin n) := S'.map ψ.symm.toEmbedding
    have hcard_ind : #((H.induce S).edges) = #(((H.mapEquiv ψ).induce S').edges) := by
      refine card_bij (fun e _ ↦ e.map ψ.toEmbedding) ?_ ?_ ?_
      · intro e he
        rcases mem_induce_edges_iff.mp he with ⟨heH, heS⟩
        refine mem_induce_edges_iff.mpr ⟨map_mem_mapEquiv_edges_iff.mpr heH, fun y hy ↦ ?_⟩
        rcases mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases mem_map.mp (heS hx) with ⟨y', hy', hEq⟩
        simpa [← hEq] using hy'
      · intro _ _ _ _ hEq; exact Finset.map_injective ψ.toEmbedding hEq
      · intro e he
        rcases mem_induce_edges_iff.mp he with ⟨heH, heS'⟩
        have heH' : e.map ψ.symm.toEmbedding ∈ H.edges := mem_mapEquiv_edges_iff.mp heH
        have heS : e.map ψ.symm.toEmbedding ⊆ S := Finset.map_subset_map.mpr heS'
        refine ⟨e.map ψ.symm.toEmbedding, mem_induce_edges_iff.mpr ⟨heH', heS⟩, ?_⟩
        ext y; simp
    exact ⟨S, by rw [card_map, hS'card], by rw [hcard_ind]; exact hS'edges⟩

/-- **Ruzsa–Szemerédi `(6, 3)` Base Case**: `BrownErdosSosConjectureAt 3` holds
unconditionally. -/
theorem brownErdosSosConjectureAt_three : BrownErdosSosConjectureAt 3 := by
  intro c hc
  obtain ⟨δ, hδ, N₀, hsup⟩ := exists_six_three_supersaturation.{0} hc
  refine ⟨max N₀ 1, fun {n} hn H hdens ↦ ?_⟩
  have hn_N₀ : N₀ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_left _ _).trans hn.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_le_of_lt (Nat.le_of_lt (by omega : 0 < 1) |>.trans (le_max_right N₀ 1)) hn
    exact_mod_cast this
  have hBad := hsup hn_N₀ H (by simpa only [Fintype.card_fin] using hdens)
  have hBad_pos :
      0 < #((univ : Finset (Fin n)).powersetCard 6 |>.filter fun S ↦ 3 ≤ #(H.induce S).edges) := by
    have hposR : (0 : ℝ) < δ * (Fintype.card (Fin n) : ℝ) ^ 3 := by
      rw [Fintype.card_fin]; positivity
    exact Nat.cast_pos.mp (lt_of_lt_of_le hposR hBad)
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hBad_pos
  rcases mem_filter.mp hS with ⟨hSpow, hS3⟩
  exact ⟨S, (mem_powersetCard.mp hSpow).2, hS3⟩

/-- **Reduction of Brown–Erdős–Sós to Linear Hypergraphs**: for every `ℓ : ℕ`,
`BrownErdosSosConjectureAt ℓ` holds if and only if its linear restriction
`LinearBrownErdosSosConjectureAt ℓ` holds. -/
theorem brownErdosSosConjectureAt_iff_linear {ℓ : ℕ} :
    BrownErdosSosConjectureAt ℓ ↔ LinearBrownErdosSosConjectureAt ℓ := by
  constructor
  · intro h c hc
    obtain ⟨n₀, hn₀⟩ := h hc
    exact ⟨n₀, fun hn H _ hdens ↦ hn₀ hn H hdens⟩
  · intro hlin
    rw [brownErdosSosConjectureAt_iff_card_le]
    intro c hc
    let M : ℕ := 1 + Nat.choose 3 2 * ((ℓ - 1) - 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : 1 ≤ M := by omega
      exact_mod_cast this
    obtain ⟨n₀, hn₀⟩ := hlin (div_pos hc hM_pos)
    refine ⟨n₀, fun {n} hn H hdens ↦ ?_⟩
    by_cases hheavy : ∃ p ∈ (univ : Finset (Fin n)).powersetCard 2, ℓ ≤ H.codegree p
    · obtain ⟨p, hp, hcod⟩ := hheavy
      rcases mem_powersetCard.mp hp with ⟨_, hp2⟩
      rw [codegree_def] at hcod
      obtain ⟨ℱ, hℱsub, hℱcard⟩ := Finset.exists_subset_card_eq hcod
      let S : Finset (Fin n) := p ∪ ℱ.biUnion fun e ↦ e \ p
      have hS_le : #S ≤ ℓ + 3 := by
        have hsum : #(ℱ.biUnion fun e ↦ e \ p) ≤ ℓ := by
          calc #(ℱ.biUnion fun e ↦ e \ p)
              ≤ ∑ e ∈ ℱ, #(e \ p) := card_biUnion_le
            _ = ∑ _e ∈ ℱ, 1 := sum_congr rfl fun e he ↦ by
                have hmem := mem_filter.mp (hℱsub he)
                rw [card_sdiff_of_subset hmem.2, H.edge_card e hmem.1, hp2]
            _ = ℓ := by rw [sum_const, smul_eq_mul, hℱcard, mul_one]
        calc #S ≤ #p + #(ℱ.biUnion fun e ↦ e \ p) := card_union_le _ _
          _ ≤ 2 + ℓ := Nat.add_le_add hp2.le hsum
          _ ≤ ℓ + 3 := by omega
      have hℱ_ind : ℱ ⊆ (H.induce S).edges := by
        intro e he
        have hmem := mem_filter.mp (hℱsub he)
        refine mem_induce_edges_iff.mpr ⟨hmem.1, fun v hv ↦ ?_⟩
        by_cases hvp : v ∈ p
        · exact mem_union_left _ hvp
        · exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hv, hvp⟩⟩)
      exact ⟨S, hS_le, hℱcard.symm.trans_le (card_le_card hℱ_ind)⟩
    · push Not at hheavy
      have hcodeg_le : ∀ p ∈ (univ : Finset (Fin n)).powersetCard 2, H.codegree p ≤ ℓ - 1 :=
        fun p hp ↦ Nat.le_sub_one_of_lt (hheavy p hp)
      obtain ⟨H', hH'sub, hH'lin, hH'card⟩ :=
        exists_isLinear_subhypergraph_of_maxCodegree_le H (k := ℓ - 1) hcodeg_le
      have hH'_dens : (c / (M : ℝ)) * (n : ℝ) ^ 2 ≤ (#H'.edges : ℝ) := by
        have hR : (#H.edges : ℝ) ≤ (M : ℝ) * (#H'.edges : ℝ) := by exact_mod_cast hH'card
        calc (c / (M : ℝ)) * (n : ℝ) ^ 2
            = (c * (n : ℝ) ^ 2) / (M : ℝ) := by ring
          _ ≤ (#H.edges : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right hdens hM_pos.le
          _ ≤ ((M : ℝ) * (#H'.edges : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right hR hM_pos.le
          _ = (#H'.edges : ℝ) := mul_div_cancel_left₀ _ hM_pos.ne'
      obtain ⟨S, hS, hSedges⟩ := hn₀ hn H' hH'lin hH'_dens
      have hind_sub : (H'.induce S).edges ⊆ (H.induce S).edges :=
        fun e he ↦ mem_induce_edges_iff.mpr
          ⟨hH'sub (mem_induce_edges_iff.mp he).1, (mem_induce_edges_iff.mp he).2⟩
      exact ⟨S, hS.le, hSedges.trans (card_le_card hind_sub)⟩

/-- Global form of `brownErdosSosConjectureAt_iff_linear`: the Brown–Erdős–Sós conjecture holds
iff `LinearBrownErdosSosConjectureAt ℓ` holds for all `ℓ ≥ 3`. -/
theorem brownErdosSosConjecture_iff_forall_linear :
    BrownErdosSosConjecture ↔ ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → LinearBrownErdosSosConjectureAt ℓ :=
  forall₂_congr fun _ _ ↦ brownErdosSosConjectureAt_iff_linear

end BrownErdosSos

/-! ### 5. Sharpness Barriers and Domain-Authentic Witnesses -/

section SharpnessAndWitnesses

/-- **Sharpness of `N₀ ≤ |V|` in `(6, 3)`-supersaturation**: without a vertex-count threshold
`N₀ ≤ |V|`, the density `c = 1 / 9` is violated on `complete 3 (Fin 3)` (which has `1 ≥ (1 / 9) *
3 ^ 2` edge yet zero `6`-vertex subsets). -/
theorem not_six_three_supersaturation_all_n :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (H : UniformHypergraph 3 (Fin n)),
      (1 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (n : ℝ) ^ 3 ≤
        (#((univ : Finset (Fin n)).powersetCard 6 |>.filter
          fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) := by
  rintro ⟨δ, hδ, h⟩
  have hdense : (1 / 9 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 ≤ (#(complete 3 (Fin 3)).edges : ℝ) := by
    rw [card_edges_complete, Fintype.card_fin]
    norm_num
  have hbound := h (complete 3 (Fin 3)) hdense
  have hemp : ((univ : Finset (Fin 3)).powersetCard 6 |>.filter
      fun S ↦ 3 ≤ #((complete 3 (Fin 3)).induce S).edges) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro S hS
    have h6 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hle : #S ≤ 3 := (card_le_univ S).trans_eq (Fintype.card_fin 3)
    omega
  rw [hemp, card_empty, Nat.cast_zero] at hbound
  linarith [mul_pos hδ (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ) ^ 3)]

/-- **Sharpness of `0 < c` in `(6, 3)`-supersaturation**: at `c = 0`, the empty `3`-uniform
hypergraph on `Fin n` has `0 ≥ 0 * n ^ 2` edges and zero `(6, 3)`-subsets for all `n`. -/
theorem not_six_three_supersaturation_zero :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → ∀ H : UniformHypergraph 3 (Fin n),
      (0 : ℝ) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      δ * (n : ℝ) ^ 3 ≤
        (#((univ : Finset (Fin n)).powersetCard 6 |>.filter
          fun S ↦ 3 ≤ #(H.induce S).edges) : ℝ) := by
  rintro ⟨δ, hδ, N₀, h⟩
  let n : ℕ := max N₀ 1
  have hbound := h (n := n) (le_max_left _ _) (empty 3 (Fin n)) (by simp)
  have hemp : ((univ : Finset (Fin n)).powersetCard 6 |>.filter
      fun S ↦ 3 ≤ #((empty 3 (Fin n)).induce S).edges) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro S hS
    have h3 := (mem_filter.mp hS).2
    simp [edges_induce] at h3
  rw [hemp, card_empty, Nat.cast_zero] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (by omega) (le_max_right N₀ 1)
  linarith [mul_pos hδ (pow_pos hn_pos 3)]

/-- **Sharpness of `0 < c` in edge-disjoint `K_4^{(3)}` supersaturation**: at `c = 0`, the
empty hypergraph on `Fin 1` with `𝒯 = ∅` satisfies `0 * 1 ^ 3 ≤ #𝒯` and
`#(empty 3 (Fin 1)).tetrahedraFinset = 0`. -/
theorem not_tetrahedron3_supersaturation_zero :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (𝒯 : Finset (Finset (Fin n))),
      𝒯 ⊆ H.tetrahedraFinset →
      (𝒯 : Set (Finset (Fin n))).PairwiseDisjoint (fun T ↦ T.powersetCard 3) →
      (0 : ℝ) * (n : ℝ) ^ 3 ≤ (#𝒯 : ℝ) →
      δ * (n : ℝ) ^ 4 ≤ (#H.tetrahedraFinset : ℝ) := by
  rintro ⟨δ, hδ, h⟩
  have hbound := h (n := 1) (empty 3 (Fin 1)) ∅ (empty_subset _) (by simp) (by simp)
  rw [tetrahedraFinset_empty, card_empty, Nat.cast_zero] at hbound
  norm_num at hbound
  linarith

/-- **Positive linear witness**: the Fano plane `fanoLinearHypergraph` embeds `sixThreeHypergraph`
(e.g. via lines `{0, 1, 3}`, `{1, 2, 4}`, `{3, 4, 6}`). -/
theorem embeds_sixThreeHypergraph_fanoLinearHypergraph :
    sixThreeHypergraph.Embeds fanoLinearHypergraph := by
  rw [embeds_sixThreeHypergraph_iff]
  refine ⟨0, 2, 6, 4, 3, 1, by decide, ?_, ?_, ?_⟩ <;>
    · rw [fanoLinearHypergraph_edges_def]; decide

/-- **Negative linear witness**: the `2`-edge linear hypergraph `{{0, 1, 2}, {0, 3, 4}}` on `Fin 6`
is linear yet does not embed `sixThreeHypergraph`. -/
theorem not_embeds_sixThreeHypergraph_pairLinear :
    let H : UniformHypergraph 3 (Fin 6) :=
      ⟨{{0, 1, 2}, {0, 3, 4}}, fun e he ↦ by
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> decide⟩
    H.IsLinear ∧ ¬ sixThreeHypergraph.Embeds H := by
  refine ⟨?_, ?_⟩
  · rw [isLinear_iff_card_inter_le_one]; decide
  · rw [embeds_iff]
    rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have h0 : ({0, 4, 5} : Finset (Fin 6)).image f ∈
        ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 6))) :=
      hhom.image_mem (by rw [sixThreeHypergraph_edges_def]; decide)
    have h1 : ({1, 3, 5} : Finset (Fin 6)).image f ∈
        ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 6))) :=
      hhom.image_mem (by rw [sixThreeHypergraph_edges_def]; decide)
    have h2 : ({2, 3, 4} : Finset (Fin 6)).image f ∈
        ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 6))) :=
      hhom.image_mem (by rw [sixThreeHypergraph_edges_def]; decide)
    have hne01 : ({0, 4, 5} : Finset (Fin 6)).image f ≠ ({1, 3, 5} : Finset (Fin 6)).image f :=
      fun hEq ↦ by
        have hEq' := image_injective hinj hEq
        revert hEq'; decide
    have hne02 : ({0, 4, 5} : Finset (Fin 6)).image f ≠ ({2, 3, 4} : Finset (Fin 6)).image f :=
      fun hEq ↦ by
        have hEq' := image_injective hinj hEq
        revert hEq'; decide
    have hne12 : ({1, 3, 5} : Finset (Fin 6)).image f ≠ ({2, 3, 4} : Finset (Fin 6)).image f :=
      fun hEq ↦ by
        have hEq' := image_injective hinj hEq
        revert hEq'; decide
    simp only [mem_insert, mem_singleton] at h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals first
      | exact hne01 (h0.trans h1.symm)
      | exact hne02 (h0.trans h2.symm)
      | exact hne12 (h1.trans h2.symm)

end SharpnessAndWitnesses

end TauCeti.UniformHypergraph
