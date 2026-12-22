module

public import PaperLib.Combinatorics.Hypergraph.Blowup
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.ErdosCliqueCount
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Hypergraph Expansions and Mubayi's Theorem

Defines the `k`-uniform expansion `G.uniformExpansion k` of a finite simple graph `G` over
`TauCeti.UniformHypergraph` and proves Mubayi's (2006) Turán density theorem for
`⊤ : SimpleGraph U`:

1. **Uniform expansion (`SimpleGraph.uniformExpansion`)**: adjoins `k - 2` private vertices to each
   edge of `G` on `U ⊕ (↥G.edgeFinset × Fin (k - 2))` for `2 ≤ k` (`∅` for `k < 2`).
2. **Lower bound (`le_singleTuranDensity_uniformExpansion_top`)**: balanced `(s - 1)`-partite
   `k`-clique hypergraph of `turanGraph ((|U| - 1) * t) (|U| - 1)`.
3. **Upper bound (`singleTuranDensity_uniformExpansion_top_le`)**: `CliqueFree` reduction for
   `k = 2`, and light-pair deletion plus greedy expansion embedding for `3 ≤ k`.
4. **Mubayi's theorem and product form**: `singleTuranDensity_uniformExpansion_top`,
   `singleTuranDensity_uniformExpansion_top_eq_prod`, `singleTuranDensity_uniformExpansion_top_fin`,
   and `singleTuranDensity_uniformExpansion_top_fin_eq_prod`.
5. **Non-vacuity and sharpness witnesses**: `K_3^{(2)+}` (`1 / 2`), `K_4^{(3)+}` (`2 / 9` and
   non-`3`-partiteness), `K_3^{(3)+}` (`3`-partiteness and `0`), and `k = 1` sharpness.

## Main declarations

- `SimpleGraph.uniformExpansion`, `SimpleGraph.uniformExpansion_def`,
  `SimpleGraph.mem_edges_uniformExpansion_iff`, `SimpleGraph.card_edges_uniformExpansion`,
  `SimpleGraph.uniformExpansion_two_iso`
- `SimpleGraph.le_singleTuranDensity_uniformExpansion_top`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_le`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_eq_prod`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_fin`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_fin_eq_prod`
- `SimpleGraph.singleTuranDensity_uniformExpansion_top_three_two`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_four_three`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_three_three`,
  `SimpleGraph.singleTuranDensity_uniformExpansion_top_three_one_ne`
- Shadow-graph clique-freeness (`PaperLib.Combinatorics.Hypergraph`):
  `exists_cliqueFree_shadowGraph_of_not_embeds_uniformExpansion_top`

## References

* David Conlon, Bjarne Schülke, *Hypergraphs accumulate infinitely often*, arXiv:2506.03080
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph (IsPartite singleTuranDensity singleTuranNumber)

namespace SimpleGraph

/-! ### 1. Uniform hypergraph expansion and basic API -/

section UniformExpansion

private def expansionEdge {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] (k : ℕ) (e : ↥G.edgeFinset) :
    Finset (U ⊕ (↥G.edgeFinset × Fin (k - 2))) :=
  e.val.toFinset.image Sum.inl ∪
    (Finset.univ : Finset (Fin (k - 2))).image (fun i ↦ Sum.inr (e, i))

private lemma card_expansionEdge {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (e : ↥G.edgeFinset) :
    #(expansionEdge k e) = k := by
  have hdisj : Disjoint (e.val.toFinset.image (Sum.inl : U → U ⊕ (↥G.edgeFinset × Fin (k - 2))))
      ((Finset.univ : Finset (Fin (k - 2))).image (fun i ↦ Sum.inr (e, i))) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, hEq⟩; exact Sum.inr_ne_inl hEq
  have hinj₂ : Function.Injective (fun i : Fin (k - 2) ↦ (Sum.inr (e, i) :
      U ⊕ (↥G.edgeFinset × Fin (k - 2)))) := fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  rw [expansionEdge, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ hinj₂, G.card_toFinset_mem_edgeFinset e,
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma expansionEdge_injective {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (k : ℕ) :
    Function.Injective (expansionEdge (G := G) k) := fun e₁ e₂ hEq ↦
  Subtype.ext (Sym2.ext fun w ↦ by
    have hiff : (Sum.inl w : U ⊕ (↥G.edgeFinset × Fin (k - 2))) ∈ expansionEdge k e₁ ↔
        Sum.inl w ∈ expansionEdge k e₂ := by rw [hEq]
    simpa [expansionEdge] using hiff)

/-- The **`k`-uniform expansion** `G.uniformExpansion k` of a finite simple graph `G` on `U`:
for `2 ≤ k`, it adjoins `k - 2` private vertices to each edge `e ∈ G.edgeFinset` on the vertex
type `U ⊕ (↥G.edgeFinset × Fin (k - 2))`; for `k < 2`, its hyperedge set is empty. -/
def uniformExpansion {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (k : ℕ) :
    UniformHypergraph k (U ⊕ (↥G.edgeFinset × Fin (k - 2))) where
  edges := if 2 ≤ k then (Finset.univ : Finset ↥G.edgeFinset).image fun e ↦
    e.val.toFinset.image Sum.inl ∪
      (Finset.univ : Finset (Fin (k - 2))).image (fun i ↦ Sum.inr (e, i))
    else ∅
  edge_card _ hf := by
    by_cases hk : 2 ≤ k
    · simp only [hk, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨e, rfl⟩; exact card_expansionEdge hk e
    · simp [hk] at hf

/-- Definitional unfolding of `G.uniformExpansion k`. -/
lemma uniformExpansion_def {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (k : ℕ) :
    G.uniformExpansion k =
      ⟨if 2 ≤ k then (Finset.univ : Finset ↥G.edgeFinset).image fun e ↦
        e.val.toFinset.image Sum.inl ∪
          (Finset.univ : Finset (Fin (k - 2))).image (fun i ↦ Sum.inr (e, i))
        else ∅,
        fun _ hf ↦ by
          by_cases hk : 2 ≤ k
          · simp only [hk, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hf
            rcases hf with ⟨e, rfl⟩; exact card_expansionEdge hk e
          · simp [hk] at hf⟩ := by rfl

/-- Membership characterization for hyperedges of `G.uniformExpansion k`. -/
@[simp, grind =] lemma mem_edges_uniformExpansion_iff {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {k : ℕ}
    {f : Finset (U ⊕ (↥G.edgeFinset × Fin (k - 2)))} :
    f ∈ (G.uniformExpansion k).edges ↔
      2 ≤ k ∧ ∃ e : ↥G.edgeFinset,
        e.val.toFinset.image Sum.inl ∪
          (Finset.univ : Finset (Fin (k - 2))).image (fun i ↦ Sum.inr (e, i)) = f := by
  rw [uniformExpansion_def]; by_cases hk : 2 ≤ k <;> simp [hk]

/-- For `2 ≤ k`, `G.uniformExpansion k` has `#G.edgeFinset` hyperedges (and `0` for `k < 2`). -/
theorem card_edges_uniformExpansion {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (k : ℕ) :
    #(G.uniformExpansion k).edges = if 2 ≤ k then #G.edgeFinset else 0 := by
  rw [uniformExpansion_def]; by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte]
    change #((Finset.univ : Finset ↥G.edgeFinset).image (expansionEdge k)) = #G.edgeFinset
    rw [Finset.card_image_of_injective _ (expansionEdge_injective G k), Finset.card_univ,
      Fintype.card_coe]
  · simp [hk]

/-- The `2`-uniform expansion `G.uniformExpansion 2` is canonically isomorphic to
`G.toUniformHypergraph`. -/
theorem uniformExpansion_two_iso {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] :
    (G.uniformExpansion 2).IsIso G.toUniformHypergraph := by
  let φ : (U ⊕ (↥G.edgeFinset × Fin (2 - 2))) ≃ U :=
    { toFun := Sum.elim id (fun p ↦ absurd p.2.isLt (by omega))
      invFun := Sum.inl
      left_inv := fun x ↦ by cases x with | inl _ => rfl | inr p => exact absurd p.2.isLt (by omega)
      right_inv := fun _ ↦ rfl }
  refine TauCeti.UniformHypergraph.isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  have hfin0 : (Finset.univ : Finset (Fin (2 - 2))) = ∅ := by ext i; exact absurd i.isLt (by omega)
  rw [mem_edges_uniformExpansion_iff]
  refine ⟨fun ⟨_, ed, hed⟩ ↦ ?_, fun heG ↦ ?_⟩
  · have ⟨u, v, huvEq⟩ : ∃ u v : U, ed.val = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) ed.val
    have he_eq : e = {Sum.inl u, Sum.inl v} := by
      rw [← hed, hfin0, Finset.image_empty, Finset.union_empty, huvEq]; ext x; simp [eq_comm]
    have hmap : e.map φ.toEmbedding = {u, v} := by rw [he_eq]; ext w; simp [φ]
    rw [hmap, insert_mem_toUniformHypergraph_edges]; exact G.mem_edgeFinset.mp (huvEq ▸ ed.property)
  · rcases Finset.card_eq_two.mp he with ⟨x, y, _, rfl⟩
    rcases x with u | p; swap; · exact absurd p.2.isLt (by omega)
    rcases y with v | p; swap; · exact absurd p.2.isLt (by omega)
    have hmap : ({Sum.inl u, Sum.inl v} : Finset (U ⊕ (↥G.edgeFinset × Fin (2 - 2)))).map
        φ.toEmbedding = {u, v} := by ext w; simp [φ]
    rw [hmap, insert_mem_toUniformHypergraph_edges] at heG
    refine ⟨le_rfl, ⟨s(u, v), G.mem_edgeFinset.mpr heG⟩, ?_⟩
    rw [hfin0, Finset.image_empty, Finset.union_empty]; ext z; simp; tauto

end UniformExpansion

/-! ### 2. Balanced `(s - 1)`-partite lower bound -/

section LowerBound

private def cliqueHypergraph (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : UniformHypergraph k V where
  edges := G.cliqueFinset k
  edge_card _ he := (G.mem_cliqueFinset_iff.mp he).card_eq

private lemma not_embeds_uniformExpansion_cliqueHypergraph_turan {U : Type*} [Fintype U]
    [DecidableEq U] {k : ℕ} (hk : 2 ≤ k) (hks : k < Fintype.card U) (t : ℕ) :
    ¬ ((⊤ : SimpleGraph U).uniformExpansion k).Embeds
        (cliqueHypergraph k (turanGraph ((Fintype.card U - 1) * t) (Fintype.card U - 1))) := by
  intro hemb
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let m := Fintype.card U - 1
  have hm_pos : 0 < m := by omega
  let c : U → Fin m := fun u ↦ ⟨(f (Sum.inl u)).val % m, Nat.mod_lt _ hm_pos⟩
  obtain ⟨u, v, huv, hcuv⟩ := Fintype.exists_ne_map_eq_of_card_lt c
    (by rw [Fintype.card_fin]; omega : Fintype.card (Fin m) < Fintype.card U)
  let ed : ↥(⊤ : SimpleGraph U).edgeFinset :=
    ⟨s(u, v), (⊤ : SimpleGraph U).mem_edgeFinset.mpr ((top_adj u v).mpr huv)⟩
  let e := expansionEdge (G := (⊤ : SimpleGraph U)) k ed
  have hcl : (turanGraph (m * t) m).IsNClique k (e.image f) := mem_cliqueFinset_iff.mp
    ((TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e
      (mem_edges_uniformExpansion_iff.mpr ⟨hk, ed, rfl⟩))
  have hadj : (turanGraph (m * t) m).Adj (f (Sum.inl u)) (f (Sum.inl v)) := hcl.isClique
    (Finset.mem_image_of_mem f (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [ed]))))
    (Finset.mem_image_of_mem f (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [ed]))))
    (hfinj.ne (fun h ↦ huv (Sum.inl.inj h)))
  rw [turanGraph_adj] at hadj; exact hadj (congrArg Fin.val hcuv)

private lemma card_edges_cliqueHypergraph_turan_mul {m k : ℕ} (hm : 0 < m) (t : ℕ) :
    #(cliqueHypergraph k (turanGraph (m * t) m)).edges = m.choose k * t ^ k := by
  change #((turanGraph (m * t) m).cliqueFinset k) = m.choose k * t ^ k
  rw [PaperLib.SimpleGraph.card_cliqueFinset_turanGraph hm k]
  have hterm : ∀ i : Fin m, (m * t + i.val) / m = t := fun i ↦ by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, add_zero]
  have hprod : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∏ i ∈ S, ((m * t + i.val) / m) = t ^ k := fun S hS ↦ by
    rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_const,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Mubayi's lower bound**: for `2 ≤ k < Fintype.card U`, the balanced `(|U| - 1)`-partite
`k`-uniform hypergraph shows
`((|U| - 1).choose k * k!) / (|U| - 1) ^ k ≤ singleTuranDensity (⊤.uniformExpansion k)`. -/
theorem le_singleTuranDensity_uniformExpansion_top {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 2 ≤ k) (hks : k < Fintype.card U) :
    ((Fintype.card U - 1).choose k : ℝ) * (k.factorial : ℝ) /
        ((Fintype.card U : ℝ) - 1) ^ k ≤
      singleTuranDensity ((⊤ : SimpleGraph U).uniformExpansion k) := by
  let F := (⊤ : SimpleGraph U).uniformExpansion k
  let m := Fintype.card U - 1
  have hm_pos : 0 < m := by omega
  have hmul_top : Tendsto (fun t : ℕ ↦ m * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ ht.trans (Nat.le_mul_of_pos_left t hm_pos)⟩
  refine ge_of_tendsto
    ((TauCeti.UniformHypergraph.tendsto_factorial_mul_singleTuranNumber_div_pow F).comp hmul_top) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm_cast : (m : ℝ) = (Fintype.card U : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card U), Nat.cast_one]
  have hnum : m.choose k * t ^ k ≤ singleTuranNumber F (m * t) := by
    rw [← card_edges_cliqueHypergraph_turan_mul hm_pos t]
    exact TauCeti.UniformHypergraph.card_edges_le_singleTuranNumber
      (not_embeds_uniformExpansion_cliqueHypergraph_turan hk hks t)
  dsimp only [Function.comp_apply]
  calc ((Fintype.card U - 1).choose k : ℝ) * (k.factorial : ℝ) / ((Fintype.card U : ℝ) - 1) ^ k
      = (k.factorial : ℝ) * ((m.choose k : ℝ) * (t : ℝ) ^ k) / (((m * t : ℕ) : ℝ) ^ k) := by
          change (m.choose k : ℝ) * (k.factorial : ℝ) / ((Fintype.card U : ℝ) - 1) ^ k = _
          rw [← hm_cast, Nat.cast_mul, mul_pow]; field_simp [hm0, ht0]
    _ ≤ (k.factorial : ℝ) * (singleTuranNumber F (m * t) : ℝ) / (((m * t : ℕ) : ℝ) ^ k) := by
          gcongr; exact_mod_cast hnum

end LowerBound

/-! ### 3. Light-pair deletion, greedy expansion embedding, and Mubayi's upper bound -/

section UpperBound

private def toSimpleGraph {V : Type*} [DecidableEq V] (H : UniformHypergraph 2 V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma card_edges_eq_card_cliqueFinset_toSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 2 V) [DecidableRel (toSimpleGraph H).Adj] :
    #H.edges = #((toSimpleGraph H).cliqueFinset 2) := by
  congr 1; ext e; rw [mem_cliqueFinset_iff, isNClique_iff]
  refine ⟨fun he ↦ ?_, fun ⟨hcl, hcard⟩ ↦ ?_⟩
  · rcases Finset.card_eq_two.mp (H.edge_card e he) with ⟨u, v, huv, rfl⟩
    refine ⟨fun a ha b hb hab ↦ ?_, Finset.card_pair huv⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨hab, he⟩
    · exact ⟨hab, by rw [Finset.pair_comm]; exact he⟩
    · exact absurd rfl hab
  · rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    exact (hcl (Finset.mem_insert_self u _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv).2

private lemma cliqueFree_toSimpleGraph_of_not_embeds {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {H : UniformHypergraph 2 V}
    (hfree : ¬ ((⊤ : SimpleGraph U).uniformExpansion 2).Embeds H) :
    (toSimpleGraph H).CliqueFree (Fintype.card U) := by
  classical
  intro K hK
  let φ : U ≃ ↥K := (Fintype.equivFin U).trans (K.equivFinOfCardEq hK.card_eq).symm
  let f : U → V := fun u ↦ (φ u).val
  have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  have hfhom : (⊤ : SimpleGraph U).toUniformHypergraph.IsHom H f :=
    TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ by
      rw [mem_toUniformHypergraph_edges, isNClique_iff] at he
      rcases Finset.card_eq_two.mp he.2 with ⟨u, v, huv, rfl⟩
      rw [Finset.image_insert, Finset.image_singleton]
      exact (hK.isClique (φ u).property (φ v).property (hfinj.ne huv)).2
  rcases TauCeti.UniformHypergraph.isIso_iff.mp
      (uniformExpansion_two_iso (⊤ : SimpleGraph U)) with ⟨ψ⟩
  exact hfree (TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨f ∘ ψ, (TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, hfhom⟩).comp
      ψ.isInducedEmbed.isEmbed⟩)

private def activePairs {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦ ∃ e ∈ H.edges, p ⊆ e

private lemma card_activePairs_le {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) : #(activePairs H) ≤ (Fintype.card V).choose 2 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (by rw [Finset.card_powersetCard, Finset.card_univ])

private lemma exists_dense_core_aux {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (T : ℕ) :
    ∀ (m : ℕ) (H : UniformHypergraph k V), #H.edges = m →
      ∃ H' : UniformHypergraph k V, H'.edges ⊆ H.edges ∧
        #H.edges ≤ #H'.edges + #(activePairs H) * T ∧
        ∀ e ∈ H'.edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → T < H'.codegree {x, y} := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm
    by_cases hdense : ∀ e ∈ H.edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → T < H.codegree {x, y}
    · exact ⟨H, Finset.Subset.rfl, Nat.le_add_right _ _, hdense⟩
    · push Not at hdense
      rcases hdense with ⟨e₀, he₀, x, hx, y, hy, hxy, hle⟩
      let H₁ : UniformHypergraph k V :=
        ⟨H.edges.filter (fun e ↦ ¬ ({x, y} ⊆ e)),
          fun e he ↦ H.edge_card e (Finset.mem_filter.mp he).1⟩
      have hH₁_sub : H₁.edges ⊆ H.edges := Finset.filter_subset _ _
      have hpart : H.codegree {x, y} + #H₁.edges = #H.edges := by
        rw [TauCeti.UniformHypergraph.codegree_def]; exact Finset.card_filter_add_card_filter_not _
      have hxy_sub : ({x, y} : Finset V) ⊆ e₀ :=
        Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
      have hcodeg_pos : 1 ≤ H.codegree {x, y} := by
        rw [TauCeti.UniformHypergraph.codegree_def]
        exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hxy_sub⟩⟩
      have hpair_mem : ({x, y} : Finset V) ∈ activePairs H := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩,
          ⟨e₀, he₀, hxy_sub⟩⟩
      have hpairs_lt : #(activePairs H₁) + 1 ≤ #(activePairs H) := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨hp2, e, he, hsub⟩
              exact Finset.mem_filter.mpr ⟨hp2, e, hH₁_sub he, hsub⟩,
            fun hEq ↦ by
              rcases (Finset.mem_filter.mp (hEq ▸ hpair_mem)).2 with ⟨e, he, hsub⟩
              exact (Finset.mem_filter.mp he).2 hsub⟩)
      rcases ih #H₁.edges (by omega) H₁ rfl with ⟨H', hH'sub, hH'card, hH'dense⟩
      refine ⟨H', hH'sub.trans hH₁_sub, ?_, hH'dense⟩
      have hmul_le := Nat.mul_le_mul_right T hpairs_lt
      calc #H.edges = #H₁.edges + H.codegree {x, y} := by omega
        _ ≤ #H₁.edges + T := Nat.add_le_add_left hle _
        _ ≤ (#H'.edges + #(activePairs H₁) * T) + T := Nat.add_le_add_right hH'card _
        _ = #H'.edges + (#(activePairs H₁) + 1) * T := by ring
        _ ≤ #H'.edges + #(activePairs H) * T := Nat.add_le_add_left hmul_le _

private def shadowGraph {k : ℕ} {V : Type*} [DecidableEq V] (H' : UniformHypergraph k V) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ H'.edges, ({x, y} : Finset V) ⊆ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨e, he, hsub⟩; exact ⟨e, he, by rw [Finset.pair_comm]; exact hsub⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma card_edges_le_cliqueFinset_shadowGraph {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H' : UniformHypergraph k V) [DecidableRel (shadowGraph H').Adj] :
    #H'.edges ≤ #((shadowGraph H').cliqueFinset k) := by
  refine Finset.card_le_card fun e he ↦ ?_; rw [mem_cliqueFinset_iff, isNClique_iff]
  exact ⟨fun x hx y hy hxy ↦ ⟨hxy, e, he,
    Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩⟩, H'.edge_card e he⟩

private lemma greedy_expansion_embedding {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {k : ℕ} {H' : UniformHypergraph k V}
    (f₀ : U → V) (hf₀_inj : Function.Injective f₀)
    (hf₀_dense : ∀ e : ↥(⊤ : SimpleGraph U).edgeFinset,
      Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2))) *
        (Fintype.card V - 2).choose (k - 3) < H'.codegree (e.val.toFinset.image f₀))
    (E : Finset ↥(⊤ : SimpleGraph U).edgeFinset) :
    ∃ g : ↥(⊤ : SimpleGraph U).edgeFinset → Fin (k - 2) → V,
      (∀ e ∈ E, Function.Injective (g e)) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ i₁ i₂, g e₁ i₁ ≠ g e₂ i₂) ∧
      (∀ e ∈ E, ∀ i : Fin (k - 2), ∀ u : U, g e i ≠ f₀ u) ∧
      (∀ e ∈ E, e.val.toFinset.image f₀ ∪ (Finset.univ : Finset (Fin (k - 2))).image (g e) ∈
        H'.edges) := by
  classical
  let M := Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2)))
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨fun e _ ↦ f₀ (Finset.card_pos.mp
      (by rw [(⊤ : SimpleGraph U).card_toFinset_mem_edgeFinset e]; decide)).choose,
      by simp, by simp, by simp, by simp⟩
  | @insert e E heE ih =>
    rcases ih with ⟨g, hg_inj, hg_disj, hg_core, hg_edge⟩
    let used : Finset V := (Finset.univ.image f₀) ∪
      (E.biUnion fun e' ↦ (Finset.univ : Finset (Fin (k - 2))).image (g e'))
    let P : Finset V := e.val.toFinset.image f₀
    have hPcard : #P = 2 := by
      rw [Finset.card_image_of_injective _ hf₀_inj,
        (⊤ : SimpleGraph U).card_toFinset_mem_edgeFinset]
    have hused_le : #used ≤ M := by
      have hcard_E : #E ≤ Fintype.card ↥(⊤ : SimpleGraph U).edgeFinset := by
        simpa [Finset.card_univ] using Finset.card_le_univ E
      have hcard_U : #(Finset.univ.image f₀) ≤ Fintype.card U := by
        rw [Finset.card_image_of_injective _ hf₀_inj, Finset.card_univ]
      have hcard_bi : #(E.biUnion fun e' ↦ (Finset.univ : Finset (Fin (k - 2))).image (g e')) ≤
          #E * (k - 2) :=
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e' _ ↦
          show #((Finset.univ : Finset (Fin (k - 2))).image (g e')) ≤ k - 2 from
            Finset.card_image_le.trans_eq (by simp))).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul])
      calc #used ≤ #(Finset.univ.image f₀) +
              #(E.biUnion fun e' ↦ (Finset.univ : Finset (Fin (k - 2))).image (g e')) :=
            Finset.card_union_le _ _
        _ ≤ Fintype.card U + Fintype.card ↥(⊤ : SimpleGraph U).edgeFinset * (k - 2) :=
            Nat.add_le_add hcard_U (hcard_bi.trans (Nat.mul_le_mul_right _ hcard_E))
        _ = M := by simp [M, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    let B : Finset V := used \ P
    let cand : Finset (Finset V) := H'.edges.filter (P ⊆ ·)
    let bad : Finset (Finset V) := B.biUnion fun b ↦ H'.edges.filter (insert b P ⊆ ·)
    have hbad_each : ∀ b ∈ B, #(H'.edges.filter (insert b P ⊆ ·)) ≤
        (Fintype.card V - 2).choose (k - 3) := fun b hb ↦ by
      have hbP_card : #(insert b P) = 3 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hb).2, hPcard]
      calc #(H'.edges.filter (insert b P ⊆ ·))
          ≤ #(((Finset.univ : Finset V) \ P).powersetCard (k - 3)) := by
            refine Finset.card_le_card_of_injOn (fun h ↦ h \ insert b P) (fun h hh ↦ ?_)
              (fun h₁ hh₁ h₂ hh₂ hEq ↦ ?_)
            · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hh) with ⟨hhH, hsub⟩
              refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, ?_⟩)
              · rcases Finset.mem_sdiff.mp hz with ⟨_, hzn⟩
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
                  fun hzP ↦ hzn (Finset.mem_insert_of_mem hzP)⟩
              · rw [Finset.card_sdiff_of_subset hsub, H'.edge_card h hhH, hbP_card]
            · dsimp only at hEq
              rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2,
                ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2,
                hEq]
        _ = (Fintype.card V - 2).choose (k - 3) := by
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ P),
              Finset.card_univ, hPcard]
    have hbad_lt : #bad < #cand := by
      calc #bad ≤ #B * (Fintype.card V - 2).choose (k - 3) :=
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum hbad_each)).trans_eq
              (by rw [Finset.sum_const, smul_eq_mul])
        _ ≤ M * (Fintype.card V - 2).choose (k - 3) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hused_le)
        _ < H'.codegree P := hf₀_dense e
        _ = #cand := by dsimp only [cand]; rw [TauCeti.UniformHypergraph.codegree_def]
    have hdiff_ne : (cand \ bad).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter cand bad
      have := Finset.card_le_card (Finset.inter_subset_right : cand ∩ bad ⊆ bad); omega)
    rcases hdiff_ne with ⟨h, hh⟩
    rcases Finset.mem_sdiff.mp hh with ⟨hh_cand, hh_not_bad⟩
    rcases Finset.mem_filter.mp hh_cand with ⟨hh_edges, hPh⟩
    have hdiff_card : #(h \ P) = k - 2 := by
      rw [Finset.card_sdiff_of_subset hPh, H'.edge_card h hh_edges, hPcard]
    have hdiff_disj : Disjoint (h \ P) used := Finset.disjoint_left.mpr fun z hzh hzused ↦ by
      rcases Finset.mem_sdiff.mp hzh with ⟨hzh', hzP⟩
      exact hh_not_bad (Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzused, hzP⟩,
        Finset.mem_filter.mpr ⟨hh_edges, Finset.insert_subset_iff.mpr ⟨hzh', hPh⟩⟩⟩)
    let ψ : Fin (k - 2) ≃ ↥(h \ P) := (Finset.equivFinOfCardEq hdiff_card).symm
    let g' : ↥(⊤ : SimpleGraph U).edgeFinset → Fin (k - 2) → V :=
      fun e' i ↦ if e' = e then (ψ i).val else g e' i
    have hg'_e : ∀ i, g' e i = (ψ i).val := fun i ↦ ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
    have hg'_ne : ∀ {e'}, e' ≠ e → ∀ i, g' e' i = g e' i :=
      fun hne i ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hne
    have hdisj_used : ∀ i {v}, v ∈ used → (ψ i).val ≠ v :=
      fun i _ hv hEq ↦ Finset.disjoint_left.mp hdiff_disj (ψ i).property (hEq ▸ hv)
    refine ⟨g', fun e' he' ↦ ?_, fun e₁ he₁ e₂ he₂ hne i₁ i₂ ↦ ?_, fun e' he' i u ↦ ?_,
      fun e' he' ↦ ?_⟩
    · rcases Finset.mem_insert.mp he' with he'eq | he'E
      · subst he'eq; exact fun i₁ i₂ hEq ↦ ψ.injective (Subtype.ext (by simpa [hg'_e] using hEq))
      · simpa [g', show e' ≠ e from fun hEq ↦ heE (hEq ▸ he'E)] using hg_inj e' he'E
    · rcases Finset.mem_insert.mp he₁ with he₁eq | he₁E <;>
        rcases Finset.mem_insert.mp he₂ with he₂eq | he₂E
      · exact absurd (he₁eq.trans he₂eq.symm) hne
      · subst he₁eq; rw [hg'_e, hg'_ne hne.symm]
        exact hdisj_used i₁ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e₂, he₂E, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      · subst he₂eq; rw [hg'_e, hg'_ne hne]
        exact (hdisj_used i₂ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e₁, he₁E, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))).symm
      · rw [hg'_ne (fun hEq ↦ heE (hEq ▸ he₁E)), hg'_ne (fun hEq ↦ heE (hEq ▸ he₂E))]
        exact hg_disj e₁ he₁E e₂ he₂E hne i₁ i₂
    · rcases Finset.mem_insert.mp he' with he'eq | he'E
      · subst he'eq; rw [hg'_e]
        exact hdisj_used i (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · rw [hg'_ne (fun hEq ↦ heE (hEq ▸ he'E))]; exact hg_core e' he'E i u
    · rcases Finset.mem_insert.mp he' with he'eq | he'E
      · subst he'eq
        have himg : (Finset.univ : Finset (Fin (k - 2))).image (g' e') = h \ P := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hg'_e i ▸ (ψ i).property), fun hz ↦
            ⟨ψ.symm ⟨z, hz⟩, (hg'_e _).trans (congrArg Subtype.val (ψ.apply_symm_apply ⟨z, hz⟩))⟩⟩
        change P ∪ (Finset.univ : Finset (Fin (k - 2))).image (g' e') ∈ H'.edges
        rwa [himg, Finset.union_sdiff_of_subset hPh]
      · rw [Finset.image_congr fun i _ ↦ hg'_ne (fun hEq ↦ heE (hEq ▸ he'E)) i]
        exact hg_edge e' he'E

private lemma cliqueFree_shadowGraph_of_dense {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {k : ℕ} {H' : UniformHypergraph k V}
    (hdense : ∀ e ∈ H'.edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2))) *
        (Fintype.card V - 2).choose (k - 3) < H'.codegree {x, y})
    (hfree : ¬ ((⊤ : SimpleGraph U).uniformExpansion k).Embeds H') :
    (shadowGraph H').CliqueFree (Fintype.card U) := by
  classical
  intro K hK
  let φ : U ≃ ↥K := (Fintype.equivFin U).trans (K.equivFinOfCardEq hK.card_eq).symm
  let f₀ : U → V := fun u ↦ (φ u).val
  have hf₀_inj : Function.Injective f₀ := Subtype.val_injective.comp φ.injective
  have hf₀_dense : ∀ e : ↥(⊤ : SimpleGraph U).edgeFinset,
      Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2))) *
        (Fintype.card V - 2).choose (k - 3) < H'.codegree (e.val.toFinset.image f₀) := fun e ↦ by
    rcases Finset.card_eq_two.mp ((⊤ : SimpleGraph U).card_toFinset_mem_edgeFinset e) with
      ⟨u, v, huv, huvEq⟩
    rcases hK.isClique (φ u).property (φ v).property (hf₀_inj.ne huv) with ⟨hne, e₀, he₀, hsub⟩
    rw [huvEq, Finset.image_insert, Finset.image_singleton]
    exact hdense e₀ he₀ (f₀ u) (hsub (Finset.mem_insert_self _ _))
      (f₀ v) (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hne
  rcases greedy_expansion_embedding f₀ hf₀_inj hf₀_dense Finset.univ with
    ⟨g, hg_inj, hg_disj, hg_core, hg_edge⟩
  let F_emb := Sum.elim f₀ (fun p : ↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2) ↦ g p.1 p.2)
  have hF_inj : Function.Injective F_emb := by
    rintro (u₁ | ⟨e₁, i₁⟩) (u₂ | ⟨e₂, i₂⟩) hEq
    · exact congrArg Sum.inl (hf₀_inj hEq)
    · exact absurd hEq.symm (hg_core e₂ (Finset.mem_univ _) i₂ u₁)
    · exact absurd hEq (hg_core e₁ (Finset.mem_univ _) i₁ u₂)
    · by_cases heq_e : e₁ = e₂
      · subst heq_e; exact congrArg (fun i ↦ Sum.inr (e₁, i)) (hg_inj e₁ (Finset.mem_univ _) hEq)
      · exact absurd hEq (hg_disj e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) heq_e i₁ i₂)
  exact hfree (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨F_emb,
    TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hF_inj, TauCeti.UniformHypergraph.isHom_iff.mpr
      fun f hf ↦ by
        rcases (mem_edges_uniformExpansion_iff.mp hf).2 with ⟨e, rfl⟩
        rw [Finset.image_union, Finset.image_image, Finset.image_image]
        exact hg_edge e (Finset.mem_univ e)⟩⟩)

/-- **Mubayi's upper bound**: for `2 ≤ k < Fintype.card U`,
`singleTuranDensity (⊤.uniformExpansion k) ≤ ((|U| - 1).choose k * k!) / (|U| - 1) ^ k`. -/
theorem singleTuranDensity_uniformExpansion_top_le {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 2 ≤ k) (hks : k < Fintype.card U) :
    singleTuranDensity ((⊤ : SimpleGraph U).uniformExpansion k) ≤
      ((Fintype.card U - 1).choose k : ℝ) * (k.factorial : ℝ) /
        ((Fintype.card U : ℝ) - 1) ^ k := by
  let F := (⊤ : SimpleGraph U).uniformExpansion k
  have hF_nonempty : 1 ≤ #F.edges := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
    rw [card_edges_uniformExpansion, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    exact Finset.card_pos.mpr
      ⟨s(u, v), (⊤ : SimpleGraph U).mem_edgeFinset.mpr ((top_adj u v).mpr huv)⟩
  have hnot_empty : ∀ n : ℕ, ¬ F.Embeds (UniformHypergraph.empty k (Fin n)) := fun n hemb ↦ by
    rcases Finset.card_pos.mp hF_nonempty with ⟨e, he⟩
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨_, hf⟩
    have hedge := (TauCeti.UniformHypergraph.isHom_iff.mp
      (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2) e he
    rw [TauCeti.UniformHypergraph.edges_empty] at hedge; exact Finset.notMem_empty _ hedge
  have hs1 : ((Fintype.card U : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card U)
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk3
  · refine le_of_tendsto
      (TauCeti.UniformHypergraph.tendsto_factorial_mul_singleTuranNumber_div_pow F) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    classical
    rcases TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber
        (hnot_empty n) with ⟨H, hHfree, hHcard⟩
    have hcl := PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_le_choose_mul_pow
      (cliqueFree_toSimpleGraph_of_not_embeds hHfree) (t := 2) (by omega)
    rw [← card_edges_eq_card_cliqueFinset_toSimpleGraph H, hHcard, Fintype.card_fin] at hcl
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    calc ((2 : ℕ).factorial : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ) ^ 2
        ≤ ((2 : ℕ).factorial : ℝ) * (((Fintype.card U - 1).choose 2 : ℝ) *
            ((n : ℝ) / ((Fintype.card U : ℝ) - 1)) ^ 2) / (n : ℝ) ^ 2 := by gcongr
      _ = ((Fintype.card U - 1).choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) /
            ((Fintype.card U : ℝ) - 1) ^ 2 := by rw [div_pow]; field_simp [hn0, hs1]
  · let M := Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2)))
    let C : ℝ := ((Fintype.card U - 1).choose k : ℝ) * (k.factorial : ℝ) /
      ((Fintype.card U : ℝ) - 1) ^ k
    have hlim : Tendsto (fun n : ℕ ↦ C + (k.factorial : ℝ) * (M : ℝ) / (n : ℝ))
        atTop (nhds C) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x :=
        (k.factorial : ℝ) * (M : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine le_of_tendsto_of_tendsto
      (TauCeti.UniformHypergraph.tendsto_factorial_mul_singleTuranNumber_div_pow F) hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    classical
    rcases TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber
        (hnot_empty n) with ⟨H, hHfree, hHcard⟩
    rcases exists_dense_core_aux (M * (n - 2).choose (k - 3)) (#H.edges) H rfl with
      ⟨H', hH'sub, hH'card, hH'dense⟩
    have hH'free : ¬ F.Embeds H' := fun hemb ↦ by
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      exact hHfree (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f,
        TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, hfhom.mono_right hH'sub⟩⟩)
    have hcl := PaperLib.SimpleGraph.CliqueFree.card_cliqueFinset_le_choose_mul_pow
      (cliqueFree_shadowGraph_of_dense
        (fun e he x hx y hy hxy ↦ by
          simpa only [Fintype.card_fin] using hH'dense e he x hx y hy hxy)
        hH'free) (t := k) hks
    have hH'le_R : (#H'.edges : ℝ) ≤
        ((Fintype.card U - 1).choose k : ℝ) * ((n : ℝ) / ((Fintype.card U : ℝ) - 1)) ^ k :=
      (Nat.cast_le.mpr (card_edges_le_cliqueFinset_shadowGraph H')).trans
        (by simpa [Fintype.card_fin] using hcl)
    have hpairs_le : (#(activePairs H) * (M * (n - 2).choose (k - 3)) : ℝ) ≤
        (n : ℝ) ^ 2 * (M : ℝ) * (n : ℝ) ^ (k - 3) := by
      have hp1 : #(activePairs H) ≤ n ^ 2 := Nat.le_trans
        (by simpa [Fintype.card_fin] using card_activePairs_le H) (Nat.choose_le_pow n 2)
      have hp2 : (n - 2).choose (k - 3) ≤ n ^ (k - 3) :=
        (Nat.choose_le_pow (n - 2) (k - 3)).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) _)
      have hr : (#(activePairs H) * (M * (n - 2).choose (k - 3)) : ℝ) ≤
          (n : ℝ) ^ 2 * ((M : ℝ) * (n : ℝ) ^ (k - 3)) := by
        exact_mod_cast Nat.mul_le_mul hp1 (Nat.mul_le_mul_left M hp2)
      linarith
    have hH_le_R : (#H.edges : ℝ) ≤
        ((Fintype.card U - 1).choose k : ℝ) * ((n : ℝ) / ((Fintype.card U : ℝ) - 1)) ^ k +
          (n : ℝ) ^ 2 * (M : ℝ) * (n : ℝ) ^ (k - 3) := by
      have : (#H.edges : ℝ) ≤ (#H'.edges : ℝ) +
          (#(activePairs H) * (M * (n - 2).choose (k - 3)) : ℝ) := by exact_mod_cast hH'card
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hpow_k : (n : ℝ) ^ k = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 3) * (n : ℝ) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc (k.factorial : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ) ^ k
        = (k.factorial : ℝ) * (#H.edges : ℝ) / (n : ℝ) ^ k := by rw [hHcard]
      _ ≤ (k.factorial : ℝ) *
            (((Fintype.card U - 1).choose k : ℝ) * ((n : ℝ) / ((Fintype.card U : ℝ) - 1)) ^ k +
              (n : ℝ) ^ 2 * (M : ℝ) * (n : ℝ) ^ (k - 3)) / (n : ℝ) ^ k := by gcongr
      _ = C + (k.factorial : ℝ) * (M : ℝ) / (n : ℝ) := by
          simp only [C, div_pow, hpow_k]; field_simp [hn0, hs1]

end UpperBound

/-! ### 4. Mubayi's theorem and product formula -/

section MubayiTheorem

private lemma cast_sub_one_descFactorial_eq_prod (s k : ℕ) (hks : k < s) :
    (((s - 1).choose k : ℝ) * (k.factorial : ℝ)) =
      ∏ i ∈ Finset.range k, ((s : ℝ) - 1 - (i : ℝ)) := by
  have h1 : (((s - 1).descFactorial k : ℕ) : ℝ) =
      ((s - 1).choose k : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  rw [← h1]; clear h1
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega), mul_comm]
      congr 1
      rw [Nat.cast_sub (by omega : k ≤ s - 1), Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]

/-- **Mubayi's theorem (2006)**: for `2 ≤ k < Fintype.card U`, the Turán density of the
`k`-uniform expansion of `K_{|U|}` equals `(|U| - 1).choose k * k! / (|U| - 1) ^ k`. -/
theorem singleTuranDensity_uniformExpansion_top {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 2 ≤ k) (hks : k < Fintype.card U) :
    singleTuranDensity ((⊤ : SimpleGraph U).uniformExpansion k) =
      ((Fintype.card U - 1).choose k : ℝ) * (k.factorial : ℝ) /
        ((Fintype.card U : ℝ) - 1) ^ k :=
  le_antisymm (singleTuranDensity_uniformExpansion_top_le hk hks)
    (le_singleTuranDensity_uniformExpansion_top hk hks)

/-- Product form of **Mubayi's theorem**: for `2 ≤ k < Fintype.card U`,
`singleTuranDensity (⊤.uniformExpansion k)` equals
`(∏ i ∈ range k, ((|U| : ℝ) - 1 - i)) / (|U| - 1) ^ k`. -/
theorem singleTuranDensity_uniformExpansion_top_eq_prod {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hk : 2 ≤ k) (hks : k < Fintype.card U) :
    singleTuranDensity ((⊤ : SimpleGraph U).uniformExpansion k) =
      (∏ i ∈ Finset.range k, ((Fintype.card U : ℝ) - 1 - (i : ℝ))) /
        ((Fintype.card U : ℝ) - 1) ^ k := by
  rw [singleTuranDensity_uniformExpansion_top hk hks,
    cast_sub_one_descFactorial_eq_prod (Fintype.card U) k hks]

/-- **Mubayi's theorem** on `Fin s`: for `2 ≤ k < s`,
`singleTuranDensity (⊤.uniformExpansion k) = (s - 1).choose k * k! / (s - 1) ^ k`. -/
theorem singleTuranDensity_uniformExpansion_top_fin {s k : ℕ} (hk : 2 ≤ k) (hks : k < s) :
    singleTuranDensity ((⊤ : SimpleGraph (Fin s)).uniformExpansion k) =
      ((s - 1).choose k : ℝ) * (k.factorial : ℝ) / ((s : ℝ) - 1) ^ k := by
  simpa using singleTuranDensity_uniformExpansion_top (U := Fin s) hk (by simpa using hks)

/-- Product form of **Mubayi's theorem** on `Fin s`: for `2 ≤ k < s`,
`singleTuranDensity (⊤.uniformExpansion k)` equals
`(∏ i ∈ range k, ((s : ℝ) - 1 - i)) / (s - 1) ^ k`. -/
theorem singleTuranDensity_uniformExpansion_top_fin_eq_prod {s k : ℕ} (hk : 2 ≤ k)
    (hks : k < s) :
    singleTuranDensity ((⊤ : SimpleGraph (Fin s)).uniformExpansion k) =
      (∏ i ∈ Finset.range k, ((s : ℝ) - 1 - (i : ℝ))) / ((s : ℝ) - 1) ^ k := by
  simpa using singleTuranDensity_uniformExpansion_top_eq_prod (U := Fin s) hk (by simpa using hks)

end MubayiTheorem

/-! ### 5. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness at `k = 2, s = 3` (Mantel's theorem): the `2`-uniform expansion of `K_3`
has Turán density `1 / 2`. -/
theorem singleTuranDensity_uniformExpansion_top_three_two :
    singleTuranDensity ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 2) = 1 / 2 := by
  rw [singleTuranDensity_uniformExpansion_top_fin (by decide) (by decide)]; norm_num

/-- Non-vacuity witness at `k = 3, s = 4`: the `3`-uniform expansion of `K_4` is not `3`-partite
and has Turán density `2 / 9`. -/
theorem singleTuranDensity_uniformExpansion_top_four_three :
    ¬ IsPartite ((⊤ : SimpleGraph (Fin 4)).uniformExpansion 3) ∧
      singleTuranDensity ((⊤ : SimpleGraph (Fin 4)).uniformExpansion 3) = 2 / 9 := by
  have hpi : singleTuranDensity ((⊤ : SimpleGraph (Fin 4)).uniformExpansion 3) = 2 / 9 := by
    rw [singleTuranDensity_uniformExpansion_top_fin (by decide) (by decide)]; norm_num
  refine ⟨fun hpart ↦ ?_, hpi⟩
  rw [← TauCeti.UniformHypergraph.singleTuranDensity_eq_zero_iff_isPartite
    (by decide : 1 ≤ 3)] at hpart
  linarith

/-- Boundary witness at `k = s = 3`: the `3`-uniform expansion of `K_3` is `3`-partite and
therefore has Turán density `0`. -/
theorem singleTuranDensity_uniformExpansion_top_three_three :
    IsPartite ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 3) ∧
      singleTuranDensity ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 3) = 0 := by
  let c : (Fin 3 ⊕ (↥(⊤ : SimpleGraph (Fin 3)).edgeFinset × Fin (3 - 2))) → Fin 3 :=
    Sum.elim id fun p ↦ Sym2.lift ⟨fun u v ↦ -(u +
        v), fun _ _ ↦ by dsimp only; rw [add_comm]⟩ p.1.val
  have hc : IsPartite ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 3) := by
    rw [TauCeti.UniformHypergraph.isPartite_iff]
    refine ⟨c, fun f hf ↦ ?_⟩
    rcases (mem_edges_uniformExpansion_iff.mp hf).2 with ⟨ed, rfl⟩
    have ⟨u, v, huvEq⟩ : ∃ u v : Fin 3, ed.val = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) ed.val
    have huve : u ≠ v :=
      (top_adj u v).mp ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinset.mp (huvEq ▸ ed.property))
    have hto : ed.val.toFinset = {u, v} := by rw [huvEq]; ext w; simp
    have hc_ed : c (Sum.inr (ed, 0)) = -(u + v) := by simp [c, huvEq]
    have hu_ne : u ≠ -(u + v) := (by decide : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b)) u v huve
    have hv_ne : v ≠ -(u + v) := (by decide : ∀ a b : Fin 3, a ≠ b → b ≠ -(a + b)) u v huve
    have hmem : ∀ x ∈ (ed.val.toFinset.image Sum.inl ∪
        (Finset.univ : Finset (Fin (3 - 2))).image (fun i ↦ Sum.inr (ed, i))),
        x = Sum.inl u ∨ x = Sum.inl v ∨ x = Sum.inr (ed, 0) := fun x hx ↦ by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, hto,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨w, rfl | rfl, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by rw [Fin.eq_zero i]))
    intro x hx y hy hxy
    rcases hmem x hx with rfl | rfl | rfl <;> rcases hmem y hy with rfl | rfl | rfl
    · rfl
    · exact absurd hxy huve
    · exact absurd (hxy.trans hc_ed) hu_ne
    · exact absurd hxy.symm huve
    · rfl
    · exact absurd (hxy.trans hc_ed) hv_ne
    · exact absurd (hc_ed.symm.trans hxy).symm hu_ne
    · exact absurd (hc_ed.symm.trans hxy).symm hv_ne
    · rfl
  exact ⟨hc, TauCeti.UniformHypergraph.singleTuranDensity_eq_zero_of_isPartite hc⟩

/-- Hypothesis sharpness for `2 ≤ k`: at `k = 1, s = 3`, `k < s` holds yet
`((⊤ : SimpleGraph (Fin 3)).uniformExpansion 1)` is empty with Turán density `0 ≠ 1`. -/
theorem singleTuranDensity_uniformExpansion_top_three_one_ne :
    singleTuranDensity ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 1) = 0 ∧
      singleTuranDensity ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 1) ≠
        ((3 - 1).choose 1 : ℝ) * ((1 : ℕ).factorial : ℝ) / ((3 : ℝ) - 1) ^ 1 := by
  have hzero : singleTuranDensity ((⊤ : SimpleGraph (Fin 3)).uniformExpansion 1) = 0 :=
    TauCeti.UniformHypergraph.singleTuranDensity_eq_zero_of_isPartite
      (TauCeti.UniformHypergraph.isPartite_iff.mpr
        ⟨fun _ ↦ 0, fun f hf ↦ by simp only [mem_edges_uniformExpansion_iff] at hf; omega⟩)
  refine ⟨hzero, ?_⟩; rw [hzero]; norm_num

end Witnesses

end SimpleGraph

namespace PaperLib.Combinatorics.Hypergraph

/-- For `k ≥ 3` and any `k`-uniform hypergraph `H` on a finite vertex set `V` avoiding
`(⊤ : SimpleGraph U).uniformExpansion k`, iterative light-pair deletion produces a dense
subhypergraph `H' ⊆ H` and a `K_{|U|}`-free `2`-shadow graph `G` on `V` satisfying
`#H.edges ≤ #H'.edges + |V(⊤.uniformExpansion k)| * |V| ^ (k - 1)`,
`#H'.edges ≤ #(G.cliqueFinset k)`, and `G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ H'.edges, {u, v} ⊆ e`. -/
theorem exists_cliqueFree_shadowGraph_of_not_embeds_uniformExpansion_top
    {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 3 ≤ k) {H : UniformHypergraph k V}
    (hfree : ¬ ((⊤ : SimpleGraph U).uniformExpansion k).Embeds H) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (H' : UniformHypergraph k V),
      H'.edges ⊆ H.edges ∧
      #H.edges ≤ #H'.edges +
        Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2))) *
          Fintype.card V ^ (k - 1) ∧
      #H'.edges ≤ #(G.cliqueFinset k) ∧
      G.CliqueFree (Fintype.card U) ∧
      ∀ ⦃u v : V⦄, G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ H'.edges, ({u, v} : Finset V) ⊆ e := by
  classical
  let M := Fintype.card (U ⊕ (↥(⊤ : SimpleGraph U).edgeFinset × Fin (k - 2)))
  rcases SimpleGraph.exists_dense_core_aux (M * (Fintype.card V - 2).choose (k - 3))
      (#H.edges) H rfl with ⟨H', hH'sub, hH'card, hH'dense⟩
  have hH'free : ¬ ((⊤ : SimpleGraph U).uniformExpansion k).Embeds H' := fun hemb ↦ by
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    exact hfree (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f,
      TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, hfhom.mono_right hH'sub⟩⟩)
  refine ⟨SimpleGraph.shadowGraph H', inferInstance, H', hH'sub, ?_,
    SimpleGraph.card_edges_le_cliqueFinset_shadowGraph H',
    SimpleGraph.cliqueFree_shadowGraph_of_dense hH'dense hH'free, fun _ _ ↦ Iff.rfl⟩
  have hp1 : #(SimpleGraph.activePairs H) ≤ Fintype.card V ^ 2 :=
    (SimpleGraph.card_activePairs_le H).trans (Nat.choose_le_pow (Fintype.card V) 2)
  have hp2 : (Fintype.card V - 2).choose (k - 3) ≤ Fintype.card V ^ (k - 3) :=
    (Nat.choose_le_pow (Fintype.card V - 2) (k - 3)).trans
      (Nat.pow_le_pow_left (Nat.sub_le (Fintype.card V) 2) _)
  have hpow : Fintype.card V ^ 2 * Fintype.card V ^ (k - 3) = Fintype.card V ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  calc #H.edges
      ≤ #H'.edges + #(SimpleGraph.activePairs H) * (M * (Fintype.card V - 2).choose (k - 3)) :=
        hH'card
    _ ≤ #H'.edges + Fintype.card V ^ 2 * (M * Fintype.card V ^ (k - 3)) :=
        Nat.add_le_add_left (Nat.mul_le_mul hp1 (Nat.mul_le_mul_left M hp2)) _
    _ = #H'.edges + M * Fintype.card V ^ (k - 1) := by
        rw [← hpow]; ring

end PaperLib.Combinatorics.Hypergraph
