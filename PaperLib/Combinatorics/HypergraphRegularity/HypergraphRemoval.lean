module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import PaperLib.Combinatorics.HypergraphRegularity.HypergraphProof
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Hypergraph Removal Lemma, Graph Removal, Ruzsa–Szemerédi (6, 3), and Behrend Sharpness

This module proves the Rödl–Nagle–Skokan–Schacht–Kohayakawa (2005) / Gowers (2007) `r`-uniform
hypergraph removal lemma unconditionally under standard Lean axioms and develops its main
combinatorial
consequences alongside base cases and sharpness obstructions:

1. **Unconditional `r`-uniform hypergraph removal lemma**:
   `TauCeti.UniformHypergraph.hypergraph_removal`, asserting that for every `1 ≤ r`, every finite
   `r`-uniform pattern `F` with at least one edge, and every `ε > 0`, there exists `δ > 0` such
   that any finite `r`-uniform host `H` with at most `δ * |V| ^ |U|` injective homomorphisms from
   `F` can be made `F`-free by deleting at most `ε * |V| ^ r` hyperedges.
2. **Removal corollaries (under standard Lean axioms)**:
   - `TauCeti.UniformHypergraph.hypergraph_removal_homCount`: homomorphism-count formulation.
   - `TauCeti.UniformHypergraph.simplex_removal`: specialization to the `r`-uniform
     `(r + 1)`-simplex `complete r (Fin (r + 1))`.
   - `SimpleGraph.graph_removal`: general graph `F`-removal lemma for any finite simple graph `F`
     with an edge, via `SimpleGraph.toUniformHypergraph`.
   - `SimpleGraph.triangle_removal_of_hypergraph_removal`: triangle removal lemma bridged to
     `SimpleGraph.cliqueFinset 3` and `SimpleGraph.CliqueFree 3`.
   - `TauCeti.UniformHypergraph.ruzsa_szemeredi_six_three`: the Ruzsa–Szemerédi `(6, 3)`-theorem
     for `3`-uniform hypergraphs in which no `6` vertices span `3` hyperedges.
3. **Explicit base cases**:
   - `TauCeti.UniformHypergraph.hypergraph_removal_one_uniform`: direct proof of the `1`-uniform
     removal lemma for arbitrary finite patterns `F` with an edge.
   - `TauCeti.UniformHypergraph.hypergraph_removal_single_edge`: direct proof for a single
     `r`-uniform hyperedge `complete r (Fin r)` with explicit `δ = ε`.
4. **Sharpness and hypothesis-necessity counterexamples**:
   - `TauCeti.UniformHypergraph.behrend_no_poly_removal`: Behrend's superpolynomial sharpness
     barrier showing that no polynomial dependence `δ(ε) = c * ε ^ d` suffices even for `r = 2`
     triangles.
   - `TauCeti.UniformHypergraph.hypergraph_removal_zero_eps_false`: necessity of `0 < ε` for every
     `1 ≤ r` and every finite `r`-uniform pattern `F` with an edge.

## Main declarations

* `TauCeti.UniformHypergraph.hypergraph_removal`: Rödl–Nagle–Skokan–Schacht–Kohayakawa / Gowers
  `r`-uniform hypergraph removal lemma (under standard Lean axioms).
* `TauCeti.UniformHypergraph.hypergraph_removal_homCount`: homomorphism-count removal corollary.
* `TauCeti.UniformHypergraph.simplex_removal`: `(r + 1)`-simplex removal corollary.
* `SimpleGraph.graph_removal`: general simple-graph `F`-removal lemma.
* `SimpleGraph.triangle_removal_of_hypergraph_removal`: triangle removal lemma via hypergraph
  removal.
* `TauCeti.UniformHypergraph.ruzsa_szemeredi_six_three`: Ruzsa–Szemerédi `(6, 3)`-theorem.
* `TauCeti.UniformHypergraph.hypergraph_removal_one_uniform`: proved under standard Lean axioms,
  `1`-uniform removal lemma.
* `TauCeti.UniformHypergraph.hypergraph_removal_single_edge`: proved under standard Lean axioms,
  single-edge removal lemma
  with explicit `δ = ε`.
* `TauCeti.UniformHypergraph.behrend_no_poly_removal`: proved under standard Lean axioms, Behrend
  superpolynomial lower
  bound against polynomial removal dependencies.
* `TauCeti.UniformHypergraph.hypergraph_removal_zero_eps_false`: sharpness in Lean with standard
  axioms of `0 < ε`.
-/

public section

open Finset

/-! ### Under standard Lean axioms, bridges between `SimpleGraph` and `2`-uniform hypergraphs -/

section GraphHypergraphBridge

private def simpleGraphOfUniform {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [pair_comm]⟩
  loopless := ⟨fun u h ↦ by have hc := H.edge_card {u, u} h; simp at hc⟩

private lemma simpleGraphOfUniform_adj_iff {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) {u v : V} :
    (simpleGraphOfUniform H).Adj u v ↔ {u, v} ∈ H.edges := Iff.rfl

private lemma toUniformHypergraph_simpleGraphOfUniform {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) [DecidableRel (simpleGraphOfUniform H).Adj] :
    (simpleGraphOfUniform H).toUniformHypergraph = H := by
  ext e
  constructor
  · intro he
    have hcard := (simpleGraphOfUniform H).toUniformHypergraph.edge_card e he
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp hcard
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
  · intro he
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (H.edge_card e he)
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr he

private lemma card_sdiff_edgeFinset_eq_toUniform {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    #(G.edgeFinset \ G'.edgeFinset) =
      #(G.toUniformHypergraph.edges \ G'.toUniformHypergraph.edges) := by
  refine card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    rcases mem_sdiff.mp he with ⟨heG, heG'⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Sym2.toFinset_mk_eq]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG heG'
      exact mem_sdiff.mpr
        ⟨SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr heG,
         fun h ↦ heG' (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp h)⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have h₁ : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet
      (SimpleGraph.mem_edgeFinset.mp (mem_sdiff.mp he₁).1)
    have h₂ : ¬ e₂.IsDiag := G.not_isDiag_of_mem_edgeSet
      (SimpleGraph.mem_edgeFinset.mp (mem_sdiff.mp he₂).1)
    induction e₁ using Sym2.inductionOn with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with
      | _ u₂ v₂ =>
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
        rw [Sym2.mk_isDiag_iff] at h₁ h₂
        have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
          have : u₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ mem_insert_self u₁ {v₁}
          simpa using this
        have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
          have : v₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ mem_insert_of_mem (mem_singleton_self v₁)
          simpa using this
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact (h₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (h₁ rfl).elim
  · intro s hs
    rcases mem_sdiff.mp hs with ⟨hsG, hsG'⟩
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (G.toUniformHypergraph.edge_card s hsG)
    refine ⟨s(u, v), mem_sdiff.mpr ⟨?_, ?_⟩, Sym2.toFinset_mk_eq⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hsG
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact fun h ↦ hsG' (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr h)

private lemma complete_two_fin3_eq_top_toUniform :
    TauCeti.UniformHypergraph.complete 2 (Fin 3) =
      (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph := by
  ext e
  rw [TauCeti.UniformHypergraph.mem_edges_complete, SimpleGraph.mem_toUniformHypergraph_edges,
    SimpleGraph.isNClique_iff]
  exact ⟨fun hc ↦ ⟨fun _ _ _ _ huv ↦ huv, hc⟩, fun h ↦ h.2⟩

private lemma free_top_fin3_iff_cliqueFree {V : Type*} (G : SimpleGraph V) :
    (⊤ : SimpleGraph (Fin 3)).Free G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro hfree s hs
    have hcard : Fintype.card s = 3 := by rw [Fintype.card_coe, hs.card_eq]
    let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    refine hfree ⟨⟨⟨fun i ↦ (e i).val, ?_⟩, Subtype.val_injective.comp e.injective⟩⟩
    intro a b hab
    exact hs.isClique (e a).property (e b).property fun hEq ↦ hab (e.injective (Subtype.ext hEq))
  · intro hcf ⟨f⟩
    refine hcf (univ.image f) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_image.mp (mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact f.toHom.map_rel fun hab ↦ hxy (congrArg f hab)
    · have hfinj : Function.Injective (f : Fin 3 → V) := fun _ _ h ↦ f.injective h
      rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]

private lemma labelledCopyCount_top_fin3_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.labelledCopyCount (⊤ : SimpleGraph (Fin 3)) = 6 * #(G.cliqueFinset 3) := by
  classical
  let eEquiv : {f : (⊤ : SimpleGraph (Fin 3)) →g G // Function.Injective f} ≃
      Σ t : G.cliqueFinset 3, (Fin 3 ≃ t.val) :=
    { toFun := fun ⟨f, hf⟩ ↦
        have hcl : univ.image f ∈ G.cliqueFinset 3 := by
          rw [SimpleGraph.mem_cliqueFinset_iff]
          refine ⟨fun x hx y hy hxy ↦ ?_, by
            rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]⟩
          rcases mem_image.mp (mem_coe.mp hx) with ⟨a, _, rfl⟩
          rcases mem_image.mp (mem_coe.mp hy) with ⟨b, _, rfl⟩
          exact f.map_rel fun hab ↦ hxy (congrArg f hab)
        ⟨⟨univ.image f, hcl⟩,
          Equiv.ofBijective (fun i ↦ ⟨f i, mem_image_of_mem f (mem_univ i)⟩)
            ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
             fun ⟨v, hv⟩ ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩⟩
      invFun := fun ⟨⟨t, ht⟩, e⟩ ↦
        ⟨⟨fun i ↦ (e i).val, fun {a b} hab ↦
            (SimpleGraph.mem_cliqueFinset_iff.mp ht).isClique (e a).property (e b).property
              fun h ↦ hab (e.injective (Subtype.ext h))⟩,
          Subtype.val_injective.comp e.injective⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; rfl)
      right_inv := fun ⟨⟨t, ht⟩, e⟩ ↦ by
        have himg : univ.image (fun i : Fin 3 ↦ (e i).val) = t := by
          ext v
          simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
        have hsig : ∀ (s : Finset V) (hs : s ∈ G.cliqueFinset 3) (_ : s = t) (e' : Fin 3 ≃ s),
            (∀ i, (e' i : V) = (e i : V)) →
              (⟨⟨s, hs⟩, e'⟩ : Σ u : G.cliqueFinset 3, Fin 3 ≃ u.val) = ⟨⟨t, ht⟩, e⟩ := by
          rintro _ _ rfl e' h
          congr 1; ext i; exact h i
        exact hsig _ _ himg _ fun _ ↦ rfl }
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, Nat.card_congr eEquiv,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ t : G.cliqueFinset 3, Fintype.card (Fin 3 ≃ t.val) = 6 := fun t ↦ by
    have ht : Fintype.card t.val = 3 := by
      rw [Fintype.card_coe, (SimpleGraph.mem_cliqueFinset_iff.mp t.property).card_eq]
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq ht).symm, Fintype.card_fin]
    decide
  simp_rw [hfiber]
  rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma injHomCount_complete_two_fin3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (TauCeti.UniformHypergraph.complete 2 (Fin 3)).injHomCount G.toUniformHypergraph =
      6 * #(G.cliqueFinset 3) := by
  rw [complete_two_fin3_eq_top_toUniform, SimpleGraph.injHomCount_toUniformHypergraph,
    labelledCopyCount_top_fin3_eq]

end GraphHypergraphBridge

/-! ### standard Lean axioms `1`-uniform base case and `r`-uniform hypergraph removal theorem
-/

namespace TauCeti.UniformHypergraph

private lemma pow_le_descFactorial_real {x y : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hyx : y ≤ x)
    (hcy : c ≤ (x : ℝ) - (y : ℝ)) : c ^ y ≤ (x.descFactorial y : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc c ^ y
      = ∏ _i ∈ range y, c := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range y, ((x - i : ℕ) : ℝ) := by
        gcongr with i hi
        have hix : i ≤ x := (mem_range.mp hi).le.trans hyx
        rw [Nat.cast_sub hix]
        have hiy : (i : ℝ) ≤ (y : ℝ) := by exact_mod_cast (mem_range.mp hi).le
        linarith

private lemma card_filter_singleton_edges {W : Type*} [Fintype W] [DecidableEq W]
    (K : UniformHypergraph 1 W) : #(univ.filter fun w : W ↦ {w} ∈ K.edges) = #K.edges := by
  refine card_bij (fun w _ ↦ ({w} : Finset W)) (fun w hw ↦ (mem_filter.mp hw).2)
    (fun _ _ _ _ h ↦ singleton_injective h) fun e he ↦ ?_
  obtain ⟨w, rfl⟩ := card_eq_one.mp (K.edge_card e he)
  exact ⟨w, mem_filter.mpr ⟨mem_univ w, he⟩, rfl⟩

private lemma one_uniform_injHomCount_ge {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph 1 U) (H : UniformHypergraph 1 V) :
    (#H.edges).descFactorial (#F.edges) *
      (Fintype.card V - #F.edges).descFactorial (Fintype.card U - #F.edges) ≤
        F.injHomCount H := by
  classical
  let SF : Finset U := univ.filter fun u ↦ {u} ∈ F.edges
  let SH : Finset V := univ.filter fun v ↦ {v} ∈ H.edges
  have hSF_card : #SF = #F.edges := card_filter_singleton_edges F
  have hSH_card : #SH = #H.edges := card_filter_singleton_edges H
  let R (g : SF ↪ SH) : Finset V := univ \ univ.image (fun x : SF ↦ (g x : V))
  have hR_card : ∀ g : SF ↪ SH, #(R g) = Fintype.card V - #F.edges := fun g ↦ by
    have hinj : Function.Injective (fun x : SF ↦ (g x : V)) :=
      Subtype.val_injective.comp g.injective
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injective _ hinj,
      card_univ, Fintype.card_coe, hSF_card]
  have hnotR : ∀ (g : SF ↪ SH) (u : SF), (g u : V) ∉ R g := fun g u ↦ by
    simp only [R, mem_sdiff, mem_univ, mem_image, true_and, not_not]; exact ⟨u, rfl⟩
  let Φ : (Σ g : SF ↪ SH, ({u : U // u ∉ SF} ↪ R g)) → (U ↪ V) := fun ⟨g, h⟩ ↦
    ⟨fun u ↦ if hu : u ∈ SF then (g ⟨u, hu⟩ : V) else (h ⟨u, hu⟩ : V), by
      intro u₁ u₂ hEq
      by_cases h₁ : u₁ ∈ SF <;> by_cases h₂ : u₂ ∈ SF
      · simp only [h₁, h₂, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (g.injective (Subtype.ext hEq))
      · simp only [h₁, h₂, ↓reduceDIte] at hEq
        exact (hnotR g ⟨u₁, h₁⟩ (hEq ▸ (h ⟨u₂, h₂⟩).property)).elim
      · simp only [h₁, h₂, ↓reduceDIte] at hEq
        exact (hnotR g ⟨u₂, h₂⟩ (hEq.symm ▸ (h ⟨u₁, h₁⟩).property)).elim
      · simp only [h₁, h₂, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (h.injective (Subtype.ext hEq))⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ hEq
    have hg : g₁ = g₂ := by
      ext ⟨u, hu⟩
      simpa only [Φ, Function.Embedding.coeFn_mk, hu, ↓reduceDIte] using DFunLike.congr_fun hEq u
    subst hg
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext ⟨u, hu⟩
    simpa only [Φ, Function.Embedding.coeFn_mk, hu, ↓reduceDIte] using DFunLike.congr_fun hEq u
  have hΦ_hom : ∀ x, F.IsHom H (Φ x) := by
    rintro ⟨g, h⟩
    rw [isHom_iff]
    intro e he
    obtain ⟨u, rfl⟩ := card_eq_one.mp (F.edge_card e he)
    have hu : u ∈ SF := mem_filter.mpr ⟨mem_univ u, he⟩
    have hval : Φ ⟨g, h⟩ u = (g ⟨u, hu⟩ : V) := by
      simp only [Φ, Function.Embedding.coeFn_mk, hu, ↓reduceDIte]
    rw [image_singleton, hval]
    exact (mem_filter.mp (g ⟨u, hu⟩).property).2
  have hcard_sigma :
      Fintype.card (Σ g : SF ↪ SH, ({u : U // u ∉ SF} ↪ R g)) =
        (#H.edges).descFactorial (#F.edges) *
          (Fintype.card V - #F.edges).descFactorial (Fintype.card U - #F.edges) := by
    rw [Fintype.card_sigma]
    have hcompl : Fintype.card {u : U // u ∉ SF} = Fintype.card U - #F.edges := by
      rw [← hSF_card, Fintype.card_subtype_compl, Fintype.card_coe]
    have hfib : ∀ g : SF ↪ SH,
        Fintype.card ({u : U // u ∉ SF} ↪ R g) =
          (Fintype.card V - #F.edges).descFactorial (Fintype.card U - #F.edges) := fun g ↦ by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, hR_card g, hcompl]
    simp_rw [hfib]
    rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      hSF_card, hSH_card, smul_eq_mul]
  rw [injHomCount_def, ← hcard_sigma]
  have hinj_fin : #(univ : Finset (Σ g : SF ↪ SH, ({u : U // u ∉ SF} ↪ R g))) ≤
      #{f : U ↪ V | F.IsHom H f} :=
    card_le_card_of_injOn Φ (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, hΦ_hom x⟩)
      (fun _ _ _ _ h ↦ hΦ_inj h)
  simpa only [card_univ] using hinj_fin

/-- **standard Lean axioms `1`-Uniform Hypergraph Removal Lemma**: exact unconditional proof of
`hypergraph_removal` at uniformity `r = 1` for every finite `1`-uniform pattern `F` with an edge
and every `ε > 0`. -/
theorem hypergraph_removal_one_uniform.{u, w}
    {U : Type w} [Fintype U]
    (F : UniformHypergraph 1 U) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 1 V),
        (F.injHomCount H : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ H' : UniformHypergraph 1 V,
          H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 1 ∧
          ¬ F.Embeds H' := by
  let k : ℕ := Fintype.card U
  let m : ℕ := #F.edges
  have hm_pos : 1 ≤ m := hF.card_pos
  have hmk : m ≤ k := by simpa only [Nat.choose_one_right] using F.card_edges_le
  have hk_pos : 1 ≤ k := hm_pos.trans hmk
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let B : ℝ := max (2 * (k : ℝ)) (2 * (m : ℝ) / ε)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ₁ : ℝ := 1 / (2 * B ^ k)
  let δ₂ : ℝ := (ε / 2) ^ m * (1 / 2 : ℝ) ^ (k - m)
  let δ : ℝ := min δ₁ δ₂
  refine ⟨δ, by positivity, fun {V} _ _ H hH ↦ ?_⟩
  let n : ℕ := Fintype.card V
  let a : ℕ := #H.edges
  by_cases hemp : ¬ F.Embeds H
  · exact ⟨H, Subset.rfl, by
      simp only [sdiff_self, bot_eq_empty, card_empty, CharP.cast_eq_zero, pow_one]
      positivity, hemp⟩
  · push Not at hemp
    by_cases ha : (a : ℝ) ≤ ε * (n : ℝ)
    · refine ⟨empty 1 V, by rw [edges_empty]; exact empty_subset _, ?_, ?_⟩
      · simpa only [edges_empty, sdiff_empty, pow_one] using ha
      · intro h
        rcases embeds_iff.mp h with ⟨f, hf⟩
        rcases hF with ⟨e, he⟩
        have hmem := (isEmbed_iff.mp hf).2.image_mem he
        simp at hmem
    · exfalso
      push Not at ha
      have hcount_pos : 1 ≤ F.injHomCount H := by
        rcases embeds_iff.mp hemp with ⟨f, hf⟩
        rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
        rw [injHomCount_def]
        exact card_pos.mpr ⟨⟨f, hinj⟩, mem_filter.mpr ⟨mem_univ _, hhom⟩⟩
      by_cases hsmall : n < 2 * k ∨ a < 2 * m
      · have hn_le_B : (n : ℝ) ≤ B := by
          rcases hsmall with hn_s | ha_s
          · exact (show (n : ℝ) ≤ 2 * (k : ℝ) by exact_mod_cast hn_s.le).trans (le_max_left _ _)
          · have ha_le : (a : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast ha_s.le
            exact ((le_div_iff₀ hε).mpr (by linarith)).trans (le_max_right _ _)
        have h1 : (F.injHomCount H : ℝ) ≤ δ₁ * (n : ℝ) ^ k :=
          hH.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        have h2 : δ₁ * (n : ℝ) ^ k ≤ (1 : ℝ) / 2 := by
          calc δ₁ * (n : ℝ) ^ k
              ≤ δ₁ * B ^ k := by gcongr
            _ = 1 / 2 := by dsimp only [δ₁]; field_simp
        have hge1 : (1 : ℝ) ≤ (F.injHomCount H : ℝ) := by exact_mod_cast hcount_pos
        linarith
      · push Not at hsmall
        rcases hsmall with ⟨hn_ge, ha_ge⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hdesc1 : ((a : ℝ) / 2) ^ m ≤ (a.descFactorial m : ℝ) := by
          refine pow_le_descFactorial_real (by positivity) (by omega) ?_
          have : 2 * (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
          linarith
        have hdesc2 : ((n : ℝ) / 2) ^ (k - m) ≤ ((n - m).descFactorial (k - m) : ℝ) := by
          refine pow_le_descFactorial_real (by positivity) (by omega) ?_
          rw [Nat.cast_sub (by omega : m ≤ n), Nat.cast_sub hmk]
          have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
          linarith
        have hstrict : (ε / 2 * (n : ℝ)) ^ m < ((a : ℝ) / 2) ^ m :=
          pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
        have hge_real : (a.descFactorial m : ℝ) * ((n - m).descFactorial (k - m) : ℝ) ≤
            (F.injHomCount H : ℝ) := by exact_mod_cast one_uniform_injHomCount_ge F H
        have hpow_split : (n : ℝ) ^ m * (n : ℝ) ^ (k - m) = (n : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hmk]
        have hgt : δ₂ * (n : ℝ) ^ k < (F.injHomCount H : ℝ) := by
          calc δ₂ * (n : ℝ) ^ k
              = (ε / 2) ^ m * (1 / 2 : ℝ) ^ (k - m) * ((n : ℝ) ^ m * (n : ℝ) ^ (k - m)) := by
                  rw [hpow_split]
            _ = (ε / 2 * (n : ℝ)) ^ m * ((n : ℝ) / 2) ^ (k - m) := by
                  simp only [mul_pow, one_pow, div_eq_mul_inv]; ring
            _ < ((a : ℝ) / 2) ^ m * ((n : ℝ) / 2) ^ (k - m) :=
                  mul_lt_mul_of_pos_right hstrict (by positivity)
            _ ≤ (a.descFactorial m : ℝ) * ((n - m).descFactorial (k - m) : ℝ) :=
                  mul_le_mul hdesc1 hdesc2 (by positivity) (by positivity)
            _ ≤ (F.injHomCount H : ℝ) := hge_real
        have hle_rhs : (F.injHomCount H : ℝ) ≤ δ₂ * (n : ℝ) ^ k :=
          hH.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        linarith

/-- **Rödl–Nagle–Skokan–Schacht–Kohayakawa / Gowers `r`-Uniform Hypergraph Removal Lemma**:
for every `1 ≤ r`, every finite `r`-uniform pattern `F` with at least one hyperedge, and every
`ε > 0`, there exists `δ > 0` such that every finite `r`-uniform host hypergraph `H` on `V` with
at most `δ * |V| ^ |U|` injective homomorphisms from `F` admits an `F`-free subhypergraph `H'`
obtained by deleting at most `ε * |V| ^ r` hyperedges. -/
theorem hypergraph_removal.{u, w} {r : ℕ} (hr : 1 ≤ r)
    {U : Type w} [Fintype U]
    (F : UniformHypergraph r U) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        (F.injHomCount H : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ H' : UniformHypergraph r V,
          H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r ∧
          ¬ F.Embeds H' := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact hypergraph_removal_one_uniform.{u, w} F hF hε
  · exact hypergraph_removal_ge_two.{u, w} hr2 F hF hε

/-! ### Corollaries of hypergraph removal -/

/-- Homomorphism-count formulation of the `r`-uniform hypergraph removal lemma: replacing
`F.injHomCount H` by `F.homCount H` yields the same removal conclusion. -/
theorem hypergraph_removal_homCount.{u, w} {r : ℕ} (hr : 1 ≤ r)
    {U : Type w} [Fintype U] [DecidableEq U]
    (F : UniformHypergraph r U) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        (F.homCount H : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ H' : UniformHypergraph r V,
          H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r ∧
          ¬ F.Embeds H' := by
  obtain ⟨δ, hδ, hrem⟩ := hypergraph_removal.{u, w} hr F hF hε
  exact ⟨δ, hδ, fun H hH ↦ hrem H ((Nat.cast_le.mpr F.injHomCount_le_homCount).trans hH)⟩

/-- **`r`-Uniform `(r + 1)`-Simplex Removal Lemma**: specialization of `hypergraph_removal` to the
complete `r`-uniform hypergraph on `r + 1` vertices (`1 ≤ r`). -/
theorem simplex_removal.{u} {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V),
        ((complete r (Fin (r + 1))).injHomCount H : ℝ) ≤
          δ * (Fintype.card V : ℝ) ^ (r + 1) →
        ∃ H' : UniformHypergraph r V,
          H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r ∧
          ¬ (complete r (Fin (r + 1))).Embeds H' := by
  have hne : (complete r (Fin (r + 1))).edges.Nonempty := by
    refine ⟨univ.erase (0 : Fin (r + 1)), ?_⟩
    rw [mem_edges_complete, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨δ, hδ, hrem⟩ := hypergraph_removal.{u, 0} hr (complete r (Fin (r + 1))) hne hε
  exact ⟨δ, hδ, fun H hH ↦ hrem H (by simpa only [Fintype.card_fin] using hH)⟩

end TauCeti.UniformHypergraph

namespace SimpleGraph

/-- **General Graph `F`-Removal Lemma**: for every finite simple graph `F` containing at least one
edge and every `ε > 0`, there exists `δ > 0` such that every finite simple graph `G` with at most
`δ * |V| ^ |U|` labelled copies of `F` admits an `F`-free spanning subgraph `G' ≤ G` obtained by
deleting at most `ε * |V| ^ 2` edges. -/
theorem graph_removal.{u, w} {U : Type w} [Fintype U]
    (F : SimpleGraph U) (hF : ∃ a b, F.Adj a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (G.labelledCopyCount F : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          G' ≤ G ∧
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          F.Free G' := by
  classical
  rcases hF with ⟨a, b, hab⟩
  have hFne : F.toUniformHypergraph.edges.Nonempty :=
    ⟨{a, b}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab⟩
  obtain ⟨δ, hδ, hrem⟩ :=
    TauCeti.UniformHypergraph.hypergraph_removal.{u, w} (r := 2) (by omega)
      F.toUniformHypergraph hFne hε
  refine ⟨δ, hδ, fun {V} _ _ G _ hG ↦ ?_⟩
  have hG' : (F.toUniformHypergraph.injHomCount G.toUniformHypergraph : ℝ) ≤
      δ * (Fintype.card V : ℝ) ^ Fintype.card U := by
    rwa [SimpleGraph.injHomCount_toUniformHypergraph]
  obtain ⟨H', hsub, hdel, hfree⟩ := hrem G.toUniformHypergraph hG'
  let G' : SimpleGraph V := simpleGraphOfUniform H'
  have htoU : G'.toUniformHypergraph = H' := toUniformHypergraph_simpleGraphOfUniform H'
  refine ⟨G', inferInstance, ?_, ?_, ?_⟩
  · intro u v huv
    exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp
      (hsub ((simpleGraphOfUniform_adj_iff H').mp huv))
  · rwa [card_sdiff_edgeFinset_eq_toUniform, htoU]
  · rintro ⟨f⟩
    refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f, ?_⟩)
    refine TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨f.injective, ?_⟩
    rw [← htoU, SimpleGraph.isHom_toUniformHypergraph_iff]
    exact fun _ _ hxy ↦ f.toHom.map_rel hxy

/-- **Triangle Removal Lemma** (as a corollary of `r`-uniform hypergraph removal at `r = 2`): for
every `ε > 0`, there exists `δ > 0` such that every finite simple graph `G` with at most
`δ * |V| ^ 3` triangles admits a triangle-free spanning subgraph `G' ≤ G` obtained by deleting at
most `ε * |V| ^ 2` edges. -/
theorem triangle_removal_of_hypergraph_removal.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          G' ≤ G ∧
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          G'.CliqueFree 3 := by
  obtain ⟨δ₁, hδ₁, hrem⟩ :=
    graph_removal.{u, 0} (⊤ : SimpleGraph (Fin 3)) ⟨0, 1, by decide⟩ hε
  refine ⟨δ₁ / 6, by positivity, fun {V} _ _ G _ htri ↦ ?_⟩
  have hcopy : (G.labelledCopyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
      δ₁ * (Fintype.card V : ℝ) ^ Fintype.card (Fin 3) := by
    rw [labelledCopyCount_top_fin3_eq, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨G', hdec, hle, hdel, hfree⟩ := hrem G hcopy
  exact ⟨G', hdec, hle, hdel, (free_top_fin3_iff_cliqueFree G').mp hfree⟩

end SimpleGraph

/-! ### Ruzsa–Szemerédi `(6, 3)`-theorem -/

namespace TauCeti.UniformHypergraph

private lemma not_six_three_three_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (h63 : ∀ S : Finset V, #S ≤ 6 → #(H.induce S).edges ≤ 2)
    {e₁ e₂ e₃ : Finset V} (h₁ : e₁ ∈ H.edges) (h₂ : e₂ ∈ H.edges) (h₃ : e₃ ∈ H.edges)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (hS : #(e₁ ∪ e₂ ∪ e₃) ≤ 6) : False := by
  let S : Finset V := e₁ ∪ e₂ ∪ e₃
  have htri_sub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ (H.induce S).edges := by
    intro f hf
    rw [mem_induce_edges_iff]
    rcases mem_insert.mp hf with rfl | hf
    · exact ⟨h₁, subset_union_left.trans subset_union_left⟩
    · rcases mem_insert.mp hf with rfl | hf
      · exact ⟨h₂, subset_union_right.trans subset_union_left⟩
      · rw [mem_singleton.mp hf]; exact ⟨h₃, subset_union_right⟩
  have htri_card : #({e₁, e₂, e₃} : Finset (Finset V)) = 3 := by
    rw [card_insert_of_notMem, card_pair h23]; simp [h12, h13]
  have hle2 := h63 S hS
  have hge3 : 3 ≤ #(H.induce S).edges := htri_card.symm.trans_le (card_le_card htri_sub)
  omega

private lemma exists_linear_subhypergraph_card_ge {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V)
    (h63 : ∀ S : Finset V, #S ≤ 6 → #(H.induce S).edges ≤ 2) :
    ∃ H' : UniformHypergraph 3 V,
      H'.edges ⊆ H.edges ∧
      (∀ e₁ ∈ H'.edges, ∀ e₂ ∈ H'.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1) ∧
      #H.edges ≤ 2 * #H'.edges := by
  classical
  let P : Finset (Finset (Finset V)) :=
    H.edges.powerset.filter fun E ↦ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1
  have hPne : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨E', hE'P, hE'max⟩ := exists_max_image P Finset.card hPne
  rcases mem_filter.mp hE'P with ⟨hE'pow, hE'lin⟩
  have hE'sub : E' ⊆ H.edges := mem_powerset.mp hE'pow
  have hpartner : ∀ e ∈ H.edges \ E', ∃ g ∈ E', g ≠ e ∧ 2 ≤ #(g ∩ e) := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heH, heE'⟩
    have hnotP : insert e E' ∉ P := fun hmem ↦ by
      have hle := hE'max (insert e E') hmem
      rw [card_insert_of_notMem heE'] at hle; omega
    have hpow : insert e E' ∈ H.edges.powerset := mem_powerset.mpr (insert_subset heH hE'sub)
    have hnotlin : ¬ (∀ e₁ ∈ insert e E', ∀ e₂ ∈ insert e E', e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1) :=
      fun hlin ↦ hnotP (mem_filter.mpr ⟨hpow, hlin⟩)
    push Not at hnotlin
    rcases hnotlin with ⟨a, ha, b, hb, hab, hcard⟩
    rcases mem_insert.mp ha with rfl | haE' <;> rcases mem_insert.mp hb with rfl | hbE'
    · exact (hab rfl).elim
    · exact ⟨b, hbE', hab.symm, by rw [inter_comm]; omega⟩
    · exact ⟨a, haE', hab, by omega⟩
    · exact absurd (hE'lin a haE' b hbE' hab) (by omega)
  have hcard_sdiff : #(H.edges \ E') ≤ #E' := by
    let φ : Finset V → Finset V := fun e ↦
      if he : e ∈ H.edges \ E' then (hpartner e he).choose else ∅
    refine card_le_card_of_injOn φ (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · have he' : e ∈ H.edges \ E' := mem_coe.mp he
      have hval : φ e = (hpartner e he').choose := by simp only [φ, he', ↓reduceDIte]
      rw [mem_coe, hval]
      exact (hpartner e he').choose_spec.1
    · by_contra hne
      have he₁' : e₁ ∈ H.edges \ E' := mem_coe.mp he₁
      have he₂' : e₂ ∈ H.edges \ E' := mem_coe.mp he₂
      have hg₁ := (hpartner e₁ he₁').choose_spec
      have hg₂ := (hpartner e₂ he₂').choose_spec
      set g := (hpartner e₁ he₁').choose
      have hge₂ : g = (hpartner e₂ he₂').choose := by
        simpa only [φ, he₁', he₂', ↓reduceDIte] using hEq
      have hgH : g ∈ H.edges := hE'sub hg₁.1
      have he₁H : e₁ ∈ H.edges := (mem_sdiff.mp he₁').1
      have he₂H : e₂ ∈ H.edges := (mem_sdiff.mp he₂').1
      have hcap₁ : 2 ≤ #(g ∩ e₁) := hg₁.2.2
      have hcap₂ : 2 ≤ #(g ∩ e₂) := hge₂ ▸ hg₂.2.2
      have hu1 : #(g ∪ e₁) ≤ 4 := by
        have h := card_union_add_card_inter g e₁
        rw [H.edge_card g hgH, H.edge_card e₁ he₁H] at h; omega
      have hcap12 : 2 ≤ #((g ∪ e₁) ∩ e₂) :=
        hcap₂.trans (card_le_card (inter_subset_inter_right subset_union_left))
      have hScard : #(g ∪ e₁ ∪ e₂) ≤ 6 := by
        have h := card_union_add_card_inter (g ∪ e₁) e₂
        rw [H.edge_card e₂ he₂H] at h; omega
      exact not_six_three_three_edges h63 hgH he₁H he₂H hg₁.2.1 (hge₂ ▸ hg₂.2.1) hne hScard
  refine ⟨⟨E', fun e he ↦ H.edge_card e (hE'sub he)⟩, hE'sub, hE'lin, ?_⟩
  have hadd : #(H.edges \ E') + #E' = #H.edges := card_sdiff_add_card_eq_card hE'sub
  dsimp only; omega

/-- **Ruzsa–Szemerédi `(6, 3)`-Theorem**: for every `ε > 0`, there exists `N₀ : ℕ` such that every
`3`-uniform hypergraph `H` on at least `N₀` vertices in which no `6` vertices span `3` hyperedges
has at most `ε * |V| ^ 2` hyperedges. -/
theorem ruzsa_szemeredi_six_three.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V →
      ∀ H : UniformHypergraph 3 V,
        (∀ S : Finset V, #S ≤ 6 → #(H.induce S).edges ≤ 2) →
        (#H.edges : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨δ, hδ, htri⟩ := SimpleGraph.triangle_removal_of_hypergraph_removal.{u} (half_pos hε)
  refine ⟨⌈(1 : ℝ) / δ⌉₊ + 1, fun {V} _ _ hcard H h63 ↦ ?_⟩
  obtain ⟨H', hH'sub, hH'lin, hH'half⟩ := exists_linear_subhypergraph_card_ge H h63
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ H'.edges, u ∈ e ∧ v ∈ e
      symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ ↦ ⟨hne.symm, e, he, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hcliques : G.cliqueFinset 3 = H'.edges := by
    ext t
    rw [SimpleGraph.mem_cliqueFinset_iff]
    constructor
    · intro ht
      rcases SimpleGraph.is3Clique_iff.mp ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      rcases hxy with ⟨hxy_ne, e₁, he₁, hx₁, hy₁⟩
      rcases hxz with ⟨hxz_ne, e₂, he₂, hx₂, hz₂⟩
      rcases hyz with ⟨hyz_ne, e₃, he₃, hy₃, hz₃⟩
      have hcard_t : #({x, y, z} : Finset V) = 3 := by
        rw [card_insert_of_notMem, card_pair hyz_ne]; simp [hxy_ne, hxz_ne]
      have hcontain : ∀ e ∈ H'.edges, x ∈ e → y ∈ e → z ∈ e →
          ({x, y, z} : Finset V) ∈ H'.edges := fun e he hx hy hz ↦ by
        have hsub : ({x, y, z} : Finset V) ⊆ e :=
          insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
        exact eq_of_subset_of_card_le hsub (by rw [H'.edge_card e he, hcard_t]) ▸ he
      by_cases h12 : e₁ = e₂
      · exact hcontain e₁ he₁ hx₁ hy₁ (h12 ▸ hz₂)
      · by_cases h13 : e₁ = e₃
        · exact hcontain e₁ he₁ hx₁ hy₁ (h13 ▸ hz₃)
        · by_cases h23 : e₂ = e₃
          · exact hcontain e₂ he₂ hx₂ (h23 ▸ hy₃) hz₂
          · exfalso
            have hcap12 : 1 ≤ #(e₁ ∩ e₂) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx₁, hx₂⟩⟩
            have hu12 : #(e₁ ∪ e₂) ≤ 5 := by
              have h := card_union_add_card_inter e₁ e₂
              rw [H'.edge_card e₁ he₁, H'.edge_card e₂ he₂] at h; omega
            have hcap3 : 2 ≤ #((e₁ ∪ e₂) ∩ e₃) := by
              have hsub : ({y, z} : Finset V) ⊆ (e₁ ∪ e₂) ∩ e₃ :=
                insert_subset (mem_inter.mpr ⟨mem_union_left _ hy₁, hy₃⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ hz₂, hz₃⟩))
              exact (card_pair hyz_ne) ▸ card_le_card hsub
            have hScard : #(e₁ ∪ e₂ ∪ e₃) ≤ 6 := by
              have h := card_union_add_card_inter (e₁ ∪ e₂) e₃
              rw [H'.edge_card e₃ he₃] at h; omega
            exact not_six_three_three_edges h63 (hH'sub he₁) (hH'sub he₂) (hH'sub he₃)
              h12 h13 h23 hScard
    · intro ht
      exact ⟨fun u hu v hv huv ↦ ⟨huv, t, ht, hu, hv⟩, H'.edge_card t ht⟩
  have hedt : G.EdgeDisjointTriangles := by
    intro s hs t ht hst
    have hs' : s ∈ H'.edges := hcliques ▸ SimpleGraph.mem_cliqueFinset_iff.mpr hs
    have ht' : t ∈ H'.edges := hcliques ▸ SimpleGraph.mem_cliqueFinset_iff.mpr ht
    rw [← coe_inter]
    exact Finset.card_le_one.mp (hH'lin s hs' t ht' hst)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 1 ≤ Fintype.card V := le_trans (Nat.le_add_left 1 _) hcard
    exact_mod_cast this
  have htri_le_sq : (#(G.cliqueFinset 3) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : 3 * #(G.cliqueFinset 3) ≤ #G.edgeFinset := hedt.card_edgeFinset_le
    have h2 : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
    have h3 : (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
      have hc := Nat.choose_two_right (Fintype.card V)
      have hsub : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hdiv := Nat.div_le_self (Fintype.card V * (Fintype.card V - 1)) 2
      rw [sq]; omega
    have h4 : #(G.cliqueFinset 3) ≤ Fintype.card V ^ 2 := by omega
    exact_mod_cast h4
  have h1_le : 1 ≤ δ * (Fintype.card V : ℝ) := by
    have hceil : (1 : ℝ) / δ ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hN : (⌈(1 : ℝ) / δ⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hcard
    exact (div_le_iff₀ hδ).mp (hceil.trans hN) |> fun h ↦ by linarith
  have htri_bound : (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 := by
    calc (#(G.cliqueFinset 3) : ℝ)
        ≤ (Fintype.card V : ℝ) ^ 2 := htri_le_sq
      _ = 1 * (Fintype.card V : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ (δ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by gcongr
      _ = δ * (Fintype.card V : ℝ) ^ 3 := by ring
  obtain ⟨G', _, hG'le, hG'del, hG'cf⟩ := htri G htri_bound
  have hfar : G.FarFromTriangleFree ((#(G.cliqueFinset 3) : ℝ) / (Fintype.card V : ℝ) ^ 2) := by
    refine hedt.farFromTriangleFree ?_
    rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hcard_pos.ne')]
  have hdel_ge : (#(G.cliqueFinset 3) : ℝ) ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have h := (SimpleGraph.farFromTriangleFree_iff.mp hfar) hG'le hG'cf
    rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hcard_pos.ne')] at h
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
    rwa [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hH'bound : (#H'.edges : ℝ) ≤ (ε / 2) * (Fintype.card V : ℝ) ^ 2 := by
    rw [← hcliques]; exact hdel_ge.trans hG'del
  have hHbound : (#H.edges : ℝ) ≤ 2 * (#H'.edges : ℝ) := by exact_mod_cast hH'half
  linarith

/-! ### Single-edge base case -/

/-- **standard Lean axioms Single-Edge Hypergraph Removal Lemma**: for every uniformity `r` and
every host
`H : UniformHypergraph r V`, if `complete r (Fin r)` has at most `ε * |V| ^ r` injective
homomorphisms into `H`, then deleting all edges of `H` removes at most `ε * |V| ^ r` edges and
leaves a `(complete r (Fin r))`-free hypergraph (explicit `δ = ε`). -/
theorem hypergraph_removal_single_edge.{u} {r : ℕ} {ε : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hH : ((complete r (Fin r)).injHomCount H : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r) :
    ∃ H' : UniformHypergraph r V,
      H'.edges ⊆ H.edges ∧
      (#(H.edges \ H'.edges) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ r ∧
      ¬ (complete r (Fin r)).Embeds H' := by
  refine ⟨empty r V, by rw [edges_empty]; exact empty_subset _, ?_, ?_⟩
  · rw [edges_empty, sdiff_empty]
    have hcount := injHomCount_complete_left_of_card_eq (H := H) (Fintype.card_fin r)
    have hle : #H.edges ≤ (complete r (Fin r)).injHomCount H := by
      rw [hcount]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    exact (Nat.cast_le.mpr hle).trans hH
  · intro h
    rcases embeds_iff.mp h with ⟨f, hf⟩
    have huniv : (univ : Finset (Fin r)) ∈ (complete r (Fin r)).edges := by
      rw [mem_edges_complete, card_univ, Fintype.card_fin]
    have hmem := (isEmbed_iff.mp hf).2.image_mem huniv
    simp at hmem

/-! ### Sharpness (under standard Lean axioms) barriers and necessity counterexamples -/

private def behrendTripleEmb (N : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) :
    Fin N × {a : ℕ // a ∈ A} ↪ Fin N × Fin (2 * N) × Fin (3 * N) where
  toFun xa :=
    (xa.1,
     ⟨xa.1.val + xa.2.val, by have := mem_range.mp (hA xa.2.property); omega⟩,
     ⟨xa.1.val + 2 * xa.2.val, by have := mem_range.mp (hA xa.2.property); omega⟩)
  inj' := by
    rintro ⟨x₁, ⟨a₁, ha₁⟩⟩ ⟨x₂, ⟨a₂, ha₂⟩⟩ h
    have h1 : x₁ = x₂ := congrArg Prod.fst h
    have h2 : x₁.val + a₁ = x₂.val + a₂ := congrArg (fun p ↦ p.2.1.val) h
    subst h1
    exact Prod.ext rfl (Subtype.ext (Nat.add_left_cancel h2))

private def behrendTriples (N : ℕ) (A : Finset ℕ) (hA : A ⊆ range N) :
    Finset (Fin N × Fin (2 * N) × Fin (3 * N)) :=
  (univ ×ˢ A.attach).map (behrendTripleEmb N A hA)

private lemma mem_behrendTriples_iff {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N}
    {p : Fin N × Fin (2 * N) × Fin (3 * N)} :
    p ∈ behrendTriples N A hA ↔
      ∃ (x : Fin N) (a : ℕ), a ∈ A ∧
        p.1 = x ∧ p.2.1.val = x.val + a ∧ p.2.2.val = x.val + 2 * a := by
  simp only [behrendTriples, behrendTripleEmb, mem_map, mem_product, mem_univ, mem_attach, true_and,
    Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨x, a, ha, rfl⟩
    exact ⟨x, a, ha, rfl, rfl, rfl⟩
  · rintro ⟨x, a, ha, h1, h2, h3⟩
    refine ⟨x, a, ha, ?_⟩
    rcases p with ⟨p1, p2, p3⟩
    exact Prod.ext h1.symm (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))

private lemma card_behrendTriples {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N} :
    #(behrendTriples N A hA) = N * #A := by
  rw [behrendTriples, card_map, card_product, card_univ, Fintype.card_fin, card_attach]

private lemma explicitDisjoint_behrendTriples {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N} :
    SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint (behrendTriples N A hA) where
  inj₀ a b c a' h₁ h₂ := by
    rcases mem_behrendTriples_iff.mp h₁ with ⟨x₁, d₁, _, hx₁, hb₁, hc₁⟩
    rcases mem_behrendTriples_iff.mp h₂ with ⟨x₂, d₂, _, hx₂, hb₂, hc₂⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂
    rw [hx₁, hx₂]; exact Fin.ext (by omega)
  inj₁ a b c b' h₁ h₂ := by
    rcases mem_behrendTriples_iff.mp h₁ with ⟨x₁, d₁, _, hx₁, hb₁, hc₁⟩
    rcases mem_behrendTriples_iff.mp h₂ with ⟨x₂, d₂, _, hx₂, hb₂, hc₂⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂
    have hx : x₁.val = x₂.val := by rw [← hx₁, hx₂]
    exact Fin.ext (by omega)
  inj₂ a b c c' h₁ h₂ := by
    rcases mem_behrendTriples_iff.mp h₁ with ⟨x₁, d₁, _, hx₁, hb₁, hc₁⟩
    rcases mem_behrendTriples_iff.mp h₂ with ⟨x₂, d₂, _, hx₂, hb₂, hc₂⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂
    have hx : x₁.val = x₂.val := by rw [← hx₁, hx₂]
    exact Fin.ext (by omega)

private lemma noAccidental_behrendTriples {N : ℕ} {A : Finset ℕ} {hA : A ⊆ range N}
    (hAP : ThreeAPFree (A : Set ℕ)) :
    SimpleGraph.TripartiteFromTriangles.NoAccidental (behrendTriples N A hA) where
  eq_or_eq_or_eq a a' b b' c c' h₁ h₂ h₃ := by
    rcases mem_behrendTriples_iff.mp h₁ with ⟨x₁, d₁, hd₁, hx₁, hb₁, hc₁⟩
    rcases mem_behrendTriples_iff.mp h₂ with ⟨x₂, d₂, hd₂, hx₂, hb₂, hc₂⟩
    rcases mem_behrendTriples_iff.mp h₃ with ⟨x₃, d₃, hd₃, hx₃, hb₃, hc₃⟩
    dsimp only at hx₁ hb₁ hc₁ hx₂ hb₂ hc₂ hx₃ hb₃ hc₃
    have hx23 : x₂.val = x₃.val := by rw [← hx₂, hx₃]
    have hsum : d₃ + d₁ = d₂ + d₂ := by omega
    have hd32 : d₃ = d₂ := hAP hd₃ hd₂ hd₁ hsum
    exact Or.inr (Or.inl (Fin.ext (by omega)))

/-- **Behrend Superpolynomial Sharpness Barrier**: no polynomial bound `δ(ε) = c * ε ^ d` can hold
in the `2`-uniform triangle removal lemma (hence in `hypergraph_removal`). For every `c > 0` and
`d : ℕ`, there exist `N ≥ 1`, a tripartite `2`-uniform hypergraph `H` on
`Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)`, and `ε > 0` with at most `c * ε ^ d * |V| ^ 3` labelled
triangles such that making `H` triangle-free requires deleting strictly more than `ε * |V| ^ 2`
edges. -/
theorem behrend_no_poly_removal {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∃ H : UniformHypergraph 2 (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)),
        ∃ ε : ℝ, 0 < ε ∧
          ((complete 2 (Fin 3)).injHomCount H : ℝ) ≤
            c * ε ^ d * (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) ^ 3 ∧
          ∀ H' : UniformHypergraph 2 (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)),
            H'.edges ⊆ H.edges → ¬ (complete 2 (Fin 3)).Embeds H' →
            ε * (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) ^ 2 <
              (#(H.edges \ H'.edges) : ℝ) := by
  classical
  let M : ℝ := (72 : ℝ) ^ d / (36 * c)
  let K : ℝ := max (4 * (d : ℝ) + 1) (max 1 (Real.log (max 1 M)))
  let N : ℕ := ⌈Real.exp (K ^ 2)⌉₊ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hK1 : (1 : ℝ) ≤ K := (le_max_left 1 _).trans (le_max_right _ _)
  have hKd : 4 * (d : ℝ) + 1 ≤ K := le_max_left _ _
  have hKM : Real.log (max 1 M) ≤ K := (le_max_right 1 _).trans (le_max_right _ _)
  have hexp_le_N : Real.exp (K ^ 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hKsq_le_log : K ^ 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le_N
    rwa [Real.log_exp] at h
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := (sq_nonneg K).trans hKsq_le_log
  let u : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hKu : K ≤ u := Real.le_sqrt_of_sq_le hKsq_le_log
  have husq : u ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlog_nonneg
  have hN_exp_bound : M ≤ (N : ℝ) * Real.exp (-4 * (d : ℝ) * u) := by
    have hN_eq : (N : ℝ) = Real.exp (u ^ 2) := by rw [husq, Real.exp_log hN_pos]
    have hmul_eq : (N : ℝ) * Real.exp (-4 * (d : ℝ) * u) = Real.exp (u * (u - 4 * (d : ℝ))) := by
      rw [hN_eq, ← Real.exp_add]; congr 1; ring
    have harg : Real.log (max 1 M) ≤ u * (u - 4 * (d : ℝ)) := by
      have hu1 : (1 : ℝ) ≤ u - 4 * (d : ℝ) := by linarith
      exact hKM.trans (hKu.trans (le_mul_of_one_le_right (by linarith) hu1))
    rw [hmul_eq]
    calc M ≤ max 1 M := le_max_right 1 M
      _ = Real.exp (Real.log (max 1 M)) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 M))).symm
      _ ≤ Real.exp (u * (u - 4 * (d : ℝ))) := Real.exp_le_exp.mpr harg
  obtain ⟨A, hAsub, hAcard, hAP⟩ := rothNumberNat_spec N
  let t := behrendTriples N A hAsub
  have hexp_disj : SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint t :=
    explicitDisjoint_behrendTriples
  have hno_acc : SimpleGraph.TripartiteFromTriangles.NoAccidental t :=
    noAccidental_behrendTriples hAP
  let G : SimpleGraph (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) :=
    SimpleGraph.TripartiteFromTriangles.graph t
  let H : UniformHypergraph 2 (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) := G.toUniformHypergraph
  let ε : ℝ := (rothNumberNat N : ℝ) / (72 * (N : ℝ))
  have hroth_lb : (N : ℝ) * Real.exp (-4 * u) ≤ (rothNumberNat N : ℝ) := by
    simpa only [u] using Behrend.roth_lower_bound (N := N)
  have hroth_pos : (0 : ℝ) < (rothNumberNat N : ℝ) :=
    lt_of_lt_of_le (mul_pos hN_pos (Real.exp_pos _)) hroth_lb
  have hε_pos : 0 < ε := div_pos hroth_pos (by positivity)
  have hcardV : Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) = 6 * N := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hcard_t : #t = N * rothNumberNat N := by rw [card_behrendTriples, hAcard]
  have htri_count : #(G.cliqueFinset 3) = N * rothNumberNat N := by
    rw [SimpleGraph.TripartiteFromTriangles.card_triangles, hcard_t]
  refine ⟨N, hN1, H, ε, hε_pos, ?_, ?_⟩
  · have hexp_le_ε : Real.exp (-4 * u) / 72 ≤ ε := by
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hpow_le : Real.exp (-4 * (d : ℝ) * u) / (72 : ℝ) ^ d ≤ ε ^ d := by
      have h1 : (Real.exp (-4 * u) / 72) ^ d ≤ ε ^ d :=
        pow_le_pow_left₀ (by positivity) hexp_le_ε d
      have harg : (d : ℝ) * (-4 * u) = -4 * (d : ℝ) * u := by ring
      rwa [div_pow, ← Real.exp_natCast_mul, harg] at h1
    have hcount_eq : ((complete 2 (Fin 3)).injHomCount H : ℝ) =
        6 * (N : ℝ) * (rothNumberNat N : ℝ) := by
      rw [injHomCount_complete_two_fin3 G, htri_count]; push_cast; ring
    have hroth_le : (rothNumberNat N : ℝ) ≤ (N : ℝ) := by exact_mod_cast rothNumberNat_le N
    have hcardV_real : (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) = 6 * (N : ℝ) := by
      exact_mod_cast hcardV
    rw [hcount_eq, hcardV_real]
    calc 6 * (N : ℝ) * (rothNumberNat N : ℝ)
        ≤ 6 * (N : ℝ) * (N : ℝ) := by gcongr
      _ = 6 * (N : ℝ) ^ 2 * ((36 * c / (72 : ℝ) ^ d) * M) := by dsimp only [M]; field_simp
      _ ≤ 6 * (N : ℝ) ^ 2 *
            ((36 * c / (72 : ℝ) ^ d) * ((N : ℝ) * Real.exp (-4 * (d : ℝ) * u))) := by gcongr
      _ = c * (Real.exp (-4 * (d : ℝ) * u) / (72 : ℝ) ^ d) * (6 * (N : ℝ)) ^ 3 := by ring
      _ ≤ c * ε ^ d * (6 * (N : ℝ)) ^ 3 := by gcongr
  · intro H' hH'sub hH'free
    let G' := simpleGraphOfUniform H'
    have htoU : G'.toUniformHypergraph = H' := toUniformHypergraph_simpleGraphOfUniform H'
    have hG'le : G' ≤ G := fun _ _ hxy ↦
      SimpleGraph.insert_mem_toUniformHypergraph_edges.mp
        (hH'sub ((simpleGraphOfUniform_adj_iff H').mp hxy))
    have hG'cf : G'.CliqueFree 3 := by
      rw [← free_top_fin3_iff_cliqueFree]
      rintro ⟨f⟩
      refine hH'free (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨f.injective, ?_⟩⟩)
      rw [complete_two_fin3_eq_top_toUniform, ← htoU, SimpleGraph.isHom_toUniformHypergraph_iff]
      exact fun _ _ hxy ↦ f.toHom.map_rel hxy
    have hfar : G.FarFromTriangleFree ((#t : ℝ) / ((6 * N : ℝ) ^ 2)) := by
      refine SimpleGraph.TripartiteFromTriangles.farFromTriangleFree t ?_
      have hsum : Fintype.card (Fin N) + Fintype.card (Fin (2 * N)) +
          Fintype.card (Fin (3 * N)) = 6 * N := by simp; omega
      rw [hsum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
        div_mul_cancel₀ _ (pow_ne_zero 2 (by positivity))]
    have hdel_ge : (#t : ℝ) ≤ (#(H.edges \ H'.edges) : ℝ) := by
      have h := (SimpleGraph.farFromTriangleFree_iff.mp hfar) hG'le hG'cf
      rw [hcardV, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
        div_mul_cancel₀ _ (pow_ne_zero 2 (by positivity))] at h
      have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
      rw [← htoU, ← card_sdiff_edgeFinset_eq_toUniform, card_sdiff_of_subset hsub,
        Nat.cast_sub (card_le_card hsub)]
      exact h
    have hcardV_real : (Fintype.card (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) : ℝ) = 6 * (N : ℝ) := by
      exact_mod_cast hcardV
    have ht_real : (#t : ℝ) = (N : ℝ) * (rothNumberNat N : ℝ) := by exact_mod_cast hcard_t
    have hlt : ε * (6 * (N : ℝ)) ^ 2 < (#t : ℝ) := by
      rw [ht_real]
      dsimp only [ε]
      have hEq : (rothNumberNat N : ℝ) / (72 * (N : ℝ)) * (6 * (N : ℝ)) ^ 2 =
          (N : ℝ) * (rothNumberNat N : ℝ) / 2 := by field_simp; ring
      rw [hEq]
      have hprod_pos : 0 < (N : ℝ) * (rothNumberNat N : ℝ) := mul_pos hN_pos hroth_pos
      linarith
    rw [hcardV_real]
    exact lt_of_lt_of_le hlt hdel_ge

/-- **Sharpness of `0 < ε` in Hypergraph Removal**: for every `1 ≤ r`, every finite `r`-uniform
pattern `F` with an edge, and every `δ > 0`, there exist `n : ℕ` and
`H : UniformHypergraph r (Fin n)` such that `(F.injHomCount H : ℝ) ≤ δ * n ^ |U|` while `F` still
embeds into `H` (showing that zero-deletion removal fails for every `δ > 0`). -/
theorem hypergraph_removal_zero_eps_false.{w} {r : ℕ} (hr : 1 ≤ r)
    {U : Type w} [Fintype U]
    (F : UniformHypergraph r U) (hF : F.edges.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      (F.injHomCount H : ℝ) ≤ δ * (n : ℝ) ^ Fintype.card U ∧ F.Embeds H := by
  classical
  let k : ℕ := Fintype.card U
  rcases hF with ⟨e₀, he₀⟩
  have he₀_ne : e₀.Nonempty := card_pos.mp (by rw [F.edge_card e₀ he₀]; omega)
  rcases he₀_ne with ⟨u₀, hu₀⟩
  have hk_pos : 1 ≤ k := (Nat.succ_le_of_lt (card_pos.mpr ⟨u₀, hu₀⟩)).trans (card_le_univ e₀)
  let n : ℕ := max k (⌈(k : ℝ) / δ⌉₊ + 1)
  have hkn : k ≤ n := le_max_left _ _
  let φ : U ↪ Fin n := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb hkn)
  let H : UniformHypergraph r (Fin n) :=
    { edges := F.edges.map (Finset.mapEmbedding φ).toEmbedding
      edge_card := fun e he ↦ by
        rcases mem_map.mp he with ⟨e', he', rfl⟩
        rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, card_map]
        exact F.edge_card e' he' }
  refine ⟨n, H, ?_, ?_⟩
  · let S : Finset (Fin n) := univ.image φ
    have hScard : #S = k := by rw [card_image_of_injective _ φ.injective, card_univ]
    have hpin : ∀ f : U → Fin n, F.IsHom H f → f u₀ ∈ S := fun f hf ↦ by
      have hmem : e₀.image f ∈ H.edges := hf.image_mem he₀
      rcases mem_map.mp hmem with ⟨e', _, heq⟩
      rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at heq
      have hfu₀ : f u₀ ∈ e'.map φ := heq ▸ mem_image_of_mem f hu₀
      rcases mem_map.mp hfu₀ with ⟨u', _, hu'eq⟩
      exact mem_image.mpr ⟨u', mem_univ u', hu'eq⟩
    let E : {f : U → Fin n // f u₀ ∈ S} ≃ S × ({u : U // u ≠ u₀} → Fin n) :=
      { toFun := fun ⟨f, hf⟩ ↦ (⟨f u₀, hf⟩, fun x ↦ f x.val)
        invFun := fun ⟨v, g⟩ ↦
          ⟨fun u ↦ if h : u = u₀ then v.val else g ⟨u, h⟩, by simp [v.property]⟩
        left_inv := fun ⟨f, _⟩ ↦ by ext u; by_cases h : u = u₀ <;> simp [h]
        right_inv := fun ⟨v, g⟩ ↦
          Prod.ext (Subtype.ext (by simp)) (funext fun x ↦ by simp [x.property]) }
    have hhom_le : F.homCount H ≤ k * n ^ (k - 1) := by
      rw [homCount_def]
      calc #{f : U → Fin n | F.IsHom H f}
          ≤ #{f : U → Fin n | f u₀ ∈ S} :=
            card_le_card fun f hf ↦ mem_filter.mpr ⟨mem_univ _, hpin f (mem_filter.mp hf).2⟩
        _ = Fintype.card {f : U → Fin n // f u₀ ∈ S} := (Fintype.card_subtype _).symm
        _ = Fintype.card (S × ({u : U // u ≠ u₀} → Fin n)) := Fintype.card_congr E
        _ = #S * n ^ Fintype.card {u : U // u ≠ u₀} := by
            rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
        _ = k * n ^ (k - 1) := by
            have hsub : Fintype.card {u : U // u ≠ u₀} = k - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            rw [hScard, hsub]
    have hinj_le : (F.injHomCount H : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast F.injHomCount_le_homCount.trans hhom_le
    have hk_le_δn : (k : ℝ) ≤ δ * (n : ℝ) := by
      have h1 : (k : ℝ) / δ ≤ (⌈(k : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(k : ℝ) / δ⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right k _)
      exact (div_le_iff₀ hδ).mp (h1.trans h2) |> fun h ↦ by linarith
    calc (F.injHomCount H : ℝ)
        ≤ (k : ℝ) * (n : ℝ) ^ (k - 1) := hinj_le
      _ ≤ (δ * (n : ℝ)) * (n : ℝ) ^ (k - 1) := by gcongr
      _ = δ * ((n : ℝ) * (n : ℝ) ^ (k - 1)) := by ring
      _ = δ * (n : ℝ) ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
  · refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨φ.injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [← map_eq_image φ e]
    exact mem_map.mpr ⟨e, he, rfl⟩

end TauCeti.UniformHypergraph
