module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.CodegreeTuran
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Multipartite Complete Hypergraphs, Link Hypergraphs, Codegree, and Tensor Products

This module develops four reusable constructions on finite uniform hypergraphs
(`TauCeti.UniformHypergraph`):

1. **General `d`-partite `q`-uniform complete hypergraphs**: `partiteCompleteOn`,
   `partiteComplete`, and `equipartiteComplete`, with edge-membership characterizations
   (`mem_edges_partiteCompleteOn_iff`, `mem_edges_partiteCompleteOn_iff_injOn`,
   `mem_edges_partiteComplete_iff`, `mem_edges_equipartiteComplete_iff`), induced and total
   edge-count formulas (`card_edges_induce_partiteCompleteOn`, `card_edges_partiteCompleteOn`,
   `card_edges_partiteComplete`, `card_edges_equipartiteComplete`), equality with
   `completeMultipartite` when `q = d` (`partiteComplete_eq_completeMultipartite`), and the
   canonical isomorphism `equipartiteCompleteIsoPartiteComplete`.
2. **Link hypergraphs and minimum positive codegree**: `linkHypergraph` on the ambient vertex
   type `V` and `linkHypergraphSubtype` on the reduced vertex type `{w : V // w ≠ v}`,
   `posCodegreeSet`, together with codegree reduction (`codegree_linkHypergraph`), link monotonicity
   and attainment for `minPosCodegree` (`minPosCodegree_le_minPosCodegree_linkHypergraph`,
   `exists_minPosCodegree_linkHypergraph_eq`, and subtype analogues), and the exact value on
   complete `d`-partite `d`-graphs (`minPosCodegree_partiteComplete`,
   `minPosCodegree_partiteComplete_of_min_zero`).
3. **Tensor product of `q`-uniform hypergraphs**: `tensorProd`, with edge-membership
   characterization (`mem_edges_tensorProd_iff`), exact edge-count identity
   `#(G.tensorProd J).edges = q.factorial * #G.edges * #J.edges` (`card_edges_tensorProd`),
   monotonicity (`edges_tensorProd_mono`), and inclusion into the equipartite complete hypergraph
   (`tensorProd_complete_edges_subset_equipartiteComplete`).
4. **Non-vacuity and separation witnesses**: concrete positive and negative witnesses on `Fin 2`,
   `Fin 3`, and `Fin 4`.

## Main declarations

- `TauCeti.UniformHypergraph.partiteCompleteOn`, `partiteComplete`, `equipartiteComplete`
- `TauCeti.UniformHypergraph.card_edges_induce_partiteCompleteOn`,
  `card_edges_partiteCompleteOn`, `card_edges_partiteComplete`, `card_edges_equipartiteComplete`,
  `partiteComplete_eq_completeMultipartite`, `equipartiteCompleteIsoPartiteComplete`
- `TauCeti.UniformHypergraph.linkHypergraph`, `linkHypergraphSubtype`,
  `codegree_linkHypergraph`, `posCodegreeSet`, `minPosCodegree_eq_min'_posCodegreeSet`
- `TauCeti.UniformHypergraph.minPosCodegree_le_minPosCodegree_linkHypergraph`,
  `exists_minPosCodegree_linkHypergraph_eq`,
  `minPosCodegree_le_minPosCodegree_linkHypergraphSubtype`,
  `exists_minPosCodegree_linkHypergraphSubtype_eq`,
  `minPosCodegree_partiteComplete`, `minPosCodegree_partiteComplete_of_min_zero`
- `TauCeti.UniformHypergraph.tensorProd`, `mem_edges_tensorProd_iff`, `card_edges_tensorProd`,
  `edges_tensorProd_mono`, `tensorProd_complete_edges_subset_equipartiteComplete`
- `TauCeti.UniformHypergraph.exists_multipartite_link_tensorProd_witnesses`

## References

* Denys Bulavka, Martin Tancer, Mykhaylo Tyomkyn, *Weak Saturation of Multipartite Hypergraphs*,
  arXiv:2109.03703 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. General `d`-Partite `q`-Uniform Complete Hypergraphs -/

section PartiteComplete

/-- The **complete multipartite `q`-uniform hypergraph** on a finite vertex type `V` partitioned
by `part : V → ι`: a `q`-element subset `e ⊆ V` is a hyperedge iff `e` contains at most one vertex
from each fiber of `part` (equivalently, `part` is injective on `e`). -/
def partiteCompleteOn {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (q : ℕ) (part : V → ι) : UniformHypergraph q V where
  edges := (univ : Finset V).powersetCard q |>.filter fun e ↦
    ∀ u ∈ e, ∀ v ∈ e, part u = part v → u = v
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `partiteCompleteOn q part`. -/
lemma partiteCompleteOn_def {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (q : ℕ) (part : V → ι) :
    partiteCompleteOn q part =
      ⟨(univ : Finset V).powersetCard q |>.filter fun e ↦
          ∀ u ∈ e, ∀ v ∈ e, part u = part v → u = v,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Injectivity characterization of hyperedges of `partiteCompleteOn q part`. -/
lemma mem_edges_partiteCompleteOn_iff_injOn {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] {q : ℕ} {part : V → ι} {e : Finset V} :
    e ∈ (partiteCompleteOn q part).edges ↔ #e = q ∧ Set.InjOn part (e : Set V) := by
  rw [partiteCompleteOn_def]
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  rfl

/-- Fiber-cardinality characterization of hyperedges of `partiteCompleteOn q part`. -/
@[simp, grind =]
lemma mem_edges_partiteCompleteOn_iff {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {q : ℕ} {part : V → ι} {e : Finset V} :
    e ∈ (partiteCompleteOn q part).edges ↔
      #e = q ∧ ∀ i : ι, #(e.filter fun v ↦ part v = i) ≤ 1 := by
  rw [mem_edges_partiteCompleteOn_iff_injOn]
  refine and_congr_right fun _ ↦ ⟨fun hinj i ↦ ?_, fun hcard u hu v hv hEq ↦ ?_⟩
  · refine card_le_one.mpr fun u hu v hv ↦ ?_
    rcases mem_filter.mp hu with ⟨hue, hpu⟩
    rcases mem_filter.mp hv with ⟨hve, hpv⟩
    exact hinj hue hve (hpu.trans hpv.symm)
  · exact card_le_one.mp (hcard (part u)) u (mem_filter.mpr ⟨hu, rfl⟩)
      v (mem_filter.mpr ⟨hv, hEq.symm⟩)

/-- Image-cardinality characterization of hyperedges of `partiteCompleteOn q part`. -/
lemma mem_edges_partiteCompleteOn_iff_card_image {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] {q : ℕ} {part : V → ι} {e : Finset V} :
    e ∈ (partiteCompleteOn q part).edges ↔ #e = q ∧ #(e.image part) = q := by
  rw [mem_edges_partiteCompleteOn_iff_injOn]
  refine and_congr_right fun hcard ↦ ?_
  rw [← hcard, card_image_iff]

/-- The **complete `d`-partite `q`-uniform hypergraph** with part sizes `n : Fin d → ℕ`, realized
on the disjoint union `Σ i : Fin d, Fin (n i)`. -/
def partiteComplete {d : ℕ} (q : ℕ) (n : Fin d → ℕ) :
    UniformHypergraph q (Σ i : Fin d, Fin (n i)) :=
  partiteCompleteOn q Sigma.fst

/-- Definitional unfolding of `partiteComplete q n`. -/
lemma partiteComplete_def {d : ℕ} (q : ℕ) (n : Fin d → ℕ) :
    partiteComplete q n = partiteCompleteOn q Sigma.fst := by rfl

/-- Membership characterization of hyperedges of `partiteComplete q n`. -/
@[simp, grind =]
lemma mem_edges_partiteComplete_iff {d q : ℕ} {n : Fin d → ℕ}
    {e : Finset (Σ i : Fin d, Fin (n i))} :
    e ∈ (partiteComplete q n).edges ↔ #e = q ∧ ∀ i : Fin d, #(e.filter fun v ↦ v.1 = i) ≤ 1 :=
  mem_edges_partiteCompleteOn_iff

/-- Injectivity characterization of hyperedges of `partiteComplete q n`. -/
lemma mem_edges_partiteComplete_iff_injOn {d q : ℕ} {n : Fin d → ℕ}
    {e : Finset (Σ i : Fin d, Fin (n i))} :
    e ∈ (partiteComplete q n).edges ↔ #e = q ∧ Set.InjOn Sigma.fst (e : Set (Σ i, Fin (n i))) :=
  mem_edges_partiteCompleteOn_iff_injOn

/-- The **balanced complete `d`-partite `q`-uniform hypergraph** with `n` vertices per part,
realized on `Fin n × Fin d`. -/
def equipartiteComplete (q d n : ℕ) : UniformHypergraph q (Fin n × Fin d) :=
  partiteCompleteOn q Prod.snd

/-- Definitional unfolding of `equipartiteComplete q d n`. -/
lemma equipartiteComplete_def (q d n : ℕ) :
    equipartiteComplete q d n = partiteCompleteOn q Prod.snd := by rfl

/-- Membership characterization of hyperedges of `equipartiteComplete q d n`. -/
@[simp, grind =]
lemma mem_edges_equipartiteComplete_iff {q d n : ℕ} {e : Finset (Fin n × Fin d)} :
    e ∈ (equipartiteComplete q d n).edges ↔
      #e = q ∧ ∀ i : Fin d, #(e.filter fun v ↦ v.2 = i) ≤ 1 :=
  mem_edges_partiteCompleteOn_iff

/-- Injectivity characterization of hyperedges of `equipartiteComplete q d n`. -/
lemma mem_edges_equipartiteComplete_iff_injOn {q d n : ℕ} {e : Finset (Fin n × Fin d)} :
    e ∈ (equipartiteComplete q d n).edges ↔ #e = q ∧ Set.InjOn Prod.snd (e : Set (Fin n × Fin d)) :=
  mem_edges_partiteCompleteOn_iff_injOn

/-- **Induced edge count for `partiteCompleteOn`**: for every vertex subset `S : Finset V`, the
number of hyperedges of `partiteCompleteOn q part` inside `S` equals the `q`-th elementary
symmetric sum of the fiber sizes `#(S.filter fun v ↦ part v = i)`. -/
theorem card_edges_induce_partiteCompleteOn {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (q : ℕ) (part : V → ι) (S : Finset V) :
    #((partiteCompleteOn q part).induce S).edges =
      ∑ I ∈ (univ : Finset ι).powersetCard q, ∏ i ∈ I, #(S.filter fun v ↦ part v = i) := by
  have hmaps : ∀ e ∈ ((partiteCompleteOn q part).induce S).edges,
      e.image part ∈ (univ : Finset ι).powersetCard q := by
    intro e he
    rcases mem_induce_edges_iff.mp he with ⟨heP, _⟩
    exact mem_powersetCard.mpr
      ⟨subset_univ _, (mem_edges_partiteCompleteOn_iff_card_image.mp heP).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun I hI ↦ ?_
  have hIcard : #I = q := (mem_powersetCard.mp hI).2
  let P := Fintype.piFinset fun i : I ↦ S.filter fun v ↦ part v = i.val
  have hPcard : #P = ∏ i ∈ I, #(S.filter fun v ↦ part v = i) := by
    rw [Fintype.card_piFinset,
      prod_coe_sort I (fun i ↦ #(S.filter fun v ↦ part v = i))]
  rw [← hPcard]
  refine (card_bij (fun (f : (i : I) → V) _ ↦ (univ : Finset I).image f) ?_ ?_ ?_).symm
  · intro f hf
    have hfmem : ∀ i : I, f i ∈ S ∧ part (f i) = i.val := fun i ↦
      mem_filter.mp (Fintype.mem_piFinset.mp hf i)
    have hfinj : Function.Injective f := fun i j hEq ↦ Subtype.ext <| by
      rw [← (hfmem i).2, ← (hfmem j).2, hEq]
    have himg_part : ((univ : Finset I).image f).image part = I := by
      ext x
      simp only [image_image, mem_image, mem_univ, true_and, Function.comp_apply]
      refine ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, (hfmem ⟨x, hx⟩).2⟩⟩
      rintro ⟨i, rfl⟩
      rw [(hfmem i).2]
      exact i.property
    refine mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨?_, ?_⟩, himg_part⟩
    · rw [mem_edges_partiteCompleteOn_iff_card_image, himg_part, card_image_of_injective _ hfinj,
        card_univ, Fintype.card_coe]
      exact ⟨hIcard, hIcard⟩
    · intro v hv
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact (hfmem i).1
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hf₁mem : ∀ i : I, part (f₁ i) = i.val := fun i ↦
      (mem_filter.mp (Fintype.mem_piFinset.mp hf₁ i)).2
    have hf₂mem : ∀ i : I, part (f₂ i) = i.val := fun i ↦
      (mem_filter.mp (Fintype.mem_piFinset.mp hf₂ i)).2
    funext i
    have hmem : f₁ i ∈ (univ : Finset I).image f₂ := by
      rw [← hEq]; exact mem_image_of_mem f₁ (mem_univ i)
    rcases mem_image.mp hmem with ⟨j, _, hj⟩
    have hij : j = i := Subtype.ext (by rw [← hf₂mem j, ← hf₁mem i, hj])
    exact (hij ▸ hj).symm
  · intro e he
    rcases mem_filter.mp he with ⟨heInd, himgI⟩
    rcases mem_induce_edges_iff.mp heInd with ⟨heP, heS⟩
    have hinj : Set.InjOn part (e : Set V) := (mem_edges_partiteCompleteOn_iff_injOn.mp heP).2
    have hex : ∀ i : I, ∃ v ∈ e, part v = i.val := fun i ↦ by
      have hi : i.val ∈ e.image part := himgI.symm ▸ i.property
      exact mem_image.mp hi
    classical
    let f : (i : I) → V := fun i ↦ (hex i).choose
    have hf_mem : ∀ i : I, f i ∈ e := fun i ↦ (hex i).choose_spec.1
    have hf_part : ∀ i : I, part (f i) = i.val := fun i ↦ (hex i).choose_spec.2
    refine ⟨f, Fintype.mem_piFinset.mpr fun i ↦ mem_filter.mpr ⟨heS (hf_mem i), hf_part i⟩, ?_⟩
    ext v
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hf_mem i, fun hv ↦ ?_⟩
    have hpI : part v ∈ I := himgI ▸ mem_image_of_mem part hv
    refine ⟨⟨part v, hpI⟩, hinj (hf_mem ⟨part v, hpI⟩) hv (hf_part ⟨part v, hpI⟩)⟩

/-- **Total edge count for `partiteCompleteOn`**: `#(partiteCompleteOn q part).edges` equals the
`q`-th elementary symmetric sum of the part sizes. -/
theorem card_edges_partiteCompleteOn {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (q : ℕ) (part : V → ι) :
    #(partiteCompleteOn q part).edges =
      ∑ I ∈ (univ : Finset ι).powersetCard q, ∏ i ∈ I, #(univ.filter fun v : V ↦ part v = i) := by
  simpa [induce_univ] using card_edges_induce_partiteCompleteOn q part univ

/-- **Total edge count for `partiteComplete`**: `#(partiteComplete q n).edges` equals
`∑ I ∈ univ.powersetCard q, ∏ i ∈ I, n i`. -/
theorem card_edges_partiteComplete {d : ℕ} (q : ℕ) (n : Fin d → ℕ) :
    #(partiteComplete q n).edges =
      ∑ I ∈ (univ : Finset (Fin d)).powersetCard q, ∏ i ∈ I, n i := by
  rw [partiteComplete_def, card_edges_partiteCompleteOn]
  refine sum_congr rfl fun I _ ↦ prod_congr rfl fun i _ ↦ ?_
  have hbij : #(univ.filter fun v : Σ j : Fin d, Fin (n j) ↦ v.1 = i) = Fintype.card (Fin (n i)) :=
    (card_bij (fun (j : Fin (n i)) _ ↦ (⟨i, j⟩ : Σ k : Fin d, Fin (n k)))
      (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      (fun v hv ↦ by
        rcases v with ⟨k, j⟩
        have hki : k = i := (mem_filter.mp hv).2
        subst hki
        exact ⟨j, mem_univ j, rfl⟩)).symm
  rw [hbij, Fintype.card_fin]

/-- **Total edge count for `equipartiteComplete`**: `#(equipartiteComplete q d n).edges` equals
`d.choose q * n ^ q`. -/
theorem card_edges_equipartiteComplete (q d n : ℕ) :
    #(equipartiteComplete q d n).edges = d.choose q * n ^ q := by
  rw [equipartiteComplete_def, card_edges_partiteCompleteOn]
  have hfiber : ∀ i : Fin d, #(univ.filter fun v : Fin n × Fin d ↦ v.2 = i) = n := fun i ↦ by
    have hbij : #(univ.filter fun v : Fin n × Fin d ↦ v.2 = i) = Fintype.card (Fin n) :=
      (card_bij (fun (x : Fin n) _ ↦ (x, i))
        (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        (fun v hv ↦ ⟨v.1, mem_univ _, Prod.ext rfl (mem_filter.mp hv).2.symm⟩)).symm
    rw [hbij, Fintype.card_fin]
  have hsum : ∑ I ∈ (univ : Finset (Fin d)).powersetCard q,
      ∏ i ∈ I, #(univ.filter fun v : Fin n × Fin d ↦ v.2 = i) =
      ∑ _I ∈ (univ : Finset (Fin d)).powersetCard q, n ^ q :=
    sum_congr rfl fun I hI ↦ by
      rw [prod_congr rfl fun i _ ↦ hfiber i, prod_const, (mem_powersetCard.mp hI).2]
  rw [hsum, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- When `q = d`, `partiteComplete d n` coincides with `completeMultipartite n`. -/
theorem partiteComplete_eq_completeMultipartite {d : ℕ} (n : Fin d → ℕ) :
    partiteComplete d n = completeMultipartite n := by
  ext e
  rw [mem_edges_partiteComplete_iff_injOn, mem_completeMultipartite_edges_iff]
  constructor
  · rintro ⟨hcard, hinj⟩
    have himg : e.image Sigma.fst = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_image_of_injOn hinj, hcard, Fintype.card_fin]
    have hex : ∀ i : Fin d, ∃ j : Fin (n i), (⟨i, j⟩ : Σ k, Fin (n k)) ∈ e := fun i ↦ by
      have hi : i ∈ e.image Sigma.fst := himg.symm ▸ mem_univ i
      rcases mem_image.mp hi with ⟨⟨k, j⟩, hkj, hki⟩
      dsimp only at hki
      subst hki
      exact ⟨j, hkj⟩
    classical
    refine ⟨fun i ↦ (hex i).choose, ?_⟩
    ext ⟨k, j⟩
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hex i).choose_spec, fun hmem ↦ ?_⟩
    refine ⟨k, hinj (hex k).choose_spec hmem rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective _ (fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1), card_fin]
    · intro u hu v hv hEq
      rcases mem_image.mp hu with ⟨i, _, rfl⟩
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      dsimp only at hEq
      subst hEq
      rfl

/-- Canonical isomorphism between `equipartiteComplete q d n` (on `Fin n × Fin d`) and
`partiteComplete q (fun _ : Fin d ↦ n)` (on `Σ _ : Fin d, Fin n`). -/
def equipartiteCompleteIsoPartiteComplete (q d n : ℕ) :
    (equipartiteComplete q d n).Iso (partiteComplete q (fun _ : Fin d ↦ n)) where
  toEquiv :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun p ↦ (p.2, p.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  mem_edges_iff e he := by
    rw [mem_edges_equipartiteComplete_iff_injOn, mem_edges_partiteComplete_iff_injOn]
    simp only [card_map, he, true_and]
    constructor
    · intro hinj u hu v hv hEq
      rcases mem_map.mp hu with ⟨a, ha, rfl⟩
      rcases mem_map.mp hv with ⟨b, hb, rfl⟩
      have hab : a = b := hinj ha hb hEq
      rw [hab]
    · intro hinj a ha b hb hEq
      have hmap := hinj (mem_map.mpr ⟨a, ha, rfl⟩) (mem_map.mpr ⟨b, hb, rfl⟩) hEq
      exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp hmap).2) (Sigma.mk.inj_iff.mp hmap).1

end PartiteComplete

/-! ### 2. Link Hypergraphs and Minimum Positive Codegree -/

section LinkAndCodegree

/-- The **link hypergraph** `L_H(v)` of a vertex `v` in a `(q + 1)`-uniform hypergraph `H`, as a
`q`-uniform hypergraph on `V` with edges `{e \ {v} | e ∈ H.edges, v ∈ e}`. -/
def linkHypergraph' {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) : UniformHypergraph q V where
  edges := (H.incEdges v).image (·.erase v)
  edge_card e he := by
    rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rcases mem_incEdges_iff.mp he₀ with ⟨he₀H, hv⟩
    rw [card_erase_of_mem hv, H.edge_card e₀ he₀H, Nat.add_sub_cancel]

/-- Definitional unfolding of `H.linkHypergraph v`. -/
lemma linkHypergraph_def {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    H.linkHypergraph' v =
      ⟨(H.incEdges v).image (·.erase v), fun e he ↦ by
        rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
        rcases mem_incEdges_iff.mp he₀ with ⟨he₀H, hv⟩
        rw [card_erase_of_mem hv, H.edge_card e₀ he₀H, Nat.add_sub_cancel]⟩ := by rfl

/-- The hyperedge finset of `H.linkHypergraph v`. -/
lemma edges_linkHypergraph {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    (H.linkHypergraph' v).edges = (H.incEdges v).image (·.erase v) := by rfl

/-- Membership characterization of `(H.linkHypergraph v).edges`: `e` is a link edge iff `v ∉ e`
and `insert v e ∈ H.edges`. -/
@[simp, grind =]
lemma mem_edges_linkHypergraph_iff' {q : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph (q + 1) V} {v : V} {e : Finset V} :
    e ∈ (H.linkHypergraph' v).edges ↔ v ∉ e ∧ insert v e ∈ H.edges := by
  rw [edges_linkHypergraph, mem_image]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    rcases mem_incEdges_iff.mp he₀ with ⟨he₀H, hv⟩
    exact ⟨notMem_erase v e₀, (insert_erase hv).symm ▸ he₀H⟩
  · rintro ⟨hv, hins⟩
    exact ⟨insert v e, mem_incEdges_iff.mpr ⟨hins, mem_insert_self v e⟩, erase_insert hv⟩

/-- The number of edges of `H.linkHypergraph v` equals the vertex degree `H.degree v`. -/
@[simp, grind =]
lemma card_edges_linkHypergraph' {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    #(H.linkHypergraph' v).edges = H.degree v := by
  rw [edges_linkHypergraph, degree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← insert_erase (mem_incEdges_iff.mp he₁).2, ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]

/-- The **reduced link hypergraph** of a vertex `v` in a `(q + 1)`-uniform hypergraph `H`, realized
as a `q`-uniform hypergraph on the reduced vertex subtype `{w : V // w ≠ v}`. -/
def linkHypergraphSubtype {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) : UniformHypergraph q {w : V // w ≠ v} where
  edges := (H.incEdges v).image fun e ↦ e.subtype fun w : V ↦ w ≠ v
  edge_card e he := by
    rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rcases mem_incEdges_iff.mp he₀ with ⟨he₀H, hv⟩
    have hfilt : e₀.filter (fun w : V ↦ w ≠ v) = e₀.erase v := by
      ext w; simp [mem_erase, and_comm]
    rw [card_subtype, hfilt, card_erase_of_mem hv, H.edge_card e₀ he₀H, Nat.add_sub_cancel]

/-- Definitional unfolding of `H.linkHypergraphSubtype v`. -/
lemma linkHypergraphSubtype_def {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    H.linkHypergraphSubtype v =
      ⟨(H.incEdges v).image fun e ↦ e.subtype fun w : V ↦ w ≠ v, fun e he ↦ by
        rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
        rcases mem_incEdges_iff.mp he₀ with ⟨he₀H, hv⟩
        have hfilt : e₀.filter (fun w : V ↦ w ≠ v) = e₀.erase v := by
          ext w; simp [mem_erase, and_comm]
        rw [card_subtype, hfilt, card_erase_of_mem hv, H.edge_card e₀ he₀H, Nat.add_sub_cancel]⟩ :=
  by rfl

/-- Membership characterization of `(H.linkHypergraphSubtype v).edges`. -/
@[simp, grind =]
lemma mem_edges_linkHypergraphSubtype_iff {q : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph (q + 1) V} {v : V} {e : Finset {w : V // w ≠ v}} :
    e ∈ (H.linkHypergraphSubtype v).edges ↔
      insert v (e.map (Function.Embedding.subtype _)) ∈ H.edges := by
  rw [linkHypergraphSubtype_def, mem_image]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    rcases mem_incEdges_iff.mp he₀ with ⟨he₀H, hv⟩
    have hmap : (e₀.subtype fun w : V ↦ w ≠ v).map (Function.Embedding.subtype _) = e₀.erase v := by
      ext w
      simp [mem_erase, and_comm]
    rw [hmap, insert_erase hv]
    exact he₀H
  · intro hins
    refine ⟨insert v (e.map (Function.Embedding.subtype _)),
      mem_incEdges_iff.mpr ⟨hins, mem_insert_self v _⟩, ?_⟩
    ext ⟨w, hw⟩
    simp [hw]

/-- The number of edges of `H.linkHypergraphSubtype v` equals `H.degree v`. -/
@[simp, grind =]
lemma card_edges_linkHypergraphSubtype {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    #(H.linkHypergraphSubtype v).edges = H.degree v := by
  rw [← H.card_edges_linkHypergraph' v]
  refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro e he
    refine mem_edges_linkHypergraph_iff'.mpr ⟨?_, mem_edges_linkHypergraphSubtype_iff.mp he⟩
    intro hv
    rcases mem_map.mp hv with ⟨⟨w, hw⟩, _, hEq⟩
    exact hw hEq
  · intro e₁ _ e₂ _ hEq
    exact (Finset.mapEmbedding (Function.Embedding.subtype _)).injective hEq
  · intro f hf
    rcases mem_edges_linkHypergraph_iff'.mp hf with ⟨hv, hins⟩
    refine ⟨f.subtype fun w : V ↦ w ≠ v, mem_edges_linkHypergraphSubtype_iff.mpr ?_, ?_⟩
    · have hmap : (f.subtype fun w : V ↦ w ≠ v).map (Function.Embedding.subtype _) = f := by
        ext w
        simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hEq ↦ hv (hEq ▸ h), h⟩⟩
      rwa [hmap]
    · ext w
      simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hEq ↦ hv (hEq ▸ h), h⟩⟩

/-- `H.linkHypergraphSubtype v` has nonempty edge set iff `H.linkHypergraph v` does. -/
lemma linkHypergraphSubtype_edges_nonempty_iff {q : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph (q + 1) V} {v : V} :
    (H.linkHypergraphSubtype v).edges.Nonempty ↔ (H.linkHypergraph' v).edges.Nonempty := by
  rw [← card_pos, ← card_pos, card_edges_linkHypergraphSubtype, card_edges_linkHypergraph']

/-- For `v ∉ W`, the codegree of `W` in `H.linkHypergraph v` equals the codegree of `insert v W`
in `H`. -/
theorem codegree_linkHypergraph {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) {v : V} {W : Finset V} (hv : v ∉ W) :
    (H.linkHypergraph' v).codegree W = H.codegree (insert v W) := by
  rw [codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ insert v e) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heL, hWe⟩
    rcases mem_edges_linkHypergraph_iff'.mp heL with ⟨_, hins⟩
    exact mem_filter.mpr ⟨hins, insert_subset_insert v hWe⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have hv₁ : v ∉ e₁ := (mem_edges_linkHypergraph_iff'.mp (mem_filter.mp he₁).1).1
    have hv₂ : v ∉ e₂ := (mem_edges_linkHypergraph_iff'.mp (mem_filter.mp he₂).1).1
    have := congrArg (·.erase v) hEq
    rwa [erase_insert hv₁, erase_insert hv₂] at this
  · intro e₀ he₀
    rcases mem_filter.mp he₀ with ⟨he₀H, hsub⟩
    have hv_e₀ : v ∈ e₀ := hsub (mem_insert_self v W)
    have hW_e₀ : W ⊆ e₀.erase v := fun w hw ↦
      mem_erase.mpr ⟨fun hEq ↦ hv (hEq ▸ hw), hsub (mem_insert_of_mem hw)⟩
    refine ⟨e₀.erase v, mem_filter.mpr ⟨mem_edges_linkHypergraph_iff'.mpr
      ⟨notMem_erase v e₀, (insert_erase hv_e₀).symm ▸ he₀H⟩, hW_e₀⟩, insert_erase hv_e₀⟩

/-- If `v ∈ W`, then `W` has codegree `0` in `H.linkHypergraph v`. -/
lemma codegree_linkHypergraph_of_mem {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) {v : V} {W : Finset V} (hv : v ∈ W) :
    (H.linkHypergraph' v).codegree W = 0 := by
  rw [codegree_def, card_eq_zero, filter_eq_empty_iff]
  intro e he hsub
  exact (mem_edges_linkHypergraph_iff'.mp he).1 (hsub hv)

/-- Codegree reduction for `linkHypergraphSubtype`: the codegree of `W` in
`H.linkHypergraphSubtype v` equals the codegree of `insert v (W.map subtype)` in `H`. -/
theorem codegree_linkHypergraphSubtype {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) (W : Finset {w : V // w ≠ v}) :
    (H.linkHypergraphSubtype v).codegree W =
      H.codegree (insert v (W.map (Function.Embedding.subtype _))) := by
  have hvnot : v ∉ W.map (Function.Embedding.subtype _) := by
    intro hv
    rcases mem_map.mp hv with ⟨⟨w, hw⟩, _, hEq⟩
    exact hw hEq
  rw [← H.codegree_linkHypergraph hvnot, codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heL, hWe⟩
    refine mem_filter.mpr ⟨mem_edges_linkHypergraph_iff'.mpr ⟨?_,
      mem_edges_linkHypergraphSubtype_iff.mp heL⟩, map_subset_map.mpr hWe⟩
    intro hv
    rcases mem_map.mp hv with ⟨⟨w, hw⟩, _, hEq⟩
    exact hw hEq
  · intro e₁ _ e₂ _ hEq
    exact (Finset.mapEmbedding (Function.Embedding.subtype _)).injective hEq
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfL, hWf⟩
    rcases mem_edges_linkHypergraph_iff'.mp hfL with ⟨hvf, hins⟩
    have hmap : (f.subtype fun w : V ↦ w ≠ v).map (Function.Embedding.subtype _) = f := by
      ext w
      simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hEq ↦ hvf (hEq ▸ h), h⟩⟩
    refine ⟨f.subtype fun w : V ↦ w ≠ v, mem_filter.mpr ⟨mem_edges_linkHypergraphSubtype_iff.mpr
      (hmap.symm ▸ hins), fun x hx ↦ mem_subtype.mpr (hWf (mem_map.mpr ⟨x, hx, rfl⟩))⟩, hmap⟩

/-- The finite set of positive `(q - 1)`-codegrees of a `q`-uniform hypergraph `H` on a finite
vertex type `V`. -/
def posCodegreeSet {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) : Finset ℕ :=
  (((univ : Finset V).powersetCard (q - 1)).image H.codegree).filter (0 < ·)

/-- Definitional unfolding of `H.posCodegreeSet`. -/
lemma posCodegreeSet_def {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) :
    H.posCodegreeSet =
      (((univ : Finset V).powersetCard (q - 1)).image H.codegree).filter (0 < ·) := by rfl

/-- Membership characterization of `H.posCodegreeSet`. -/
@[simp, grind =]
lemma mem_posCodegreeSet_iff {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph q V} {m : ℕ} :
    m ∈ H.posCodegreeSet ↔ 0 < m ∧ ∃ W : Finset V, #W = q - 1 ∧ H.codegree W = m := by
  rw [posCodegreeSet_def, mem_filter, mem_image, and_comm]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_powersetCard, subset_univ, true_and]

/-- When `1 ≤ q` and `H.edges` is nonempty, `H.posCodegreeSet` is nonempty. -/
lemma posCodegreeSet_nonempty {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph q V} (hq : 1 ≤ q) (hH : H.edges.Nonempty) :
    H.posCodegreeSet.Nonempty := by
  rcases hH with ⟨e, he⟩
  have hene : e.Nonempty := card_pos.mp (by rw [H.edge_card e he]; omega)
  rcases hene with ⟨x, hx⟩
  refine ⟨H.codegree (e.erase x), mem_posCodegreeSet_iff.mpr ⟨?_, e.erase x, ?_, rfl⟩⟩
  · rw [codegree_def, card_pos]
    exact ⟨e, mem_filter.mpr ⟨he, erase_subset x e⟩⟩
  · rw [card_erase_of_mem hx, H.edge_card e he]

/-- When `H.posCodegreeSet` is nonempty, `H.minPosCodegree` equals `H.posCodegreeSet.min'`. -/
lemma minPosCodegree_eq_min'_posCodegreeSet {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph q V} (hne : H.posCodegreeSet.Nonempty) :
    H.minPosCodegree = H.posCodegreeSet.min' hne := by
  refine le_antisymm ?_ ?_
  · rcases mem_posCodegreeSet_iff.mp (min'_mem _ hne) with ⟨hpos, W, hW, hEq⟩
    rw [← hEq]
    exact minPosCodegree_le_codegree hW (Nat.succ_le_of_lt (hEq.symm ▸ hpos))
  · rcases hne with ⟨m, hm⟩
    rcases mem_posCodegreeSet_iff.mp hm with ⟨hpos, W, -, rfl⟩
    have hHne : H.edges.Nonempty := by
      rw [codegree_def, card_pos] at hpos
      rcases hpos with ⟨e, he⟩
      exact ⟨e, (mem_filter.mp he).1⟩
    rcases exists_codegree_eq_minPosCodegree hHne with ⟨S, hS, hSpos, hSEq⟩
    exact min'_le _ H.minPosCodegree (mem_posCodegreeSet_iff.mpr
      ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (hSEq ▸ hSpos), S, hS, hSEq⟩)

/-- For a `2`-uniform hypergraph with nonempty edge set, there exists a vertex `v` whose degree
equals `H.minPosCodegree`. -/
theorem exists_degree_eq_minPosCodegree_two {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 2 V} (hH : H.edges.Nonempty) :
    ∃ v : V, H.degree v = H.minPosCodegree := by
  rcases exists_codegree_eq_minPosCodegree hH with ⟨W, hW, _, hEq⟩
  rcases card_eq_one.mp hW with ⟨v, rfl⟩
  exact ⟨v, by rwa [← codegree_singleton]⟩

/-- The reduced link hypergraph `H.linkHypergraphSubtype v` and ambient link hypergraph
`H.linkHypergraph v` have identical positive codegree sets. -/
lemma posCodegreeSet_linkHypergraphSubtype_eq {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    (H.linkHypergraphSubtype v).posCodegreeSet = (H.linkHypergraph' v).posCodegreeSet := by
  ext m
  simp only [mem_posCodegreeSet_iff]
  refine and_congr_right fun hm ↦ ⟨?_, ?_⟩
  · rintro ⟨W, hWcard, hWcod⟩
    have hvnot : v ∉ W.map (Function.Embedding.subtype _) := by
      intro hv
      rcases mem_map.mp hv with ⟨⟨w, hw⟩, _, hEq⟩
      exact hw hEq
    refine ⟨W.map (Function.Embedding.subtype _), by simpa using hWcard, ?_⟩
    rw [H.codegree_linkHypergraph hvnot, ← H.codegree_linkHypergraphSubtype v W]
    exact hWcod
  · rintro ⟨W, hWcard, hWcod⟩
    have hvnot : v ∉ W := fun hv ↦ by
      rw [H.codegree_linkHypergraph_of_mem hv] at hWcod
      omega
    let W' : Finset {w : V // w ≠ v} := W.subtype fun w : V ↦ w ≠ v
    have hmap : W'.map (Function.Embedding.subtype _) = W := by
      ext w
      simp only [W', mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hEq ↦ hvnot (hEq ▸ h), h⟩⟩
    refine ⟨W', by rw [← card_map (Function.Embedding.subtype _), hmap]; exact hWcard, ?_⟩
    rw [H.codegree_linkHypergraphSubtype v W', hmap, ← H.codegree_linkHypergraph hvnot]
    exact hWcod

/-- The reduced link hypergraph `H.linkHypergraphSubtype v` has the same minimum positive codegree
as `H.linkHypergraph v`. -/
@[simp, grind =]
lemma minPosCodegree_linkHypergraphSubtype_eq {q : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph (q + 1) V) (v : V) :
    (H.linkHypergraphSubtype v).minPosCodegree = (H.linkHypergraph' v).minPosCodegree := by
  by_cases hne : (H.linkHypergraph' v).edges.Nonempty
  · have hneS : (H.linkHypergraphSubtype v).edges.Nonempty :=
      linkHypergraphSubtype_edges_nonempty_iff.mpr hne
    refine le_antisymm ?_ ?_
    · rcases exists_codegree_eq_minPosCodegree hne with ⟨W, hWcard, hWpos, hWcod⟩
      have hvnot : v ∉ W := fun hv ↦ by
        rw [H.codegree_linkHypergraph_of_mem hv] at hWpos
        omega
      let W' : Finset {w : V // w ≠ v} := W.subtype fun w : V ↦ w ≠ v
      have hmap : W'.map (Function.Embedding.subtype _) = W := by
        ext w
        simp only [W', mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hEq ↦ hvnot (hEq ▸ h), h⟩⟩
      have hW'card : #W' = q - 1 := by
        rw [← card_map (Function.Embedding.subtype _), hmap, hWcard]
      have hW'cod : (H.linkHypergraphSubtype v).codegree W' = (H.linkHypergraph' v).codegree W := by
        rw [H.codegree_linkHypergraphSubtype v W', hmap, ← H.codegree_linkHypergraph hvnot]
      rw [← hWcod, ← hW'cod]
      exact minPosCodegree_le_codegree hW'card (hW'cod ▸ hWpos)
    · rcases exists_codegree_eq_minPosCodegree hneS with ⟨W', hW'card, hW'pos, hW'cod⟩
      have hvnot : v ∉ W'.map (Function.Embedding.subtype _) := by
        intro hv
        rcases mem_map.mp hv with ⟨⟨w, hw⟩, _, hEq⟩
        exact hw hEq
      have hWcard : #(W'.map (Function.Embedding.subtype _)) = q - 1 := by
        simpa using hW'card
      have hWcod : (H.linkHypergraph' v).codegree (W'.map (Function.Embedding.subtype _)) =
          (H.linkHypergraphSubtype v).codegree W' := by
        rw [H.codegree_linkHypergraph hvnot, ← H.codegree_linkHypergraphSubtype v W']
      rw [← hW'cod, ← hWcod]
      exact minPosCodegree_le_codegree hWcard (hWcod ▸ hW'pos)
  · have hemp : (H.linkHypergraph' v).edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hempS : (H.linkHypergraphSubtype v).edges = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (by rwa [linkHypergraphSubtype_edges_nonempty_iff])
    rw [minPosCodegree_eq_zero_iff.mpr hempS, minPosCodegree_eq_zero_iff.mpr hemp]

/-- **Link monotonicity of minimum positive codegree**: for `1 ≤ q` and any vertex `v` whose link
is nonempty, `H.minPosCodegree ≤ (H.linkHypergraph v).minPosCodegree`. -/
theorem minPosCodegree_le_minPosCodegree_linkHypergraph {q : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph (q + 1) V} {v : V} (hq : 1 ≤ q)
    (hL : (H.linkHypergraph' v).edges.Nonempty) :
    H.minPosCodegree ≤ (H.linkHypergraph' v).minPosCodegree := by
  rcases exists_codegree_eq_minPosCodegree hL with ⟨W, hWcard, hpos, hWcod⟩
  have hvnot : v ∉ W := fun hv ↦ by
    rw [H.codegree_linkHypergraph_of_mem hv] at hpos
    omega
  rw [← hWcod, H.codegree_linkHypergraph hvnot]
  refine minPosCodegree_le_codegree ?_ (by rwa [← H.codegree_linkHypergraph hvnot])
  rw [card_insert_of_notMem hvnot, hWcard, Nat.sub_add_cancel hq, Nat.add_sub_cancel]

/-- **Link attainment of minimum positive codegree**: for `1 ≤ q` and nonempty `H.edges`, some
vertex `v : V` has nonempty link hypergraph attaining
`(H.linkHypergraph v).minPosCodegree = H.minPosCodegree`. -/
theorem exists_minPosCodegree_linkHypergraph_eq {q : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph (q + 1) V} (hq : 1 ≤ q) (hH : H.edges.Nonempty) :
    ∃ v : V, (H.linkHypergraph' v).edges.Nonempty ∧
      (H.linkHypergraph' v).minPosCodegree = H.minPosCodegree := by
  rcases exists_codegree_eq_minPosCodegree hH with ⟨W, hWcard, hWpos, hWcod⟩
  have hWne : W.Nonempty := card_pos.mp (by omega)
  rcases hWne with ⟨v, hv⟩
  have hcod : (H.linkHypergraph' v).codegree (W.erase v) = H.minPosCodegree := by
    rw [H.codegree_linkHypergraph (notMem_erase v W), insert_erase hv, hWcod]
  have hLpos : 1 ≤ (H.linkHypergraph' v).codegree (W.erase v) := by
    rw [hcod]; exact minPosCodegree_pos_iff.mpr hH
  have hLne : (H.linkHypergraph' v).edges.Nonempty := by
    rw [codegree_def, Nat.succ_le_iff, card_pos] at hLpos
    rcases hLpos with ⟨e, he⟩
    exact ⟨e, (mem_filter.mp he).1⟩
  refine ⟨v, hLne, le_antisymm ?_ (minPosCodegree_le_minPosCodegree_linkHypergraph hq hLne)⟩
  rw [← hcod]
  refine minPosCodegree_le_codegree ?_ hLpos
  rw [card_erase_of_mem hv, hWcard, Nat.add_sub_cancel]

/-- Subtype link monotonicity of minimum positive codegree. -/
theorem minPosCodegree_le_minPosCodegree_linkHypergraphSubtype {q : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph (q + 1) V} {v : V} (hq : 1 ≤ q)
    (hL : (H.linkHypergraphSubtype v).edges.Nonempty) :
    H.minPosCodegree ≤ (H.linkHypergraphSubtype v).minPosCodegree := by
  rw [minPosCodegree_linkHypergraphSubtype_eq]
  exact minPosCodegree_le_minPosCodegree_linkHypergraph hq
    (linkHypergraphSubtype_edges_nonempty_iff.mp hL)

/-- Subtype link attainment of minimum positive codegree. -/
theorem exists_minPosCodegree_linkHypergraphSubtype_eq {q : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph (q + 1) V} (hq : 1 ≤ q) (hH : H.edges.Nonempty) :
    ∃ v : V, (H.linkHypergraphSubtype v).edges.Nonempty ∧
      (H.linkHypergraphSubtype v).minPosCodegree = H.minPosCodegree := by
  rcases exists_minPosCodegree_linkHypergraph_eq hq hH with ⟨v, hL, hEq⟩
  exact ⟨v, linkHypergraphSubtype_edges_nonempty_iff.mpr hL,
    (minPosCodegree_linkHypergraphSubtype_eq H v).trans hEq⟩

/-- Helper computing the `(d - 1)`-codegree of a rainbow subset `W` missing part `i₀` in
`partiteComplete d r`. -/
private lemma codegree_partiteComplete_of_notMem_image {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℕ)
    {W : Finset (Σ i : Fin d, Fin (r i))} (hWcard : #W = d - 1)
    (hWinj : Set.InjOn Sigma.fst (W : Set (Σ i, Fin (r i))))
    {i₀ : Fin d} (hi₀_not : i₀ ∉ W.image Sigma.fst)
    (hi₀_unique : ∀ k : Fin d, k ∉ W.image Sigma.fst → k = i₀) :
    (partiteComplete d r).codegree W = r i₀ := by
  rw [codegree_def, ← Fintype.card_fin (r i₀)]
  refine (card_bij (fun (j : Fin (r i₀)) _ ↦ insert (⟨i₀, j⟩ : Σ k, Fin (r k)) W)
    (fun j _ ↦ by
      have hnot : (⟨i₀, j⟩ : Σ k, Fin (r k)) ∉ W := fun hmem ↦
        hi₀_not (mem_image.mpr ⟨⟨i₀, j⟩, hmem, rfl⟩)
      refine mem_filter.mpr ⟨mem_edges_partiteComplete_iff_injOn.mpr ⟨?_, ?_⟩, subset_insert _ _⟩
      · rw [card_insert_of_notMem hnot, hWcard, Nat.sub_add_cancel hd]
      · intro u hu v hv hEq
        rcases mem_insert.mp hu with rfl | huW <;> rcases mem_insert.mp hv with rfl | hvW
        · rfl
        · exact absurd (mem_image.mpr ⟨v, hvW, hEq.symm⟩) hi₀_not
        · exact absurd (mem_image.mpr ⟨u, huW, hEq⟩) hi₀_not
        · exact hWinj huW hvW hEq)
    (fun j₁ _ j₂ _ hEq ↦ by
      have hnot₁ : (⟨i₀, j₁⟩ : Σ k, Fin (r k)) ∉ W := fun hmem ↦
        hi₀_not (mem_image.mpr ⟨⟨i₀, j₁⟩, hmem, rfl⟩)
      have hmem : (⟨i₀, j₁⟩ : Σ k, Fin (r k)) ∈ insert (⟨i₀, j₂⟩ : Σ k, Fin (r k)) W := by
        rw [← hEq]; exact mem_insert_self _ _
      rcases mem_insert.mp hmem with h | h
      · exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · exact absurd h hnot₁)
    (fun e he ↦ by
      rcases mem_filter.mp he with ⟨heP, hWe⟩
      rcases mem_edges_partiteComplete_iff_injOn.mp heP with ⟨hecard, heinj⟩
      have hcard_sdiff : #(e \ W) = 1 := by
        rw [card_sdiff_of_subset hWe, hecard, hWcard]; omega
      rcases card_eq_one.mp hcard_sdiff with ⟨⟨k, j⟩, hkj⟩
      have hmem_sdiff : (⟨k, j⟩ : Σ l, Fin (r l)) ∈ e \ W := hkj.symm ▸ mem_singleton_self _
      rcases mem_sdiff.mp hmem_sdiff with ⟨hkj_e, hkj_notW⟩
      have hk_not : k ∉ W.image Sigma.fst := fun hk ↦ by
        rcases mem_image.mp hk with ⟨w, hwW, hwk⟩
        exact hkj_notW (heinj hkj_e (hWe hwW) hwk.symm ▸ hwW)
      have hk_eq : k = i₀ := hi₀_unique k hk_not
      subst hk_eq
      refine ⟨j, mem_univ j, ?_⟩
      have hunion : (e \ W) ∪ W = e := sdiff_union_of_subset hWe
      rwa [hkj, singleton_union] at hunion)).symm

/-- The positive `(d - 1)`-codegree set of the complete `d`-partite `d`-graph `partiteComplete d r`
(with `1 ≤ d` and `∀ i, 1 ≤ r i`) is the image `univ.image r` of the part sizes. -/
theorem posCodegreeSet_partiteComplete {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℕ)
    (hr : ∀ i, 1 ≤ r i) :
    (partiteComplete d r).posCodegreeSet = univ.image r := by
  ext m
  rw [mem_posCodegreeSet_iff, mem_image]
  constructor
  · rintro ⟨hm, W, hWcard, hWcod⟩
    have hWpos : 0 < (partiteComplete d r).codegree W := hWcod.symm ▸ hm
    rw [codegree_def, card_pos] at hWpos
    rcases hWpos with ⟨e₀, he₀⟩
    rcases mem_filter.mp he₀ with ⟨he₀P, hWe₀⟩
    have hWinj : Set.InjOn Sigma.fst (W : Set (Σ i, Fin (r i))) :=
      (mem_edges_partiteComplete_iff_injOn.mp he₀P).2.mono hWe₀
    have hcard_compl : #(univ \ W.image Sigma.fst) = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_image_of_injOn hWinj, hWcard]
      omega
    rcases card_eq_one.mp hcard_compl with ⟨i₀, hi₀⟩
    have hi₀_not : i₀ ∉ W.image Sigma.fst :=
      (mem_sdiff.mp (hi₀.symm ▸ mem_singleton_self i₀)).2
    have hcod_eq := codegree_partiteComplete_of_notMem_image hd r hWcard hWinj hi₀_not
      fun k hk ↦ mem_singleton.mp (hi₀ ▸ mem_sdiff.mpr ⟨mem_univ k, hk⟩)
    exact ⟨i₀, mem_univ i₀, hcod_eq.symm.trans hWcod⟩
  · rintro ⟨i₀, -, rfl⟩
    let W : Finset (Σ i : Fin d, Fin (r i)) :=
      (univ.erase i₀).image fun i ↦ ⟨i, ⟨0, hr i⟩⟩
    have hWcard : #W = d - 1 := by
      rw [card_image_of_injective _ (fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1),
        card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have hWimg : W.image Sigma.fst = univ.erase i₀ := by ext k; simp [W]
    have hi₀_not : i₀ ∉ W.image Sigma.fst := hWimg ▸ notMem_erase i₀ univ
    have hWinj : Set.InjOn Sigma.fst (W : Set (Σ i, Fin (r i))) := fun u hu v hv hEq ↦ by
      rcases mem_image.mp hu with ⟨i, _, rfl⟩
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      dsimp only at hEq; subst hEq; rfl
    refine ⟨hr i₀, W, hWcard, codegree_partiteComplete_of_notMem_image hd r hWcard hWinj hi₀_not
      fun k hk ↦ by by_contra hne; exact hk (hWimg.symm ▸ mem_erase.mpr ⟨hne, mem_univ k⟩)⟩

/-- **Exact minimum positive codegree of complete `d`-partite `d`-graphs**: for `[NeZero d]` and
positive part sizes `r : Fin d → ℕ`, `(partiteComplete d r).minPosCodegree` equals the minimum
part size `(univ.image r).min' (univ_nonempty.image r)`. -/
theorem minPosCodegree_partiteComplete {d : ℕ} [NeZero d] (r : Fin d → ℕ) (hr : ∀ i, 1 ≤ r i) :
    (partiteComplete d r).minPosCodegree = (univ.image r).min' (univ_nonempty.image r) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hne : (partiteComplete d r).posCodegreeSet.Nonempty := by
    rw [posCodegreeSet_partiteComplete hd r hr]
    exact univ_nonempty.image r
  rw [minPosCodegree_eq_min'_posCodegreeSet hne]
  simp only [posCodegreeSet_partiteComplete hd r hr]

/-- When `r 0 ≤ r i` for all `i : Fin d` (`[NeZero d]`, `∀ i, 1 ≤ r i`), the minimum positive
codegree of `partiteComplete d r` equals `r 0`. -/
theorem minPosCodegree_partiteComplete_of_min_zero {d : ℕ} [NeZero d] (r : Fin d → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hmin : ∀ i : Fin d, r 0 ≤ r i) :
    (partiteComplete d r).minPosCodegree = r 0 := by
  rw [minPosCodegree_partiteComplete r hr]
  refine le_antisymm (min'_le _ _ (mem_image_of_mem r (mem_univ 0))) ?_
  refine le_min' _ _ _ fun m hm ↦ ?_
  rcases mem_image.mp hm with ⟨i, -, rfl⟩
  exact hmin i

end LinkAndCodegree

/-! ### 3. Tensor Product of `q`-Uniform Hypergraphs -/

section TensorProd

/-- The **tensor product** `G × J` of two `q`-uniform hypergraphs `G` (on `U`) and `J` (on `V`):
a `q`-subset `e ⊆ U × V` is an edge iff its first projection `e.image Prod.fst` is an edge of `G`
and its second projection `e.image Prod.snd` is an edge of `J`. -/
def tensorProd {q : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : UniformHypergraph q U) (J : UniformHypergraph q V) : UniformHypergraph q (U × V) where
  edges := G.edges.biUnion fun e₁ ↦ J.edges.biUnion fun e₂ ↦
    ((e₁ ×ˢ e₂).powersetCard q).filter fun e ↦ e.image Prod.fst = e₁ ∧ e.image Prod.snd = e₂
  edge_card e he := by
    rcases mem_biUnion.mp he with ⟨_, _, he⟩
    rcases mem_biUnion.mp he with ⟨_, _, he⟩
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `G.tensorProd J`. -/
lemma tensorProd_def {q : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : UniformHypergraph q U) (J : UniformHypergraph q V) :
    G.tensorProd J =
      ⟨G.edges.biUnion fun e₁ ↦ J.edges.biUnion fun e₂ ↦
          ((e₁ ×ˢ e₂).powersetCard q).filter fun e ↦ e.image Prod.fst = e₁ ∧ e.image Prod.snd = e₂,
        fun e he ↦ by
          rcases mem_biUnion.mp he with ⟨_, _, he⟩
          rcases mem_biUnion.mp he with ⟨_, _, he⟩
          exact (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization of `(G.tensorProd J).edges`. -/
@[simp, grind =]
lemma mem_edges_tensorProd_iff {q : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {G : UniformHypergraph q U} {J : UniformHypergraph q V} {e : Finset (U × V)} :
    e ∈ (G.tensorProd J).edges ↔
      #e = q ∧ e.image Prod.fst ∈ G.edges ∧ e.image Prod.snd ∈ J.edges := by
  rw [tensorProd_def]
  simp only [mem_biUnion, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨e₁, he₁, e₂, he₂, ⟨_, hcard⟩, rfl, rfl⟩
    exact ⟨hcard, he₁, he₂⟩
  · rintro ⟨hcard, hfst, hsnd⟩
    refine ⟨e.image Prod.fst, hfst, e.image Prod.snd, hsnd, ⟨?_, hcard⟩, rfl, rfl⟩
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩

/-- The number of `q`-subsets of `e₁ ×ˢ e₂` projecting onto both `e₁` and `e₂` (each of size `q`)
equals `q.factorial`. -/
private lemma card_filter_prod_powersetCard_eq_factorial {q : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] {e₁ : Finset U} {e₂ : Finset V}
    (h₁ : #e₁ = q) (h₂ : #e₂ = q) :
    #(((e₁ ×ˢ e₂).powersetCard q).filter fun e ↦ e.image Prod.fst = e₁ ∧ e.image Prod.snd = e₂) =
      q.factorial := by
  have hcard_equiv : Fintype.card (e₁ ≃ e₂) = q.factorial := by
    let α : e₁ ≃ Fin q := e₁.equivFinOfCardEq h₁
    let β : e₂ ≃ Fin q := e₂.equivFinOfCardEq h₂
    have heq : (e₁ ≃ e₂) ≃ Equiv.Perm (Fin q) :=
      { toFun := fun φ ↦ α.symm.trans (φ.trans β)
        invFun := fun π ↦ α.trans (π.trans β.symm)
        left_inv := fun φ ↦ by ext x; simp
        right_inv := fun π ↦ by ext i; simp }
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_equiv]
  refine (card_bij (fun (φ : e₁ ≃ e₂) _ ↦ (univ : Finset e₁).image fun x ↦ (x.val, (φ x).val))
    ?_ ?_ ?_).symm
  · intro φ _
    have hinj : Function.Injective (fun x : e₁ ↦ (x.val, (φ x).val)) := fun x y h ↦
      Subtype.ext (Prod.mk.inj h).1
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      rcases mem_image.mp hp with ⟨x, _, rfl⟩
      exact mem_product.mpr ⟨x.property, (φ x).property⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, h₁]
    · ext u
      simp only [image_image, mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩
    · ext v
      simp only [image_image, mem_image, mem_univ, true_and, Function.comp_apply]
      refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (φ x).property, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, ?_⟩⟩
      simp
  · intro φ₁ _ φ₂ _ hEq
    ext x
    have hmem : (x.val, (φ₁ x).val) ∈ (univ : Finset e₁).image fun y ↦ (y.val, (φ₂ y).val) := by
      rw [← hEq]; exact mem_image_of_mem _ (mem_univ x)
    rcases mem_image.mp hmem with ⟨y, _, hy⟩
    have hxy : y = x := Subtype.ext (Prod.mk.inj hy).1
    subst hxy
    exact (Prod.mk.inj hy).2.symm
  · intro e he
    rcases mem_filter.mp he with ⟨hpow, hfst, hsnd⟩
    have hcard : #e = q := (mem_powersetCard.mp hpow).2
    have hfst_inj : Set.InjOn Prod.fst (e : Set (U × V)) :=
      injOn_of_card_image_eq (by rw [hfst, h₁, hcard])
    have hsnd_inj : Set.InjOn Prod.snd (e : Set (U × V)) :=
      injOn_of_card_image_eq (by rw [hsnd, h₂, hcard])
    have hex₁ : ∀ x : e₁, ∃ y : e₂, (x.val, y.val) ∈ e := fun x ↦ by
      have hx : x.val ∈ e.image Prod.fst := hfst.symm ▸ x.property
      rcases mem_image.mp hx with ⟨⟨u, v⟩, hp, hpx⟩
      dsimp only at hpx
      subst hpx
      have hp₂ : v ∈ e₂ := hsnd ▸ mem_image_of_mem Prod.snd hp
      exact ⟨⟨v, hp₂⟩, hp⟩
    have hex₂ : ∀ y : e₂, ∃ x : e₁, (x.val, y.val) ∈ e := fun y ↦ by
      have hy : y.val ∈ e.image Prod.snd := hsnd.symm ▸ y.property
      rcases mem_image.mp hy with ⟨⟨u, v⟩, hp, hpy⟩
      dsimp only at hpy
      subst hpy
      have hp₁ : u ∈ e₁ := hfst ▸ mem_image_of_mem Prod.fst hp
      exact ⟨⟨u, hp₁⟩, hp⟩
    classical
    let φ : e₁ ≃ e₂ :=
      { toFun := fun x ↦ (hex₁ x).choose
        invFun := fun y ↦ (hex₂ y).choose
        left_inv := fun x ↦ Subtype.ext <|
          (Prod.mk.inj (hsnd_inj (hex₂ (hex₁ x).choose).choose_spec (hex₁ x).choose_spec rfl)).1
        right_inv := fun y ↦ Subtype.ext <|
          (Prod.mk.inj (hfst_inj (hex₁ (hex₂ y).choose).choose_spec (hex₂ y).choose_spec rfl)).2 }
    refine ⟨φ, mem_univ φ, ?_⟩
    ext ⟨u, v⟩
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      have hxu : x.val = u := (Prod.mk.inj hx).1
      have hxv : (φ x).val = v := (Prod.mk.inj hx).2
      rw [← hxu, ← hxv]
      exact (hex₁ x).choose_spec
    · intro huv
      have hu : u ∈ e₁ := hfst ▸ mem_image_of_mem Prod.fst huv
      refine ⟨⟨u, hu⟩, Prod.ext rfl ?_⟩
      exact (Prod.mk.inj (hfst_inj (hex₁ ⟨u, hu⟩).choose_spec huv rfl)).2

/-- **Exact edge count of tensor product**:
`#(G.tensorProd J).edges = q.factorial * #G.edges * #J.edges`. -/
theorem card_edges_tensorProd {q : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : UniformHypergraph q U) (J : UniformHypergraph q V) :
    #(G.tensorProd J).edges = q.factorial * #G.edges * #J.edges := by
  rw [tensorProd_def]
  rw [card_biUnion]
  · have hinner : ∀ e₁ ∈ G.edges,
        #(J.edges.biUnion fun e₂ ↦ ((e₁ ×ˢ e₂).powersetCard q).filter
            fun e ↦ e.image Prod.fst = e₁ ∧ e.image Prod.snd = e₂) =
          #J.edges * q.factorial := by
      intro e₁ he₁
      rw [card_biUnion]
      · rw [sum_congr rfl fun e₂ he₂ ↦
          card_filter_prod_powersetCard_eq_factorial (G.edge_card e₁ he₁) (J.edge_card e₂ he₂),
          sum_const, smul_eq_mul]
      · intro e₂ _ e₂' _ hne
        refine disjoint_left.mpr fun e he he' ↦ hne ?_
        rw [← (mem_filter.mp he).2.2, (mem_filter.mp he').2.2]
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
    ring
  · intro e₁ _ e₁' _ hne
    refine disjoint_left.mpr fun e he he' ↦ hne ?_
    rcases mem_biUnion.mp he with ⟨_, _, he⟩
    rcases mem_biUnion.mp he' with ⟨_, _, he'⟩
    rw [← (mem_filter.mp he).2.1, (mem_filter.mp he').2.1]

/-- Monotonicity of `tensorProd` with respect to hyperedge inclusion in both factors. -/
theorem edges_tensorProd_mono {q : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {G₁ G₂ : UniformHypergraph q U} {J₁ J₂ : UniformHypergraph q V}
    (hG : G₁.edges ⊆ G₂.edges) (hJ : J₁.edges ⊆ J₂.edges) :
    (G₁.tensorProd J₁).edges ⊆ (G₂.tensorProd J₂).edges := by
  intro e he
  rcases mem_edges_tensorProd_iff.mp he with ⟨hcard, hfst, hsnd⟩
  exact mem_edges_tensorProd_iff.mpr ⟨hcard, hG hfst, hJ hsnd⟩

/-- Every edge of `(complete q (Fin n)).tensorProd (complete q (Fin q))` is an edge of
`equipartiteComplete q q n`. -/
theorem tensorProd_complete_edges_subset_equipartiteComplete (q n : ℕ) :
    ((complete q (Fin n)).tensorProd (complete q (Fin q))).edges ⊆
      (equipartiteComplete q q n).edges := by
  intro e he
  rcases mem_edges_tensorProd_iff.mp he with ⟨hcard, _, hsnd⟩
  exact mem_edges_equipartiteComplete_iff_injOn.mpr
    ⟨hcard, injOn_of_card_image_eq ((mem_edges_complete.mp hsnd).trans hcard.symm)⟩

end TensorProd

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive and negative witnesses on `Fin 2`, `Fin 3`, and `Fin 4` for `equipartiteComplete`,
`partiteComplete`, `linkHypergraph`, `minPosCodegree`, and `tensorProd`. -/
theorem exists_multipartite_link_tensorProd_witnesses :
    ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) ∈ (equipartiteComplete 2 2 2).edges ∧
      ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) ∉ (equipartiteComplete 2 2 2).edges ∧
      ({1, 2} : Finset (Fin 3)) ∈ ((complete 3 (Fin 3)).linkHypergraph' 0).edges ∧
      ({0, 1} : Finset (Fin 3)) ∉ ((complete 3 (Fin 3)).linkHypergraph' 0).edges ∧
      (partiteComplete 2 (![2, 3] : Fin 2 → ℕ)).minPosCodegree = 2 ∧
      (complete 3 (Fin 4)).minPosCodegree = 2 ∧
      ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) ∈
        ((complete 2 (Fin 2)).tensorProd (complete 2 (Fin 2))).edges ∧
      ({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)) ∉
        ((complete 2 (Fin 2)).tensorProd (complete 2 (Fin 2))).edges ∧
      #((complete 2 (Fin 2)).tensorProd (complete 2 (Fin 2))).edges = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_edges_equipartiteComplete_iff]
    exact ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩
  · rw [mem_edges_equipartiteComplete_iff]
    rintro ⟨-, h⟩
    exact (by decide : ¬ #(({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)).filter
      fun v ↦ v.2 = (0 : Fin 2)) ≤ 1) (h 0)
  · rw [mem_edges_linkHypergraph_iff', mem_edges_complete]
    decide
  · rw [mem_edges_linkHypergraph_iff']
    rintro ⟨hnot, -⟩
    exact hnot (by decide)
  · exact minPosCodegree_partiteComplete_of_min_zero (![2, 3] : Fin 2 → ℕ)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
  · have hne : (complete 3 (Fin 4)).edges.Nonempty :=
      ⟨{0, 1, 2}, mem_edges_complete.mpr (by decide)⟩
    refine le_antisymm ?_ ?_
    · refine (minPosCodegree_le_codegree (S := {0, 1}) (by decide) ?_).trans ?_
      · rw [codegree_def, Nat.succ_le_iff, card_pos]
        exact ⟨{0, 1, 2}, mem_filter.mpr ⟨mem_edges_complete.mpr (by decide), by decide⟩⟩
      · exact (codegree_pair_le_choose (complete 3 (Fin 4)) (by omega)
          (by decide : (0 : Fin 4) ≠ 1)).trans (by decide)
    · refine (le_minPosCodegree_iff_of_nonempty hne).mpr fun W hW _ ↦ ?_
      have hcard_compl : #(univ \ W) = 2 := by
        rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
      rw [codegree_def]
      have hbij : #((complete 3 (Fin 4)).edges.filter (W ⊆ ·)) = #(univ \ W) :=
        (card_bij (fun x _ ↦ insert x W)
          (fun x hx ↦ mem_filter.mpr ⟨mem_edges_complete.mpr (by
            rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hW]), subset_insert x W⟩)
          (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
            have hmem : x₁ ∈ insert x₂ W := hEq ▸ mem_insert_self x₁ W
            rcases mem_insert.mp hmem with rfl | h
            · rfl
            · exact absurd h (mem_sdiff.mp hx₁).2)
          (fun e he ↦ by
            rcases mem_filter.mp he with ⟨heC, hWe⟩
            have h1 : #(e \ W) = 1 := by
              rw [card_sdiff_of_subset hWe, mem_edges_complete.mp heC, hW]
            rcases card_eq_one.mp h1 with ⟨x, hx⟩
            have hx_mem : x ∈ e \ W := hx.symm ▸ mem_singleton_self x
            refine ⟨x, mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx_mem).2⟩, ?_⟩
            have hunion : (e \ W) ∪ W = e := sdiff_union_of_subset hWe
            rwa [hx, singleton_union] at hunion)).symm
      rw [hbij, hcard_compl]
  · rw [mem_edges_tensorProd_iff, mem_edges_complete, mem_edges_complete]
    decide
  · rw [mem_edges_tensorProd_iff, mem_edges_complete]
    rintro ⟨-, hfst, -⟩
    exact (by decide : ¬ #(({(0, 0), (0, 1)} : Finset (Fin 2 × Fin 2)).image Prod.fst) = 2) hfst
  · rw [card_edges_tensorProd, card_edges_complete]
    decide

end Witnesses

end TauCeti.UniformHypergraph
