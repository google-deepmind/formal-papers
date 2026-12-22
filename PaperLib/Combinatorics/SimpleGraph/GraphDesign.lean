/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Graph Designs and Edge-Disjoint Subgraph Decompositions

Foundational definitions and structural lemmas for graph designs ($G$-designs) on simple graphs:
an indexed `G`-design `SimpleGraph.IsGraphDesign Γ G H` partitions the edge set of a host graph
`Γ` into pairwise edge-disjoint subgraphs isomorphic to a pattern graph `G`, and
`SimpleGraph.HasGraphDesign Γ G k` asserts the existence of a `k`-part `G`-design of `Γ`.

## Main declarations

* `SimpleGraph.IsGraphDesign`, `SimpleGraph.isGraphDesign_def`, `SimpleGraph.isGraphDesign_iff`:
  indexed `G`-design predicate on a family of subgraphs `H : ι → Γ.Subgraph`, requiring each
  part `H i` to be isomorphic to `G`, pairwise edge-disjoint, and collectively covering every edge
  of `Γ`.
* `SimpleGraph.IsGraphDesign.iso`, `SimpleGraph.IsGraphDesign.pairwise_disjoint`,
  `SimpleGraph.IsGraphDesign.exists_adj`, `SimpleGraph.IsGraphDesign.existsUnique_adj`,
  `SimpleGraph.IsGraphDesign.isSpanning_of_card_eq`,
  `SimpleGraph.IsGraphDesign.card_mul_edgeFinset_eq`: structural elimination lemmas, spanning
  criterion for equicardinal finite vertex sets, and edge-count divisibility.
* `SimpleGraph.IsGraphDesign.comp_equiv`, `SimpleGraph.IsGraphDesign.iso_left`,
  `SimpleGraph.IsGraphDesign.iso_right`: reindexing and graph-isomorphism transport.
* `SimpleGraph.HasGraphDesign`, `SimpleGraph.hasGraphDesign_def`, `SimpleGraph.hasGraphDesign_iff`,
  `SimpleGraph.HasGraphDesign.iso_left`, `SimpleGraph.HasGraphDesign.iso_right`,
  `SimpleGraph.HasGraphDesign.card_mul_edgeFinset_eq`, `SimpleGraph.HasGraphDesign.trans`,
  `SimpleGraph.HasGraphDesign.boxProd_of_spanning`, `SimpleGraph.HasGraphDesign.refl`,
  `SimpleGraph.hasGraphDesign_bot_zero`: existence predicate for `k`-part `G`-designs, isomorphism
  transport, edge-count identity, transitivity of decompositions, and spanning Cartesian-product
  composition.
* `SimpleGraph.hasGraphDesign_top_fin_three_pathGraph_two`,
  `SimpleGraph.hasGraphDesign_top_fin_four_pathGraph_three`,
  `SimpleGraph.not_hasGraphDesign_top_fin_four_pathGraph_three_two`: non-vacuity and
  edge-count sharpness witnesses.

## References

* Alon Danai, Joshua Kou, Andy Latto, Haran Mouli, Jim Propp, *Scrambling Connections Puzzles
  with Finite Fields*, arXiv:2601.00165 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Indexed Graph Designs (`IsGraphDesign`) -/

section IsGraphDesign

variable {V V' W W' ι ι' : Type*}

/-- A family of subgraphs `H : ι → Γ.Subgraph` is a **`G`-design** of `Γ` if every part
`(H i).coe` is isomorphic to `G`, distinct parts have disjoint edge sets, and every edge of `Γ`
lies in at least one part. -/
@[expose] def IsGraphDesign (Γ : SimpleGraph V) (G : SimpleGraph W)
    (H : ι → Γ.Subgraph) : Prop :=
  (∀ i : ι, Nonempty ((H i).coe ≃g G)) ∧
    Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧
    (∀ u v : V, Γ.Adj u v → ∃ i : ι, (H i).Adj u v)

/-- Definitional expansion of `SimpleGraph.IsGraphDesign`. -/
theorem isGraphDesign_def (Γ : SimpleGraph V) (G : SimpleGraph W) (H : ι → Γ.Subgraph) :
    IsGraphDesign Γ G H =
      ((∀ i : ι, Nonempty ((H i).coe ≃g G)) ∧
        Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧
        (∀ u v : V, Γ.Adj u v → ∃ i : ι, (H i).Adj u v)) :=
  rfl

/-- Characterization of `SimpleGraph.IsGraphDesign`. -/
@[simp, grind =]
theorem isGraphDesign_iff {Γ : SimpleGraph V} {G : SimpleGraph W} {H : ι → Γ.Subgraph} :
    IsGraphDesign Γ G H ↔
      (∀ i : ι, Nonempty ((H i).coe ≃g G)) ∧
        Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧
        (∀ u v : V, Γ.Adj u v → ∃ i : ι, (H i).Adj u v) :=
  Iff.rfl

/-- Every part in a `G`-design is isomorphic to `G`. -/
theorem IsGraphDesign.iso {Γ : SimpleGraph V} {G : SimpleGraph W} {H : ι → Γ.Subgraph}
    (hH : IsGraphDesign Γ G H) (i : ι) : Nonempty ((H i).coe ≃g G) :=
  hH.1 i

/-- Distinct parts in a `G`-design are edge-disjoint. -/
theorem IsGraphDesign.pairwise_disjoint {Γ : SimpleGraph V} {G : SimpleGraph W}
    {H : ι → Γ.Subgraph} (hH : IsGraphDesign Γ G H) :
    Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) :=
  hH.2.1

/-- Every edge of `Γ` lies in some part of a `G`-design. -/
theorem IsGraphDesign.exists_adj {Γ : SimpleGraph V} {G : SimpleGraph W} {H : ι → Γ.Subgraph}
    (hH : IsGraphDesign Γ G H) {u v : V} (huv : Γ.Adj u v) : ∃ i : ι, (H i).Adj u v :=
  hH.2.2 u v huv

/-- Every edge of `Γ` lies in a unique part of a `G`-design. -/
theorem IsGraphDesign.existsUnique_adj {Γ : SimpleGraph V} {G : SimpleGraph W}
    {H : ι → Γ.Subgraph} (hH : IsGraphDesign Γ G H) {u v : V} (huv : Γ.Adj u v) :
    ∃! i : ι, (H i).Adj u v := by
  obtain ⟨i, hi⟩ := hH.exists_adj huv
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hH.pairwise_disjoint hne)
    (show s(u, v) ∈ (H j).edgeSet from hj)
    (show s(u, v) ∈ (H i).edgeSet from hi)

/-- In a `G`-design between finite graphs with equal vertex cardinalities, every part is
spanning. -/
theorem IsGraphDesign.isSpanning_of_card_eq [Fintype V] [Fintype W] {Γ : SimpleGraph V}
    {G : SimpleGraph W} {H : ι → Γ.Subgraph} (hH : IsGraphDesign Γ G H)
    (hcard : Fintype.card V = Fintype.card W) (i : ι) : (H i).IsSpanning := by
  classical
  obtain ⟨φ⟩ := hH.iso i
  have hsub : (H i).verts.toFinset.card = Fintype.card V := by
    rw [Set.toFinset_card, Fintype.card_congr φ.toEquiv, hcard]
  have huniv : (H i).verts.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hsub)
  rw [Subgraph.isSpanning_iff]
  ext v
  have hv : v ∈ (H i).verts.toFinset := huniv ▸ Finset.mem_univ v
  simpa using hv

/-- Edge-counting identity for a finite `G`-design: `|ι| * |E(G)| = |E(Γ)|`. -/
theorem IsGraphDesign.card_mul_edgeFinset_eq [Fintype ι] {Γ : SimpleGraph V} {G : SimpleGraph W}
    [Fintype Γ.edgeSet] [Fintype G.edgeSet] {H : ι → Γ.Subgraph} (hH : IsGraphDesign Γ G H) :
    Fintype.card ι * G.edgeFinset.card = Γ.edgeFinset.card := by
  classical
  have hfin : ∀ i : ι, (H i).edgeSet.Finite :=
    fun i ↦ (Set.toFinite Γ.edgeSet).subset (H i).edgeSet_subset
  let E : ι → Finset (Sym2 V) := fun i ↦ (hfin i).toFinset
  have hcov : Γ.edgeFinset = Finset.univ.biUnion E := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
      E, Set.Finite.mem_toFinset, Subgraph.mem_edgeSet]
    exact ⟨fun huv ↦ hH.exists_adj huv, fun ⟨i, hi⟩ ↦ (H i).adj_sub hi⟩
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint E := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E, Set.Finite.mem_toFinset] at he1 he2
    exact Set.disjoint_left.mp (hH.pairwise_disjoint hij) he1 he2
  have hpart : ∀ i : ι, (E i).card = G.edgeFinset.card := fun i ↦ by
    have hE : (E i).card = (H i).edgeSet.ncard :=
      (Set.ncard_eq_toFinset_card (H i).edgeSet (hfin i)).symm
    have hG : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [hE, hG, ← Subgraph.image_coe_edgeSet_coe (H i),
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    exact Set.ncard_congr' (Classical.choice (hH.iso i)).mapEdgeSet
  rw [hcov, Finset.card_biUnion hdisj]
  simp [hpart]

/-- Reindexing an `IsGraphDesign` along an equivalence of index types. -/
theorem IsGraphDesign.comp_equiv {Γ : SimpleGraph V} {G : SimpleGraph W}
    {H : ι → Γ.Subgraph} (hH : IsGraphDesign Γ G H) (e : ι' ≃ ι) :
    IsGraphDesign Γ G (H ∘ e) :=
  ⟨fun i ↦ hH.iso (e i),
   fun _ _ hij ↦ hH.pairwise_disjoint (e.injective.ne hij),
   fun _ _ huv ↦ let ⟨i, hi⟩ := hH.exists_adj huv; ⟨e.symm i, by simpa using hi⟩⟩

private def subgraphMapIso {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} (e : Γ ≃g Γ')
    (S : Γ.Subgraph) : (S.map e.toHom).coe ≃g S.coe where
  toFun x := ⟨e.symm x.val, by
    rcases x.property with ⟨y, hy, hyx⟩
    change e y = x.val at hyx
    rwa [← hyx, e.symm_apply_apply]⟩
  invFun y := ⟨e y.val, ⟨y.val, y.property, rfl⟩⟩
  left_inv x := Subtype.ext (e.apply_symm_apply x.val)
  right_inv y := Subtype.ext (e.symm_apply_apply y.val)
  map_rel_iff' {a b} := by
    change S.Adj (e.symm a.val) (e.symm b.val) ↔ (S.map e.toHom).Adj a.val b.val
    rw [Subgraph.map_adj]
    constructor
    · intro h
      exact ⟨e.symm a.val, e.symm b.val, h, e.apply_symm_apply a.val, e.apply_symm_apply b.val⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      change e x = a.val at hx
      change e y = b.val at hy
      rw [← hx, ← hy, e.symm_apply_apply, e.symm_apply_apply]
      exact hxy

/-- Transporting an `IsGraphDesign` across an isomorphism of the host graph. -/
theorem IsGraphDesign.iso_left {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} {G : SimpleGraph W}
    {H : ι → Γ.Subgraph} (e : Γ ≃g Γ') (hH : IsGraphDesign Γ G H) :
    IsGraphDesign Γ' G (fun i ↦ (H i).map e.toHom) := by
  refine ⟨fun i ↦ ⟨(subgraphMapIso e (H i)).trans (Classical.choice (hH.iso i))⟩,
    fun i j hij ↦ ?_, fun u v huv ↦ ?_⟩
  · dsimp only
    rw [Set.disjoint_left]
    rintro x hx1 hx2
    induction x using Sym2.ind with | _ u v =>
    rw [Subgraph.mem_edgeSet, Subgraph.map_adj] at hx1 hx2
    rcases hx1 with ⟨a₁, b₁, ha₁, ha₁u, hb₁v⟩
    rcases hx2 with ⟨a₂, b₂, ha₂, ha₂u, hb₂v⟩
    change e a₁ = u at ha₁u
    change e b₁ = v at hb₁v
    change e a₂ = u at ha₂u
    change e b₂ = v at hb₂v
    have ha : a₁ = a₂ := e.injective (ha₁u.trans ha₂u.symm)
    have hb : b₁ = b₂ := e.injective (hb₁v.trans hb₂v.symm)
    subst ha hb
    exact Set.disjoint_left.mp (hH.pairwise_disjoint hij)
      (show s(a₁, b₁) ∈ (H i).edgeSet from ha₁)
      (show s(a₁, b₁) ∈ (H j).edgeSet from ha₂)
  · have huv' : Γ.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    obtain ⟨i, hi⟩ := hH.exists_adj huv'
    exact ⟨i, ⟨e.symm u, e.symm v, hi, e.apply_symm_apply u, e.apply_symm_apply v⟩⟩

/-- Transporting an `IsGraphDesign` across an isomorphism of the pattern graph. -/
theorem IsGraphDesign.iso_right {Γ : SimpleGraph V} {G : SimpleGraph W} {G' : SimpleGraph W'}
    {H : ι → Γ.Subgraph} (e : G ≃g G') (hH : IsGraphDesign Γ G H) :
    IsGraphDesign Γ G' H :=
  ⟨fun i ↦ ⟨(Classical.choice (hH.iso i)).trans e⟩, hH.pairwise_disjoint, hH.2.2⟩

end IsGraphDesign

/-! ### 2. Existence of $k$-Part Graph Designs (`HasGraphDesign`) -/

section HasGraphDesign

variable {V V' W W' U : Type*}

/-- A simple graph `Γ` admits a `k`-part **`G`-design** if its edge set partitions into `k`
edge-disjoint subgraphs each isomorphic to `G`. -/
@[expose] def HasGraphDesign (Γ : SimpleGraph V) (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ H : Fin k → Γ.Subgraph, IsGraphDesign Γ G H

/-- Definitional expansion of `SimpleGraph.HasGraphDesign`. -/
theorem hasGraphDesign_def (Γ : SimpleGraph V) (G : SimpleGraph W) (k : ℕ) :
    HasGraphDesign Γ G k = ∃ H : Fin k → Γ.Subgraph, IsGraphDesign Γ G H :=
  rfl

/-- Characterization of `SimpleGraph.HasGraphDesign`. -/
@[simp, grind =]
theorem hasGraphDesign_iff {Γ : SimpleGraph V} {G : SimpleGraph W} {k : ℕ} :
    HasGraphDesign Γ G k ↔ ∃ H : Fin k → Γ.Subgraph, IsGraphDesign Γ G H :=
  Iff.rfl

/-- Transporting `HasGraphDesign` across an isomorphism of the host graph. -/
theorem HasGraphDesign.iso_left {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} {G : SimpleGraph W}
    {k : ℕ} (e : Γ ≃g Γ') (h : HasGraphDesign Γ G k) : HasGraphDesign Γ' G k :=
  let ⟨_, hH⟩ := h
  ⟨_, hH.iso_left e⟩

/-- Transporting `HasGraphDesign` across an isomorphism of the pattern graph. -/
theorem HasGraphDesign.iso_right {Γ : SimpleGraph V} {G : SimpleGraph W} {G' : SimpleGraph W'}
    {k : ℕ} (e : G ≃g G') (h : HasGraphDesign Γ G k) : HasGraphDesign Γ G' k :=
  let ⟨H, hH⟩ := h
  ⟨H, hH.iso_right e⟩

/-- Edge-count divisibility for a `k`-part `G`-design: `k * |E(G)| = |E(Γ)|`. -/
theorem HasGraphDesign.card_mul_edgeFinset_eq {Γ : SimpleGraph V} {G : SimpleGraph W}
    [Fintype Γ.edgeSet] [Fintype G.edgeSet] {k : ℕ} (h : HasGraphDesign Γ G k) :
    k * G.edgeFinset.card = Γ.edgeFinset.card := by
  obtain ⟨H, hH⟩ := h
  simpa using hH.card_mul_edgeFinset_eq

private noncomputable def mapHomInjectiveIso {A : SimpleGraph W} {B : SimpleGraph V}
    (f : A →g B) (hf : Function.Injective f) (S : A.Subgraph) :
    (S.map f).coe ≃g S.coe where
  toFun x :=
    let hx : ∃ y ∈ S.verts, f y = x.val := x.property
    ⟨hx.choose, hx.choose_spec.1⟩
  invFun y := ⟨f y.val, ⟨y.val, y.property, rfl⟩⟩
  left_inv x := by
    have hx : ∃ y ∈ S.verts, f y = x.val := x.property
    exact Subtype.ext hx.choose_spec.2
  right_inv y := by
    apply Subtype.ext
    have hx : ∃ z ∈ S.verts, f z = f y.val := ⟨y.val, y.property, rfl⟩
    exact hf hx.choose_spec.2
  map_rel_iff' {a b} := by
    have ha : ∃ y ∈ S.verts, f y = a.val := a.property
    have hb : ∃ y ∈ S.verts, f y = b.val := b.property
    change S.Adj ha.choose hb.choose ↔ (S.map f).Adj a.val b.val
    rw [Subgraph.map_adj]
    constructor
    · intro hab
      exact ⟨ha.choose, hb.choose, hab, ha.choose_spec.2, hb.choose_spec.2⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hxa : x = ha.choose := hf (hx.trans ha.choose_spec.2.symm)
      have hyb : y = hb.choose := hf (hy.trans hb.choose_spec.2.symm)
      rwa [← hxa, ← hyb]

/-- Transitivity of `G`-designs: if `Γ₁` decomposes into `k₁` copies of `Γ₂` and `Γ₂` decomposes
into `k₂` copies of `Γ₃`, then `Γ₁` decomposes into `k₁ * k₂` copies of `Γ₃`. -/
theorem HasGraphDesign.trans {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} {Γ₃ : SimpleGraph U}
    {k₁ k₂ : ℕ} (h₁ : HasGraphDesign Γ₁ Γ₂ k₁) (h₂ : HasGraphDesign Γ₂ Γ₃ k₂) :
    HasGraphDesign Γ₁ Γ₃ (k₁ * k₂) := by
  classical
  obtain ⟨H₁, hH₁⟩ := h₁
  obtain ⟨H₂, hH₂⟩ := h₂
  let φ₁ : ∀ i : Fin k₁, (H₁ i).coe ≃g Γ₂ := fun i ↦ Classical.choice (hH₁.iso i)
  let emb : Fin k₁ → Γ₂ →g Γ₁ := fun i ↦ (H₁ i).hom.comp (φ₁ i).symm.toHom
  have hemb_inj : ∀ i : Fin k₁, Function.Injective (emb i) := fun i x y hxy ↦
    (φ₁ i).symm.injective (Subtype.val_injective hxy)
  let F : Fin k₁ × Fin k₂ → Γ₁.Subgraph := fun p ↦ (H₂ p.2).map (emb p.1)
  have hF_design : IsGraphDesign Γ₁ Γ₃ F := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_, fun u v huv ↦ ?_⟩
    · exact ⟨(mapHomInjectiveIso (emb p.1) (hemb_inj p.1) (H₂ p.2)).trans
        (Classical.choice (hH₂.iso p.2))⟩
    · rcases p with ⟨p₁, p₂⟩
      rcases q with ⟨q₁, q₂⟩
      rw [Set.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with | _ u v =>
      rw [Subgraph.mem_edgeSet, Subgraph.map_adj] at he1 he2
      rcases he1 with ⟨a₁, b₁, ha₁, rfl, rfl⟩
      rcases he2 with ⟨a₂, b₂, ha₂, hua, hvb⟩
      have h1 : (H₁ p₁).Adj (emb p₁ a₁) (emb p₁ b₁) := by
        have hadj₂ : Γ₂.Adj a₁ b₁ := (H₂ p₂).adj_sub ha₁
        have hcoe : (H₁ p₁).coe.Adj ((φ₁ p₁).symm a₁) ((φ₁ p₁).symm b₁) :=
          (φ₁ p₁).symm.map_rel_iff.mpr hadj₂
        exact (H₁ p₁).coe_adj _ _ |>.mp hcoe
      have h2 : (H₁ q₁).Adj (emb p₁ a₁) (emb p₁ b₁) := by
        have hadj₂ : Γ₂.Adj a₂ b₂ := (H₂ q₂).adj_sub ha₂
        have hcoe : (H₁ q₁).coe.Adj ((φ₁ q₁).symm a₂) ((φ₁ q₁).symm b₂) :=
          (φ₁ q₁).symm.map_rel_iff.mpr hadj₂
        rw [← hua, ← hvb]
        exact (H₁ q₁).coe_adj _ _ |>.mp hcoe
      by_cases hpq1 : p₁ = q₁
      · have hpq2 : p₂ ≠ q₂ := fun h2' ↦ hpq (Prod.ext hpq1 h2')
        subst hpq1
        have ha : a₁ = a₂ := hemb_inj p₁ hua.symm
        have hb : b₁ = b₂ := hemb_inj p₁ hvb.symm
        subst ha hb
        exact Set.disjoint_left.mp (hH₂.pairwise_disjoint hpq2)
          (show s(a₁, b₁) ∈ (H₂ p₂).edgeSet from ha₁)
          (show s(a₁, b₁) ∈ (H₂ q₂).edgeSet from ha₂)
      · exact Set.disjoint_left.mp (hH₁.pairwise_disjoint hpq1)
          (show s(emb p₁ a₁, emb p₁ b₁) ∈ (H₁ p₁).edgeSet from h1)
          (show s(emb p₁ a₁, emb p₁ b₁) ∈ (H₁ q₁).edgeSet from h2)
    · obtain ⟨i, hi⟩ := hH₁.exists_adj huv
      have hu : u ∈ (H₁ i).verts := (H₁ i).edge_vert hi
      have hv : v ∈ (H₁ i).verts := (H₁ i).edge_vert hi.symm
      have hcoe : (H₁ i).coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := ((H₁ i).coe_adj ⟨u, hu⟩ ⟨v, hv⟩).mpr hi
      obtain ⟨j, hj⟩ := hH₂.exists_adj ((φ₁ i).map_rel_iff.mpr hcoe)
      refine ⟨(i, j), ⟨φ₁ i ⟨u, hu⟩, φ₁ i ⟨v, hv⟩, hj, ?_, ?_⟩⟩
      · change ((φ₁ i).symm (φ₁ i ⟨u, hu⟩)).val = u
        rw [(φ₁ i).symm_apply_apply]
      · change ((φ₁ i).symm (φ₁ i ⟨v, hv⟩)).val = v
        rw [(φ₁ i).symm_apply_apply]
  exact ⟨F ∘ finProdFinEquiv.symm, hF_design.comp_equiv finProdFinEquiv.symm⟩

private def isoBoxProd {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₁' : SimpleGraph V'}
    {G₂' : SimpleGraph W'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    (G₁ □ G₂) ≃g (G₁' □ G₂') where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {p q} := by
    change (G₁' □ G₂').Adj (e₁ p.1, e₂ p.2) (e₁ q.1, e₂ q.2) ↔ (G₁ □ G₂).Adj p q
    simp only [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff,
      e₂.injective.eq_iff]

private def boxProdSubgraph {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (S₁ : Γ₁.Subgraph) (S₂ : Γ₂.Subgraph) : (Γ₁ □ Γ₂).Subgraph where
  verts := Set.univ
  Adj p q := (S₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (S₂.Adj p.2 q.2 ∧ p.1 = q.1)
  adj_sub {p q} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact boxProd_adj.mpr (Or.inl ⟨S₁.adj_sub h1, h2⟩)
    · exact boxProd_adj.mpr (Or.inr ⟨S₂.adj_sub h2, h1⟩)
  edge_vert _ := Set.mem_univ _
  symm.symm {p q} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

private def boxProdSubgraphCoeIso {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (S₁ : Γ₁.Subgraph) (S₂ : Γ₂.Subgraph) (hS₁ : S₁.IsSpanning) (hS₂ : S₂.IsSpanning) :
    (boxProdSubgraph S₁ S₂).coe ≃g (S₁.coe □ S₂.coe) where
  toFun p := (⟨p.val.1, hS₁ p.val.1⟩, ⟨p.val.2, hS₂ p.val.2⟩)
  invFun q := ⟨(q.1.val, q.2.val), Set.mem_univ _⟩
  left_inv p := Subtype.ext (Prod.ext rfl rfl)
  right_inv q := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_rel_iff' {p q} := by
    change (S₁.coe □ S₂.coe).Adj (⟨p.val.1, hS₁ p.val.1⟩, ⟨p.val.2, hS₂ p.val.2⟩)
        (⟨q.val.1, hS₁ q.val.1⟩, ⟨q.val.2, hS₂ q.val.2⟩) ↔
      (S₁.Adj p.val.1 q.val.1 ∧ p.val.2 = q.val.2) ∨ (S₂.Adj p.val.2 q.val.2 ∧ p.val.1 = q.val.1)
    rw [boxProd_adj, Subtype.ext_iff, Subtype.ext_iff]
    rfl

/-- Cartesian-product composition for spanning `k`-part graph designs: if `Γ₁` decomposes into
`k` spanning copies of `G₁` and `Γ₂` decomposes into `k` spanning copies of `G₂`, then
`Γ₁ □ Γ₂` decomposes into `k` spanning copies of `G₁ □ G₂`. -/
theorem HasGraphDesign.boxProd_of_spanning {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph V'}
    {G₁ : SimpleGraph W} {G₂ : SimpleGraph W'} {k : ℕ}
    {H₁ : Fin k → Γ₁.Subgraph} (h₁ : IsGraphDesign Γ₁ G₁ H₁)
    (hspan₁ : ∀ i, (H₁ i).IsSpanning)
    {H₂ : Fin k → Γ₂.Subgraph} (h₂ : IsGraphDesign Γ₂ G₂ H₂)
    (hspan₂ : ∀ i, (H₂ i).IsSpanning) :
    HasGraphDesign (Γ₁ □ Γ₂) (G₁ □ G₂) k := by
  let H : Fin k → (Γ₁ □ Γ₂).Subgraph := fun i ↦ boxProdSubgraph (H₁ i) (H₂ i)
  refine ⟨H, fun i ↦ ?_, fun i j hij ↦ ?_, fun p q hpq ↦ ?_⟩
  · exact ⟨(boxProdSubgraphCoeIso (H₁ i) (H₂ i) (hspan₁ i) (hspan₂ i)).trans
      (isoBoxProd (Classical.choice (h₁.iso i)) (Classical.choice (h₂.iso i)))⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ p q =>
    rcases he1 with ⟨hpq1, hpq2⟩ | ⟨hpq2, hpq1⟩
    · rcases he2 with ⟨hpq1', _⟩ | ⟨_, hpq1'⟩
      · exact Set.disjoint_left.mp (h₁.pairwise_disjoint hij)
          (show s(p.1, q.1) ∈ (H₁ i).edgeSet from hpq1)
          (show s(p.1, q.1) ∈ (H₁ j).edgeSet from hpq1')
      · exact hpq1.ne hpq1'
    · rcases he2 with ⟨hpq1', _⟩ | ⟨hpq2', _⟩
      · exact hpq1'.ne hpq1
      · exact Set.disjoint_left.mp (h₂.pairwise_disjoint hij)
          (show s(p.2, q.2) ∈ (H₂ i).edgeSet from hpq2)
          (show s(p.2, q.2) ∈ (H₂ j).edgeSet from hpq2')
  · rcases boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · obtain ⟨i, hi⟩ := h₁.exists_adj h1
      exact ⟨i, Or.inl ⟨hi, h2⟩⟩
    · obtain ⟨i, hi⟩ := h₂.exists_adj h2
      exact ⟨i, Or.inr ⟨hi, h1⟩⟩

/-- Every simple graph `G` admits a trivial `1`-part `G`-design of itself. -/
theorem HasGraphDesign.refl (G : SimpleGraph V) : HasGraphDesign G G 1 := by
  refine ⟨fun _ ↦ ⊤, fun _ ↦ ⟨Subgraph.topIso⟩, ?_, fun _ _ huv ↦ ⟨0, huv⟩⟩
  intro i j hij
  exact False.elim (hij (Subsingleton.elim i j))

end HasGraphDesign

/-- The edgeless graph `⊥` admits a `0`-part `G`-design for any pattern graph `G`. -/
theorem hasGraphDesign_bot_zero (V : Type*) {W : Type*} (G : SimpleGraph W) :
    HasGraphDesign (⊥ : SimpleGraph V) G 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ h ↦ False.elim h⟩

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def embSubgraph {V W : Type*} (Γ : SimpleGraph V) (G : SimpleGraph W)
    (f : W ↪ V) (hle : ∀ ⦃a b : W⦄, G.Adj a b → Γ.Adj (f a) (f b)) : Γ.Subgraph where
  verts := Set.range f
  Adj u v := ∃ a b : W, G.Adj a b ∧ f a = u ∧ f b = v
  adj_sub := by rintro u v ⟨a, b, hab, rfl, rfl⟩; exact hle hab
  edge_vert := by rintro u v ⟨a, b, -, rfl, -⟩; exact ⟨a, rfl⟩
  symm.symm := by rintro u v ⟨a, b, hab, rfl, rfl⟩; exact ⟨b, a, hab.symm, rfl, rfl⟩

private noncomputable def embSubgraphIso {V W : Type*} (Γ : SimpleGraph V) (G : SimpleGraph W)
    (f : W ↪ V) (hle : ∀ ⦃a b : W⦄, G.Adj a b → Γ.Adj (f a) (f b)) :
    (embSubgraph Γ G f hle).coe ≃g G where
  toFun x := x.property.choose
  invFun w := ⟨f w, w, rfl⟩
  left_inv x := Subtype.ext x.property.choose_spec
  right_inv w := by
    dsimp only
    exact f.injective (⟨f w, w, rfl⟩ : (embSubgraph Γ G f hle).verts).property.choose_spec
  map_rel_iff' {a b} := by
    change G.Adj a.property.choose b.property.choose ↔ ∃ x y, G.Adj x y ∧ f x = a.val ∧ f y = b.val
    constructor
    · intro h
      exact ⟨a.property.choose, b.property.choose, h, a.property.choose_spec,
        b.property.choose_spec⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hxa : x = a.property.choose := f.injective (hx.trans a.property.choose_spec.symm)
      have hyb : y = b.property.choose := f.injective (hy.trans b.property.choose_spec.symm)
      rwa [← hxa, ← hyb]

private def embTopOfFin {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    Fin m ↪ Fin n :=
  ⟨f, hf⟩

private lemma top_adj_of_emb {m n : ℕ} (G : SimpleGraph (Fin m)) (f : Fin m ↪ Fin n) :
    ∀ ⦃a b : Fin m⦄, G.Adj a b → (⊤ : SimpleGraph (Fin n)).Adj (f a) (f b) :=
  fun _ _ hab ↦ f.injective.ne (G.ne_of_adj hab)

/-- Non-vacuity witness: $K_3$ decomposes into $3$ edge-disjoint copies of $P_2$. -/
theorem hasGraphDesign_top_fin_three_pathGraph_two :
    HasGraphDesign (⊤ : SimpleGraph (Fin 3)) (pathGraph 2) 3 := by
  let f : Fin 3 → Fin 2 ↪ Fin 3
    | 0 => embTopOfFin ![0, 1] (by decide)
    | 1 => embTopOfFin ![1, 2] (by decide)
    | 2 => embTopOfFin ![0, 2] (by decide)
  let H : Fin 3 → (⊤ : SimpleGraph (Fin 3)).Subgraph := fun i ↦
    embSubgraph (⊤ : SimpleGraph (Fin 3)) (pathGraph 2) (f i) (top_adj_of_emb (pathGraph 2) (f i))
  refine ⟨H, fun i ↦ ⟨embSubgraphIso _ _ (f i) _⟩, fun i j hij ↦ ?_, fun u v huv ↦ ?_⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    rw [Subgraph.mem_edgeSet] at he1 he2
    rcases he1 with ⟨a₁, b₁, ha₁, rfl, hfb⟩
    rcases he2 with ⟨a₂, b₂, ha₂, ha₂u, hb₂v⟩
    fin_cases i <;> fin_cases j <;> fin_cases a₁ <;> fin_cases b₁ <;>
      fin_cases a₂ <;> fin_cases b₂ <;>
      simp [f, embTopOfFin, pathGraph_adj] at hij ha₁ ha₂ ha₂u hb₂v hfb <;> omega
  · fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · exact ⟨0, 0, 1, by decide, rfl, rfl⟩
    · exact ⟨2, 0, 1, by decide, rfl, rfl⟩
    · exact ⟨0, 1, 0, by decide, rfl, rfl⟩
    · exact False.elim (huv rfl)
    · exact ⟨1, 0, 1, by decide, rfl, rfl⟩
    · exact ⟨2, 1, 0, by decide, rfl, rfl⟩
    · exact ⟨1, 1, 0, by decide, rfl, rfl⟩
    · exact False.elim (huv rfl)

/-- Non-vacuity witness: $K_4$ decomposes into $3$ edge-disjoint copies of $P_3$. -/
theorem hasGraphDesign_top_fin_four_pathGraph_three :
    HasGraphDesign (⊤ : SimpleGraph (Fin 4)) (pathGraph 3) 3 := by
  let f : Fin 3 → Fin 3 ↪ Fin 4
    | 0 => embTopOfFin ![0, 1, 2] (by decide)
    | 1 => embTopOfFin ![1, 3, 0] (by decide)
    | 2 => embTopOfFin ![0, 2, 3] (by decide)
  let H : Fin 3 → (⊤ : SimpleGraph (Fin 4)).Subgraph := fun i ↦
    embSubgraph (⊤ : SimpleGraph (Fin 4)) (pathGraph 3) (f i) (top_adj_of_emb (pathGraph 3) (f i))
  refine ⟨H, fun i ↦ ⟨embSubgraphIso _ _ (f i) _⟩, fun i j hij ↦ ?_, fun u v huv ↦ ?_⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    rw [Subgraph.mem_edgeSet] at he1 he2
    rcases he1 with ⟨a₁, b₁, ha₁, rfl, hfb⟩
    rcases he2 with ⟨a₂, b₂, ha₂, ha₂u, hb₂v⟩
    fin_cases i <;> fin_cases j <;> fin_cases a₁ <;> fin_cases b₁ <;>
      fin_cases a₂ <;> fin_cases b₂ <;>
      simp [f, embTopOfFin, pathGraph_adj] at hij ha₁ ha₂ ha₂u hb₂v hfb <;> omega
  · fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · exact ⟨0, 0, 1, by decide, rfl, rfl⟩
    · exact ⟨2, 0, 1, by decide, rfl, rfl⟩
    · exact ⟨1, 2, 1, by decide, rfl, rfl⟩
    · exact ⟨0, 1, 0, by decide, rfl, rfl⟩
    · exact False.elim (huv rfl)
    · exact ⟨0, 1, 2, by decide, rfl, rfl⟩
    · exact ⟨1, 0, 1, by decide, rfl, rfl⟩
    · exact ⟨2, 1, 0, by decide, rfl, rfl⟩
    · exact ⟨0, 2, 1, by decide, rfl, rfl⟩
    · exact False.elim (huv rfl)
    · exact ⟨2, 1, 2, by decide, rfl, rfl⟩
    · exact ⟨1, 1, 2, by decide, rfl, rfl⟩
    · exact ⟨1, 1, 0, by decide, rfl, rfl⟩
    · exact ⟨2, 2, 1, by decide, rfl, rfl⟩
    · exact False.elim (huv rfl)

/-- Sharpness counterexample: $K_4$ ($6$ edges) admits no $2$-part $P_3$-design ($4$ edges). -/
theorem not_hasGraphDesign_top_fin_four_pathGraph_three_two :
    ¬ HasGraphDesign (⊤ : SimpleGraph (Fin 4)) (pathGraph 3) 2 := by
  intro h
  have hcard := h.card_mul_edgeFinset_eq
  have hp : (pathGraph 3).edgeFinset.card = 2 := by decide
  have ht : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  rw [hp, ht] at hcard
  omega

end Witnesses

end SimpleGraph
