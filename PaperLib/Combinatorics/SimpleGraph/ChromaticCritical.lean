/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Chromatic-Critical Simple Graphs

Reusable graph-theory infrastructure for `k`-chromatic-critical (minimal `k`-chromatic)
simple graphs, i.e. graphs whose chromatic number equals `k` and every proper subgraph has
chromatic number strictly less than `k`.

## Main declarations

- `SimpleGraph.IsChromaticCritical`, `SimpleGraph.isChromaticCritical_def`,
  `SimpleGraph.isChromaticCritical_iff`, `SimpleGraph.IsChromaticCritical.chromaticNumber_eq`,
  `SimpleGraph.IsChromaticCritical.chromaticNumber_coe_lt`,
  `SimpleGraph.isChromaticCritical_succ_iff_colorable`.
- `SimpleGraph.isChromaticCritical_zero_iff`, `SimpleGraph.isChromaticCritical_one_iff`,
  `SimpleGraph.IsChromaticCritical.of_iso`, `SimpleGraph.Iso.isChromaticCritical_iff`.
- `SimpleGraph.IsChromaticCritical.isVertexCritical`,
  `SimpleGraph.IsChromaticCritical.isEdgeChromaticCritical`,
  `SimpleGraph.isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical`.
- `SimpleGraph.IsChromaticCritical.connected`,
  `SimpleGraph.IsChromaticCritical.sub_one_le_degree`,
  `SimpleGraph.IsChromaticCritical.le_card`,
  `SimpleGraph.IsChromaticCritical.two_mul_card_edgeFinset_ge`.
- `SimpleGraph.IsIndepSet.colorable_succ_of_colorable_induce_compl`,
  `SimpleGraph.IsIndepSet.chromaticNumber_le_induce_compl_add_one`,
  `SimpleGraph.IsIndepSet.sub_one_le_chromaticNumber_induce_compl`,
  `SimpleGraph.exists_subgraph_isChromaticCritical`.
- `SimpleGraph.Connected.card_verts_add_card_edgeFinset_subgraph_le`.
- `SimpleGraph.IsOddCycle.isChromaticCritical`,
  `SimpleGraph.IsChromaticCritical.isOddCycle_of_three`,
  `SimpleGraph.isChromaticCritical_three_iff_isOddCycle`.
- Concrete witnesses: `SimpleGraph.isChromaticCritical_top`,
  `SimpleGraph.isChromaticCritical_cycleGraph_five`,
  `SimpleGraph.not_isChromaticCritical_pathGraph_three`.

## References

* Saieed Akbari, Arash Beikmohammadi, *Bounds for the Vertex Chromatic Number of Connected
  Triangle-Free Graphs*, arXiv:2609.07014 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definition, Elementary Properties, and Isomorphism Invariance -/

section Definition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `H` is **`k`-chromatic-critical** if its chromatic number equals `k` and every
proper subgraph `J : H.Subgraph` (`J ≠ ⊤`) has chromatic number strictly less than `k`. -/
def IsChromaticCritical (H : SimpleGraph W) (k : ℕ) : Prop :=
  H.chromaticNumber = k ∧ ∀ J : H.Subgraph, J ≠ ⊤ → J.coe.chromaticNumber < k

/-- Definitional expansion of `SimpleGraph.IsChromaticCritical`. -/
lemma isChromaticCritical_def (H : SimpleGraph W) (k : ℕ) :
    H.IsChromaticCritical k =
      (H.chromaticNumber = k ∧ ∀ J : H.Subgraph, J ≠ ⊤ → J.coe.chromaticNumber < k) := by
  rfl

-- `@[simp]` omitted on `isChromaticCritical_iff` so `isChromaticCritical_zero_iff`,
-- `isChromaticCritical_one_iff`, and `isChromaticCritical_top` remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsChromaticCritical`. -/
@[grind =]
theorem isChromaticCritical_iff {k : ℕ} :
    H.IsChromaticCritical k ↔
      H.chromaticNumber = k ∧ ∀ J : H.Subgraph, J ≠ ⊤ → J.coe.chromaticNumber < k := by
  rfl

/-- A `k`-chromatic-critical graph has chromatic number equal to `k`. -/
theorem IsChromaticCritical.chromaticNumber_eq {k : ℕ} (h : H.IsChromaticCritical k) :
    H.chromaticNumber = k := by
  exact h.1

/-- Every proper subgraph of a `k`-chromatic-critical graph has chromatic number strictly less
than `k`. -/
theorem IsChromaticCritical.chromaticNumber_coe_lt {k : ℕ} (h : H.IsChromaticCritical k)
    {J : H.Subgraph} (hJ : J ≠ ⊤) : J.coe.chromaticNumber < k := by
  exact h.2 J hJ

/-- For `k : ℕ`, a graph `H` is `(k + 1)`-chromatic-critical if and only if `H` is not
`k`-colorable and every proper subgraph `J ≠ ⊤` is `k`-colorable. -/
theorem isChromaticCritical_succ_iff_colorable {k : ℕ} :
    H.IsChromaticCritical (k + 1) ↔
      ¬ H.Colorable k ∧ ∀ J : H.Subgraph, J ≠ ⊤ → J.coe.Colorable k := by
  have hlt_iff : ∀ J : H.Subgraph,
      J.coe.chromaticNumber < (k + 1 : ℕ) ↔ J.coe.Colorable k := fun J ↦ by
    rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable]
  constructor
  · intro h
    refine ⟨?_, fun J hJ ↦ (hlt_iff J).mp (h.2 J hJ)⟩
    have hch : H.chromaticNumber = k + 1 := by simpa using h.1
    exact (chromaticNumber_eq_iff_colorable_not_colorable.mp hch).2
  · rintro ⟨hnc, hc⟩
    have hne : Nonempty W := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty k)
    obtain ⟨v₀⟩ := hne
    let J₀ : H.Subgraph := (⊤ : H.Subgraph).induce ({v₀}ᶜ : Set W)
    have hJ₀ : J₀ ≠ ⊤ := fun heq ↦ by
      have hv : v₀ ∈ (⊤ : H.Subgraph).verts := Set.mem_univ v₀
      rw [← heq] at hv
      exact hv rfl
    have hc_ind : (H.induce ({v₀}ᶜ : Set W)).Colorable k := by
      rw [induce_eq_coe_induce_top]
      exact hc J₀ hJ₀
    have hc_succ : H.Colorable (k + 1) :=
      colorable_succ_of_colorable_induce_compl_singleton hc_ind
    refine ⟨?_, fun J hJ ↦ (hlt_iff J).mpr (hc J hJ)⟩
    simpa using chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hc_succ, hnc⟩

/-- A graph is `0`-chromatic-critical if and only if its vertex type is empty. -/
@[simp]
theorem isChromaticCritical_zero_iff : H.IsChromaticCritical 0 ↔ IsEmpty W := by
  rw [isChromaticCritical_iff, Nat.cast_zero, chromaticNumber_eq_zero_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun J hJ ↦ False.elim (hJ ?_)⟩⟩
  ext v w
  · exact isEmptyElim v
  · exact isEmptyElim v

/-- A graph is `1`-chromatic-critical if and only if its vertex type has a unique vertex
(`Nonempty W ∧ Subsingleton W`). -/
@[simp]
theorem isChromaticCritical_one_iff : H.IsChromaticCritical 1 ↔ Nonempty W ∧ Subsingleton W := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, isChromaticCritical_succ_iff_colorable, colorable_zero_iff,
    not_isEmpty_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [colorable_zero_iff]
  constructor
  · intro h
    refine ⟨fun u v ↦ by_contra fun huv ↦ ?_⟩
    let J : H.Subgraph := H.singletonSubgraph u
    have hJ : J ≠ ⊤ := fun heq ↦ by
      have hv : v ∈ (⊤ : H.Subgraph).verts := Set.mem_univ v
      rw [← heq] at hv
      exact huv (Set.mem_singleton_iff.mp hv).symm
    exact (h J hJ).false ⟨u, Set.mem_singleton u⟩
  · rintro ⟨hsub⟩ J hJ
    refine ⟨fun x ↦ ?_⟩
    apply hJ
    ext u v
    · simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
      exact (hsub u x.val).symm ▸ x.property
    · exact ⟨fun hadj ↦ J.adj_sub hadj, fun hadj ↦ absurd (hsub u v) hadj.ne⟩

private def isoMapSubgraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (J : H.Subgraph) : (J.map e.symm.toHom).coe ≃g J.coe where
  toFun x := ⟨e x.val, by
    obtain ⟨y, hy, hyx⟩ := x.property
    exact (hyx ▸ e.apply_symm_apply y) ▸ hy⟩
  invFun y := ⟨e.symm y.val, Set.mem_image_of_mem _ y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    change J.Adj (e u) (e v) ↔ (J.map e.symm.toHom).Adj u v
    simp only [Subgraph.map_adj, Relation.Map, Iso.toHom, Embedding.coe_toHom,
      RelIso.coe_toRelEmbedding]
    refine ⟨fun hadj ↦ ⟨e u, e v, hadj, e.symm_apply_apply u, e.symm_apply_apply v⟩, ?_⟩
    rintro ⟨a, b, hadj, rfl, rfl⟩
    simpa using hadj

/-- Subgraph chromatic-criticality transfers along a graph isomorphism. -/
theorem IsChromaticCritical.of_iso {k : ℕ} (h : G.IsChromaticCritical k) (e : G ≃g H) :
    H.IsChromaticCritical k := by
  refine ⟨(chromaticNumber_congr e.symm).trans h.1, fun J hJ ↦ ?_⟩
  have hmap_ne : J.map e.symm.toHom ≠ ⊤ := fun heq ↦ hJ <| by
    calc J = J.map Hom.id := J.map_id.symm
      _ = J.map (e.toHom.comp e.symm.toHom) := by rw [e.toHom_comp_symm_toHom]
      _ = (J.map e.symm.toHom).map e.toHom := J.map_comp e.symm.toHom e.toHom
      _ = (⊤ : G.Subgraph).map e.toHom := by rw [heq]
      _ = ⊤ := Subgraph.map_iso_top e
  rw [← chromaticNumber_congr (isoMapSubgraph e J)]
  exact h.2 (J.map e.symm.toHom) hmap_ne

/-- Graph isomorphisms preserve and reflect `k`-chromatic-criticality. -/
theorem Iso.isChromaticCritical_iff {k : ℕ} (e : G ≃g H) :
    G.IsChromaticCritical k ↔ H.IsChromaticCritical k :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end Definition

/-! ### 2. Equivalence with Vertex- and Edge-Criticality and Structural Bounds -/

section CriticalEquivalence

variable {W : Type*} {H : SimpleGraph W}

/-- Every `k`-chromatic-critical graph is `k`-vertex-critical. -/
theorem IsChromaticCritical.isVertexCritical {k : ℕ} (h : H.IsChromaticCritical k) :
    H.IsVertexCritical k := by
  refine ⟨h.1, fun v ↦ ?_⟩
  let J : H.Subgraph := (⊤ : H.Subgraph).induce ({v}ᶜ : Set W)
  have hJ : J ≠ ⊤ := fun heq ↦ by
    have hv : v ∈ (⊤ : H.Subgraph).verts := Set.mem_univ v
    rw [← heq] at hv
    exact hv rfl
  rw [induce_eq_coe_induce_top]
  exact h.2 J hJ

/-- Every `k`-chromatic-critical graph is `k`-edge-chromatic-critical. -/
theorem IsChromaticCritical.isEdgeChromaticCritical {k : ℕ} (h : H.IsChromaticCritical k) :
    H.IsEdgeChromaticCritical k := by
  refine ⟨h.1, fun e he ↦ ?_⟩
  let J : H.Subgraph := (⊤ : H.Subgraph).deleteEdges {e}
  have hJ : J ≠ ⊤ := by
    induction e using Sym2.ind with
    | _ u v =>
      intro heq
      have huv : (⊤ : H.Subgraph).Adj u v := H.mem_edgeSet.mp he
      rw [← heq] at huv
      exact huv.2 (Set.mem_singleton _)
  have hspan : H.deleteEdges {e} = J.spanningCoe := by
    ext u v
    simp [J]
  have hiso : H.deleteEdges {e} ≃g J.coe :=
    hspan ▸ Subgraph.spanningCoeEquivCoeOfSpanning J fun _ ↦ Set.mem_univ _
  rw [chromaticNumber_congr hiso]
  exact h.2 J hJ

/-- A graph is `k`-chromatic-critical if and only if it is both `k`-vertex-critical and
`k`-edge-chromatic-critical. -/
theorem isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical {k : ℕ} :
    H.IsChromaticCritical k ↔ H.IsVertexCritical k ∧ H.IsEdgeChromaticCritical k := by
  refine ⟨fun h ↦ ⟨h.isVertexCritical, h.isEdgeChromaticCritical⟩, ?_⟩
  rintro ⟨hvc, hec⟩
  refine ⟨hvc.chromaticNumber_eq, fun J hJ ↦ ?_⟩
  by_cases hv : J.verts = Set.univ
  · have hex : ∃ u v : W, H.Adj u v ∧ ¬ J.Adj u v := by
      by_contra hnone
      push Not at hnone
      apply hJ
      ext u v
      · simp [hv]
      · exact ⟨fun hadj ↦ J.adj_sub hadj, fun hadj ↦ hnone u v hadj⟩
    obtain ⟨u, v, huv, hnJ⟩ := hex
    let f : J.coe →g H.deleteEdges {s(u, v)} :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy ↦ by
          refine deleteEdges_adj.mpr ⟨J.adj_sub hxy, fun heq ↦ hnJ ?_⟩
          exact (J.adj_congr_of_sym2 heq).mp hxy }
    exact (chromaticNumber_mono_of_hom f).trans_lt
      (hec.chromaticNumber_deleteEdges_lt (H.mem_edgeSet.mpr huv))
  · have hex : ∃ v : W, v ∉ J.verts := by
      by_contra hall
      push Not at hall
      exact hv (Set.eq_univ_of_forall hall)
    obtain ⟨v, hv_not⟩ := hex
    let f : J.coe →g H.induce ({v}ᶜ : Set W) :=
      { toFun := fun x ↦ ⟨x.val, fun hxv ↦ hv_not (hxv ▸ x.property)⟩
        map_rel' := J.adj_sub }
    exact (chromaticNumber_mono_of_hom f).trans_lt (hvc.chromaticNumber_induce_compl_singleton_lt v)

/-- Every `k`-chromatic-critical graph with `1 ≤ k` is connected. -/
theorem IsChromaticCritical.connected {k : ℕ} (hH : H.IsChromaticCritical k) (hk : 1 ≤ k) :
    H.Connected :=
  hH.isVertexCritical.connected hk

/-- Every vertex of a finite `k`-chromatic-critical graph has degree at least `k - 1`. -/
theorem IsChromaticCritical.sub_one_le_degree [Fintype W] [DecidableRel H.Adj] {k : ℕ}
    (hH : H.IsChromaticCritical k) (v : W) : k - 1 ≤ H.degree v :=
  hH.isVertexCritical.sub_one_le_degree v

/-- Every finite `k`-chromatic-critical graph has at least `k` vertices. -/
theorem IsChromaticCritical.le_card [Fintype W] {k : ℕ} (hH : H.IsChromaticCritical k) :
    k ≤ Fintype.card W := by
  have hle : (k : ℕ∞) ≤ (Fintype.card W : ℕ∞) := by
    rw [← hH.chromaticNumber_eq]
    exact H.chromaticNumber_le_card
  exact ENat.natCast_le_natCast.mp hle

/-- Every finite `k`-chromatic-critical graph has at least `(k - 1) * |W| / 2` edges, stated
integrally as `(k - 1) * Fintype.card W ≤ 2 * H.edgeFinset.card`. -/
theorem IsChromaticCritical.two_mul_card_edgeFinset_ge [Fintype W] [DecidableRel H.Adj] {k : ℕ}
    (hH : H.IsChromaticCritical k) : (k - 1) * Fintype.card W ≤ 2 * H.edgeFinset.card := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  calc (k - 1) * Fintype.card W = ∑ _v : W, (k - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ v : W, H.degree v := Finset.sum_le_sum fun v _ ↦ hH.sub_one_le_degree v

end CriticalEquivalence

/-! ### 3. Independent Set Chromatic Bound and Critical Subgraph Existence -/

section IndepAndExistence

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting an independent set `S` and `k`-coloring the remainder yields a `(k + 1)`-coloring of
`G`. -/
theorem IsIndepSet.colorable_succ_of_colorable_induce_compl {S : Set V} {k : ℕ}
    (hS : G.IsIndepSet S) (hc : (G.induce Sᶜ).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hc
  refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ S then Fin.last k else (C ⟨x, hx⟩).castSucc) ?_⟩
  intro x y hxy
  split_ifs with hx hy hy
  · exact absurd hxy (hS hx hy hxy.ne)
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact (Fin.castSucc_injective k).ne (C.valid hxy)

/-- Deleting an independent set drops the chromatic number by at most `1`. -/
theorem IsIndepSet.chromaticNumber_le_induce_compl_add_one {S : Set V} (hS : G.IsIndepSet S) :
    G.chromaticNumber ≤ (G.induce Sᶜ).chromaticNumber + 1 := by
  by_cases htop : (G.induce Sᶜ).chromaticNumber = ⊤
  · rw [htop]
    simp
  · obtain ⟨m, hm⟩ := chromaticNumber_ne_top_iff_exists.mp htop
    have hm_eq : ((G.induce Sᶜ).chromaticNumber.toNat : ℕ∞) = (G.induce Sᶜ).chromaticNumber :=
      ENat.natCast_toNat htop
    have hc : (G.induce Sᶜ).Colorable (G.induce Sᶜ).chromaticNumber.toNat :=
      colorable_chromaticNumber hm
    have hsucc := (hS.colorable_succ_of_colorable_induce_compl hc).chromaticNumber_le
    simpa [hm_eq, Nat.cast_add_one] using hsucc

/-- If `G` has chromatic number at least `k` (`1 ≤ k`) and `S` is an independent set, then
`G.induce Sᶜ` has chromatic number at least `k - 1`. -/
theorem IsIndepSet.sub_one_le_chromaticNumber_induce_compl {S : Set V} {k : ℕ}
    (hS : G.IsIndepSet S) (hk : (k : ℕ∞) ≤ G.chromaticNumber) (hk1 : 1 ≤ k) :
    ((k - 1 : ℕ) : ℕ∞) ≤ (G.induce Sᶜ).chromaticNumber := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, le_chromaticNumber_iff_colorable]
  intro n hc
  by_contra hlt
  push Not at hlt
  have hcol : G.Colorable (n + 1) := hS.colorable_succ_of_colorable_induce_compl hc
  have hle : (m + 1 : ℕ∞) ≤ (n + 1 : ℕ∞) := by
    have hle' := hk.trans hcol.chromaticNumber_le
    simpa using hle'
  have hle_nat : m + 1 ≤ n + 1 := ENat.natCast_le_natCast.mp hle
  omega

private def isoCoeSubgraph {G : SimpleGraph V} (H : G.Subgraph) (J : H.coe.Subgraph) :
    (H.coeSubgraph J).coe ≃g J.coe where
  toFun x :=
    ⟨⟨x.val, by obtain ⟨y, _, hyx⟩ := x.property; exact hyx ▸ y.property⟩,
      by obtain ⟨y, hy, hyx⟩ := x.property; exact (Subtype.ext hyx : y = ⟨x.val, _⟩) ▸ hy⟩
  invFun y := ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    change J.Adj _ _ ↔ (H.coeSubgraph J).Adj u v
    rw [Subgraph.coeSubgraph_adj]
    exact ⟨fun hadj ↦ ⟨_, _, hadj⟩, fun ⟨_, _, hadj⟩ ↦ hadj⟩

/-- Every finite graph of chromatic number at least `k` contains a `k`-chromatic-critical subgraph.
-/
theorem exists_subgraph_isChromaticCritical [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : (k : ℕ∞) ≤ G.chromaticNumber) : ∃ H : G.Subgraph, H.coe.IsChromaticCritical k := by
  classical
  let S : Set G.Subgraph := {H : G.Subgraph | (k : ℕ∞) ≤ H.coe.chromaticNumber}
  have htop : (⊤ : G.Subgraph) ∈ S := by
    simpa [S, chromaticNumber_congr (Subgraph.topIso (G := G))] using hk
  obtain ⟨H, hHS, hmin⟩ := (Set.toFinite S).exists_minimal ⟨⊤, htop⟩
  refine ⟨H, le_antisymm ?_ hHS, fun J hJ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hk_lt : (k : ℕ∞) < H.coe.chromaticNumber := hnot
    have hk1_le : ((k + 1 : ℕ) : ℕ∞) ≤ H.coe.chromaticNumber := by
      simpa using Order.add_one_le_of_lt hk_lt
    have hne : Nonempty H.verts := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have h0 : H.coe.chromaticNumber = 0 := chromaticNumber_eq_zero_of_isEmpty
      rw [h0] at hk1_le
      exact absurd hk1_le (by simp)
    obtain ⟨v⟩ := hne
    have hind : H.coe.IsIndepSet ({v} : Set H.verts) :=
      fun x hx y hy hxy ↦ absurd (hx.trans hy.symm) hxy
    have hle_ind : (k : ℕ∞) ≤ (H.coe.induce ({v}ᶜ : Set H.verts)).chromaticNumber := by
      have hsub := hind.sub_one_le_chromaticNumber_induce_compl hk1_le (by omega)
      simpa using hsub
    let J₀ : H.coe.Subgraph := (⊤ : H.coe.Subgraph).induce ({v}ᶜ : Set H.verts)
    have hJ₀_ne : J₀ ≠ ⊤ := fun heq ↦ by
      have hv : v ∈ (⊤ : H.coe.Subgraph).verts := Set.mem_univ v
      rw [← heq] at hv
      exact hv rfl
    have hJ₀_mem : H.coeSubgraph J₀ ∈ S := by
      change (k : ℕ∞) ≤ (H.coeSubgraph J₀).coe.chromaticNumber
      rw [chromaticNumber_congr (isoCoeSubgraph H J₀), ← induce_eq_coe_induce_top]
      exact hle_ind
    have hle_H : H.coeSubgraph J₀ ≤ H := Subgraph.coeSubgraph_le J₀
    have heq_H : H = H.coeSubgraph J₀ := (hmin hJ₀_mem hle_H).antisymm hle_H
    have heq_top : J₀ = ⊤ :=
      Subgraph.coeSubgraph_injective H (heq_H.symm.trans (Subgraph.map_hom_top H).symm)
    exact hJ₀_ne heq_top
  · by_contra hnot
    push Not at hnot
    have hJ_mem : H.coeSubgraph J ∈ S := by
      change (k : ℕ∞) ≤ (H.coeSubgraph J).coe.chromaticNumber
      rw [chromaticNumber_congr (isoCoeSubgraph H J)]
      exact hnot
    have hle_H : H.coeSubgraph J ≤ H := Subgraph.coeSubgraph_le J
    have heq_H : H = H.coeSubgraph J := (hmin hJ_mem hle_H).antisymm hle_H
    exact hJ (Subgraph.coeSubgraph_injective H (heq_H.symm.trans (Subgraph.map_hom_top H).symm))

end IndepAndExistence

/-! ### 4. Connected Subgraph Edge-Extension Bound -/

section ConnectedExtension

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma exists_edgeFinset_extension {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (E₀ : Finset (Sym2 V)) (S₀ : Finset V) (hE₀_verts : E₀ ⊆ S₀.sym2) (hS₀_ne : S₀.Nonempty) :
    ∀ n : ℕ, S₀.card + n ≤ Fintype.card V →
      ∃ (S : Finset V) (F : Finset (Sym2 V)),
        S₀ ⊆ S ∧ F ⊆ G.edgeFinset \ E₀ ∧ F ⊆ S.sym2 ∧ S.card = S₀.card + n ∧ F.card = n := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨S₀, ∅, Finset.Subset.rfl, Finset.empty_subset _, Finset.empty_subset _, rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, F, hS₀S, hFsub, hFverts, hScard, hFcard⟩ := ih (by omega)
    have hS_lt : S.card < Fintype.card V := by omega
    have hS_ne_univ : S ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ] at hS_lt
      exact hS_lt.false
    obtain ⟨b, hb⟩ : ∃ b : V, b ∉ S := by
      by_contra hall
      push Not at hall
      exact hS_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨a, ha⟩ := hS₀_ne.mono hS₀S
    obtain ⟨p⟩ := hconn a b
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk (S := (S : Set V)) p ha hb
    have hmem_edge : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
    have hnot_E₀ : s(x, y) ∉ E₀ := fun hmem ↦ by
      have hy_sym : y ∈ s(x, y) := Sym2.mem_mk_right x y
      have hsub := Finset.mem_sym2_iff.mp (hE₀_verts hmem) y hy_sym
      exact hyS (hS₀S hsub)
    have hnot_F : s(x, y) ∉ F := fun hmem ↦ by
      have hy_sym : y ∈ s(x, y) := Sym2.mem_mk_right x y
      exact hyS (Finset.mem_sym2_iff.mp (hFverts hmem) y hy_sym)
    have hxy_sym : s(x, y) ∈ (insert y S).sym2 := by
      rw [Finset.mem_sym2_iff]
      intro z hz
      rcases Sym2.mem_iff.mp hz with hzx | hzy
      · exact Finset.mem_insert_of_mem (hzx ▸ hxS)
      · exact hzy ▸ Finset.mem_insert_self y S
    have hF'_verts : insert s(x, y) F ⊆ (insert y S).sym2 :=
      Finset.insert_subset_iff.mpr
        ⟨hxy_sym, hFverts.trans (Finset.sym2_mono (Finset.subset_insert y S))⟩
    refine ⟨insert y S, insert s(x, y) F, hS₀S.trans (Finset.subset_insert y S), ?_,
      hF'_verts, ?_, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem_edge, hnot_E₀⟩, hFsub⟩
    · rw [Finset.card_insert_of_notMem hyS, hScard]
      omega
    · rw [Finset.card_insert_of_notMem hnot_F, hFcard]

/-- In a finite connected graph `G`, extending any nonempty subgraph `H` to span `V` requires at
least `|V| - |H.verts|` additional edges:
`H.coe.edgeFinset.card + Fintype.card V ≤ G.edgeFinset.card + Fintype.card H.verts`. -/
theorem Connected.card_verts_add_card_edgeFinset_subgraph_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (H : G.Subgraph) [Fintype H.verts] [DecidableRel H.Adj] (hne : H.verts.Nonempty) :
    H.coe.edgeFinset.card + Fintype.card V ≤ G.edgeFinset.card + Fintype.card H.verts := by
  classical
  let E₀ : Finset (Sym2 V) :=
    H.coe.edgeFinset.map (Function.Embedding.subtype (· ∈ H.verts)).sym2Map
  have hE₀_card : E₀.card = H.coe.edgeFinset.card := Finset.card_map _
  have hE₀_sub : E₀ ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he' ⊢
      exact H.adj_sub he'
  have hE₀_verts : E₀ ⊆ H.verts.toFinset.sym2 := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', _, rfl⟩ := he
    induction e' using Sym2.ind with
    | _ u v =>
      simp [Finset.mem_sym2_iff]
  have hS₀_le : H.verts.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  have hS₀_card : H.verts.toFinset.card = Fintype.card H.verts := Set.toFinset_card H.verts
  obtain ⟨_, F, _, hFsub, _, _, hFcard⟩ :=
    exists_edgeFinset_extension hconn E₀ H.verts.toFinset hE₀_verts
      (Set.toFinset_nonempty.mpr hne) (Fintype.card V - H.verts.toFinset.card) (by omega)
  have hdisj : Disjoint F E₀ :=
    Finset.disjoint_left.mpr fun e he ↦ (Finset.mem_sdiff.mp (hFsub he)).2
  have hunion_sub : F ∪ E₀ ⊆ G.edgeFinset :=
    Finset.union_subset (hFsub.trans Finset.sdiff_subset) hE₀_sub
  have hcard_le : F.card + E₀.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  omega

end ConnectedExtension

/-! ### 5. Characterization of `3`-Critical Graphs as Odd Cycles -/

section ThreeCritical

variable {W : Type*} {H : SimpleGraph W}

/-- Every odd cycle graph is `3`-chromatic-critical. -/
theorem IsOddCycle.isChromaticCritical (hH : H.IsOddCycle) : H.IsChromaticCritical 3 := by
  obtain ⟨n, hn3, hodd, ⟨e⟩⟩ := isOddCycle_iff.mp hH
  rw [e.isChromaticCritical_iff]
  rw [isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical]
  have hec : (cycleGraph n).IsEdgeChromaticCritical 3 :=
    isEdgeChromaticCritical_cycleGraph_odd hodd hn3
  have hdeg : ∀ v : Fin n, ∃ w : Fin n, (cycleGraph n).Adj v w := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    intro v
    refine ⟨v + 1, ?_⟩
    rw [← mem_neighborSet, cycleGraph_neighborSet]
    simp
  exact ⟨hec.isVertexCritical_of_forall_exists_adj hdeg, hec⟩

/-- Every finite `3`-chromatic-critical simple graph is an odd cycle. -/
theorem IsChromaticCritical.isOddCycle_of_three [Finite W] (hH : H.IsChromaticCritical 3) :
    H.IsOddCycle := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hnb : ¬ H.IsBipartite := fun hb ↦ by
    have hle : H.chromaticNumber ≤ 2 := hb.chromaticNumber_le
    have h3 : H.chromaticNumber = 3 := hH.chromaticNumber_eq
    rw [h3] at hle
    exact absurd hle (by decide)
  rw [isBipartite_iff_not_exists_odd_isCycle, not_not] at hnb
  obtain ⟨u, c, hc, hodd⟩ := hnb
  have htop_eq : c.toSubgraph = ⊤ := by
    by_contra hne
    have hlt := hH.chromaticNumber_coe_lt hne
    let c' := c.mapToSubgraph
    have hlen : c'.length = c.length :=
      (c'.length_map c.toSubgraph.hom).symm.trans (congrArg Walk.length c.map_mapToSubgraph_hom)
    have h3le : 3 ≤ c.toSubgraph.coe.chromaticNumber :=
      Walk.three_le_chromaticNumber_of_odd_loop c' (hlen ▸ hodd)
    exact not_lt_of_ge h3le hlt
  have hsupp : ∀ v : W, v ∈ c.support := fun v ↦ by
    rw [← c.mem_verts_toSubgraph, htop_eq]
    exact Set.mem_univ v
  have hreg : H.IsRegularOfDegree 2 := fun v ↦ by
    have hncard := hc.ncard_neighborSet_toSubgraph_eq_two (hsupp v)
    rw [htop_eq, Subgraph.neighborSet_top, ncard_neighborSet] at hncard
    exact hncard
  obtain ⟨h3, ⟨e⟩⟩ :=
    nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two (hH.connected (by decide)) hreg
  have hodd_card : Odd (Fintype.card W) := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    have h2 : (cycleGraph (Fintype.card W)).chromaticNumber = 2 :=
      chromaticNumber_cycleGraph_of_even (Fintype.card W) (by omega) heven
    rw [← chromaticNumber_congr e, hH.chromaticNumber_eq] at h2
    exact absurd h2 (by decide)
  exact isOddCycle_iff.mpr ⟨Fintype.card W, h3, hodd_card, ⟨e⟩⟩

/-- A finite simple graph is `3`-chromatic-critical if and only if it is an odd cycle. -/
theorem isChromaticCritical_three_iff_isOddCycle [Finite W] :
    H.IsChromaticCritical 3 ↔ H.IsOddCycle :=
  ⟨IsChromaticCritical.isOddCycle_of_three, IsOddCycle.isChromaticCritical⟩

end ThreeCritical

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- Every finite complete graph `⊤` on `V` is `Fintype.card V`-chromatic-critical. -/
@[simp]
theorem isChromaticCritical_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).IsChromaticCritical (Fintype.card V) := by
  rw [isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical]
  exact ⟨isVertexCritical_top, isEdgeChromaticCritical_top⟩

/-- Positive witness: the `5`-cycle `C₅` is `3`-chromatic-critical. -/
theorem isChromaticCritical_cycleGraph_five : (cycleGraph 5).IsChromaticCritical 3 :=
  isOddCycle_cycleGraph_five.isChromaticCritical

/-- Negative witness on `Fin 3`: the `3`-vertex path `P₃` is not `2`-chromatic-critical. -/
theorem not_isChromaticCritical_pathGraph_three : ¬ (pathGraph 3).IsChromaticCritical 2 :=
  fun h ↦ not_isVertexCritical_pathGraph_three h.isVertexCritical

end Witnesses

end SimpleGraph
