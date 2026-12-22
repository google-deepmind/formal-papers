module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.DistanceRegular.LocallyLinear
public import PaperLib.Combinatorics.DistanceRegular.SquareGrid
public import PaperLib.Combinatorics.SimpleGraph.CubicTriangleFree
public import PaperLib.Combinatorics.SimpleGraph.MobiusLadder
public import PaperLib.Combinatorics.SimpleGraph.NicelyDistanceBalanced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Classification of Locally Linear 4-Regular Graphs of Orders 9 and 12

This module establishes the exact isomorphism classifications of `(v, 4, 1)`-edge-regular
(equivalently, finite locally linear `4`-regular) simple graphs at orders `9` and `12`:

1. **Order `9` uniqueness**: `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` is
   connected, has diameter `2`, and is `(9, 4, 1)`-edge-regular; conversely, every
   `(9, 4, 1)`-edge-regular simple graph is isomorphic to
   `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`
   (`nonempty_iso_top_boxProd_top_of_isEdgeRegularWith_nine_four_one`,
   `isEdgeRegularWith_nine_four_one_iff`).
2. **Order `12` line-graph realizations**: the line graph of any `8`-vertex `3`-regular
   triangle-free simple graph is `(12, 4, 1)`-edge-regular
   (`isEdgeRegularWith_lineGraph_of_cubic_cliqueFree`); in particular,
   `(hypercubeGraph 3).lineGraph` and `(mobiusLadderGraph 4).lineGraph` are connected,
   non-isomorphic, and `(12, 4, 1)`-edge-regular.
3. **Order `12` classification**: every `(12, 4, 1)`-edge-regular simple graph is isomorphic
   either to the cuboctahedral graph `(hypercubeGraph 3).lineGraph` or to
   `(mobiusLadderGraph 4).lineGraph` (`nonempty_iso_lineGraph_twelve_four_one`,
   `isEdgeRegularWith_twelve_four_one_iff`).

All theorems in this module hold under standard Lean axioms.

## Main declarations

- `SimpleGraph.isEdgeRegularWith_top_boxProd_top_fin_three`,
  `SimpleGraph.connected_top_boxProd_top_fin_three`,
  `SimpleGraph.diam_top_boxProd_top_fin_three`,
  `SimpleGraph.nonempty_iso_top_boxProd_top_of_isEdgeRegularWith_nine_four_one`,
  `SimpleGraph.isEdgeRegularWith_nine_four_one_iff`
- `SimpleGraph.isEdgeRegularWith_lineGraph_of_cubic_cliqueFree`,
  `SimpleGraph.isEdgeRegularWith_lineGraph_hypercubeGraph_three`,
  `SimpleGraph.instDecidableRelLineGraphMobiusLadderGraphAdj`,
  `SimpleGraph.isEdgeRegularWith_lineGraph_mobiusLadderGraph_four`,
  `SimpleGraph.connected_lineGraph_hypercubeGraph_three`,
  `SimpleGraph.connected_lineGraph_mobiusLadderGraph_four`,
  `SimpleGraph.not_nonempty_iso_lineGraph_hypercubeGraph_three_mobiusLadderGraph_four`
- `SimpleGraph.nonempty_iso_lineGraph_twelve_four_one`,
  `SimpleGraph.isEdgeRegularWith_twelve_four_one_iff`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 0. Private Helpers -/

private noncomputable def isoOfSurjectiveOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hregH : H.IsRegularOfDegree k)
    (hregG : G.IsRegularOfDegree k) (f : α → β) (hf : Function.Surjective f)
    (hadj : ∀ x y : α, H.Adj x y → G.Adj (f x) (f y)) : H ≃g G := by
  classical
  let e : α ≃ β := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩)
  have hnbhd : ∀ x : α, (H.neighborFinset x).map e.toEmbedding = G.neighborFinset (e x) :=
    fun x ↦ Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        exact (G.mem_neighborFinset _ _).mpr (hadj x y ((H.mem_neighborFinset _ _).mp hy)))
      (by
        rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
          hregH x, hregG (e x)])
  refine RelIso.mk e fun {x y} ↦ ⟨fun h ↦ ?_, fun h ↦ hadj x y h⟩
  obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp (hnbhd x ▸ (G.mem_neighborFinset _ _).mpr h)
  exact e.injective hze ▸ (H.mem_neighborFinset _ _).mp hz

private lemma adj_fin3_triple {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) {i j : Fin 3} (hij : i ≠ j) :
    G.Adj (![a, b, c] i) (![a, b, c] j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact hab | exact hac | exact hbc |
      exact hab.symm | exact hac.symm | exact hbc.symm

private lemma pair_split {V : Type*} {a b u₁ u₂ : V}
    (hor : a = u₁ ∨ a = u₂ ∨ b = u₁ ∨ b = u₂)
    (hn : ¬ ((a = u₁ ∨ a = u₂) ∧ (b = u₁ ∨ b = u₂))) :
    ∃ y₁ y₂ : V, (y₁ = a ∧ y₂ = b ∨ y₁ = b ∧ y₂ = a) ∧
      (y₁ = u₁ ∨ y₁ = u₂) ∧ (y₂ ≠ u₁ ∧ y₂ ≠ u₂) := by
  by_cases ha : a = u₁ ∨ a = u₂
  · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, ha, not_or.mp (fun hb ↦ hn ⟨ha, hb⟩)⟩
  · have hb : b = u₁ ∨ b = u₂ := by tauto
    exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hb, not_or.mp ha⟩

/-! ### 1. Uniqueness of the Nine-Vertex (9, 4, 1)-Edge-Regular Graph -/

/-- The `3 × 3` rook graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` is
`(9, 4, 1)`-edge-regular. -/
theorem isEdgeRegularWith_top_boxProd_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).IsEdgeRegularWith 9 4 1 := by
  classical
  have hiso : (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) ≃g
      squareGridGraph (Fin 3) :=
    RelIso.refl _
  exact hiso.isEdgeRegularWith_iff.mpr
    (by simpa using isEdgeRegularWith_squareGridGraph (α := Fin 3) (by decide))

/-- The `3 × 3` rook graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` is
connected. -/
theorem connected_top_boxProd_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Connected :=
  (connected_top (V := Fin 3)).boxProd (connected_top (V := Fin 3))

/-- The `3 × 3` rook graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` has diameter
`2`. -/
theorem diam_top_boxProd_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).diam = 2 := by
  let K3 := (⊤ : SimpleGraph (Fin 3))
  have hed_le : (K3 □ K3).ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
    rw [edist_boxProd]
    exact (add_le_add (edist_le_ediam.trans_eq ediam_top)
      (edist_le_ediam.trans_eq ediam_top)).trans_eq (by decide)
  have hed01 : (K3 □ K3).edist ((0 : Fin 3), (0 : Fin 3)) (1, 1) = 2 := by
    rw [edist_boxProd, edist_top_of_ne (by decide)]; rfl
  have hed_eq : (K3 □ K3).ediam = 2 := le_antisymm hed_le (hed01 ▸ edist_le_ediam)
  rw [SimpleGraph.diam, hed_eq]; rfl

private lemma commonNeighbor_unique_of_edgeRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ} (her : G.IsEdgeRegularWith v k 1)
    {x y a b : V} (hxy : G.Adj x y) (hxa : G.Adj x a) (hya : G.Adj y a)
    (hxb : G.Adj x b) (hyb : G.Adj y b) : a = b := by
  have hsub : Subsingleton (G.commonNeighbors x y) :=
    Fintype.card_le_one_iff_subsingleton.mp (her.card_commonNeighbors_eq hxy).le
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨a, hxa, hya⟩ : G.commonNeighbors x y) ⟨b, hxb, hyb⟩)

private lemma second_triangle_off_closed_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1)
    {x₀ u v : V} (hxu : G.Adj x₀ u) (hxv : G.Adj x₀ v) (huv : G.Adj u v)
    (hclosed : ∀ z ∈ insert x₀ (G.neighborFinset x₀), G.Adj u z → z = x₀ ∨ z = v) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ w₁ ∉ insert x₀ (G.neighborFinset x₀) ∧
      w₂ ∉ insert x₀ (G.neighborFinset x₀) ∧ G.Adj u w₁ ∧ G.Adj u w₂ ∧ G.Adj w₁ w₂ := by
  let S₀ := insert x₀ (G.neighborFinset x₀)
  have hinter : G.neighborFinset u ∩ S₀ = {x₀, v} := by
    ext z
    simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨huz, hzS⟩ ↦ hclosed z hzS huz, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨hxu.symm, Finset.mem_insert_self _ _⟩
    · exact ⟨huv, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxv)⟩
  have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset u) S₀
  rw [hinter, Finset.card_pair hxv.ne, her.card_neighborFinset_eq u] at hadd
  have hsdiff_card : (G.neighborFinset u \ S₀).card = 2 := by omega
  obtain ⟨w₁, w₂, hw12, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
  have hw₁_s : w₁ ∈ G.neighborFinset u \ S₀ := hsdiff_eq ▸ Finset.mem_insert_self w₁ {w₂}
  have hw₂_s : w₂ ∈ G.neighborFinset u \ S₀ :=
    hsdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
  have huw₁ : G.Adj u w₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw₁_s).1
  have huw₂ : G.Adj u w₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw₂_s).1
  have hw₁_not : w₁ ∉ S₀ := (Finset.mem_sdiff.mp hw₁_s).2
  have hw₂_not : w₂ ∉ S₀ := (Finset.mem_sdiff.mp hw₂_s).2
  obtain ⟨⟨c, huc, hw₁c⟩⟩ :=
    Fintype.card_pos_iff.mp (by rw [her.card_commonNeighbors_eq huw₁]; decide)
  have hc_eq : c = w₂ := by
    by_cases hcS : c ∈ S₀
    · rcases hclosed c hcS huc with rfl | rfl
      · exact absurd ((G.mem_neighborFinset _ _).mpr hw₁c.symm)
          fun h ↦ hw₁_not (Finset.mem_insert_of_mem h)
      · have hx₀_eq := commonNeighbor_unique_of_edgeRegular her huv
          hxu.symm hxv.symm huw₁ hw₁c.symm
        exact absurd hx₀_eq fun h ↦ hw₁_not (h ▸ Finset.mem_insert_self _ _)
    · have hc_sd : c ∈ G.neighborFinset u \ S₀ :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huc, hcS⟩
      rw [hsdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hc_sd
      exact hc_sd.resolve_left hw₁c.ne.symm
  exact ⟨w₁, w₂, hw12, hw₁_not, hw₂_not, huw₁, huw₂, hc_eq ▸ hw₁c⟩

private lemma nine_vertex_grid_map_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1)
    (x₀₀ x₀₁ x₀₂ x₁₀ y₁₁ y₁₂ x₂₀ y₂₁ y₂₂ : V)
    (hS₀_mem : ∀ z, z = x₀₀ ∨ z = x₀₁ ∨ z = x₀₂ ∨ z = x₁₀ ∨ z = x₂₀ ∨
      z = y₁₁ ∨ z = y₁₂ ∨ z = y₂₁ ∨ z = y₂₂)
    (hrow0 : G.Adj x₀₀ x₀₁ ∧ G.Adj x₀₀ x₀₂ ∧ G.Adj x₀₁ x₀₂)
    (hrow1 : G.Adj x₁₀ y₁₁ ∧ G.Adj x₁₀ y₁₂ ∧ G.Adj y₁₁ y₁₂)
    (hrow2 : G.Adj x₂₀ y₂₁ ∧ G.Adj x₂₀ y₂₂ ∧ G.Adj y₂₁ y₂₂)
    (hcol0 : G.Adj x₀₀ x₁₀ ∧ G.Adj x₀₀ x₂₀ ∧ G.Adj x₁₀ x₂₀)
    (hcol1 : G.Adj x₀₁ y₁₁ ∧ G.Adj x₀₁ y₂₁ ∧ G.Adj y₁₁ y₂₁)
    (hcol2 : G.Adj x₀₂ y₁₂ ∧ G.Adj x₀₂ y₂₂ ∧ G.Adj y₁₂ y₂₂) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) := by
  let f : Fin 3 × Fin 3 → V := fun p ↦
    match p.1, p.2 with
    | 0, 0 => x₀₀ | 0, 1 => x₀₁ | 0, 2 => x₀₂
    | 1, 0 => x₁₀ | 1, 1 => y₁₁ | 1, 2 => y₁₂
    | 2, 0 => x₂₀ | 2, 1 => y₂₁ | 2, 2 => y₂₂
  have hf_surj : Function.Surjective f := fun z ↦ by
    rcases hS₀_mem z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨(0, 0), rfl⟩, ⟨(0, 1), rfl⟩, ⟨(0, 2), rfl⟩, ⟨(1, 0), rfl⟩, ⟨(2, 0), rfl⟩,
      ⟨(1, 1), rfl⟩, ⟨(1, 2), rfl⟩, ⟨(2, 1), rfl⟩, ⟨(2, 2), rfl⟩]
  have hR0 : (fun j : Fin 3 ↦ f (0, j)) = ![x₀₀, x₀₁, x₀₂] := by ext j; fin_cases j <;> rfl
  have hR1 : (fun j : Fin 3 ↦ f (1, j)) = ![x₁₀, y₁₁, y₁₂] := by ext j; fin_cases j <;> rfl
  have hR2 : (fun j : Fin 3 ↦ f (2, j)) = ![x₂₀, y₂₁, y₂₂] := by ext j; fin_cases j <;> rfl
  have hC0 : (fun i : Fin 3 ↦ f (i, 0)) = ![x₀₀, x₁₀, x₂₀] := by ext i; fin_cases i <;> rfl
  have hC1 : (fun i : Fin 3 ↦ f (i, 1)) = ![x₀₁, y₁₁, y₂₁] := by ext i; fin_cases i <;> rfl
  have hC2 : (fun i : Fin 3 ↦ f (i, 2)) = ![x₀₂, y₁₂, y₂₂] := by ext i; fin_cases i <;> rfl
  refine ⟨(isoOfSurjectiveOfRegular (by simp [her.card_eq])
    isEdgeRegularWith_top_boxProd_top_fin_three.regular her.regular f hf_surj ?_).symm⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (⟨hi, hj⟩ | ⟨hj, hi⟩)
  · rw [top_adj] at hi; subst hj
    change G.Adj (f (i₁, j₁)) (f (i₂, j₁))
    fin_cases j₁
    · exact congrFun hC0 i₁ ▸ congrFun hC0 i₂ ▸ adj_fin3_triple hcol0.1 hcol0.2.1 hcol0.2.2 hi
    · exact congrFun hC1 i₁ ▸ congrFun hC1 i₂ ▸ adj_fin3_triple hcol1.1 hcol1.2.1 hcol1.2.2 hi
    · exact congrFun hC2 i₁ ▸ congrFun hC2 i₂ ▸ adj_fin3_triple hcol2.1 hcol2.2.1 hcol2.2.2 hi
  · rw [top_adj] at hj; subst hi
    change G.Adj (f (i₁, j₁)) (f (i₁, j₂))
    fin_cases i₁
    · exact congrFun hR0 j₁ ▸ congrFun hR0 j₂ ▸ adj_fin3_triple hrow0.1 hrow0.2.1 hrow0.2.2 hj
    · exact congrFun hR1 j₁ ▸ congrFun hR1 j₂ ▸ adj_fin3_triple hrow1.1 hrow1.2.1 hrow1.2.2 hj
    · exact congrFun hR2 j₁ ▸ congrFun hR2 j₂ ▸ adj_fin3_triple hrow2.1 hrow2.2.1 hrow2.2.2 hj

private lemma nine_vertex_grid_compl_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1)
    {S₀ : Finset V} (hS₀_card : S₀.card = 5)
    {x₁₁ x₁₂ x₂₁ x₂₂ : V} (h12 : x₁₁ ≠ x₁₂) (h34 : x₂₁ ≠ x₂₂)
    (hx₁₁ : x₁₁ ∉ S₀) (hx₁₂ : x₁₂ ∉ S₀) (hx₂₁ : x₂₁ ∉ S₀) (hx₂₂ : x₂₂ ∉ S₀)
    (hdisj : ∀ a ∈ ({x₁₁, x₁₂} : Finset V), ∀ b ∈ ({x₂₁, x₂₂} : Finset V), a ≠ b) :
    ∀ z : V, z ∉ S₀ → z = x₁₁ ∨ z = x₁₂ ∨ z = x₂₁ ∨ z = x₂₂ := by
  have hS₀_compl : S₀ᶜ = {x₁₁, x₁₂, x₂₁, x₂₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [Finset.mem_compl.mpr hx₁₁, Finset.mem_compl.mpr hx₁₂,
        Finset.mem_compl.mpr hx₂₁, Finset.mem_compl.mpr hx₂₂]
    · have hS₀c_card : S₀ᶜ.card = 4 := by rw [Finset.card_compl, hS₀_card, her.card_eq]
      rw [hS₀c_card, Finset.card_insert_of_notMem (fun h ↦ by
          rcases (by simpa using h) with h | h | h
          exacts [h12 h, hdisj x₁₁ (by simp) x₂₁ (by simp) h,
            hdisj x₁₁ (by simp) x₂₂ (by simp) h]),
        Finset.card_insert_of_notMem (fun h ↦ by
          rcases (by simpa using h) with h | h
          exacts [hdisj x₁₂ (by simp) x₂₁ (by simp) h,
            hdisj x₁₂ (by simp) x₂₂ (by simp) h]),
        Finset.card_pair h34]
  intro z hz
  have hz' : z ∈ S₀ᶜ := Finset.mem_compl.mpr hz
  rw [hS₀_compl] at hz'
  simpa [Finset.mem_insert, Finset.mem_singleton] using hz'

private lemma pair_disj_off_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1)
    {x₀ x₁₀ x₂₀ : V} {S₀ : Finset V} (hx₀ : x₀ ∈ S₀)
    (h10 : G.Adj x₀ x₁₀) (h20 : G.Adj x₀ x₂₀) (hb_adj : G.Adj x₁₀ x₂₀)
    {x₁₁ x₁₂ x₂₁ x₂₂ : V} (hx₁₁ : x₁₁ ∉ S₀) (hx₁₂ : x₁₂ ∉ S₀)
    (h10_11 : G.Adj x₁₀ x₁₁) (h10_12 : G.Adj x₁₀ x₁₂)
    (h20_21 : G.Adj x₂₀ x₂₁) (h20_22 : G.Adj x₂₀ x₂₂) :
    ∀ a ∈ ({x₁₁, x₁₂} : Finset V), ∀ b ∈ ({x₂₁, x₂₂} : Finset V), a ≠ b := by
  intro a ha b hb hab; subst hab
  have ha10 : G.Adj x₁₀ a := by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    exacts [h10_11, Finset.mem_singleton.mp ha' ▸ h10_12]
  have ha20 : G.Adj x₂₀ a := by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    exacts [h20_21, Finset.mem_singleton.mp hb' ▸ h20_22]
  have ha_not : a ∉ S₀ := by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    exacts [hx₁₁, Finset.mem_singleton.mp ha' ▸ hx₁₂]
  have hx_eq := commonNeighbor_unique_of_edgeRegular her hb_adj h10.symm h20.symm ha10 ha20
  exact ha_not (hx_eq ▸ hx₀)

private lemma nine_vertex_grid_col_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1)
    {S₀ : Finset V} {x₀₁ x₁₀ x₂₀ x₁₁ x₁₂ x₂₁ x₂₂ u₁ u₂ : V}
    (hu12 : u₁ ≠ u₂) (hu₁_not : u₁ ∉ S₀) (hu₂_not : u₂ ∉ S₀)
    (h10_11 : G.Adj x₁₀ x₁₁) (h10_12 : G.Adj x₁₀ x₁₂) (h11_12 : G.Adj x₁₁ x₁₂)
    (h20_21 : G.Adj x₂₀ x₂₁) (h20_22 : G.Adj x₂₀ x₂₂) (h21_22 : G.Adj x₂₁ x₂₂)
    (h01_u1 : G.Adj x₀₁ u₁) (h01_u2 : G.Adj x₀₁ u₂) (hu1_u2 : G.Adj u₁ u₂)
    (hb_adj : G.Adj x₁₀ x₂₀) (hx₀₁_x₁₀ : ¬ G.Adj x₀₁ x₁₀) (hx₀₁_x₂₀ : ¬ G.Adj x₀₁ x₂₀)
    (hS₀c_mem : ∀ z : V, z ∉ S₀ → z = x₁₁ ∨ z = x₁₂ ∨ z = x₂₁ ∨ z = x₂₂)
    (hdisj : ∀ a ∈ ({x₁₁, x₁₂} : Finset V), ∀ b ∈ ({x₂₁, x₂₂} : Finset V), a ≠ b) :
    ∃ y₁₁ y₁₂ y₂₁ y₂₂ : V,
      (y₁₁ = x₁₁ ∧ y₁₂ = x₁₂ ∨ y₁₁ = x₁₂ ∧ y₁₂ = x₁₁) ∧
      (y₂₁ = x₂₁ ∧ y₂₂ = x₂₂ ∨ y₂₁ = x₂₂ ∧ y₂₂ = x₂₁) ∧
      (G.Adj x₁₀ y₁₁ ∧ G.Adj x₁₀ y₁₂ ∧ G.Adj y₁₁ y₁₂) ∧
      (G.Adj x₂₀ y₂₁ ∧ G.Adj x₂₀ y₂₂ ∧ G.Adj y₂₁ y₂₂) ∧
      (G.Adj x₀₁ y₁₁ ∧ G.Adj x₀₁ y₂₁ ∧ G.Adj y₁₁ y₂₁) := by
  have h01_of : ∀ z, (z = u₁ ∨ z = u₂) → G.Adj x₀₁ z := fun z h ↦
    h.elim (fun e ↦ e ▸ h01_u1) (fun e ↦ e ▸ h01_u2)
  have hn1 : ¬ ((x₁₁ = u₁ ∨ x₁₁ = u₂) ∧ (x₁₂ = u₁ ∨ x₁₂ = u₂)) := fun ⟨h1, h2⟩ ↦
    hx₀₁_x₂₀ ((commonNeighbor_unique_of_edgeRegular her h11_12
      h10_11.symm h10_12.symm (h01_of x₁₁ h1).symm (h01_of x₁₂ h2).symm) ▸ hb_adj)
  have hn2 : ¬ ((x₂₁ = u₁ ∨ x₂₁ = u₂) ∧ (x₂₂ = u₁ ∨ x₂₂ = u₂)) := fun ⟨h1, h2⟩ ↦
    hx₀₁_x₁₀ ((commonNeighbor_unique_of_edgeRegular her h21_22
      h20_21.symm h20_22.symm (h01_of x₂₁ h1).symm (h01_of x₂₂ h2).symm) ▸ hb_adj.symm)
  have hor_of : ∀ a₁ a₂ b₁ b₂ : V, (∀ z, z ∉ S₀ → z = a₁ ∨ z = a₂ ∨ z = b₁ ∨ z = b₂) →
      ¬ ((b₁ = u₁ ∨ b₁ = u₂) ∧ (b₂ = u₁ ∨ b₂ = u₂)) →
      a₁ = u₁ ∨ a₁ = u₂ ∨ a₂ = u₁ ∨ a₂ = u₂ := by
    intro a₁ a₂ b₁ b₂ hmem hnb; by_contra h
    have hm1 : u₁ = b₁ ∨ u₁ = b₂ := by
      rcases hmem u₁ hu₁_not with h1 | h1 | h1 | h1
      exacts [absurd h1.symm (fun e ↦ h (Or.inl e)),
        absurd h1.symm (fun e ↦ h (Or.inr (Or.inr (Or.inl e)))), Or.inl h1, Or.inr h1]
    have hm2 : u₂ = b₁ ∨ u₂ = b₂ := by
      rcases hmem u₂ hu₂_not with h2 | h2 | h2 | h2
      exacts [absurd h2.symm (fun e ↦ h (Or.inr (Or.inl e))),
        absurd h2.symm (fun e ↦ h (Or.inr (Or.inr (Or.inr e)))), Or.inl h2, Or.inr h2]
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
    exacts [hu12 rfl, hnb ⟨Or.inl rfl, Or.inr rfl⟩, hnb ⟨Or.inr rfl, Or.inl rfl⟩, hu12 rfl]
  have hor1 := hor_of x₁₁ x₁₂ x₂₁ x₂₂ hS₀c_mem hn2
  have hor2 := hor_of x₂₁ x₂₂ x₁₁ x₁₂
    (fun z hz ↦ by
      rcases hS₀c_mem z hz with h | h | h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)),
        Or.inl h, Or.inr (Or.inl h)]) hn1
  obtain ⟨y₁₁, y₁₂, hy1_sw, hy₁₁_u, -⟩ := pair_split hor1 hn1
  obtain ⟨y₂₁, y₂₂, hy2_sw, hy₂₁_u, -⟩ := pair_split hor2 hn2
  have hne_y1 : y₁₁ ≠ y₂₁ := by
    rcases hy1_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy2_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hdisj _ (by simp) _ (by simp)
  refine ⟨y₁₁, y₁₂, y₂₁, y₂₂, hy1_sw, hy2_sw, ?_, ?_, ?_⟩
  · rcases hy1_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h10_11, h10_12, h11_12⟩, ⟨h10_12, h10_11, h11_12.symm⟩]
  · rcases hy2_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h20_21, h20_22, h21_22⟩, ⟨h20_22, h20_21, h21_22.symm⟩]
  · rcases hy₁₁_u with h1 | h1 <;> rcases hy₂₁_u with h2 | h2
    exacts [absurd (h1.trans h2.symm) hne_y1, ⟨h1 ▸ h01_u1, h2 ▸ h01_u2, h1 ▸ h2 ▸ hu1_u2⟩,
      ⟨h1 ▸ h01_u2, h2 ▸ h01_u1, h1 ▸ h2 ▸ hu1_u2.symm⟩, absurd (h1.trans h2.symm) hne_y1]

private lemma nine_vertex_grid_iso_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1)
    (x₀₀ x₀₁ x₀₂ x₁₀ x₂₀ : V)
    (h01 : G.Adj x₀₀ x₀₁) (h02 : G.Adj x₀₀ x₀₂) (h10 : G.Adj x₀₀ x₁₀) (h20 : G.Adj x₀₀ x₂₀)
    (ha_adj : G.Adj x₀₁ x₀₂) (hb_adj : G.Adj x₁₀ x₂₀)
    (hx₀₁_x₁₀ : ¬ G.Adj x₀₁ x₁₀) (hx₀₁_x₂₀ : ¬ G.Adj x₀₁ x₂₀)
    (hx₀₂_x₁₀ : ¬ G.Adj x₀₂ x₁₀) (hx₀₂_x₂₀ : ¬ G.Adj x₀₂ x₂₀)
    (hnbhd_eq : G.neighborFinset x₀₀ = {x₀₁, x₀₂, x₁₀, x₂₀}) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) := by
  have hS₀_card : (insert x₀₀ (G.neighborFinset x₀₀)).card = 5 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x₀₀),
      her.card_neighborFinset_eq x₀₀]
  have hS₀_mem : ∀ z ∈ insert x₀₀ (G.neighborFinset x₀₀),
      z = x₀₀ ∨ z = x₀₁ ∨ z = x₀₂ ∨ z = x₁₀ ∨ z = x₂₀ := fun z hz ↦ by
    simpa [hnbhd_eq, Finset.mem_insert, Finset.mem_singleton] using hz
  have hx₁₀_closed : ∀ z ∈ insert x₀₀ (G.neighborFinset x₀₀),
      G.Adj x₁₀ z → z = x₀₀ ∨ z = x₂₀ := fun z hz hadj ↦ by
    rcases hS₀_mem z hz with rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, absurd hadj.symm hx₀₁_x₁₀, absurd hadj.symm hx₀₂_x₁₀,
      absurd hadj (G.loopless.irrefl _), .inr rfl]
  have hx₂₀_closed : ∀ z ∈ insert x₀₀ (G.neighborFinset x₀₀),
      G.Adj x₂₀ z → z = x₀₀ ∨ z = x₁₀ := fun z hz hadj ↦ by
    rcases hS₀_mem z hz with rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, absurd hadj.symm hx₀₁_x₂₀, absurd hadj.symm hx₀₂_x₂₀,
      .inr rfl, absurd hadj (G.loopless.irrefl _)]
  have hx₀₁_closed : ∀ z ∈ insert x₀₀ (G.neighborFinset x₀₀),
      G.Adj x₀₁ z → z = x₀₀ ∨ z = x₀₂ := fun z hz hadj ↦ by
    rcases hS₀_mem z hz with rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, absurd hadj (G.loopless.irrefl _), .inr rfl,
      absurd hadj hx₀₁_x₁₀, absurd hadj hx₀₁_x₂₀]
  have hx₀₂_closed : ∀ z ∈ insert x₀₀ (G.neighborFinset x₀₀),
      G.Adj x₀₂ z → z = x₀₀ ∨ z = x₀₁ := fun z hz hadj ↦ by
    rcases hS₀_mem z hz with rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, absurd hadj (G.loopless.irrefl _),
      absurd hadj hx₀₂_x₁₀, absurd hadj hx₀₂_x₂₀]
  obtain ⟨x₁₁, x₁₂, hx₁_ne, hx₁₁_not, hx₁₂_not, h10_11, h10_12, h11_12⟩ :=
    second_triangle_off_closed_nbhd her h10 h20 hb_adj hx₁₀_closed
  obtain ⟨x₂₁, x₂₂, hx₂_ne, hx₂₁_not, hx₂₂_not, h20_21, h20_22, h21_22⟩ :=
    second_triangle_off_closed_nbhd her h20 h10 hb_adj.symm hx₂₀_closed
  have hdisj_12 := pair_disj_off_closed her (Finset.mem_insert_self _ _) h10 h20 hb_adj
    hx₁₁_not hx₁₂_not h10_11 h10_12 h20_21 h20_22
  have hS₀c_mem := nine_vertex_grid_compl_mem her hS₀_card hx₁_ne hx₂_ne
    hx₁₁_not hx₁₂_not hx₂₁_not hx₂₂_not hdisj_12
  obtain ⟨u₁, u₂, hu12, hu₁_not, hu₂_not, h01_u1, h01_u2, hu1_u2⟩ :=
    second_triangle_off_closed_nbhd her h01 h02 ha_adj hx₀₁_closed
  obtain ⟨y₁₁, y₁₂, y₂₁, y₂₂, hy1_swap, hy2_swap, hy_row1, hy_row2, hy_col1⟩ :=
    nine_vertex_grid_col_split her hu12 hu₁_not hu₂_not h10_11 h10_12 h11_12
      h20_21 h20_22 h21_22 h01_u1 h01_u2 hu1_u2 hb_adj hx₀₁_x₁₀ hx₀₁_x₂₀ hS₀c_mem hdisj_12
  obtain ⟨v₁, v₂, hv12, hv₁_not, hv₂_not, h02_v1, h02_v2, hv1_v2⟩ :=
    second_triangle_off_closed_nbhd her h02 h01 ha_adj.symm hx₀₂_closed
  have hS₀c_y : ∀ z : V, z ∉ insert x₀₀ (G.neighborFinset x₀₀) →
      z = y₁₁ ∨ z = y₁₂ ∨ z = y₂₁ ∨ z = y₂₂ := fun z hz ↦ by
    rcases hy1_swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy2_swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hS₀c_mem z hz with h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h)),
      .inl h, .inr (.inl h), .inr (.inr (.inr h)), .inr (.inr (.inl h)),
      .inr (.inl h), .inl h, .inr (.inr (.inl h)), .inr (.inr (.inr h)),
      .inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]
  have hv_mem_2 : ∀ z : V, z ∉ insert x₀₀ (G.neighborFinset x₀₀) →
      G.Adj x₀₂ z → z = y₁₂ ∨ z = y₂₂ := fun z hz h02z ↦ by
    have hnot11 : z ≠ y₁₁ := fun h ↦ hz ((commonNeighbor_unique_of_edgeRegular her ha_adj
      h01.symm h02.symm hy_col1.1 (h ▸ h02z)).trans h.symm ▸ Finset.mem_insert_self _ _)
    have hnot21 : z ≠ y₂₁ := fun h ↦ hz ((commonNeighbor_unique_of_edgeRegular her ha_adj
      h01.symm h02.symm hy_col1.2.1 (h ▸ h02z)).trans h.symm ▸ Finset.mem_insert_self _ _)
    rcases hS₀c_y z hz with h | h | h | h
    exacts [absurd h hnot11, Or.inl h, absurd h hnot21, Or.inr h]
  have hy_col2 : G.Adj x₀₂ y₁₂ ∧ G.Adj x₀₂ y₂₂ ∧ G.Adj y₁₂ y₂₂ := by
    rcases hv_mem_2 v₁ hv₁_not h02_v1 with h1 | h1 <;>
      rcases hv_mem_2 v₂ hv₂_not h02_v2 with h2 | h2
    exacts [absurd (h1.trans h2.symm) hv12, ⟨h1 ▸ h02_v1, h2 ▸ h02_v2, h1 ▸ h2 ▸ hv1_v2⟩,
      ⟨h2 ▸ h02_v2, h1 ▸ h02_v1, h1 ▸ h2 ▸ hv1_v2.symm⟩, absurd (h1.trans h2.symm) hv12]
  have hall : ∀ z, z = x₀₀ ∨ z = x₀₁ ∨ z = x₀₂ ∨ z = x₁₀ ∨ z = x₂₀ ∨
      z = y₁₁ ∨ z = y₁₂ ∨ z = y₂₁ ∨ z = y₂₂ := fun z ↦ by
    by_cases hz : z ∈ insert x₀₀ (G.neighborFinset x₀₀)
    · simpa only [or_assoc] using Or.inl (hS₀_mem z hz)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS₀c_y z hz)))))
  exact nine_vertex_grid_map_aux her x₀₀ x₀₁ x₀₂ x₁₀ y₁₁ y₁₂ x₂₀ y₂₁ y₂₂ hall
    ⟨h01, h02, ha_adj⟩ hy_row1 hy_row2 ⟨h10, h20, hb_adj⟩ hy_col1 hy_col2

/-- Every `(9, 4, 1)`-edge-regular finite simple graph is isomorphic to
`(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`. -/
theorem nonempty_iso_top_boxProd_top_of_isEdgeRegularWith_nine_four_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (her : G.IsEdgeRegularWith 9 4 1) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) := by
  classical
  obtain ⟨x₀₀⟩ := her.nonempty
  obtain ⟨φ⟩ := her.nonempty_induce_neighborSet_iso_top_sum_top x₀₀
  let a₀ := φ.symm (.inl 0); let a₁ := φ.symm (.inl 1)
  let b₀ := φ.symm (.inr 0); let b₁ := φ.symm (.inr 1)
  let x₀₁ := a₀.val; let x₀₂ := a₁.val; let x₁₀ := b₀.val; let x₂₀ := b₁.val
  have ha_adj : G.Adj x₀₁ x₀₂ := φ.symm.map_rel_iff.mpr (by simp)
  have hb_adj : G.Adj x₁₀ x₂₀ := φ.symm.map_rel_iff.mpr (by simp)
  have hx₀₁_x₁₀ : ¬ G.Adj x₀₁ x₁₀ := fun h ↦ by simpa using φ.symm.map_rel_iff.mp h
  have hx₀₁_x₂₀ : ¬ G.Adj x₀₁ x₂₀ := fun h ↦ by simpa using φ.symm.map_rel_iff.mp h
  have hx₀₂_x₁₀ : ¬ G.Adj x₀₂ x₁₀ := fun h ↦ by simpa using φ.symm.map_rel_iff.mp h
  have hx₀₂_x₂₀ : ¬ G.Adj x₀₂ x₂₀ := fun h ↦ by simpa using φ.symm.map_rel_iff.mp h
  have hnbhd_eq : G.neighborFinset x₀₀ = {x₀₁, x₀₂, x₁₀, x₂₀} := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · let y' : G.neighborSet x₀₀ := ⟨z, (G.mem_neighborFinset _ _).mp hz⟩
      have hzw : z = (φ.symm (φ y')).val := congrArg Subtype.val (φ.symm_apply_apply y').symm
      rw [hzw]
      rcases φ y' with i | i <;> fin_cases i <;> simp [x₀₁, x₀₂, x₁₀, x₂₀, a₀, a₁, b₀, b₁]
    · rw [her.card_neighborFinset_eq x₀₀]
      exact (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1) 1
  exact nine_vertex_grid_iso_aux her x₀₀ x₀₁ x₀₂ x₁₀ x₂₀ a₀.property a₁.property b₀.property
      b₁.property
    ha_adj hb_adj hx₀₁_x₁₀ hx₀₁_x₂₀ hx₀₂_x₁₀ hx₀₂_x₂₀ hnbhd_eq

/-- A `9`-vertex finite simple graph is `(9, 4, 1)`-edge-regular if and only if it is isomorphic
to `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`. -/
theorem isEdgeRegularWith_nine_four_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsEdgeRegularWith 9 4 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨fun her ↦ nonempty_iso_top_boxProd_top_of_isEdgeRegularWith_nine_four_one her, ?_⟩
  rintro ⟨φ⟩; classical
  exact φ.isEdgeRegularWith_iff.mpr isEdgeRegularWith_top_boxProd_top_fin_three

/-! ### 2. Classification of Twelve-Vertex (12, 4, 1)-Edge-Regular Graphs -/

private lemma lineGraph_degree_of_cubic {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel H.lineGraph.Adj] (hreg : H.IsRegularOfDegree 3)
    (e : H.edgeSet) : H.lineGraph.degree e = 4 := by
  classical
  rcases e with ⟨se, hse⟩
  refine Sym2.ind (fun u v hse ↦ ?_) se hse
  have huv : H.Adj u v := H.mem_edgeSet.mp hse
  have hu_er : ((H.neighborFinset u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset _ _).mpr huv),
      card_neighborFinset_eq_degree, hreg u]
  have hv_er : ((H.neighborFinset v).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset _ _).mpr huv.symm),
      card_neighborFinset_eq_degree, hreg v]
  let f₁ : {x : W // x ∈ (H.neighborFinset u).erase v} → H.edgeSet := fun ⟨x, hx⟩ ↦
    ⟨s(u, x), H.mem_edgeSet.mpr ((H.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx))⟩
  let f₂ : {y : W // y ∈ (H.neighborFinset v).erase u} → H.edgeSet := fun ⟨y, hy⟩ ↦
    ⟨s(v, y), H.mem_edgeSet.mpr ((H.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hy))⟩
  have hf₁_inj : Function.Injective f₁ := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨hux, _⟩
    · rfl
    · exact absurd hux.symm
        ((H.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx₂)).ne.symm
  have hf₂_inj : Function.Injective f₂ := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨hvy, _⟩
    · rfl
    · exact absurd hvy.symm
        ((H.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hy₂)).ne.symm
  let S₁ : Finset H.edgeSet := Finset.univ.image f₁
  let S₂ : Finset H.edgeSet := Finset.univ.image f₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun e' h1 h2 ↦ by
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨y, hy⟩, -, hxy⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hxy) with ⟨huv', _⟩ | ⟨huy, _⟩
    · exact huv.ne huv'.symm
    · exact (Finset.mem_erase.mp hx).1 huy.symm
  have hnbhd : H.lineGraph.neighborFinset ⟨s(u, v), hse⟩ = S₁ ∪ S₂ := by
    ext e'
    simp only [H.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists, Finset.mem_union]
    constructor
    · rintro ⟨hne, w, hw1, hw2⟩
      rcases e' with ⟨se', hse'⟩
      refine Sym2.ind (fun a b hse' hne hw2 ↦ ?_) se' hse' hne hw2
      change w ∈ s(u, v) at hw1; change w ∈ s(a, b) at hw2
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with hwa | hwb
      · exact Or.inl (Finset.mem_image.mpr ⟨⟨b, Finset.mem_erase.mpr
            ⟨fun h ↦ hne (Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨hwa, h.symm⟩))),
              (H.mem_neighborFinset _ _).mpr (hwa ▸ H.mem_edgeSet.mp hse')⟩⟩,
          Finset.mem_univ _, Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨hwa, rfl⟩))⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨⟨a, Finset.mem_erase.mpr
            ⟨fun h ↦ hne (Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨hwb, h.symm⟩))),
              (H.mem_neighborFinset _ _).mpr (hwb ▸ (H.mem_edgeSet.mp hse').symm)⟩⟩,
          Finset.mem_univ _, Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨hwb, rfl⟩))⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨⟨b, Finset.mem_erase.mpr
            ⟨fun h ↦ hne (Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨h.symm, hwa⟩))),
              (H.mem_neighborFinset _ _).mpr (hwa ▸ H.mem_edgeSet.mp hse')⟩⟩,
          Finset.mem_univ _, Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨hwa, rfl⟩))⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨⟨a, Finset.mem_erase.mpr
            ⟨fun h ↦ hne (Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨h.symm, hwb⟩))),
              (H.mem_neighborFinset _ _).mpr (hwb ▸ (H.mem_edgeSet.mp hse').symm)⟩⟩,
          Finset.mem_univ _, Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨hwb, rfl⟩))⟩)
    · rintro (h1 | h2)
      · obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (by
            rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hvx⟩ | ⟨hux, _⟩
            exacts [hvx.symm,
              absurd hux ((H.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)).ne]),
          u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u x⟩
      · obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (by
            rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨huv', _⟩ | ⟨huy, _⟩
            exacts [absurd huv' huv.ne, huy.symm]),
          v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v y⟩
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hf₁_inj, Finset.card_image_of_injective _ hf₂_inj,
    Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe, hu_er, hv_er]

private lemma lineGraph_card_commonNeighbors_of_cubic_cliqueFree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel H.lineGraph.Adj]
    (hreg : H.IsRegularOfDegree 3) (htri : H.CliqueFree 3)
    (e₁ e₂ : H.edgeSet) (hadj : H.lineGraph.Adj e₁ e₂) :
    Fintype.card (H.lineGraph.commonNeighbors e₁ e₂) = 1 := by
  classical
  obtain ⟨hne12, u, hu1, hu2⟩ := lineGraph_adj_iff_exists.mp hadj
  have hv : ∃ v, H.Adj u v ∧ (e₁ : Sym2 W) = s(u, v) := by
    rcases e₁ with ⟨se₁, hse₁⟩; rcases Quot.exists_rep se₁ with ⟨⟨u₁, v₁⟩, rfl⟩
    rcases Sym2.mem_iff.mp hu1 with rfl | rfl
    exacts [⟨v₁, H.mem_edgeSet.mp hse₁, rfl⟩,
      ⟨u₁, (H.mem_edgeSet.mp hse₁).symm, Sym2.eq_swap⟩]
  have hw : ∃ w, H.Adj u w ∧ (e₂ : Sym2 W) = s(u, w) := by
    rcases e₂ with ⟨se₂, hse₂⟩; rcases Quot.exists_rep se₂ with ⟨⟨u₂, v₂⟩, rfl⟩
    rcases Sym2.mem_iff.mp hu2 with rfl | rfl
    exacts [⟨v₂, H.mem_edgeSet.mp hse₂, rfl⟩,
      ⟨u₂, (H.mem_edgeSet.mp hse₂).symm, Sym2.eq_swap⟩]
  obtain ⟨v, huv, hv_eq⟩ := hv; obtain ⟨w, huw, hw_eq⟩ := hw
  have hvw : v ≠ w := fun h ↦ hne12 (Subtype.ext (hv_eq.trans (h ▸ hw_eq.symm)))
  have hcard1 : (((H.neighborFinset u).erase v).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hvw.symm, (H.mem_neighborFinset _ _).mpr huw⟩),
      Finset.card_erase_of_mem ((H.mem_neighborFinset _ _).mpr huv),
      card_neighborFinset_eq_degree, hreg u]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
  have hz_mem : z ∈ ((H.neighborFinset u).erase v).erase w := hz_eq ▸ Finset.mem_singleton_self z
  have hzw : z ≠ w := (Finset.mem_erase.mp hz_mem).1
  have hzv : z ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_mem)).1
  have huz : H.Adj u z :=
    (H.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem))
  let e₃ : H.edgeSet := ⟨s(u, z), H.mem_edgeSet.mpr huz⟩
  have he3_1 : H.lineGraph.Adj e₃ e₁ := lineGraph_adj_iff_exists.mpr
    ⟨fun h ↦ by
        rcases Sym2.eq_iff.mp ((congrArg Subtype.val h).trans hv_eq) with ⟨_, h'⟩ | ⟨huz', _⟩
        exacts [hzv h', absurd huz' huv.ne],
      u, Sym2.mem_mk_left u z, hv_eq ▸ Sym2.mem_mk_left u v⟩
  have he3_2 : H.lineGraph.Adj e₃ e₂ := lineGraph_adj_iff_exists.mpr
    ⟨fun h ↦ by
        rcases Sym2.eq_iff.mp ((congrArg Subtype.val h).trans hw_eq) with ⟨_, h'⟩ | ⟨huz', _⟩
        exacts [hzw h', absurd huz' huw.ne],
      u, Sym2.mem_mk_left u z, hw_eq ▸ Sym2.mem_mk_left u w⟩
  refine Fintype.card_eq_one_iff.mpr ⟨⟨e₃, he3_1.symm, he3_2.symm⟩, fun ⟨e', he1, he2⟩ ↦ ?_⟩
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨hne'1, a, ha1, ha'⟩ := lineGraph_adj_iff_exists.mp he1
  obtain ⟨hne'2, b, hb2, hb'⟩ := lineGraph_adj_iff_exists.mp he2
  rw [hv_eq] at ha1; rw [hw_eq] at hb2
  rcases e' with ⟨se', hse'⟩; rcases Quot.exists_rep se' with ⟨⟨p, q⟩, rfl⟩
  have hu_in : u ∈ s(p, q) := by
    by_contra hu_not
    simp only [Sym2.mem_iff] at ha1 hb2
    have hv_in : v ∈ s(p, q) := (ha1.resolve_left fun h ↦ hu_not (h ▸ ha')) ▸ ha'
    have hw_in : w ∈ s(p, q) := (hb2.resolve_left fun h ↦ hu_not (h ▸ hb')) ▸ hb'
    have hspq : s(p, q) = s(v, w) := by
      simp only [Sym2.mem_iff] at hv_in hw_in
      rcases hv_in with rfl | rfl <;> rcases hw_in with rfl | rfl
      exacts [absurd rfl hvw, rfl, Sym2.eq_swap, absurd rfl hvw]
    exact htri {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, H.mem_edgeSet.mp (hspq ▸ hse')⟩)
  rcases Sym2.mem_iff.mp hu_in with rfl | rfl
  · have hq_mem : q ∈ ((H.neighborFinset u).erase v).erase w :=
      Finset.mem_erase.mpr
        ⟨fun h ↦ hne'2 (Subtype.ext (hw_eq.trans (congrArg (s(u, ·)) h.symm))),
        Finset.mem_erase.mpr
          ⟨fun h ↦ hne'1 (Subtype.ext (hv_eq.trans (congrArg (s(u, ·)) h.symm))),
          (H.mem_neighborFinset _ _).mpr (H.mem_edgeSet.mp hse')⟩⟩
    rw [hz_eq, Finset.mem_singleton] at hq_mem; exact congrArg (s(u, ·)) hq_mem
  · have hp_mem : p ∈ ((H.neighborFinset u).erase v).erase w :=
      Finset.mem_erase.mpr
        ⟨fun h ↦ hne'2 (Subtype.ext (hw_eq.trans
          ((congrArg (s(u, ·)) h.symm).trans Sym2.eq_swap))),
        Finset.mem_erase.mpr
          ⟨fun h ↦ hne'1 (Subtype.ext (hv_eq.trans
            ((congrArg (s(u, ·)) h.symm).trans Sym2.eq_swap))),
          (H.mem_neighborFinset _ _).mpr (H.mem_edgeSet.mp hse').symm⟩⟩
    rw [hz_eq, Finset.mem_singleton] at hp_mem
    exact Sym2.eq_swap.trans (congrArg (s(u, ·)) hp_mem)

/-- The line graph of any `8`-vertex `3`-regular triangle-free finite simple graph is
`(12, 4, 1)`-edge-regular. -/
theorem isEdgeRegularWith_lineGraph_of_cubic_cliqueFree {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel H.lineGraph.Adj]
    (hcard : Fintype.card W = 8) (hreg : H.IsRegularOfDegree 3) (htri : H.CliqueFree 3) :
    H.lineGraph.IsEdgeRegularWith 12 4 1 := by
  classical
  have hsum : 2 * H.edgeFinset.card = 24 := by
    rw [← H.sum_degrees_eq_twice_card_edges, Finset.sum_congr rfl (fun w _ ↦ hreg w),
      Finset.sum_const, Finset.card_univ, hcard]; decide
  have hcard_edge : Fintype.card H.edgeSet = 12 := by
    have heq : Fintype.card H.edgeSet = H.edgeFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨e, he⟩ ↦ ⟨e, H.mem_edgeFinset.mpr he⟩
          invFun := fun ⟨e, he⟩ ↦ ⟨e, H.mem_edgeFinset.mp he⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq]; omega
  refine ⟨hcard_edge, by decide, lineGraph_degree_of_cubic hreg,
    lineGraph_card_commonNeighbors_of_cubic_cliqueFree hreg htri⟩

/-- The cuboctahedral graph `(hypercubeGraph 3).lineGraph` is `(12, 4, 1)`-edge-regular. -/
theorem isEdgeRegularWith_lineGraph_hypercubeGraph_three :
    (hypercubeGraph 3).lineGraph.IsEdgeRegularWith 12 4 1 :=
  isEdgeRegularWith_lineGraph_of_cubic_cliqueFree (hypercubeGraph 3) (by simp)
    (isRegularOfDegree_hypercubeGraph 3) ((isBipartite_hypercubeGraph 3).cliqueFree (by decide))

/-- Computable decidability of adjacency in `(SimpleGraph.mobiusLadderGraph n).lineGraph`. -/
scoped instance instDecidableRelLineGraphMobiusLadderGraphAdj (n : ℕ) [NeZero n] :
    DecidableRel (mobiusLadderGraph n).lineGraph.Adj := fun e₁ e₂ ↦ by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  exact decidable_of_iff
    (e₁ ≠ e₂ ∧ ∃ v : ZMod (2 * n), v ∈ (e₁ : Sym2 _) ∧ v ∈ (e₂ : Sym2 _))
    lineGraph_adj_iff_exists.symm

/-- The line graph `(mobiusLadderGraph 4).lineGraph` of the eight-vertex Möbius ladder is
`(12, 4, 1)`-edge-regular. -/
theorem isEdgeRegularWith_lineGraph_mobiusLadderGraph_four :
    (mobiusLadderGraph 4).lineGraph.IsEdgeRegularWith 12 4 1 :=
  isEdgeRegularWith_lineGraph_of_cubic_cliqueFree (mobiusLadderGraph 4) (ZMod.card 8)
    (isRegularOfDegree_mobiusLadderGraph (n := 4) (by decide))
    (cliqueFree_three_mobiusLadderGraph (n := 4) (by decide))

private lemma connected_lineGraph_of_connected {W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (hne : H.edgeSet.Nonempty) : H.lineGraph.Connected := by
  have hreach_walk : ∀ {u v : W}, H.Walk u v →
      ∀ e₁ e₂ : H.edgeSet, u ∈ (e₁ : Sym2 W) → v ∈ (e₂ : Sym2 W) →
      H.lineGraph.Reachable e₁ e₂ := by
    intro u v w; induction w with
    | nil =>
      intro e₁ e₂ hu1 hu2
      by_cases he : e₁ = e₂
      · exact he ▸ Reachable.refl e₁
      · exact (lineGraph_adj_iff_exists.mpr ⟨he, _, hu1, hu2⟩).reachable
    | @cons u m v hadj w' ih =>
      intro e₁ e₂ hu1 hv2
      let em : H.edgeSet := ⟨s(u, m), H.mem_edgeSet.mpr hadj⟩
      have h1 : H.lineGraph.Reachable e₁ em := by
        by_cases he : e₁ = em
        · exact he ▸ Reachable.refl e₁
        · exact (lineGraph_adj_iff_exists.mpr ⟨he, u, hu1, by simp [em]⟩).reachable
      exact h1.trans (ih em e₂ (by simp [em]) hv2)
  have : Nonempty H.edgeSet := ⟨⟨hne.some, hne.some_mem⟩⟩
  refine Connected.mk fun e₁ e₂ ↦ ?_
  rcases e₁ with ⟨se₁, hse₁⟩; rcases e₂ with ⟨se₂, hse₂⟩
  induction se₁ using Sym2.ind with | _ u₁ v₁ =>
  induction se₂ using Sym2.ind with | _ u₂ v₂ =>
  obtain ⟨w⟩ := hH u₁ u₂
  exact hreach_walk w ⟨s(u₁, v₁), hse₁⟩ ⟨s(u₂, v₂), hse₂⟩ (by simp) (by simp)

/-- The cuboctahedral graph `(hypercubeGraph 3).lineGraph` is connected. -/
theorem connected_lineGraph_hypercubeGraph_three : (hypercubeGraph 3).lineGraph.Connected :=
  connected_lineGraph_of_connected (connected_hypercubeGraph 3)
    ⟨s(fun _ ↦ false, Function.update (fun _ ↦ false) 0 true), by
      rw [mem_edgeSet, hypercubeGraph_adj_iff_exists_update_not]; exact ⟨0, by simp⟩⟩

/-- The line graph `(mobiusLadderGraph 4).lineGraph` of the eight-vertex Möbius ladder is
connected. -/
theorem connected_lineGraph_mobiusLadderGraph_four : (mobiusLadderGraph 4).lineGraph.Connected :=
  connected_lineGraph_of_connected (connected_mobiusLadderGraph (n := 4) (by decide))
    ⟨s((0 : ZMod (2 * 4)), 1), by decide⟩

/-- The two `(12, 4, 1)`-edge-regular graphs `(hypercubeGraph 3).lineGraph` and
`(mobiusLadderGraph 4).lineGraph` are non-isomorphic. -/
theorem not_nonempty_iso_lineGraph_hypercubeGraph_three_mobiusLadderGraph_four :
    ¬ Nonempty ((hypercubeGraph 3).lineGraph ≃g (mobiusLadderGraph 4).lineGraph) := by
  rintro ⟨φ⟩
  let e₁ : (mobiusLadderGraph 4).edgeSet := ⟨s((0 : ZMod (2 * 4)), 1), by decide⟩
  have hQ_anti : ∀ e : (hypercubeGraph 3).edgeSet, ∃ e' : (hypercubeGraph 3).edgeSet,
      3 ≤ (hypercubeGraph 3).lineGraph.edist e e' := by
    rintro ⟨se, hse⟩; induction se using Sym2.ind with | _ x y =>
    have hxy : (hypercubeGraph 3).Adj x y := (hypercubeGraph 3).mem_edgeSet.mp hse
    let x' : Fin 3 → Bool := fun i ↦ !(x i)
    let y' : Fin 3 → Bool := fun i ↦ !(y i)
    have hx'y' : (hypercubeGraph 3).Adj x' y' := by
      rw [hypercubeGraph_adj] at hxy ⊢; rcases hxy with ⟨i, hne, heq⟩
      exact ⟨i, fun h ↦ hne (Bool.not_inj h), fun j hj ↦ congrArg Bool.not (heq j hj)⟩
    let e' : (hypercubeGraph 3).edgeSet := ⟨s(x', y'), (hypercubeGraph 3).mem_edgeSet.mpr hx'y'⟩
    have hham : ∀ u ∈ s(x, y), ∀ v ∈ s(x', y'), 2 ≤ hammingDist u v := fun u hu v hv ↦ by
      have h3x : hammingDist x x' = 3 := by rw [hammingDist]; simp [x']
      have h3y : hammingDist y y' = 3 := by rw [hammingDist]; simp [y']
      have hx'y'1 : hammingDist x' y' = 1 := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hx'y'
      have hx_y' : 2 ≤ hammingDist x y' := by
        have htri := hammingDist_triangle x y' x'; rw [hammingDist_comm y' x'] at htri; omega
      have hy_x' : 2 ≤ hammingDist y x' := by
        have htri := hammingDist_triangle y x' y'; omega
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
    refine ⟨e', ?_⟩; by_contra! hlt
    have hcases : (hypercubeGraph 3).lineGraph.edist ⟨s(x, y), hse⟩ e' = 0 ∨
        (hypercubeGraph 3).lineGraph.edist ⟨s(x, y), hse⟩ e' = 1 ∨
        (hypercubeGraph 3).lineGraph.edist ⟨s(x, y), hse⟩ e' = 2 := by
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hn3 : n < 3 := by rw [← hn] at hlt; exact_mod_cast hlt
      interval_cases n
      exacts [Or.inl hn.symm, Or.inr (Or.inl hn.symm), Or.inr (Or.inr hn.symm)]
    rcases hcases with h0 | h1 | h2
    · have hval : s(x, y) = s(x', y') :=
        congrArg Subtype.val ((edist_eq_zero_iff (G := (hypercubeGraph 3).lineGraph)).mp h0)
      have h2 := hham x (by simp) x (hval ▸ Sym2.mem_mk_left x y); simp at h2
    · obtain ⟨-, u, hu1, hu2⟩ := lineGraph_adj_iff_exists.mp (edist_eq_one_iff_adj.mp h1)
      have h2 := hham u hu1 u hu2; simp at h2
    · obtain ⟨f, hf1, hf2⟩ := (edist_eq_two_iff.mp h2).2.2
      obtain ⟨-, u, hu1, huf⟩ := lineGraph_adj_iff_exists.mp hf1
      obtain ⟨-, v, hvf, hv2⟩ := lineGraph_adj_iff_exists.mp hf2.symm
      have h2uv : 2 ≤ hammingDist u v := hham u hu1 v hv2
      have huv_ne : u ≠ v := fun h ↦ by subst h; simp at h2uv
      rcases f with ⟨sf, hsf⟩; induction sf using Sym2.ind with | _ a b =>
      have hsf_eq : s(a, b) = s(u, v) := by
        simp only [Sym2.mem_iff] at huf hvf
        rcases huf with h_ua | h_ub <;> rcases hvf with h_va | h_vb
        · exact absurd (h_ua.trans h_va.symm) huv_ne
        · rw [h_ua, h_vb]
        · rw [h_ub, h_va, Sym2.eq_swap]
        · exact absurd (h_ub.trans h_vb.symm) huv_ne
      have hadj_uv : (hypercubeGraph 3).Adj u v := (hypercubeGraph 3).mem_edgeSet.mp (hsf_eq ▸ hsf)
      have h1uv := hypercubeGraph_adj_iff_hammingDist_eq_one.mp hadj_uv; omega
  have hM_le2 : ∀ e : (mobiusLadderGraph 4).edgeSet,
      (mobiusLadderGraph 4).lineGraph.edist e₁ e ≤ 2 := by
    have hcov : ∀ a b : ZMod (2 * 4), (mobiusLadderGraph 4).Adj a b →
        a ∈ ({0, 1, 2, 4, 5, 7} : Finset (ZMod (2 * 4))) ∨
          b ∈ ({0, 1, 2, 4, 5, 7} : Finset (ZMod (2 * 4))) := by decide
    have hadj_le : ∀ {a b : (mobiusLadderGraph 4).edgeSet} (v : ZMod (2 * 4)),
        v ∈ (a : Sym2 _) → v ∈ (b : Sym2 _) → (mobiusLadderGraph 4).lineGraph.edist a b ≤ 1 := by
      intro a b v ha hb
      by_cases h : a = b
      · rw [h, edist_self]; exact OrderBot.bot_le _
      · exact (edist_eq_one_iff_adj.mpr (lineGraph_adj_iff_exists.mpr ⟨h, v, ha, hb⟩)).le
    have hstep : ∀ x y : ZMod (2 * 4), (hxy : s(x, y) ∈ (mobiusLadderGraph 4).edgeSet) →
        x ∈ ({0, 1, 2, 4, 5, 7} : Finset (ZMod (2 * 4))) →
        (mobiusLadderGraph 4).lineGraph.edist e₁ ⟨s(x, y), hxy⟩ ≤ 2 := by
      intro x y hxy hx
      have hvia2 : ∀ (v₀ vx : ZMod (2 * 4)) (hmid : s(v₀, vx) ∈ (mobiusLadderGraph 4).edgeSet),
          v₀ ∈ (e₁ : Sym2 _) → vx ∈ s(x, y) →
          (mobiusLadderGraph 4).lineGraph.edist e₁ ⟨s(x, y), hxy⟩ ≤ 2 :=
          fun v₀ vx hmid hv₀1 hve ↦
        ((mobiusLadderGraph 4).lineGraph.edist_triangle
          (v := (⟨s(v₀, vx), hmid⟩ : (mobiusLadderGraph 4).edgeSet))).trans
          ((add_le_add (hadj_le v₀ hv₀1 (Sym2.mem_mk_left v₀ vx))
            (hadj_le vx (Sym2.mem_mk_right v₀ vx) hve)).trans_eq (by decide))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hadj_le 0 (by simp [e₁]) (Sym2.mem_mk_left 0 y)).trans (by decide)
      · exact (hadj_le 1 (by simp [e₁]) (Sym2.mem_mk_left 1 y)).trans (by decide)
      · exact hvia2 1 2 (by decide) (by simp [e₁]) (Sym2.mem_mk_left 2 y)
      · exact hvia2 0 4 (by decide) (by simp [e₁]) (Sym2.mem_mk_left 4 y)
      · exact hvia2 1 5 (by decide) (by simp [e₁]) (Sym2.mem_mk_left 5 y)
      · exact hvia2 0 7 (by decide) (by simp [e₁]) (Sym2.mem_mk_left 7 y)
    rintro ⟨se, hse⟩; induction se using Sym2.ind with | _ a b =>
    rcases hcov a b hse with ha | hb
    · exact hstep a b hse ha
    · have hse' : s(b, a) ∈ (mobiusLadderGraph 4).edgeSet := Sym2.eq_swap ▸ hse
      have hsym : (⟨s(a, b), hse⟩ : (mobiusLadderGraph 4).edgeSet) = ⟨s(b, a), hse'⟩ :=
        Subtype.ext Sym2.eq_swap
      exact hsym ▸ hstep b a hse' hb
  obtain ⟨e', h3⟩ := hQ_anti (φ.symm e₁)
  have h2 := hM_le2 (φ e')
  have heq : (hypercubeGraph 3).lineGraph.edist (φ.symm e₁) e' =
      (mobiusLadderGraph 4).lineGraph.edist e₁ (φ e') :=
    ((φ.edist_eq (φ.symm e₁) e').symm).trans (by simp)
  rw [heq] at h3
  exact absurd (h3.trans h2 : (3 : ℕ∞) ≤ 2) (by decide)

/-- Every `(12, 4, 1)`-edge-regular finite simple graph is isomorphic either to the cuboctahedral
graph `(hypercubeGraph 3).lineGraph` or to `(mobiusLadderGraph 4).lineGraph`. -/
theorem nonempty_iso_lineGraph_twelve_four_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (her : G.IsEdgeRegularWith 12 4 1) :
    Nonempty (G ≃g (hypercubeGraph 3).lineGraph) ∨
      Nonempty (G ≃g (mobiusLadderGraph 4).lineGraph) := by
  classical
  have hreg := her.regular
  have hll := her.locallyLinear
  have hcardH : Fintype.card {t : Finset V // t ∈ G.cliqueFinset 3} = 8 := by
    have h := three_mul_card_krauszTriangleGraph_eq hreg hll
    rw [her.card_eq] at h; omega
  obtain ⟨φG⟩ := nonempty_iso_lineGraph_krauszTriangleGraph hreg hll
  rcases nonempty_iso_hypercubeGraph_three_or_mobiusLadderGraph_four_of_cubic_cliqueFree
      hcardH (isRegularOfDegree_krauszTriangleGraph hreg hll)
      (cliqueFree_three_krauszTriangleGraph hreg hll) with hψ | hψ
  · obtain ⟨ψ⟩ := hψ; exact Or.inl ⟨φG.trans (Iso.lineGraph ψ)⟩
  · obtain ⟨ψ⟩ := hψ; exact Or.inr ⟨φG.trans (Iso.lineGraph ψ)⟩

/-- A `12`-vertex finite simple graph is `(12, 4, 1)`-edge-regular if and only if it is
isomorphic either to `(hypercubeGraph 3).lineGraph` or to `(mobiusLadderGraph 4).lineGraph`. -/
theorem isEdgeRegularWith_twelve_four_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsEdgeRegularWith 12 4 1 ↔
      Nonempty (G ≃g (hypercubeGraph 3).lineGraph) ∨
        Nonempty (G ≃g (mobiusLadderGraph 4).lineGraph) := by
  refine ⟨nonempty_iso_lineGraph_twelve_four_one, fun h ↦ ?_⟩
  classical
  rcases h with hφ | hφ
  · obtain ⟨φ⟩ := hφ
    exact φ.isEdgeRegularWith_iff.mpr isEdgeRegularWith_lineGraph_hypercubeGraph_three
  · obtain ⟨φ⟩ := hφ
    exact φ.isEdgeRegularWith_iff.mpr isEdgeRegularWith_lineGraph_mobiusLadderGraph_four

end SimpleGraph
