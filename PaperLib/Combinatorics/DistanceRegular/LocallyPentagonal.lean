module

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Locally Pentagonal Graphs and Characterization of the Icosahedron

This module formalizes Brouwer, Cohen, and Neumaier's local-to-global characterization of the
regular icosahedral graph (*Distance-Regular Graphs*, Springer, 1989, Proposition 1.1.4): every
finite connected `5`-regular simple graph in which every adjacent pair of vertices has exactly `2`
common neighbors is locally pentagonal (every open neighborhood induces `SimpleGraph.cycleGraph 5`)
and is isomorphic to `SimpleGraph.icosahedronGraph`.

1. **Five-cycle uniqueness at degree two**
   (`SimpleGraph.nonempty_iso_cycleGraph_five_of_isRegularOfDegree_two`): every finite `2`-regular
   simple graph on `5` vertices is isomorphic to `cycleGraph 5`.
2. **Locally pentagonal open neighborhoods**
   (`SimpleGraph.nonempty_induce_neighborSet_iso_cycleGraph_five`,
   `SimpleGraph.IsEdgeRegularWith.nonempty_induce_neighborSet_iso_cycleGraph_five`): in any finite
   `5`-regular simple graph where adjacent vertices share `2` common neighbors, every induced open
   neighborhood `G.induce (G.neighborSet x)` is isomorphic to `cycleGraph 5`.
3. **Uniqueness and characterization of the icosahedral graph**
   (`SimpleGraph.nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five`,
   `SimpleGraph.card_eq_twelve_of_connected_of_isRegularOfDegree_five`,
   `SimpleGraph.nonempty_iso_icosahedronGraph_of_isEdgeRegularWith`,
   `SimpleGraph.nonempty_iso_icosahedronGraph_iff`,
   `SimpleGraph.nonempty_iso_icosahedronGraph_iff_isEdgeRegularWith`): a finite simple graph is
   isomorphic to `icosahedronGraph` if and only if it is connected, `5`-regular, and every adjacent
   pair has `2` common neighbors (equivalently, connected and `(12, 5, 2)`-edge-regular).

## Main declarations

* `SimpleGraph.nonempty_iso_cycleGraph_five_of_isRegularOfDegree_two`
* `SimpleGraph.nonempty_induce_neighborSet_iso_cycleGraph_five`
* `SimpleGraph.IsEdgeRegularWith.nonempty_induce_neighborSet_iso_cycleGraph_five`
* `SimpleGraph.nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five`
* `SimpleGraph.card_eq_twelve_of_connected_of_isRegularOfDegree_five`
* `SimpleGraph.nonempty_iso_icosahedronGraph_of_isEdgeRegularWith`
* `SimpleGraph.nonempty_iso_icosahedronGraph_iff`
* `SimpleGraph.nonempty_iso_icosahedronGraph_iff_isEdgeRegularWith`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Finite `Fin 5` Cycle Arithmetic and Regular-Graph Helpers -/

section Helpers

private lemma cycleGraph_five_isRegularOfDegree_two : (cycleGraph 5).IsRegularOfDegree 2 := by
  intro i; revert i; decide

private lemma cycleGraph_five_adj_iff (i j : Fin 5) :
    (cycleGraph 5).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  revert i j; decide

private lemma cycleGraph_five_adj_sub_one (i : Fin 5) : (cycleGraph 5).Adj (i - 1) i := by
  revert i; decide

private lemma cycleGraph_five_adj_add_one (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  revert i; decide

private lemma cycleGraph_five_not_common_adj (i k : Fin 5) :
    ¬ ((cycleGraph 5).Adj (i - 1) k ∧ (cycleGraph 5).Adj i k) := by
  revert i k; decide

private lemma cycleGraph_five_card_common_le_one (p q : Fin 5) (hpq : p ≠ q) :
    ((cycleGraph 5).neighborFinset p ∩ (cycleGraph 5).neighborFinset q).card ≤ 1 := by
  revert p q hpq; decide

private lemma fin5_sub_one_ne_self (i : Fin 5) : i - 1 ≠ i := by
  revert i; decide

private lemma fin5_sub_one_ne_add_one (i : Fin 5) : i - 1 ≠ i + 1 := by
  revert i; decide

private lemma fin5_add_one_sub_one (i : Fin 5) : i + 1 - 1 = i := by
  revert i; decide

private lemma fin5_sub_one_add_one (i : Fin 5) : i - 1 + 1 = i := by
  revert i; decide

private lemma fin5_sub_one_sub_one (i : Fin 5) : i - 1 - 1 = i - 2 := by
  revert i; decide

private lemma fin5_add_two_sub_two (i : Fin 5) : i + 2 - 2 = i := by
  revert i; decide

private lemma fin5_ne_cases (i j : Fin 5) (hij : i ≠ j) :
    j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by
  revert i j hij; decide

private lemma fin5_chord_cases (i k : Fin 5) (hk1 : k ≠ i - 1) (hk0 : k ≠ i) (hk2 : k ≠ i + 1) :
    k = i + 2 ∨ k = i - 2 := by
  revert i k hk1 hk0 hk2; decide

private lemma fin5_card_pair_pred_self (k : Fin 5) :
    ({k - 1, k} : Finset (Fin 5)).card = 2 := by
  revert k; decide

private lemma fin5_card_four_of_eq_add_two (i k : Fin 5) (hk : k = i + 2) :
    ({k - 1, k + 1, i, i - 1} : Finset (Fin 5)).card = 4 := by
  revert i k hk; decide

private lemma fin5_card_four_of_eq_sub_two (i k : Fin 5) (hk : k = i - 2) :
    ({k - 1, k + 1, i, i + 1} : Finset (Fin 5)).card = 4 := by
  revert i k hk; decide

private def isoOfEquivOfAdjOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {k : ℕ}
    (h₁ : G₁.IsRegularOfDegree k) (h₂ : G₂.IsRegularOfDegree k)
    (e : α ≃ β) (hadj : ∀ x y : α, G₁.Adj x y → G₂.Adj (e x) (e y)) :
    G₁ ≃g G₂ where
  toEquiv := e
  map_rel_iff' {x y} := by
    constructor
    · intro hxy
      have hsub : (G₁.neighborFinset x).map e.toEmbedding ⊆ G₂.neighborFinset (e x) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        exact (mem_neighborFinset G₂ _ _).mpr (hadj x w ((mem_neighborFinset G₁ _ _).mp hw))
      have heq : (G₁.neighborFinset x).map e.toEmbedding = G₂.neighborFinset (e x) := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_map, G₁.card_neighborFinset_eq_degree, G₂.card_neighborFinset_eq_degree,
          h₁ x, h₂ (e x)]
      have hmem : e y ∈ (G₁.neighborFinset x).map e.toEmbedding :=
        heq ▸ (mem_neighborFinset G₂ _ _).mpr hxy
      exact (mem_neighborFinset G₁ _ _).mp ((Finset.mem_map' e.toEmbedding).mp hmem)
    · exact hadj x y

private lemma closed_finset_card_eq_or_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ} (hreg : H.IsRegularOfDegree k)
    {S : Finset W} (hclosed : ∀ x ∈ S, H.neighborFinset x ⊆ S) :
    S.card = Fintype.card W ∨ k + 1 ≤ Fintype.card W - S.card := by
  classical
  by_cases hcard : S.card = Fintype.card W
  · exact Or.inl hcard
  · right
    have hlt : S.card < Fintype.card W := lt_of_le_of_ne S.card_le_univ hcard
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨y, hy⟩ := hne
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hsub : H.neighborFinset y ⊆ (Finset.univ \ S).erase y := by
      intro z hz
      have hyz : H.Adj y z := (mem_neighborFinset H y z).mp hz
      refine Finset.mem_erase.mpr ⟨hyz.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
      intro hzS
      exact hyS (hclosed z hzS ((mem_neighborFinset H z y).mpr hyz.symm))
    have hle : (H.neighborFinset y).card ≤ ((Finset.univ \ S).erase y).card :=
      Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hreg y, Finset.card_erase_of_mem hy,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
    omega

private lemma exists_other_neighbor_of_deg_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2) {v u : W}
    (hvu : H.Adj v u) :
    ∃ w : W, w ≠ u ∧ H.neighborFinset v = {u, w} := by
  have hu : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr hvu
  have hcard : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree, hreg v]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hmem : w ∈ (H.neighborFinset v).erase u := hw ▸ Finset.mem_singleton_self w
  refine ⟨w, (Finset.mem_erase.mp hmem).1, ?_⟩
  rw [← Finset.insert_erase hu, hw]

private lemma neighborFinset_eq_pair_of_deg_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2) {v a b : W}
    (hab : a ≠ b) (ha : H.Adj v a) (hb : H.Adj v b) :
    H.neighborFinset v = {a, b} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · rw [hz]; exact (mem_neighborFinset H v a).mpr ha
    · rw [Finset.mem_singleton.mp hz]; exact (mem_neighborFinset H v b).mpr hb
  · rw [card_neighborFinset_eq_degree, hreg v, Finset.card_pair hab]

private lemma no_quad_of_iso_cycleGraph_five {W : Type*} {H : SimpleGraph W}
    (φ : H ≃g cycleGraph 5) {x y p q : W} (hxy : x ≠ y) (hpq : p ≠ q)
    (hxp : H.Adj x p) (hxq : H.Adj x q) (hyp : H.Adj y p) (hyq : H.Adj y q) : False := by
  have hφxy : φ x ≠ φ y := fun h ↦ hxy (φ.injective h)
  have hφpq : φ p ≠ φ q := fun h ↦ hpq (φ.injective h)
  have hsub : ({φ x, φ y} : Finset (Fin 5)) ⊆
      (cycleGraph 5).neighborFinset (φ p) ∩ (cycleGraph 5).neighborFinset (φ q) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · rw [hz]
      exact Finset.mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr (φ.map_adj_iff.mpr hxp.symm),
         (mem_neighborFinset _ _ _).mpr (φ.map_adj_iff.mpr hxq.symm)⟩
    · rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr (φ.map_adj_iff.mpr hyp.symm),
         (mem_neighborFinset _ _ _).mpr (φ.map_adj_iff.mpr hyq.symm)⟩
  have h2 : 2 ≤ ((cycleGraph 5).neighborFinset (φ p) ∩ (cycleGraph 5).neighborFinset (φ q)).card :=
    Finset.card_pair hφxy ▸ Finset.card_le_card hsub
  have h1 := cycleGraph_five_card_common_le_one (φ p) (φ q) hφpq
  omega

private lemma walk_mem_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {u v : V} (p : G.Walk u v) (hu : u ∈ S) :
    v ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

end Helpers

/-! ### 2. Local Five-Cycle Structure -/

section LocalCycle

/-- Every finite `2`-regular simple graph on `5` vertices is isomorphic to `cycleGraph 5`. -/
theorem nonempty_iso_cycleGraph_five_of_isRegularOfDegree_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hcard : Fintype.card W = 5)
    (hreg : H.IsRegularOfDegree 2) :
    Nonempty (H ≃g cycleGraph 5) := by
  classical
  obtain ⟨w₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hw₀_card : (H.neighborFinset w₀).card = 2 := by
    rw [card_neighborFinset_eq_degree, hreg w₀]
  obtain ⟨w₁, w₄, h14, hw₀_nbr⟩ := Finset.card_eq_two.mp hw₀_card
  have hadj01 : H.Adj w₀ w₁ :=
    (mem_neighborFinset H w₀ w₁).mp (hw₀_nbr ▸ Finset.mem_insert_self w₁ {w₄})
  have hadj04 : H.Adj w₀ w₄ :=
    (mem_neighborFinset H w₀ w₄).mp
      (hw₀_nbr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₄))
  have h01 : w₀ ≠ w₁ := hadj01.ne
  have h04 : w₀ ≠ w₄ := hadj04.ne
  have hnot14 : ¬ H.Adj w₁ w₄ := by
    intro hadj14
    let S₃ : Finset W := {w₀, w₁, w₄}
    have hS₃_card : S₃.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h14]
      simp [h01, h04]
    have hw₁_s3 : H.neighborFinset w₁ = {w₀, w₄} :=
      neighborFinset_eq_pair_of_deg_two hreg h04 hadj01.symm hadj14
    have hw₄_s3 : H.neighborFinset w₄ = {w₀, w₁} :=
      neighborFinset_eq_pair_of_deg_two hreg h01 hadj04.symm hadj14.symm
    have hclosed : ∀ x ∈ S₃, H.neighborFinset x ⊆ S₃ := by
      intro x hx
      simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hw₀_nbr]; intro z hz; simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      · rw [hw₁_s3]; intro z hz; simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      · rw [hw₄_s3]; intro z hz; simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
    have hbd := closed_finset_card_eq_or_le hreg hclosed
    omega
  obtain ⟨w₂, h20, hw₁_nbr⟩ := exists_other_neighbor_of_deg_two hreg hadj01.symm
  obtain ⟨w₃, h30, hw₄_nbr⟩ := exists_other_neighbor_of_deg_two hreg hadj04.symm
  have hadj12 : H.Adj w₁ w₂ :=
    (mem_neighborFinset H w₁ w₂).mp
      (hw₁_nbr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
  have hadj43 : H.Adj w₄ w₃ :=
    (mem_neighborFinset H w₄ w₃).mp
      (hw₄_nbr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₃))
  have h12 : w₁ ≠ w₂ := hadj12.ne
  have h43 : w₄ ≠ w₃ := hadj43.ne
  have h24 : w₂ ≠ w₄ := fun h ↦ hnot14 (h ▸ hadj12)
  have h31 : w₃ ≠ w₁ := fun h ↦ hnot14 (h ▸ hadj43).symm
  have h23 : w₂ ≠ w₃ := by
    intro hEq
    subst hEq
    let S₄ : Finset W := {w₀, w₁, w₂, w₄}
    have hS₄_card : S₄.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h24]
      · simp [h12, h14]
      · simp [h01, h20.symm, h04]
    have hw₂_s4 : H.neighborFinset w₂ = {w₁, w₄} :=
      neighborFinset_eq_pair_of_deg_two hreg h14 hadj12.symm hadj43.symm
    have hclosed : ∀ x ∈ S₄, H.neighborFinset x ⊆ S₄ := by
      intro x hx
      simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hw₀_nbr]; intro z hz; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      · rw [hw₁_nbr]; intro z hz; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      · rw [hw₂_s4]; intro z hz; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      · rw [hw₄_nbr]; intro z hz; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
    have hbd := closed_finset_card_eq_or_le hreg hclosed
    omega
  let f : Fin 5 → W := fun i ↦
    if i.val = 0 then w₀
    else if i.val = 1 then w₁
    else if i.val = 2 then w₂
    else if i.val = 3 then w₃
    else w₄
  have h5_card : ({w₀, w₁, w₂, w₃, w₄} : Finset W).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair h43.symm]
    · simp [h23, h24]
    · simp [h12, h31.symm, h14]
    · simp [h01, h20.symm, h30.symm, h04]
  have hsub_img : ({w₀, w₁, w₂, w₃, w₄} : Finset W) ⊆ Finset.univ.image f := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
  have hf_inj : Function.Injective f := by
    have himg : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 5)).card :=
      le_antisymm Finset.card_image_le (by simpa [← h5_card] using Finset.card_le_card hsub_img)
    intro i j hij
    exact Finset.injOn_of_card_image_eq himg (Finset.mem_univ i) (Finset.mem_univ j) hij
  let e : Fin 5 ≃ W :=
    Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩)
  have hadj23 : H.Adj w₂ w₃ := by
    obtain ⟨z, hz1, hw₂_nbr⟩ := exists_other_neighbor_of_deg_two hreg hadj12.symm
    have hadj2z : H.Adj w₂ z :=
      (mem_neighborFinset H w₂ z).mp
        (hw₂_nbr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    obtain ⟨k, hk⟩ := e.surjective z
    change f k = z at hk
    subst hk
    rcases k with ⟨_ | _ | _ | _ | _ | _, hk5⟩ <;> try omega
    · have hmem : w₂ ∈ H.neighborFinset w₀ := (mem_neighborFinset H w₀ w₂).mpr hadj2z.symm
      rw [hw₀_nbr, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h ↦ absurd h h12.symm) (fun h ↦ absurd h h24)
    · exact absurd rfl hz1
    · exact absurd rfl hadj2z.ne
    · exact hadj2z
    · have hmem : w₂ ∈ H.neighborFinset w₄ := (mem_neighborFinset H w₄ w₂).mpr hadj2z.symm
      rw [hw₄_nbr, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h ↦ absurd h h20) (fun h ↦ absurd h h23)
  have hstep : ∀ i : Fin 5, H.Adj (e i) (e (i + 1)) := by
    intro i
    change H.Adj (f i) (f (i + 1))
    rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩ <;> try omega
    · exact hadj01
    · exact hadj12
    · exact hadj23
    · exact hadj43.symm
    · exact hadj04.symm
  refine ⟨(isoOfEquivOfAdjOfRegular cycleGraph_five_isRegularOfDegree_two hreg e ?_).symm⟩
  intro i j hij
  rcases (cycleGraph_five_adj_iff i j).mp hij with rfl | rfl
  · have hs := (hstep (i - 1)).symm
    rwa [fin5_sub_one_add_one i] at hs
  · exact hstep i

/-- In a finite `5`-regular simple graph where every adjacent pair has `2` common neighbors, every
open neighborhood induces a graph isomorphic to `cycleGraph 5`. -/
theorem nonempty_induce_neighborSet_iso_cycleGraph_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5)
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2) (x : V) :
    Nonempty (G.induce (G.neighborSet x) ≃g cycleGraph 5) := by
  classical
  let H : SimpleGraph (G.neighborSet x) := G.induce (G.neighborSet x)
  have hcard : Fintype.card (G.neighborSet x) = 5 := by
    rw [G.card_neighborSet_eq_degree x, hreg x]
  have hHreg : H.IsRegularOfDegree 2 := by
    intro u
    rw [← H.card_neighborSet_eq_degree u]
    have heq : H.neighborSet u ≃ G.commonNeighbors x u.val :=
      { toFun := fun w ↦ ⟨w.val.val, (G.mem_commonNeighbors).mpr ⟨w.val.property, w.property⟩⟩
        invFun := fun w ↦
          ⟨⟨w.val, ((G.mem_commonNeighbors).mp w.property).1⟩,
            ((G.mem_commonNeighbors).mp w.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, hlam x u.val u.property]
  exact nonempty_iso_cycleGraph_five_of_isRegularOfDegree_two hcard hHreg

/-- In any `(v, 5, 2)`-edge-regular graph, every open neighborhood induces a graph isomorphic to
`cycleGraph 5`. -/
theorem IsEdgeRegularWith.nonempty_induce_neighborSet_iso_cycleGraph_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ} (her : G.IsEdgeRegularWith v 5 2) (x : V) :
    Nonempty (G.induce (G.neighborSet x) ≃g cycleGraph 5) :=
  SimpleGraph.nonempty_induce_neighborSet_iso_cycleGraph_five her.regular
    (fun _ _ h ↦ her.card_commonNeighbors_eq h) x

end LocalCycle

/-! ### 3. Global Uniqueness and Characterization of the Icosahedral Graph -/

section IcosahedronUniqueness

private lemma exists_other_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2)
    {u v c : V} (huv : G.Adj u v) (huc : G.Adj u c) (hvc : G.Adj v c) :
    ∃ d : V, d ≠ c ∧ G.neighborFinset u ∩ G.neighborFinset v = {c, d} := by
  have hc : c ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G u c).mpr huc, (mem_neighborFinset G v c).mpr hvc⟩
  have hcard : ((G.neighborFinset u ∩ G.neighborFinset v).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc, card_neighborFinset_inter_eq_card_commonNeighbors,
      hlam u v huv]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  have hmem : d ∈ (G.neighborFinset u ∩ G.neighborFinset v).erase c :=
    hd ▸ Finset.mem_singleton_self d
  refine ⟨d, (Finset.mem_erase.mp hmem).1, ?_⟩
  rw [← Finset.insert_erase hc, hd]

private lemma inter_neighborFinset_eq_pair_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2)
    {u v d₁ d₂ : V} (huv : G.Adj u v)
    (hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆ {d₁, d₂}) :
    G.neighborFinset u ∩ G.neighborFinset v = {d₁, d₂} := by
  have hcard : (G.neighborFinset u ∩ G.neighborFinset v).card = 2 := by
    rw [card_neighborFinset_inter_eq_card_commonNeighbors, hlam u v huv]
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hle : ({d₁, d₂} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

private structure SecondRingData {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ : V) where
  a : Fin 5 → V
  b : Fin 5 → V
  ha_inj : Function.Injective a
  hb_inj : Function.Injective b
  ha_u0 : ∀ i : Fin 5, G.Adj u₀ (a i)
  hu0_nbr : ∀ v : V, G.Adj u₀ v ↔ ∃ i : Fin 5, v = a i
  ha_ne_u0 : ∀ i : Fin 5, a i ≠ u₀
  hb_ne_u0 : ∀ i : Fin 5, b i ≠ u₀
  hb_not_adj_u0 : ∀ i : Fin 5, ¬ G.Adj u₀ (b i)
  hb_ne_a : ∀ i k : Fin 5, b i ≠ a k
  ha_adj_succ : ∀ i : Fin 5, G.Adj (a i) (a (i + 1))
  hb_adj_succ : ∀ i : Fin 5, G.Adj (b i) (b (i + 1))
  ha_sub_adj_b : ∀ i : Fin 5, G.Adj (a (i - 1)) (b i)
  ha_adj_b : ∀ i : Fin 5, G.Adj (a i) (b i)
  ha_adj_b_succ : ∀ i : Fin 5, G.Adj (a i) (b (i + 1))
  ha_b_adj_iff : ∀ k j : Fin 5, G.Adj (a k) (b j) ↔ j = k ∨ j = k + 1
  ha_nbr : ∀ i : Fin 5, G.neighborFinset (a i) = {u₀, a (i - 1), a (i + 1), b i, b (i + 1)}

private lemma exists_secondRingData {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5)
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2) (u₀ : V) :
    Nonempty (SecondRingData G u₀) := by
  obtain ⟨φ₀⟩ := nonempty_induce_neighborSet_iso_cycleGraph_five hreg hlam u₀
  let ψ₀ : cycleGraph 5 ≃g G.induce (G.neighborSet u₀) := φ₀.symm
  let a : Fin 5 → V := fun i ↦ (ψ₀ i).val
  have ha_inj : Function.Injective a := fun i j hij ↦ ψ₀.injective (Subtype.ext hij)
  have ha_u0 : ∀ i : Fin 5, G.Adj u₀ (a i) := fun i ↦ (ψ₀ i).property
  have ha_ne_u0 : ∀ i : Fin 5, a i ≠ u₀ := fun i ↦ (ha_u0 i).ne.symm
  have hu0_nbr : ∀ v : V, G.Adj u₀ v ↔ ∃ i : Fin 5, v = a i := by
    intro v
    refine ⟨fun hv ↦ ⟨φ₀ ⟨v, hv⟩, by change v = (ψ₀ (φ₀ ⟨v, hv⟩)).val; simp [ψ₀]⟩, ?_⟩
    rintro ⟨i, rfl⟩; exact ha_u0 i
  have ha_adj : ∀ i j : Fin 5, G.Adj (a i) (a j) ↔ (cycleGraph 5).Adj i j :=
    fun i j ↦ ψ₀.map_adj_iff
  have ha_adj_succ : ∀ i : Fin 5, G.Adj (a i) (a (i + 1)) :=
    fun i ↦ (ha_adj i (i + 1)).mpr (cycleGraph_five_adj_add_one i)
  have hb_ex : ∀ i : Fin 5, ∃ d : V, d ≠ u₀ ∧
      G.neighborFinset (a (i - 1)) ∩ G.neighborFinset (a i) = {u₀, d} := fun i ↦
    exists_other_common_neighbor hlam
      ((ha_adj (i - 1) i).mpr (cycleGraph_five_adj_sub_one i))
      (ha_u0 (i - 1)).symm (ha_u0 i).symm
  let b : Fin 5 → V := fun i ↦ Classical.choose (hb_ex i)
  have hb_ne_u0 : ∀ i : Fin 5, b i ≠ u₀ := fun i ↦ (Classical.choose_spec (hb_ex i)).1
  have hb_inter : ∀ i : Fin 5,
      G.neighborFinset (a (i - 1)) ∩ G.neighborFinset (a i) = {u₀, b i} :=
    fun i ↦ (Classical.choose_spec (hb_ex i)).2
  have ha_sub_adj_b : ∀ i : Fin 5, G.Adj (a (i - 1)) (b i) := fun i ↦ by
    have hmem : b i ∈ G.neighborFinset (a (i - 1)) ∩ G.neighborFinset (a i) := by
      rw [hb_inter i]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hmem).1
  have ha_adj_b : ∀ i : Fin 5, G.Adj (a i) (b i) := fun i ↦ by
    have hmem : b i ∈ G.neighborFinset (a (i - 1)) ∩ G.neighborFinset (a i) := by
      rw [hb_inter i]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hmem).2
  have ha_adj_b_succ : ∀ i : Fin 5, G.Adj (a i) (b (i + 1)) := fun i ↦ by
    simpa [fin5_add_one_sub_one i] using ha_sub_adj_b (i + 1)
  have hb_not_adj_u0 : ∀ i : Fin 5, ¬ G.Adj u₀ (b i) := by
    intro i hadj
    obtain ⟨k, hk⟩ := (hu0_nbr (b i)).mp hadj
    exact cycleGraph_five_not_common_adj i k
      ⟨(ha_adj (i - 1) k).mp (hk ▸ ha_sub_adj_b i), (ha_adj i k).mp (hk ▸ ha_adj_b i)⟩
  have hb_ne_a : ∀ i k : Fin 5, b i ≠ a k := fun i k h ↦ hb_not_adj_u0 i (h ▸ ha_u0 k)
  have hb_succ_ne : ∀ i : Fin 5, b i ≠ b (i + 1) := by
    intro i hEq
    obtain ⟨φᵢ⟩ := nonempty_induce_neighborSet_iso_cycleGraph_five hreg hlam (a i)
    have hpred : G.Adj (a i) (a (i - 1)) :=
      (ha_adj i (i - 1)).mpr (cycleGraph_five_adj_sub_one i).symm
    have hyq : G.Adj (b i) (a (i + 1)) := by rw [hEq]; exact (ha_adj_b (i + 1)).symm
    exact no_quad_of_iso_cycleGraph_five φᵢ
      (x := ⟨u₀, (ha_u0 i).symm⟩) (y := ⟨b i, ha_adj_b i⟩)
      (p := ⟨a (i - 1), hpred⟩) (q := ⟨a (i + 1), ha_adj_succ i⟩)
      (fun h ↦ hb_ne_u0 i (congrArg Subtype.val h).symm)
      (fun h ↦ fin5_sub_one_ne_add_one i
        (ha_inj (congrArg (Subtype.val : G.neighborSet (a i) → V) h)))
      (ha_u0 (i - 1)) (ha_u0 (i + 1)) (ha_sub_adj_b i).symm hyq
  have ha_nbr : ∀ i : Fin 5,
      G.neighborFinset (a i) = {u₀, a (i - 1), a (i + 1), b i, b (i + 1)} := by
    intro i
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr (ha_u0 i).symm
      · exact (mem_neighborFinset G _ _).mpr
          ((ha_adj i (i - 1)).mpr (cycleGraph_five_adj_sub_one i).symm)
      · exact (mem_neighborFinset G _ _).mpr (ha_adj_succ i)
      · exact (mem_neighborFinset G _ _).mpr (ha_adj_b i)
      · exact (mem_neighborFinset G _ _).mpr (ha_adj_b_succ i)
    · rw [card_neighborFinset_eq_degree, hreg (a i)]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair (hb_succ_ne i)]
      · simp [(hb_ne_a i (i + 1)).symm, (hb_ne_a (i + 1) (i + 1)).symm]
      · simp [ha_inj.ne_iff, fin5_sub_one_ne_add_one i,
          (hb_ne_a i (i - 1)).symm, (hb_ne_a (i + 1) (i - 1)).symm]
      · simp [(ha_ne_u0 (i - 1)).symm, (ha_ne_u0 (i + 1)).symm,
          (hb_ne_u0 i).symm, (hb_ne_u0 (i + 1)).symm]
  have ha_succ_not_adj_b : ∀ i : Fin 5, ¬ G.Adj (a (i + 1)) (b i) := by
    intro i hadj
    have hmem : b i ∈ G.neighborFinset (a i) ∩ G.neighborFinset (a (i + 1)) :=
      Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G _ _).mpr (ha_adj_b i), (mem_neighborFinset G _ _).mpr hadj⟩
    have hinter := hb_inter (i + 1)
    rw [fin5_add_one_sub_one i] at hinter
    rw [hinter, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim (hb_ne_u0 i) (hb_succ_ne i)
  have ha_sub_two_not_adj_b : ∀ i : Fin 5, ¬ G.Adj (a (i - 2)) (b i) := by
    intro i hadj
    have hmem : b i ∈ G.neighborFinset (a (i - 1 - 1)) ∩ G.neighborFinset (a (i - 1)) :=
      Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G _ _).mpr ((fin5_sub_one_sub_one i).symm ▸ hadj),
         (mem_neighborFinset G _ _).mpr (ha_sub_adj_b i)⟩
    rw [hb_inter (i - 1), Finset.mem_insert, Finset.mem_singleton] at hmem
    have hne : b i ≠ b (i - 1) := by
      have hs := hb_succ_ne (i - 1)
      simpa [fin5_sub_one_add_one i] using hs.symm
    exact hmem.elim (hb_ne_u0 i) hne
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    rcases fin5_ne_cases i j hne with rfl | rfl | rfl | rfl
    · exact hb_succ_ne i hij
    · have hs := hb_succ_ne (i - 1)
      exact hs (by simpa [fin5_sub_one_add_one i] using hij.symm)
    · exact ha_sub_two_not_adj_b (i + 2)
        ((fin5_add_two_sub_two i).symm ▸ hij ▸ ha_adj_b i)
    · exact ha_sub_two_not_adj_b i (hij ▸ ha_adj_b (i - 2))
  have ha_b_adj_iff : ∀ k j : Fin 5, G.Adj (a k) (b j) ↔ j = k ∨ j = k + 1 := by
    intro k j
    rw [← mem_neighborFinset, ha_nbr k]
    simp only [Finset.mem_insert, Finset.mem_singleton, hb_ne_u0 j, hb_ne_a j, hb_inj.eq_iff,
      false_or]
  have hb_adj_succ : ∀ i : Fin 5, G.Adj (b i) (b (i + 1)) := by
    intro i
    have hsub : G.neighborFinset (a i) ∩ G.neighborFinset (b i) ⊆ {a (i - 1), b (i + 1)} := by
      intro z hz
      obtain ⟨hza, hzb⟩ := Finset.mem_inter.mp hz
      have hzb' : G.Adj (b i) z := (mem_neighborFinset G _ _).mp hzb
      rw [ha_nbr i] at hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hza ⊢
      rcases hza with rfl | rfl | rfl | rfl | rfl
      · exact absurd hzb'.symm (hb_not_adj_u0 i)
      · exact Or.inl rfl
      · exact absurd hzb'.symm (ha_succ_not_adj_b i)
      · exact absurd rfl hzb'.ne
      · exact Or.inr rfl
    have heq := inter_neighborFinset_eq_pair_of_subset hlam (ha_adj_b i) hsub
    have hmem : b (i + 1) ∈ G.neighborFinset (a i) ∩ G.neighborFinset (b i) := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hmem).2
  exact ⟨⟨a, b, ha_inj, hb_inj, ha_u0, hu0_nbr, ha_ne_u0, hb_ne_u0, hb_not_adj_u0, hb_ne_a,
    ha_adj_succ, hb_adj_succ, ha_sub_adj_b, ha_adj_b, ha_adj_b_succ, ha_b_adj_iff, ha_nbr⟩⟩

private lemma SecondRingData.not_four_b_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ : V} (r : SecondRingData G u₀)
    (hreg : G.IsRegularOfDegree 5) {k : Fin 5} {B₄ : Finset (Fin 5)} (hB4 : B₄.card = 4)
    (hB4_adj : ∀ j ∈ B₄, G.Adj (r.b k) (r.b j)) : False := by
  let A₂ : Finset V := ({k - 1, k} : Finset (Fin 5)).map ⟨r.a, r.ha_inj⟩
  let B₄' : Finset V := B₄.map ⟨r.b, r.hb_inj⟩
  have hdisj : Disjoint A₂ B₄' := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hzA
    obtain ⟨j, _, hbj⟩ := Finset.mem_map.mp hzB
    exact r.hb_ne_a j m hbj
  have hsub : A₂ ∪ B₄' ⊆ G.neighborFinset (r.b k) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzA | hzB
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hzA
      rcases Finset.mem_insert.mp hm with hm | hm
      · rw [hm]; exact (mem_neighborFinset G _ _).mpr (r.ha_sub_adj_b k).symm
      · rw [Finset.mem_singleton.mp hm]
        exact (mem_neighborFinset G _ _).mpr (r.ha_adj_b k).symm
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hzB
      exact (mem_neighborFinset G _ _).mpr (hB4_adj j hj)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    fin5_card_pair_pred_self k, hB4, card_neighborFinset_eq_degree, hreg (r.b k)] at hle
  omega

private structure IcoShell {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  u₀ : V
  u₁ : V
  r : SecondRingData G u₀
  hb_u1 : ∀ i : Fin 5, G.Adj (r.b i) u₁
  hu1_nbr : G.neighborFinset u₁ = Finset.univ.map ⟨r.b, r.hb_inj⟩
  hu1_ne_u0 : u₁ ≠ u₀
  hu1_ne_a : ∀ i : Fin 5, u₁ ≠ r.a i
  hu1_ne_b : ∀ i : Fin 5, u₁ ≠ r.b i
  hb_nbr : ∀ i : Fin 5,
    G.neighborFinset (r.b i) = {r.a (i - 1), r.a i, r.b (i - 1), r.b (i + 1), u₁}

private lemma exists_icoShell {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5)
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2) (u₀ : V) :
    Nonempty (IcoShell G) := by
  obtain ⟨r⟩ := exists_secondRingData hreg hlam u₀
  have hb_adj_pred : ∀ i : Fin 5, G.Adj (r.b i) (r.b (i - 1)) := fun i ↦ by
    have hs := r.hb_adj_succ (i - 1)
    simpa [fin5_sub_one_add_one i] using hs.symm
  have hs_ex : ∀ i : Fin 5, ∃ z : V,
      z ∉ ({r.a (i - 1), r.a i, r.b (i - 1), r.b (i + 1)} : Finset V) ∧
      G.neighborFinset (r.b i) = {r.a (i - 1), r.a i, r.b (i - 1), r.b (i + 1), z} := by
    intro i
    let F : Finset V := {r.a (i - 1), r.a i, r.b (i - 1), r.b (i + 1)}
    have hF_sub : F ⊆ G.neighborFinset (r.b i) := by
      intro z hz
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr (r.ha_sub_adj_b i).symm
      · exact (mem_neighborFinset G _ _).mpr (r.ha_adj_b i).symm
      · exact (mem_neighborFinset G _ _).mpr (hb_adj_pred i)
      · exact (mem_neighborFinset G _ _).mpr (r.hb_adj_succ i)
    have hF_card : F.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair (r.hb_inj.ne (fin5_sub_one_ne_add_one i))]
      · simp [(r.hb_ne_a _ i).symm]
      · simp [r.ha_inj.ne_iff, fin5_sub_one_ne_self i, (r.hb_ne_a _ (i - 1)).symm]
    have hsdiff_card : (G.neighborFinset (r.b i) \ F).card = 1 := by
      rw [Finset.card_sdiff_of_subset hF_sub, card_neighborFinset_eq_degree, hreg (r.b i), hF_card]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff_card
    have hz_mem : z ∈ G.neighborFinset (r.b i) \ F := hz ▸ Finset.mem_singleton_self z
    refine ⟨z, (Finset.mem_sdiff.mp hz_mem).2, ?_⟩
    have hunion : F ∪ (G.neighborFinset (r.b i) \ F) = G.neighborFinset (r.b i) :=
      Finset.union_sdiff_of_subset hF_sub
    rw [hz] at hunion
    ext w
    rw [← hunion]
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  let s : Fin 5 → V := fun i ↦ Classical.choose (hs_ex i)
  have hs_notMem : ∀ i : Fin 5,
      s i ∉ ({r.a (i - 1), r.a i, r.b (i - 1), r.b (i + 1)} : Finset V) :=
    fun i ↦ (Classical.choose_spec (hs_ex i)).1
  have hb_nbr_s : ∀ i : Fin 5,
      G.neighborFinset (r.b i) = {r.a (i - 1), r.a i, r.b (i - 1), r.b (i + 1), s i} :=
    fun i ↦ (Classical.choose_spec (hs_ex i)).2
  have hb_adj_s : ∀ i : Fin 5, G.Adj (r.b i) (s i) := fun i ↦ by
    have hmem : s i ∈ G.neighborFinset (r.b i) := by rw [hb_nbr_s i]; simp
    exact (mem_neighborFinset G _ _).mp hmem
  have hs_ne_u0 : ∀ i : Fin 5, s i ≠ u₀ := by
    intro i h
    refine r.hb_not_adj_u0 i ?_
    have hadj := (hb_adj_s i).symm
    rwa [h] at hadj
  have hs_ne_a : ∀ i k : Fin 5, s i ≠ r.a k := by
    intro i k h
    have hadj : G.Adj (r.a k) (r.b i) := h ▸ (hb_adj_s i).symm
    have hnm := hs_notMem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnm
    rcases (r.ha_b_adj_iff k i).mp hadj with rfl | rfl
    · exact hnm (Or.inr (Or.inl h))
    · exact hnm (Or.inl (by simpa [fin5_add_one_sub_one k] using h))
  have hs_not_adj_a_pred : ∀ i : Fin 5, ¬ G.Adj (r.a (i - 1)) (s i) := by
    intro i hadj
    have hmem : s i ∈ G.neighborFinset (r.a (i - 1)) := (mem_neighborFinset G _ _).mpr hadj
    rw [r.ha_nbr (i - 1), fin5_sub_one_add_one i] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hnm := hs_notMem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnm
    rcases hmem with h | h | h | h | h
    · exact hs_ne_u0 i h
    · exact hs_ne_a i (i - 1 - 1) h
    · exact hs_ne_a i i h
    · exact hnm (Or.inr (Or.inr (Or.inl h)))
    · exact (hb_adj_s i).ne h.symm
  have hs_not_adj_a : ∀ i : Fin 5, ¬ G.Adj (r.a i) (s i) := by
    intro i hadj
    have hmem : s i ∈ G.neighborFinset (r.a i) := (mem_neighborFinset G _ _).mpr hadj
    rw [r.ha_nbr i] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hnm := hs_notMem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnm
    rcases hmem with h | h | h | h | h
    · exact hs_ne_u0 i h
    · exact hs_ne_a i (i - 1) h
    · exact hs_ne_a i (i + 1) h
    · exact (hb_adj_s i).ne h.symm
    · exact hnm (Or.inr (Or.inr (Or.inr h)))
  have hs_adj_b_neighbors :
      ∀ i : Fin 5, G.Adj (s i) (r.b (i - 1)) ∧ G.Adj (s i) (r.b (i + 1)) := by
    intro i
    have hsub : G.neighborFinset (r.b i) ∩ G.neighborFinset (s i) ⊆
        {r.b (i - 1), r.b (i + 1)} := by
      intro z hz
      obtain ⟨hzb, hzs⟩ := Finset.mem_inter.mp hz
      have hzs' : G.Adj (s i) z := (mem_neighborFinset G _ _).mp hzs
      rw [hb_nbr_s i] at hzb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzb ⊢
      rcases hzb with rfl | rfl | rfl | rfl | rfl
      · exact absurd hzs'.symm (hs_not_adj_a_pred i)
      · exact absurd hzs'.symm (hs_not_adj_a i)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hzs'.ne
    have heq := inter_neighborFinset_eq_pair_of_subset hlam (hb_adj_s i) hsub
    have hm1 : r.b (i - 1) ∈ G.neighborFinset (r.b i) ∩ G.neighborFinset (s i) := by
      rw [heq]; exact Finset.mem_insert_self _ _
    have hm2 : r.b (i + 1) ∈ G.neighborFinset (r.b i) ∩ G.neighborFinset (s i) := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨(mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm1).2,
      (mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm2).2⟩
  have hs_ne_b : ∀ i k : Fin 5, s i ≠ r.b k := by
    intro i k hEq
    have hnm := hs_notMem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnm
    have hk_pred : k ≠ i - 1 := fun h ↦ hnm (Or.inr (Or.inr (Or.inl (h ▸ hEq))))
    have hk_self : k ≠ i := fun h ↦ (hb_adj_s i).ne (h ▸ hEq).symm
    have hk_succ : k ≠ i + 1 := fun h ↦ hnm (Or.inr (Or.inr (Or.inr (h ▸ hEq))))
    rcases fin5_chord_cases i k hk_pred hk_self hk_succ with hki | hki
    · refine r.not_four_b_neighbors hreg (k := k) (fin5_card_four_of_eq_add_two i k hki) ?_
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj <;> rw [hj]
      · exact hb_adj_pred k
      · exact r.hb_adj_succ k
      · exact (hEq ▸ hb_adj_s i).symm
      · exact hEq ▸ (hs_adj_b_neighbors i).1
    · refine r.not_four_b_neighbors hreg (k := k) (fin5_card_four_of_eq_sub_two i k hki) ?_
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj <;> rw [hj]
      · exact hb_adj_pred k
      · exact r.hb_adj_succ k
      · exact (hEq ▸ hb_adj_s i).symm
      · exact hEq ▸ (hs_adj_b_neighbors i).2
  have hs_step : ∀ i : Fin 5, s i = s (i + 1) := by
    intro i
    have hmem : s i ∈ G.neighborFinset (r.b (i + 1)) :=
      (mem_neighborFinset G _ _).mpr (hs_adj_b_neighbors i).2.symm
    rw [hb_nbr_s (i + 1)] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, hs_ne_a i, hs_ne_b i, false_or] at hmem
    exact hmem
  let u₁ : V := s 0
  have hs_eq : ∀ i : Fin 5, s i = u₁ := by
    have h1 : s 1 = u₁ := (hs_step 0).symm
    have h2 : s 2 = u₁ := (hs_step 1).symm.trans h1
    have h3 : s 3 = u₁ := (hs_step 2).symm.trans h2
    have h4 : s 4 = u₁ := (hs_step 3).symm.trans h3
    intro i
    rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · omega
  have hb_u1 : ∀ i : Fin 5, G.Adj (r.b i) u₁ := fun i ↦ hs_eq i ▸ hb_adj_s i
  have hu1_nbr : G.neighborFinset u₁ = Finset.univ.map ⟨r.b, r.hb_inj⟩ := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
      exact (mem_neighborFinset G _ _).mpr (hb_u1 i).symm
    · rw [card_neighborFinset_eq_degree, hreg u₁, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
  exact ⟨⟨u₀, u₁, r, hb_u1, hu1_nbr, hs_ne_u0 0, hs_ne_a 0, hs_ne_b 0,
    fun i ↦ hs_eq i ▸ hb_nbr_s i⟩⟩

private noncomputable def IcoShell.toIso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : IcoShell G)
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 5) :
    icosahedronGraph ≃g G := by
  let icoMap : Fin 12 → V := fun x ↦
    if hx5 : x.val < 5 then S.r.a ⟨x.val, hx5⟩
    else if hx10 : x.val < 10 then S.r.b ⟨x.val - 5, by omega⟩
    else if x.val = 10 then S.u₀
    else S.u₁
  have hmap_lt5 : ∀ (x : Fin 12) (hx : x.val < 5), icoMap x = S.r.a ⟨x.val, hx⟩ := by
    intro x hx; dsimp [icoMap]; split_ifs; rfl
  have hmap_5_10 : ∀ (x : Fin 12) (hx1 : 5 ≤ x.val) (hx2 : x.val < 10),
      icoMap x = S.r.b ⟨x.val - 5, by omega⟩ := by
    intro x hx1 hx2; dsimp [icoMap]; split_ifs <;> first | rfl | omega
  have hmap_eq10 : ∀ (x : Fin 12), x.val = 10 → icoMap x = S.u₀ := by
    intro x hx; dsimp [icoMap]; split_ifs <;> first | rfl | omega
  have hmap_eq11 : ∀ (x : Fin 12), x.val = 11 → icoMap x = S.u₁ := by
    intro x hx; dsimp [icoMap]; split_ifs <;> first | rfl | omega
  have hmap_a : ∀ i : Fin 5, icoMap ⟨i.val, by omega⟩ = S.r.a i :=
    fun i ↦ hmap_lt5 ⟨i.val, by omega⟩ i.isLt
  have hmap_b : ∀ i : Fin 5, icoMap ⟨5 + i.val, by omega⟩ = S.r.b i := by
    intro i
    rw [hmap_5_10 ⟨5 + i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    congr 1; apply Fin.ext; dsimp; omega
  have hmap_inj : Function.Injective icoMap := by
    intro x y hxy
    dsimp [icoMap] at hxy
    split_ifs at hxy
    · exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (S.r.ha_inj hxy))
    · exact absurd hxy (S.r.hb_ne_a _ _).symm
    · exact absurd hxy (S.r.ha_ne_u0 _)
    · exact absurd hxy (S.hu1_ne_a _).symm
    · exact absurd hxy (S.r.hb_ne_a _ _)
    · have hv : x.val - 5 = y.val - 5 := congrArg Fin.val (S.r.hb_inj hxy)
      exact Fin.ext (by omega)
    · exact absurd hxy (S.r.hb_ne_u0 _)
    · exact absurd hxy (S.hu1_ne_b _).symm
    · exact absurd hxy (S.r.ha_ne_u0 _).symm
    · exact absurd hxy (S.r.hb_ne_u0 _).symm
    · exact Fin.ext (by omega)
    · exact absurd hxy S.hu1_ne_u0.symm
    · exact absurd hxy (S.hu1_ne_a _)
    · exact absurd hxy (S.hu1_ne_b _)
    · exact absurd hxy S.hu1_ne_u0
    · exact Fin.ext (by omega)
  have hrange_closed : ∀ z ∈ Set.range icoMap, ∀ w, G.Adj z w → w ∈ Set.range icoMap := by
    rintro _ ⟨x, rfl⟩ w hzw
    have hw : w ∈ G.neighborFinset (icoMap x) := (mem_neighborFinset G _ _).mpr hzw
    by_cases hx5 : x.val < 5
    · let i : Fin 5 := ⟨x.val, hx5⟩
      rw [hmap_lt5 x hx5, S.r.ha_nbr i] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨10, hmap_eq10 10 rfl⟩
      · exact ⟨⟨(i - 1).val, by omega⟩, hmap_a (i - 1)⟩
      · exact ⟨⟨(i + 1).val, by omega⟩, hmap_a (i + 1)⟩
      · exact ⟨⟨5 + i.val, by omega⟩, hmap_b i⟩
      · exact ⟨⟨5 + (i + 1).val, by omega⟩, hmap_b (i + 1)⟩
    · by_cases hx10 : x.val < 10
      · let i : Fin 5 := ⟨x.val - 5, by omega⟩
        rw [hmap_5_10 x (by omega) hx10, S.hb_nbr i] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨(i - 1).val, by omega⟩, hmap_a (i - 1)⟩
        · exact ⟨⟨i.val, by omega⟩, hmap_a i⟩
        · exact ⟨⟨5 + (i - 1).val, by omega⟩, hmap_b (i - 1)⟩
        · exact ⟨⟨5 + (i + 1).val, by omega⟩, hmap_b (i + 1)⟩
        · exact ⟨11, hmap_eq11 11 rfl⟩
      · by_cases hxEq : x.val = 10
        · rw [hmap_eq10 x hxEq] at hzw
          obtain ⟨i, rfl⟩ := (S.r.hu0_nbr w).mp hzw
          exact ⟨⟨i.val, by omega⟩, hmap_a i⟩
        · rw [hmap_eq11 x (by omega), S.hu1_nbr] at hw
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
          exact ⟨⟨5 + i.val, by omega⟩, hmap_b i⟩
  have hmap_surj : Function.Surjective icoMap := by
    intro v
    obtain ⟨p⟩ := hconn S.u₀ v
    exact walk_mem_of_closed hrange_closed p ⟨10, hmap_eq10 10 rfl⟩
  let e : Fin 12 ≃ V := Equiv.ofBijective icoMap ⟨hmap_inj, hmap_surj⟩
  have hdir_adj : ∀ x y : Fin 12, icoDirAdj x y = true → G.Adj (e x) (e y) := by
    intro x y hdir
    change G.Adj (icoMap x) (icoMap y)
    rw [icoDirAdj_eq_true] at hdir
    rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy1, hy2⟩ | ⟨hx, hy, hxy⟩ |
      ⟨hx1, hx2, hy1, hy2, hxy⟩ | ⟨hx, hy1, hy2, hxy | hxy⟩
    · rw [hmap_eq10 x hx, hmap_lt5 y hy]
      exact S.r.ha_u0 ⟨y.val, hy⟩
    · rw [hmap_eq11 x hx, hmap_5_10 y hy1 hy2]
      exact (S.hb_u1 ⟨y.val - 5, by omega⟩).symm
    · rw [hmap_lt5 x hx, hmap_lt5 y hy]
      have hj : (⟨y.val, hy⟩ : Fin 5) = ⟨x.val, hx⟩ + 1 :=
        Fin.ext (by change y.val = (x.val + 1) % 5; exact hxy.symm)
      rw [hj]
      exact S.r.ha_adj_succ ⟨x.val, hx⟩
    · rw [hmap_5_10 x hx1 hx2, hmap_5_10 y hy1 hy2]
      have hj : (⟨y.val - 5, by omega⟩ : Fin 5) = ⟨x.val - 5, by omega⟩ + 1 :=
        Fin.ext (by change y.val - 5 = (x.val - 5 + 1) % 5; exact hxy.symm)
      rw [hj]
      exact S.r.hb_adj_succ ⟨x.val - 5, by omega⟩
    · rw [hmap_lt5 x hx, hmap_5_10 y hy1 hy2]
      have hj : (⟨y.val - 5, by omega⟩ : Fin 5) = ⟨x.val, hx⟩ := Fin.ext hxy
      rw [hj]
      exact S.r.ha_adj_b ⟨x.val, hx⟩
    · rw [hmap_lt5 x hx, hmap_5_10 y hy1 hy2]
      have hj : (⟨y.val - 5, by omega⟩ : Fin 5) = ⟨x.val, hx⟩ + 1 :=
        Fin.ext (by change y.val - 5 = (x.val + 1) % 5; exact hxy)
      rw [hj]
      exact S.r.ha_adj_b_succ ⟨x.val, hx⟩
  refine isoOfEquivOfAdjOfRegular isRegularOfDegree_icosahedronGraph hreg e ?_
  intro x y hxy
  rcases hxy.2 with h | h
  · exact hdir_adj x y h
  · exact (hdir_adj y x h).symm

/-- Every finite connected `5`-regular simple graph in which every adjacent pair of vertices has
exactly `2` common neighbors is isomorphic to `SimpleGraph.icosahedronGraph`. -/
theorem nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 5)
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2) :
    Nonempty (G ≃g icosahedronGraph) := by
  classical
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨S⟩ := exists_icoShell hreg hlam u₀
  exact ⟨(S.toIso hconn hreg).symm⟩

/-- Every finite connected `5`-regular simple graph in which every adjacent pair of vertices has
exactly `2` common neighbors has `12` vertices. -/
theorem card_eq_twelve_of_connected_of_isRegularOfDegree_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 5)
    (hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2) :
    Fintype.card V = 12 := by
  obtain ⟨φ⟩ := nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five hconn hreg hlam
  simpa using Fintype.card_congr φ.toEquiv

/-- Every finite connected `(v, 5, 2)`-edge-regular graph satisfies `v = 12` and is isomorphic to
`SimpleGraph.icosahedronGraph`. -/
theorem nonempty_iso_icosahedronGraph_of_isEdgeRegularWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ} (hconn : G.Connected)
    (her : G.IsEdgeRegularWith v 5 2) :
    v = 12 ∧ Nonempty (G ≃g icosahedronGraph) := by
  have hiso := nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five hconn
    her.regular (fun _ _ h ↦ her.card_commonNeighbors_eq h)
  obtain ⟨φ⟩ := hiso
  refine ⟨?_, ⟨φ⟩⟩
  rw [← her.card_eq]
  simpa using Fintype.card_congr φ.toEquiv

/-- A finite simple graph is isomorphic to `SimpleGraph.icosahedronGraph` if and only if it is
connected and `(12, 5, 2)`-edge-regular. -/
theorem nonempty_iso_icosahedronGraph_iff_isEdgeRegularWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    Nonempty (G ≃g icosahedronGraph) ↔ G.Connected ∧ G.IsEdgeRegularWith 12 5 2 := by
  have her_ico : icosahedronGraph.IsEdgeRegularWith 12 5 2 := by
    refine ⟨Fintype.card_fin 12, by decide, isRegularOfDegree_icosahedronGraph, fun x y hxy ↦ ?_⟩
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hxy; decide
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.connected_iff.mpr connected_icosahedronGraph, φ.isEdgeRegularWith_iff.mpr her_ico⟩
  · rintro ⟨hconn, her⟩
    exact (nonempty_iso_icosahedronGraph_of_isEdgeRegularWith hconn her).2

/-- A finite simple graph is isomorphic to `SimpleGraph.icosahedronGraph` if and only if it is
connected, `5`-regular, and every adjacent pair of vertices has `2` common neighbors. -/
theorem nonempty_iso_icosahedronGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    Nonempty (G ≃g icosahedronGraph) ↔
      G.Connected ∧ G.IsRegularOfDegree 5 ∧
        ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2 := by
  constructor
  · intro hiso
    obtain ⟨hconn, her⟩ := nonempty_iso_icosahedronGraph_iff_isEdgeRegularWith.mp hiso
    exact ⟨hconn, her.regular, fun _ _ h ↦ her.card_commonNeighbors_eq h⟩
  · rintro ⟨hconn, hreg, hlam⟩
    exact nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five hconn hreg hlam

end IcosahedronUniqueness

end SimpleGraph
