module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Locally Linear 4-Regular Graphs and the Krausz Triangle Graph

This module develops structural properties of finite locally linear simple graphs and finite
locally linear `4`-regular simple graphs (in particular `(v, 4, 1)`-edge-regular graphs):

1. **Locally linear neighborhood and clique decomposition**: every `(v, k, 1)`-edge-regular
   graph is `SimpleGraph.LocallyLinear` (`locallyLinear_iff_card_commonNeighbors_eq_one`,
   `IsEdgeRegularWith.locallyLinear`), every edge lies in a unique `3`-clique
   (`existsUnique_mem_cliqueFinset_three_of_adj`), distinct `3`-cliques share at most one vertex
   (`card_inter_le_one_of_mem_cliqueFinset_three`), and open neighborhoods induce `1`-regular
   subgraphs (`isRegularOfDegree_induce_neighborSet_one`).
2. **Structure at degree `4` and lower bound `v ≥ 9`**: when `G` is `4`-regular and locally
   linear, every open neighborhood induces `K₂ ⊕g K₂`
   (`nonempty_induce_neighborSet_iso_top_sum_top`), every vertex lies in `2` edge-disjoint
   triangles (`card_cliqueFinset_three_filter_mem_eq_two`), `3 * (G.cliqueFinset 3).card =
   2 * Fintype.card V` (`three_mul_card_cliqueFinset_three_eq`), `3 ∣ v`
   (`three_dvd_card_of_isEdgeRegularWith_four_one`), and `9 ≤ v`
   (`nine_le_card_of_isEdgeRegularWith_four_one`).
3. **Krausz triangle intersection graph**: `SimpleGraph.krauszTriangleGraph G` on the `3`-cliques
   of `G` is `3`-regular (`isRegularOfDegree_krauszTriangleGraph`), triangle-free
   (`cliqueFree_three_krauszTriangleGraph`), satisfies `3 * |V(K)| = 2 * |V(G)|`
   (`three_mul_card_krauszTriangleGraph_eq`), and yields
   `Nonempty (G ≃g G.krauszTriangleGraph.lineGraph)`
   (`nonempty_iso_lineGraph_krauszTriangleGraph`).

All theorems in this module hold under standard Lean axioms.

## Main declarations

- `SimpleGraph.locallyLinear_iff_card_commonNeighbors_eq_one`,
  `SimpleGraph.IsEdgeRegularWith.locallyLinear`,
  `SimpleGraph.existsUnique_mem_cliqueFinset_three_of_adj`,
  `SimpleGraph.card_inter_le_one_of_mem_cliqueFinset_three`
- `SimpleGraph.isRegularOfDegree_induce_neighborSet_one`,
  `SimpleGraph.nonempty_induce_neighborSet_iso_top_sum_top`,
  `SimpleGraph.IsEdgeRegularWith.nonempty_induce_neighborSet_iso_top_sum_top`,
  `SimpleGraph.card_cliqueFinset_three_filter_mem_eq_two`,
  `SimpleGraph.three_mul_card_cliqueFinset_three_eq`,
  `SimpleGraph.three_dvd_card_of_isEdgeRegularWith_four_one`,
  `SimpleGraph.nine_le_card_of_isEdgeRegularWith_four_one`
- `SimpleGraph.krauszTriangleGraph`, `SimpleGraph.krauszTriangleGraph_def`,
  `SimpleGraph.krauszTriangleGraph_adj`, `SimpleGraph.instDecidableRelKrauszTriangleGraphAdj`,
  `SimpleGraph.three_mul_card_krauszTriangleGraph_eq`,
  `SimpleGraph.isRegularOfDegree_krauszTriangleGraph`,
  `SimpleGraph.cliqueFree_three_krauszTriangleGraph`,
  `SimpleGraph.nonempty_iso_lineGraph_krauszTriangleGraph`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 0. Private Helpers -/

private noncomputable def isoOfBijectiveOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj] {k : ℕ}
    (hregH : H.IsRegularOfDegree k) (hregG : G.IsRegularOfDegree k)
    (f : α → β) (hf : Function.Bijective f)
    (hadj : ∀ x y : α, H.Adj x y → G.Adj (f x) (f y)) : H ≃g G := by
  classical
  let e : α ≃ β := Equiv.ofBijective f hf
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

private noncomputable def isoOfInjectiveOfRegular {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} {G : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hregH : H.IsRegularOfDegree k)
    (hregG : G.IsRegularOfDegree k) (f : α → β) (hf : Function.Injective f)
    (hadj : ∀ x y : α, H.Adj x y → G.Adj (f x) (f y)) : H ≃g G :=
  isoOfBijectiveOfRegular hregH hregG f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩) hadj

private lemma exists_third_of_isNClique_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsNClique 3 s) {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ s = {x, y, z} ∧ G.Adj x z ∧ G.Adj y z := by
  have h1 : ((s.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx, hs.card_eq]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hzmem : z ∈ (s.erase x).erase y := hz ▸ Finset.mem_singleton_self z
  have hzy : z ≠ y := (Finset.mem_erase.mp hzmem).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzmem)).1
  have hzs : z ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzmem)
  have heq : s = {x, y, z} := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · by_cases hwx : w = x
      · exact hwx ▸ Finset.mem_insert_self _ _
      · by_cases hwy : w = y
        · exact hwy ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hwmem : w ∈ (s.erase x).erase y :=
            Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩
          rw [hz, Finset.mem_singleton] at hwmem
          exact hwmem ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))
    · rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
        Finset.card_pair hzy.symm, hs.card_eq]
  exact ⟨z, hzx, hzy, heq, hs.isClique hx hzs hzx.symm, hs.isClique hy hzs hzy.symm⟩

/-! ### 1. Locally Linear Graphs, Local Neighborhoods, and the Krausz Triangle Graph -/

/-- A finite simple graph is `SimpleGraph.LocallyLinear` if and only if every adjacent pair of
vertices has exactly one common neighbor. -/
theorem locallyLinear_iff_card_commonNeighbors_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.LocallyLinear ↔ ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 1 := by
  classical
  constructor
  · intro hll x y hxy
    obtain ⟨s, hs, hx, hy⟩ := hll.2 hxy
    obtain ⟨z, hzx, hzy, heq, hxz, hyz⟩ := exists_third_of_isNClique_three hs hx hy hxy.ne
    refine Fintype.card_eq_one_iff.mpr ⟨⟨z, hxz, hyz⟩, fun ⟨w, hxw, hyw⟩ ↦ Subtype.ext ?_⟩
    have hws : G.IsNClique 3 ({x, y, w} : Finset V) :=
      is3Clique_triple_iff.mpr ⟨hxy, hxw, hyw⟩
    have hnt : ((s ∩ ({x, y, w} : Finset V) : Set V)).Nontrivial :=
      ⟨x, ⟨hx, by simp⟩, y, ⟨hy, by simp⟩, hxy.ne⟩
    have hseq : s = {x, y, w} := hll.1.eq hs hws (Set.Nontrivial.not_subsingleton hnt)
    have hwin : w ∈ (s.erase x).erase y :=
      Finset.mem_erase.mpr ⟨hyw.ne.symm,
        Finset.mem_erase.mpr ⟨hxw.ne.symm, hseq ▸ by simp⟩⟩
    have hzmem : z ∈ (s.erase x).erase y :=
      Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, heq ▸ by simp⟩⟩
    have hcard1 : ((s.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.ne.symm, hy⟩),
        Finset.card_erase_of_mem hx, hs.card_eq]
    exact Finset.card_le_one.mp hcard1.le w hwin z hzmem
  · intro hl
    refine ⟨fun s hs t ht hst ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_contra hns
      obtain ⟨x, hx, y, hy, hxy_ne⟩ := Set.not_subsingleton_iff.mp hns
      have hxs : x ∈ s := hx.1; have hxt : x ∈ t := hx.2
      have hys : y ∈ s := hy.1; have hyt : y ∈ t := hy.2
      have hadj : G.Adj x y := hs.isClique hxs hys hxy_ne
      obtain ⟨z₁, -, -, heq₁, hx1, hy1⟩ :=
        exists_third_of_isNClique_three hs hxs hys hxy_ne
      obtain ⟨z₂, -, -, heq₂, hx2, hy2⟩ :=
        exists_third_of_isNClique_three ht hxt hyt hxy_ne
      have hsub : Subsingleton (G.commonNeighbors x y) :=
        Fintype.card_le_one_iff_subsingleton.mp (hl x y hadj).le
      have hz : (⟨z₁, hx1, hy1⟩ : G.commonNeighbors x y) = ⟨z₂, hx2, hy2⟩ :=
        Subsingleton.elim _ _
      have hz' : z₁ = z₂ := congrArg Subtype.val hz
      exact hst (heq₁.trans (hz' ▸ heq₂.symm))
    · obtain ⟨⟨z, hzx, hzy⟩⟩ := Fintype.card_pos_iff.mp (by rw [hl x y hxy]; decide)
      exact ⟨{x, y, z}, is3Clique_triple_iff.mpr ⟨hxy, hzx, hzy⟩, by simp, by simp⟩

/-- Any finite `(v, k, 1)`-edge-regular simple graph is `SimpleGraph.LocallyLinear`. -/
theorem IsEdgeRegularWith.locallyLinear {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v k : ℕ} (her : G.IsEdgeRegularWith v k 1) : G.LocallyLinear :=
  locallyLinear_iff_card_commonNeighbors_eq_one.mpr fun _ _ hxy ↦
    her.card_commonNeighbors_eq hxy

/-- In a locally linear finite simple graph, every edge lies in a unique `3`-clique. -/
theorem existsUnique_mem_cliqueFinset_three_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hll : G.LocallyLinear) {x y : V}
    (hxy : G.Adj x y) :
    ∃! t ∈ G.cliqueFinset 3, x ∈ t ∧ y ∈ t := by
  obtain ⟨t, ht, hx, hy⟩ := hll.2 hxy
  refine ⟨t, ⟨mem_cliqueFinset_iff.mpr ht, hx, hy⟩, fun t' ⟨ht', hx', hy'⟩ ↦ ?_⟩
  have hnt : ((t' ∩ t : Set V)).Nontrivial := ⟨x, ⟨hx', hx⟩, y, ⟨hy', hy⟩, hxy.ne⟩
  exact hll.1.eq (mem_cliqueFinset_iff.mp ht') ht (Set.Nontrivial.not_subsingleton hnt)

/-- In a locally linear finite simple graph, any two distinct `3`-cliques share at most one
vertex. -/
theorem card_inter_le_one_of_mem_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hll : G.LocallyLinear) {t₁ t₂ : Finset V}
    (ht₁ : t₁ ∈ G.cliqueFinset 3) (ht₂ : t₂ ∈ G.cliqueFinset 3) (hne : t₁ ≠ t₂) :
    (t₁ ∩ t₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  have hnt : ((t₁ ∩ t₂ : Set V)).Nontrivial :=
    ⟨a, Finset.mem_inter.mp ha, b, Finset.mem_inter.mp hb, hab⟩
  exact hne (hll.1.eq (mem_cliqueFinset_iff.mp ht₁) (mem_cliqueFinset_iff.mp ht₂)
    (Set.Nontrivial.not_subsingleton hnt))

/-- In a locally linear finite simple graph, the subgraph induced on the open neighborhood of any
vertex `x` is `1`-regular. -/
theorem isRegularOfDegree_induce_neighborSet_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hll : G.LocallyLinear) (x : V) :
    (G.induce (G.neighborSet x)).IsRegularOfDegree 1 := by
  classical
  rintro ⟨y, hy⟩
  have hl := locallyLinear_iff_card_commonNeighbors_eq_one.mp hll x y hy
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr ?_).trans hl
  exact
    ({ toFun := fun ⟨⟨z, hxz⟩, hyz⟩ ↦ ⟨z, hxz, hyz⟩
       invFun := fun ⟨z, hxz, hyz⟩ ↦ ⟨⟨z, hxz⟩, hyz⟩
       left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
       right_inv := fun ⟨_, _, _⟩ ↦ rfl } :
      (G.induce (G.neighborSet x)).neighborSet ⟨y, hy⟩ ≃ G.commonNeighbors x y)

private lemma isRegularOfDegree_top_sum_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree 1 := by
  rintro (i | i) <;> rw [← card_neighborSet_eq_degree, Fintype.card_eq_one_iff]
  · refine ⟨⟨.inl (1 - i), by
        simp only [Fin.isValue, mem_neighborSet, sum_adj, top_adj, ne_eq]
        fin_cases i <;> decide⟩, fun ⟨z, hz⟩ ↦ Subtype.ext ?_⟩
    rcases z with j | j
    · simp only [mem_neighborSet, sum_adj, top_adj] at hz
      fin_cases i <;> fin_cases j <;> simp at hz ⊢
    · simp at hz
  · refine ⟨⟨.inr (1 - i), by
        simp only [Fin.isValue, mem_neighborSet, sum_adj, top_adj, ne_eq]
        fin_cases i <;> decide⟩, fun ⟨z, hz⟩ ↦ Subtype.ext ?_⟩
    rcases z with j | j
    · simp at hz
    · simp only [mem_neighborSet, sum_adj, top_adj] at hz
      fin_cases i <;> fin_cases j <;> simp at hz ⊢

private lemma nonempty_iso_top_sum_top_of_card_four_of_isRegularOfDegree_one {W : Type*}
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 4) (hreg : H.IsRegularOfDegree 1) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  obtain ⟨a₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have ha₀_deg : (H.neighborFinset a₀).card = 1 := by
    rw [card_neighborFinset_eq_degree, hreg a₀]
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp ha₀_deg
  have ha₁_mem : a₁ ∈ H.neighborFinset a₀ := ha₁_eq ▸ Finset.mem_singleton_self a₁
  have hadj_a : H.Adj a₀ a₁ := (H.mem_neighborFinset a₀ a₁).mp ha₁_mem
  have ha_ne : a₀ ≠ a₁ := hadj_a.ne
  have hcompl_card : (Finset.univ \ ({a₀, a₁} : Finset W)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_pair ha_ne]
  obtain ⟨b₀, hb₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {a₀, a₁}).card)
  have hb₀_ne0 : b₀ ≠ a₀ := fun h ↦
    (Finset.mem_sdiff.mp hb₀_mem).2 (h ▸ Finset.mem_insert_self _ _)
  have hb₀_ne1 : b₀ ≠ a₁ := fun h ↦
    (Finset.mem_sdiff.mp hb₀_mem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb₀_deg : (H.neighborFinset b₀).card = 1 := by
    rw [card_neighborFinset_eq_degree, hreg b₀]
  obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hb₀_deg
  have hb₁_mem : b₁ ∈ H.neighborFinset b₀ := hb₁_eq ▸ Finset.mem_singleton_self b₁
  have hadj_b : H.Adj b₀ b₁ := (H.mem_neighborFinset b₀ b₁).mp hb₁_mem
  have hb_ne : b₀ ≠ b₁ := hadj_b.ne
  have hb₁_ne0 : b₁ ≠ a₀ := fun h ↦ by
    have hmem : b₀ ∈ H.neighborFinset a₀ := (H.mem_neighborFinset a₀ b₀).mpr (h ▸ hadj_b.symm)
    rw [ha₁_eq, Finset.mem_singleton] at hmem
    exact hb₀_ne1 hmem
  have hb₁_ne1 : b₁ ≠ a₁ := fun h ↦ by
    have h_a₁_deg : (H.neighborFinset a₁).card = 1 := by
      rw [card_neighborFinset_eq_degree, hreg a₁]
    have hsub : ({a₀, b₀} : Finset W) ⊆ H.neighborFinset a₁ := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (H.mem_neighborFinset _ _).mpr hadj_a.symm
      · rw [Finset.mem_singleton.mp hz']
        exact (H.mem_neighborFinset _ _).mpr (h ▸ hadj_b.symm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hb₀_ne0.symm, h_a₁_deg] at hle
    omega
  let f : Fin 2 ⊕ Fin 2 → W := fun x ↦
    match x with
    | .inl 0 => a₀
    | .inl 1 => a₁
    | .inr 0 => b₀
    | .inr 1 => b₁
  have hf_inj : Function.Injective f := by
    rintro (i | i) (j | j) hij <;> fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
      first | rfl | exact absurd hij ha_ne | exact absurd hij.symm ha_ne |
        exact absurd hij hb_ne | exact absurd hij.symm hb_ne |
        exact absurd hij hb₀_ne0 | exact absurd hij.symm hb₀_ne0 |
        exact absurd hij hb₀_ne1 | exact absurd hij.symm hb₀_ne1 |
        exact absurd hij hb₁_ne0 | exact absurd hij.symm hb₁_ne0 |
        exact absurd hij hb₁_ne1 | exact absurd hij.symm hb₁_ne1
  have hcard_sum : Fintype.card (Fin 2 ⊕ Fin 2) = Fintype.card W := by simp [hcard]
  refine ⟨(isoOfInjectiveOfRegular hcard_sum
    (by convert isRegularOfDegree_top_sum_top_fin_two) hreg f hf_inj ?_).symm⟩
  rintro (i | i) (j | j) hadj <;> fin_cases i <;> fin_cases j <;> simp at hadj
  · exact hadj_a
  · exact hadj_a.symm
  · exact hadj_b
  · exact hadj_b.symm

/-- In any finite locally linear `4`-regular simple graph, the subgraph induced on the open
neighborhood of every vertex is isomorphic to `K₂ ⊕g K₂`. -/
theorem nonempty_induce_neighborSet_iso_top_sum_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) (x : V) :
    Nonempty (G.induce (G.neighborSet x) ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  nonempty_iso_top_sum_top_of_card_four_of_isRegularOfDegree_one
    (by rw [card_neighborSet_eq_degree, hreg x])
    (isRegularOfDegree_induce_neighborSet_one hll x)

/-- In any finite `(v, 4, 1)`-edge-regular simple graph, the subgraph induced on the open
neighborhood of every vertex is isomorphic to `K₂ ⊕g K₂`. -/
theorem IsEdgeRegularWith.nonempty_induce_neighborSet_iso_top_sum_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ} (her : G.IsEdgeRegularWith v 4 1) (x : V) :
    Nonempty (G.induce (G.neighborSet x) ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  SimpleGraph.nonempty_induce_neighborSet_iso_top_sum_top her.regular her.locallyLinear x

/-- In a locally linear `4`-regular finite simple graph, every vertex belongs to exactly two
`3`-cliques. -/
theorem card_cliqueFinset_three_filter_mem_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) (x : V) :
    ((G.cliqueFinset 3).filter (x ∈ ·)).card = 2 := by
  obtain ⟨φ⟩ := nonempty_induce_neighborSet_iso_top_sum_top hreg hll x
  let a₀ := φ.symm (.inl 0)
  let a₁ := φ.symm (.inl 1)
  let b₀ := φ.symm (.inr 0)
  let b₁ := φ.symm (.inr 1)
  have ha_adj : G.Adj a₀.val a₁.val := φ.symm.map_rel_iff.mpr (by simp)
  have hb_adj : G.Adj b₀.val b₁.val := φ.symm.map_rel_iff.mpr (by simp)
  let t₁ : Finset V := {x, a₀.val, a₁.val}
  let t₂ : Finset V := {x, b₀.val, b₁.val}
  have ht₁ : t₁ ∈ G.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨a₀.property, a₁.property, ha_adj⟩)
  have ht₂ : t₂ ∈ G.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨b₀.property, b₁.property, hb_adj⟩)
  have hne : t₁ ≠ t₂ := fun h ↦ by
    have ha₀_mem : a₀.val ∈ t₂ := h ▸ by simp [t₁]
    simp only [t₂, Finset.mem_insert, Finset.mem_singleton] at ha₀_mem
    rcases ha₀_mem with h1 | h1 | h1
    · exact (G.mem_neighborSet _ _).mp a₀.property |>.ne.symm h1
    · have hc := congrArg φ (Subtype.ext h1); simp [a₀, b₀] at hc
    · have hc := congrArg φ (Subtype.ext h1); simp [a₀, b₁] at hc
  have hfilter : (G.cliqueFinset 3).filter (x ∈ ·) = {t₁, t₂} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨ht, hxt⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hcard3 := (mem_cliqueFinset_iff.mp ht).card_eq
      have hpos : 0 < (t.erase x).card := by rw [Finset.card_erase_of_mem hxt, hcard3]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
      have hy_t : y ∈ t := Finset.mem_of_mem_erase hy
      have hadj : G.Adj x y := (mem_cliqueFinset_iff.mp ht).isClique hxt hy_t hy_ne.symm
      let y' : G.neighborSet x := ⟨y, hadj⟩
      have hy_eq : φ.symm (φ y') = y' := φ.symm_apply_apply y'
      rcases hφ : φ y' with i | i <;> fin_cases i
      · left
        have hya : y = a₀.val := congrArg Subtype.val (hφ ▸ hy_eq).symm
        exact (existsUnique_mem_cliqueFinset_three_of_adj hll a₀.property).unique
          ⟨ht, hxt, hya ▸ hy_t⟩ ⟨ht₁, by simp [t₁], by simp [t₁]⟩
      · left
        have hya : y = a₁.val := congrArg Subtype.val (hφ ▸ hy_eq).symm
        exact (existsUnique_mem_cliqueFinset_three_of_adj hll a₁.property).unique
          ⟨ht, hxt, hya ▸ hy_t⟩ ⟨ht₁, by simp [t₁], by simp [t₁]⟩
      · right
        have hyb : y = b₀.val := congrArg Subtype.val (hφ ▸ hy_eq).symm
        exact (existsUnique_mem_cliqueFinset_three_of_adj hll b₀.property).unique
          ⟨ht, hxt, hyb ▸ hy_t⟩ ⟨ht₂, by simp [t₂], by simp [t₂]⟩
      · right
        have hyb : y = b₁.val := congrArg Subtype.val (hφ ▸ hy_eq).symm
        exact (existsUnique_mem_cliqueFinset_three_of_adj hll b₁.property).unique
          ⟨ht, hxt, hyb ▸ hy_t⟩ ⟨ht₂, by simp [t₂], by simp [t₂]⟩
    · rcases h with rfl | rfl
      · exact ⟨ht₁, by simp [t₁]⟩
      · exact ⟨ht₂, by simp [t₂]⟩
  rw [hfilter, Finset.card_pair hne]

/-- Double counting triangles and vertices in any finite locally linear `4`-regular simple graph
yields `3 * (G.cliqueFinset 3).card = 2 * Fintype.card V`. -/
theorem three_mul_card_cliqueFinset_three_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) :
    3 * (G.cliqueFinset 3).card = 2 * Fintype.card V := by
  have h1 : G.edgeFinset.card = 3 * (G.cliqueFinset 3).card := hll.card_edgeFinset
  have h2 : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 4 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ ↦ hreg v), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  omega

/-- For any `(v, 4, 1)`-edge-regular finite simple graph, `3 ∣ v`. -/
theorem three_dvd_card_of_isEdgeRegularWith_four_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ} (her : G.IsEdgeRegularWith v 4 1) :
    3 ∣ v := by
  classical
  have hcnt := three_mul_card_cliqueFinset_three_eq her.regular her.locallyLinear
  rw [her.card_eq] at hcnt
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) ⟨(G.cliqueFinset 3).card, hcnt.symm⟩

/-- Every `(v, 4, 1)`-edge-regular finite simple graph has at least `9` vertices. -/
theorem nine_le_card_of_isEdgeRegularWith_four_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : ℕ} (her : G.IsEdgeRegularWith v 4 1) :
    9 ≤ v := by
  classical
  obtain ⟨x₀⟩ := her.nonempty
  obtain ⟨φ⟩ := her.nonempty_induce_neighborSet_iso_top_sum_top x₀
  let a₀ := φ.symm (.inl 0)
  let a₁ := φ.symm (.inl 1)
  let b₀ := φ.symm (.inr 0)
  let b₁ := φ.symm (.inr 1)
  have ha_adj : G.Adj a₀.val a₁.val := φ.symm.map_rel_iff.mpr (by simp)
  have hna0 : ¬ G.Adj a₀.val b₀.val := fun h ↦ by
    have h' := φ.symm.map_rel_iff.mp h; simp at h'
  have hna1 : ¬ G.Adj a₀.val b₁.val := fun h ↦ by
    have h' := φ.symm.map_rel_iff.mp h; simp at h'
  have h5_subset : ({x₀, a₀.val, a₁.val, b₀.val, b₁.val} : Finset V) ⊆
      insert x₀ (G.neighborFinset x₀) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr a₀.property)
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr a₁.property)
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr b₀.property)
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr b₁.property)
  have h5_card : ({x₀, a₀.val, a₁.val, b₀.val, b₁.val} : Finset V).card = 5 := by
    have hval_ne : ∀ u w : G.neighborSet x₀, φ u ≠ φ w → u.val ≠ w.val :=
      fun _ _ h hw ↦ h (congrArg φ (Subtype.ext hw))
    have hd1 : a₀.val ≠ a₁.val := hval_ne a₀ a₁ (by simp [a₀, a₁])
    have hd2 : a₀.val ≠ b₀.val := hval_ne a₀ b₀ (by simp [a₀, b₀])
    have hd3 : a₀.val ≠ b₁.val := hval_ne a₀ b₁ (by simp [a₀, b₁])
    have hd4 : a₁.val ≠ b₀.val := hval_ne a₁ b₀ (by simp [a₁, b₀])
    have hd5 : a₁.val ≠ b₁.val := hval_ne a₁ b₁ (by simp [a₁, b₁])
    have hd6 : b₀.val ≠ b₁.val := hval_ne b₀ b₁ (by simp [b₀, b₁])
    have heq : ({x₀, a₀.val, a₁.val, b₀.val, b₁.val} : Finset V) =
        insert x₀ (G.neighborFinset x₀) := by
      refine Finset.eq_of_subset_of_card_le h5_subset ?_
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x₀),
        her.card_neighborFinset_eq x₀]
      rw [Finset.card_insert_of_notMem
          (by simp [a₀.property.ne, a₁.property.ne, b₀.property.ne, b₁.property.ne]),
        Finset.card_insert_of_notMem (by simp [hd1, hd2, hd3]),
        Finset.card_insert_of_notMem (by simp [hd4, hd5]), Finset.card_pair hd6]
    rw [heq, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x₀),
      her.card_neighborFinset_eq x₀]
  have htri_a₀ : ((G.cliqueFinset 3).filter (a₀.val ∈ ·)).card = 2 :=
    card_cliqueFinset_three_filter_mem_eq_two her.regular her.locallyLinear a₀.val
  let t₁ : Finset V := {x₀, a₀.val, a₁.val}
  have ht₁_mem : t₁ ∈ (G.cliqueFinset 3).filter (a₀.val ∈ ·) :=
    Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
      (is3Clique_triple_iff.mpr ⟨a₀.property, a₁.property, ha_adj⟩), by simp [t₁]⟩
  have herase_card : (((G.cliqueFinset 3).filter (a₀.val ∈ ·)).erase t₁).card = 1 := by
    rw [Finset.card_erase_of_mem ht₁_mem, htri_a₀]
  obtain ⟨t₂, ht₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (((G.cliqueFinset 3).filter
    (a₀.val ∈ ·)).erase t₁).card)
  have ht₂_ne : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂_er).1
  have ht₂_fil := Finset.mem_of_mem_erase ht₂_er
  have ht₂_cf : t₂ ∈ G.cliqueFinset 3 := (Finset.mem_filter.mp ht₂_fil).1
  have ha₀_t₂ : a₀.val ∈ t₂ := (Finset.mem_filter.mp ht₂_fil).2
  have hcard_t₂ : t₂.card = 3 := (mem_cliqueFinset_iff.mp ht₂_cf).card_eq
  have hx₀_not : x₀ ∉ t₂ := fun hx₀_t₂ ↦ ht₂_ne
    ((existsUnique_mem_cliqueFinset_three_of_adj her.locallyLinear a₀.property).unique
      ⟨ht₂_cf, hx₀_t₂, ha₀_t₂⟩ ⟨(Finset.mem_filter.mp ht₁_mem).1, by simp [t₁], by simp [t₁]⟩)
  have ha₁_not : a₁.val ∉ t₂ := fun ha₁_t₂ ↦ ht₂_ne
    ((existsUnique_mem_cliqueFinset_three_of_adj her.locallyLinear ha_adj).unique
      ⟨ht₂_cf, ha₀_t₂, ha₁_t₂⟩ ⟨(Finset.mem_filter.mp ht₁_mem).1, by simp [t₁], by simp [t₁]⟩)
  have hb₀_not : b₀.val ∉ t₂ := fun hb₀_t₂ ↦
    hna0 ((mem_cliqueFinset_iff.mp ht₂_cf).isClique ha₀_t₂ hb₀_t₂
      (fun h ↦ by have hc := congrArg φ (Subtype.ext h); simp [a₀, b₀] at hc))
  have hb₁_not : b₁.val ∉ t₂ := fun hb₁_t₂ ↦
    hna1 ((mem_cliqueFinset_iff.mp ht₂_cf).isClique ha₀_t₂ hb₁_t₂
      (fun h ↦ by have hc := congrArg φ (Subtype.ext h); simp [a₀, b₁] at hc))
  have h_er_disj : Disjoint ({x₀, a₀.val, a₁.val, b₀.val, b₁.val} : Finset V)
      (t₂.erase a₀.val) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have hz_ne := (Finset.mem_erase.mp hz2).1
    have hz_t₂ := Finset.mem_of_mem_erase hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
    rcases hz1 with rfl | rfl | rfl | rfl | rfl
    exacts [hx₀_not hz_t₂, hz_ne rfl, ha₁_not hz_t₂, hb₀_not hz_t₂, hb₁_not hz_t₂]
  have h7_le : 7 ≤ Fintype.card V := by
    have hcard_er : (t₂.erase a₀.val).card = 2 := by rw [Finset.card_erase_of_mem ha₀_t₂, hcard_t₂]
    calc 7 = ({x₀, a₀.val, a₁.val, b₀.val, b₁.val} : Finset V).card + (t₂.erase a₀.val).card := by
          rw [h5_card, hcard_er]
      _ = ({x₀, a₀.val, a₁.val, b₀.val, b₁.val} ∪ t₂.erase a₀.val).card :=
          (Finset.card_union_of_disjoint h_er_disj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  rw [her.card_eq] at h7_le
  have hdvd : 3 ∣ v := three_dvd_card_of_isEdgeRegularWith_four_one her
  rcases hdvd with ⟨k, rfl⟩
  omega

/-- The **Krausz triangle intersection graph** on the `3`-cliques of a finite simple graph `G`:
two distinct `3`-cliques are adjacent if and only if they share at least one vertex. -/
@[expose] def krauszTriangleGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph {t : Finset V // t ∈ G.cliqueFinset 3} where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ (t₁.val ∩ t₂.val).Nonempty
  symm := ⟨fun t₁ t₂ h ↦ ⟨h.1.symm, Finset.inter_comm t₁.val t₂.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.krauszTriangleGraph`. -/
theorem krauszTriangleGraph_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.krauszTriangleGraph =
      { Adj := fun t₁ t₂ ↦ t₁ ≠ t₂ ∧ (t₁.val ∩ t₂.val).Nonempty
        symm := ⟨fun t₁ t₂ h ↦ ⟨h.1.symm, Finset.inter_comm t₁.val t₂.val ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.krauszTriangleGraph`. -/
@[simp, grind =]
theorem krauszTriangleGraph_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t₁ t₂ : {t : Finset V // t ∈ G.cliqueFinset 3}} :
    G.krauszTriangleGraph.Adj t₁ t₂ ↔ t₁ ≠ t₂ ∧ (t₁.val ∩ t₂.val).Nonempty := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.krauszTriangleGraph`. -/
@[instance_reducible]
instance instDecidableRelKrauszTriangleGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.krauszTriangleGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ krauszTriangleGraph_adj

/-- In a locally linear `4`-regular finite graph, three times the vertex count of
`G.krauszTriangleGraph` equals `2 * Fintype.card V`. -/
theorem three_mul_card_krauszTriangleGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) :
    3 * Fintype.card {t : Finset V // t ∈ G.cliqueFinset 3} = 2 * Fintype.card V := by
  rw [Fintype.card_coe]
  exact three_mul_card_cliqueFinset_three_eq hreg hll

private noncomputable def otherTriangleAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) (t : {t : Finset V // t ∈ G.cliqueFinset 3}) {x : V} (hx : x ∈ t.val) :
    {t' : {t' : Finset V // t' ∈ G.cliqueFinset 3} //
      G.krauszTriangleGraph.Adj t t' ∧ x ∈ t'.val.val} := by
  have hfil := card_cliqueFinset_three_filter_mem_eq_two hreg hll x
  have ht_fil : t.val ∈ (G.cliqueFinset 3).filter (x ∈ ·) := Finset.mem_filter.mpr ⟨t.property, hx⟩
  have h1 : (((G.cliqueFinset 3).filter (x ∈ ·)).erase t.val).card = 1 := by
    rw [Finset.card_erase_of_mem ht_fil, hfil]
  let s' := Classical.choose (Finset.card_eq_one.mp h1)
  have hs'_eq : ((G.cliqueFinset 3).filter (x ∈ ·)).erase t.val = {s'} :=
    Classical.choose_spec (Finset.card_eq_one.mp h1)
  have hs'_mem : s' ∈ ((G.cliqueFinset 3).filter (x ∈ ·)).erase t.val :=
    hs'_eq ▸ Finset.mem_singleton_self s'
  have hs'_ne : s' ≠ t.val := (Finset.mem_erase.mp hs'_mem).1
  have hs'_fil := Finset.mem_of_mem_erase hs'_mem
  have hs'_cf : s' ∈ G.cliqueFinset 3 := (Finset.mem_filter.mp hs'_fil).1
  have hs'_x : x ∈ s' := (Finset.mem_filter.mp hs'_fil).2
  exact ⟨⟨s', hs'_cf⟩, krauszTriangleGraph_adj.mpr ⟨fun h ↦ hs'_ne (congrArg Subtype.val h).symm,
    ⟨x, Finset.mem_inter.mpr ⟨hx, hs'_x⟩⟩⟩, hs'_x⟩

/-- For any locally linear `4`-regular finite simple graph `G`, `G.krauszTriangleGraph` is
`3`-regular. -/
theorem isRegularOfDegree_krauszTriangleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) :
    G.krauszTriangleGraph.IsRegularOfDegree 3 := by
  intro t
  let f : {x : V // x ∈ t.val} → G.krauszTriangleGraph.neighborSet t :=
    fun x ↦ ⟨(otherTriangleAt hreg hll t x.property).val,
        (otherTriangleAt hreg hll t x.property).property.1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have ht'eq : (otherTriangleAt hreg hll t hx).val = (otherTriangleAt hreg hll t hy).val :=
        congrArg Subtype.val hxy
      have hne : t.val ≠ (otherTriangleAt hreg hll t hx).val.val := fun h ↦
        (otherTriangleAt hreg hll t hx).property.1.ne (Subtype.ext h)
      have hle := card_inter_le_one_of_mem_cliqueFinset_three hll t.property
        (otherTriangleAt hreg hll t hx).val.property hne
      have hx_in : x ∈ t.val ∩ (otherTriangleAt hreg hll t hx).val.val :=
        Finset.mem_inter.mpr ⟨hx, (otherTriangleAt hreg hll t hx).property.2⟩
      have hy_in : y ∈ t.val ∩ (otherTriangleAt hreg hll t hx).val.val :=
        Finset.mem_inter.mpr ⟨hy, ht'eq ▸ (otherTriangleAt hreg hll t hy).property.2⟩
      exact Subtype.ext (Finset.card_le_one.mp hle x hx_in y hy_in)
    · rintro ⟨t', ht'⟩
      obtain ⟨hne, x, hx_int⟩ := krauszTriangleGraph_adj.mp ht'
      have hx_t : x ∈ t.val := (Finset.mem_inter.mp hx_int).1
      have hx_t' : x ∈ t'.val := (Finset.mem_inter.mp hx_int).2
      refine ⟨⟨x, hx_t⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hfil := card_cliqueFinset_three_filter_mem_eq_two hreg hll x
      have ht_fil : t.val ∈ (G.cliqueFinset 3).filter (x ∈ ·) :=
          Finset.mem_filter.mpr ⟨t.property, hx_t⟩
      have h1 : (((G.cliqueFinset 3).filter (x ∈ ·)).erase t.val).card = 1 := by
        rw [Finset.card_erase_of_mem ht_fil, hfil]
      have hm1 : (otherTriangleAt hreg hll t hx_t).val.val ∈
          ((G.cliqueFinset 3).filter (x ∈ ·)).erase t.val :=
        Finset.mem_erase.mpr ⟨fun h ↦ (otherTriangleAt hreg hll t hx_t).property.1.ne
            (Subtype.ext h.symm),
          Finset.mem_filter.mpr ⟨(otherTriangleAt hreg hll t hx_t).val.property,
            (otherTriangleAt hreg hll t hx_t).property.2⟩⟩
      have hm2 : t'.val ∈ ((G.cliqueFinset 3).filter (x ∈ ·)).erase t.val :=
        Finset.mem_erase.mpr ⟨fun h ↦ hne
            (Subtype.ext h.symm), Finset.mem_filter.mpr ⟨t'.property, hx_t'⟩⟩
      exact Finset.card_le_one.mp h1.le _ hm1 _ hm2
  rw [← card_neighborSet_eq_degree, ← Fintype.card_of_bijective hf_bij, Fintype.card_coe,
    (mem_cliqueFinset_iff.mp t.property).card_eq]

/-- For any locally linear `4`-regular finite simple graph `G`, `G.krauszTriangleGraph` is
triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_krauszTriangleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) :
    G.krauszTriangleGraph.CliqueFree 3 := by
  intro s hs
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj12 : G.krauszTriangleGraph.Adj t₁ t₂ := hs.isClique (by simp) (by simp) h12
  have hadj13 : G.krauszTriangleGraph.Adj t₁ t₃ := hs.isClique (by simp) (by simp) h13
  have hadj23 : G.krauszTriangleGraph.Adj t₂ t₃ := hs.isClique (by simp) (by simp) h23
  obtain ⟨c, hc⟩ := (krauszTriangleGraph_adj.mp hadj12).2
  obtain ⟨b, hb⟩ := (krauszTriangleGraph_adj.mp hadj13).2
  obtain ⟨a, ha⟩ := (krauszTriangleGraph_adj.mp hadj23).2
  have hc1 : c ∈ t₁.val := (Finset.mem_inter.mp hc).1
  have hc2 : c ∈ t₂.val := (Finset.mem_inter.mp hc).2
  have hb1 : b ∈ t₁.val := (Finset.mem_inter.mp hb).1
  have hb3 : b ∈ t₃.val := (Finset.mem_inter.mp hb).2
  have ha2 : a ∈ t₂.val := (Finset.mem_inter.mp ha).1
  have ha3 : a ∈ t₃.val := (Finset.mem_inter.mp ha).2
  have hno_triple : ∀ v : V, ¬ (v ∈ t₁.val ∧ v ∈ t₂.val ∧ v ∈ t₃.val) := by
    rintro v ⟨hv1, hv2, hv3⟩
    have hfil := card_cliqueFinset_three_filter_mem_eq_two hreg hll v
    have hsub : ({t₁.val, t₂.val, t₃.val} : Finset (Finset V)) ⊆
        (G.cliqueFinset 3).filter (v ∈ ·) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [Finset.mem_filter.mpr ⟨t₁.property, hv1⟩, Finset.mem_filter.mpr ⟨t₂.property, hv2⟩,
        Finset.mem_filter.mpr ⟨t₃.property, hv3⟩]
    have hle := Finset.card_le_card hsub
    have hn12 : t₁.val ≠ t₂.val := fun h ↦ h12 (Subtype.ext h)
    have hn13 : t₁.val ≠ t₃.val := fun h ↦ h13 (Subtype.ext h)
    have hn23 : t₂.val ≠ t₃.val := fun h ↦ h23 (Subtype.ext h)
    rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]), Finset.card_pair hn23, hfil] at hle
    omega
  have hab : a ≠ b := fun h ↦ hno_triple b ⟨hb1, h ▸ ha2, hb3⟩
  have hac : a ≠ c := fun h ↦ hno_triple c ⟨hc1, hc2, h ▸ ha3⟩
  have hbc : b ≠ c := fun h ↦ hno_triple c ⟨hc1, hc2, h ▸ hb3⟩
  have hadj_bc : G.Adj b c := (mem_cliqueFinset_iff.mp t₁.property).isClique hb1 hc1 hbc
  have hadj_ac : G.Adj a c := (mem_cliqueFinset_iff.mp t₂.property).isClique ha2 hc2 hac
  have hadj_ab : G.Adj a b := (mem_cliqueFinset_iff.mp t₃.property).isClique ha3 hb3 hab
  have ht₄ : ({a, b, c} : Finset V) ∈ G.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hadj_ab, hadj_ac, hadj_bc⟩)
  have hne41 : ({a, b, c} : Finset V) ≠ t₁.val := fun h ↦
    hno_triple a ⟨h ▸ by simp, ha2, ha3⟩
  have hle1 : (({a, b, c} : Finset V) ∩ t₁.val).card ≤ 1 :=
    card_inter_le_one_of_mem_cliqueFinset_three hll ht₄ t₁.property hne41
  have hsub2 : ({b, c} : Finset V) ⊆ {a, b, c} ∩ t₁.val := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_inter.mpr ⟨by simp, hb1⟩
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_inter.mpr ⟨by simp, hc1⟩
  have hle2 := (Finset.card_le_card hsub2).trans hle1
  rw [Finset.card_pair hbc] at hle2
  omega

/-- Every locally linear `4`-regular finite simple graph `G` is isomorphic to the line graph
`(G.krauszTriangleGraph).lineGraph`. -/
theorem nonempty_iso_lineGraph_krauszTriangleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hll : G.LocallyLinear) :
    Nonempty (G ≃g G.krauszTriangleGraph.lineGraph) := by
  let H := G.krauszTriangleGraph
  let V_H := {t : Finset V // t ∈ G.cliqueFinset 3}
  have hex_pair : ∀ x : V, ∃ p : V_H × V_H,
      p.1 ≠ p.2 ∧ ∀ t : V_H, x ∈ t.val ↔ t = p.1 ∨ t = p.2 := fun x ↦ by
    have hcard2 := card_cliqueFinset_three_filter_mem_eq_two hreg hll x
    obtain ⟨s₁, s₂, hs12, hfil⟩ := Finset.card_eq_two.mp hcard2
    have hs₁_cf : s₁ ∈ G.cliqueFinset 3 :=
      (Finset.mem_filter.mp (hfil ▸ Finset.mem_insert_self s₁ {s₂})).1
    have hs₂_cf : s₂ ∈ G.cliqueFinset 3 :=
      (Finset.mem_filter.mp (hfil ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂))).1
    refine ⟨(⟨s₁, hs₁_cf⟩, ⟨s₂, hs₂_cf⟩), fun h ↦ hs12 (congrArg Subtype.val h), fun t ↦ ?_⟩
    have hm : x ∈ t.val ↔ t.val ∈ (G.cliqueFinset 3).filter (x ∈ ·) := by
      simp [t.property]
    rw [hm, hfil, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Subtype.ext h1)) (fun h2 ↦ Or.inr (Subtype.ext h2)),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
        (fun h2 ↦ Or.inr (congrArg Subtype.val h2))⟩
  choose pair hpair_ne hpair_mem using hex_pair
  let f : V → H.edgeSet := fun x ↦
    ⟨s((pair x).1, (pair x).2), H.mem_edgeSet.mpr <| krauszTriangleGraph_adj.mpr
      ⟨hpair_ne x, ⟨x, Finset.mem_inter.mpr
        ⟨(hpair_mem x (pair x).1).mpr (.inl rfl), (hpair_mem x (pair x).2).mpr (.inr rfl)⟩⟩⟩⟩
  have hf_mem : ∀ (x : V) (t : V_H), t ∈ (f x : Sym2 V_H) ↔ x ∈ t.val := fun x t ↦ by
    simp [f, hpair_mem x t]
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have ht1 : x ∈ (pair x).1.val ∧ y ∈ (pair x).1.val :=
      ⟨(hf_mem x _).mp (by simp [f]), (hf_mem y _).mp (hxy ▸ by simp [f])⟩
    have ht2 : x ∈ (pair x).2.val ∧ y ∈ (pair x).2.val :=
      ⟨(hf_mem x _).mp (by simp [f]), (hf_mem y _).mp (hxy ▸ by simp [f])⟩
    have hle := card_inter_le_one_of_mem_cliqueFinset_three hll (pair x).1.property
        (pair x).2.property
      (fun h ↦ hpair_ne x (Subtype.ext h))
    exact Finset.card_le_one.mp hle x (Finset.mem_inter.mpr ⟨ht1.1, ht2.1⟩) y
      (Finset.mem_inter.mpr ⟨ht1.2, ht2.2⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ t₁ t₂ =>
    obtain ⟨hne, x, hx_int⟩ := krauszTriangleGraph_adj.mp (H.mem_edgeSet.mp he)
    have ht1 : t₁ ∈ (f x : Sym2 V_H) := (hf_mem x t₁).mpr (Finset.mem_inter.mp hx_int).1
    have ht2 : t₂ ∈ (f x : Sym2 V_H) := (hf_mem x t₂).mpr (Finset.mem_inter.mp hx_int).2
    refine ⟨x, Subtype.ext ?_⟩
    simp only [f] at ht1 ht2 ⊢
    rw [Sym2.mem_iff] at ht1 ht2
    rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  let e : V ≃ H.edgeSet := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨RelIso.mk e fun {x y} ↦ ?_⟩
  change H.lineGraph.Adj (f x) (f y) ↔ G.Adj x y
  rw [lineGraph_adj_iff_exists, hf_inj.ne_iff]
  constructor
  · rintro ⟨hne, t, hxt, hyt⟩
    exact (mem_cliqueFinset_iff.mp t.property).isClique ((hf_mem x t).mp hxt)
        ((hf_mem y t).mp hyt) hne
  · intro hxy
    obtain ⟨t, ⟨ht_cf, hxt, hyt⟩, -⟩ := existsUnique_mem_cliqueFinset_three_of_adj hll hxy
    exact ⟨hxy.ne, ⟨t, ht_cf⟩, (hf_mem x ⟨t, ht_cf⟩).mpr hxt, (hf_mem y ⟨t, ht_cf⟩).mpr hyt⟩

end SimpleGraph
