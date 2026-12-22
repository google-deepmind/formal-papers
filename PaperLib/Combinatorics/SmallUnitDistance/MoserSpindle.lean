module

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike

/-!
# Moser's Spindle and the Hadwiger–Nelson Chromatic Lower Bound

This module formalizes Moser's 7-vertex, 11-edge spindle graph (`SimpleGraph.moserSpindle`),
establishes its combinatorial invariants and explicit strict planar unit-distance realization, and
deduces the Moser–Hadwiger–Nelson chromatic lower bound `4 ≤ χ(unitDistGraph E)` for every real
inner product space of cardinal dimension at least `2` (covering all Euclidean spaces
`EuclideanSpace ℝ (Fin m)` with `m ≥ 2` as well as all infinite-dimensional real inner product
spaces):

1. **Moser's spindle (`SimpleGraph.moserSpindle`)**: the simple graph on `Fin 7` formed by two
   shared-apex unit diamonds `{0, 1, 2, 3}` and `{0, 4, 5, 6}` joined by the bridge edge `{3, 6}`,
   equipped with its explicit symmetric irreflexive adjacency predicate and decidable adjacency
   instance (`SimpleGraph.instDecidableRelMoserSpindle`).
2. **Combinatorial invariants**: exact edge count `11` (`SimpleGraph.card_edgeFinset_moserSpindle`,
   `SimpleGraph.natCard_edgeSet_moserSpindle`), maximum degree `4`
   (`SimpleGraph.degree_moserSpindle_le_four`), forbidden subgraphs
   (`SimpleGraph.cliqueFree_four_moserSpindle`,
   `SimpleGraph.completeBipartiteGraph_two_three_free_moserSpindle`,
   `SimpleGraph.fiveWheelLikeFree_two_one_moserSpindle`), independence number `2`
   (`SimpleGraph.isIndepSet_moserSpindle_zero_three`,
   `SimpleGraph.IsIndepSet.ncard_le_two_moserSpindle`,
   `SimpleGraph.indepSetFree_three_moserSpindle`, `SimpleGraph.indepNum_moserSpindle`), and
   chromatic number `4` (`SimpleGraph.coloring_moserSpindle_eq_of_card_le_three`,
   `SimpleGraph.not_colorable_three_moserSpindle`, `SimpleGraph.moserSpindleColoringFour`,
   `SimpleGraph.colorable_four_moserSpindle`, `SimpleGraph.chromaticNumber_moserSpindle`).
3. **Strict planar unit-distance realization**: the orthogonal rotation `SimpleGraph.moserRotation`
   with `cos θ = 5 / 6` and `sin θ = √11 / 6`, the unrotated unit diamond
   `SimpleGraph.moserDiamondPoint`, the 7-point configuration `SimpleGraph.moserSpindlePoint`,
   its injectivity (`SimpleGraph.moserSpindlePoint_injective`), the exact unit-distance adjacency
   equivalence (`SimpleGraph.moserSpindle_adj_iff_dist_eq_one`), the bundled strict planar
   embedding (`SimpleGraph.moserSpindleStrictEmbeddingPlane`), and strict realizability in any
   2-dimensional real inner product space
   (`SimpleGraph.isStrictUnitDistRealizable_moserSpindle_of_rank_eq_two`).
4. **Moser–Hadwiger–Nelson chromatic lower bound**: isometric embedding of `ℝ²` into any real inner
   product space with `2 ≤ Module.rank ℝ E`
   (`SimpleGraph.exists_linearIsometry_plane_of_two_le_rank`), strict realizability of Moser's
   spindle (`SimpleGraph.isStrictUnitDistRealizable_moserSpindle_of_two_le_rank`), failure of
   3-colorability (`SimpleGraph.not_colorable_three_unitDistGraph_of_two_le_rank`), the lower bound
   `4 ≤ (unitDistGraph E).chromaticNumber`
   (`SimpleGraph.four_le_chromaticNumber_unitDistGraph_of_two_le_rank`), monochromatic unit-distance
   pairs under ≤ 3 colors (`SimpleGraph.exists_monochromatic_unit_dist_of_card_le_three`), concrete
   planar/Euclidean specializations, and the dimensional chromatic jump between `ℝ¹` and `ℝ²`
   (`SimpleGraph.chromaticNumber_unitDistGraph_dim_one_lt_dim_two`).

## Main declarations

- `SimpleGraph.moserSpindle`, `SimpleGraph.instDecidableRelMoserSpindle`
- `SimpleGraph.card_edgeFinset_moserSpindle`, `SimpleGraph.natCard_edgeSet_moserSpindle`,
  `SimpleGraph.degree_moserSpindle_le_four`
- `SimpleGraph.cliqueFree_four_moserSpindle`,
  `SimpleGraph.completeBipartiteGraph_two_three_free_moserSpindle`,
  `SimpleGraph.fiveWheelLikeFree_two_one_moserSpindle`
- `SimpleGraph.isIndepSet_moserSpindle_zero_three`,
  `SimpleGraph.IsIndepSet.ncard_le_two_moserSpindle`,
  `SimpleGraph.indepSetFree_three_moserSpindle`, `SimpleGraph.indepNum_moserSpindle`
- `SimpleGraph.coloring_moserSpindle_eq_of_card_le_three`,
  `SimpleGraph.coloring_moserSpindle_fin_three_eq`,
  `SimpleGraph.not_colorable_three_moserSpindle`, `SimpleGraph.moserSpindleColoringFour`,
  `SimpleGraph.colorable_four_moserSpindle`, `SimpleGraph.chromaticNumber_moserSpindle`
- `SimpleGraph.moserRotation`, `SimpleGraph.moserDiamondPoint`, `SimpleGraph.moserSpindlePoint`,
  `SimpleGraph.moserSpindlePoint_injective`, `SimpleGraph.moserSpindle_adj_iff_dist_eq_one`,
  `SimpleGraph.moserSpindleStrictEmbeddingPlane`,
  `SimpleGraph.isStrictUnitDistRealizable_moserSpindle_plane`,
  `SimpleGraph.isUnitDistRealizable_moserSpindle_plane`,
  `SimpleGraph.isStrictUnitDistRealizable_moserSpindle_of_rank_eq_two`
- `SimpleGraph.exists_linearIsometry_plane_of_two_le_rank`,
  `SimpleGraph.isStrictUnitDistRealizable_moserSpindle_of_two_le_rank`,
  `SimpleGraph.not_colorable_three_unitDistGraph_of_two_le_rank`,
  `SimpleGraph.four_le_chromaticNumber_unitDistGraph_of_two_le_rank`,
  `SimpleGraph.exists_monochromatic_unit_dist_of_card_le_three`
- `SimpleGraph.not_colorable_three_unitDistGraph_plane`,
  `SimpleGraph.four_le_chromaticNumber_unitDistGraph_plane`,
  `SimpleGraph.four_le_chromaticNumber_unitDistGraph_euclidean`,
  `SimpleGraph.chromaticNumber_unitDistGraph_euclidean_one`,
  `SimpleGraph.chromaticNumber_unitDistGraph_dim_one_lt_dim_two`

## Source correspondence

- `subsec:sud-moser-spindle`: Moser's spindle, its combinatorial and geometric properties, and the
  Hadwiger–Nelson chromatic lower bound.
- `def:sud-moser-spindle`: `SimpleGraph.moserSpindle`, `SimpleGraph.moserSpindle_def`,
  `SimpleGraph.moserSpindle_adj`, `SimpleGraph.instDecidableRelMoserSpindle`.
- `thm:sud-moser-spindle-properties`: `SimpleGraph.card_edgeFinset_moserSpindle`,
  `SimpleGraph.natCard_edgeSet_moserSpindle`, `SimpleGraph.degree_moserSpindle_le_four`,
  `SimpleGraph.cliqueFree_four_moserSpindle`,
  `SimpleGraph.completeBipartiteGraph_two_three_free_moserSpindle`,
  `SimpleGraph.fiveWheelLikeFree_two_one_moserSpindle`,
  `SimpleGraph.isIndepSet_moserSpindle_zero_three`,
  `SimpleGraph.IsIndepSet.ncard_le_two_moserSpindle`,
  `SimpleGraph.indepSetFree_three_moserSpindle`, `SimpleGraph.indepNum_moserSpindle`,
  `SimpleGraph.coloring_moserSpindle_eq_of_card_le_three`,
  `SimpleGraph.coloring_moserSpindle_fin_three_eq`,
  `SimpleGraph.not_colorable_three_moserSpindle`, `SimpleGraph.moserSpindleColoringFour`,
  `SimpleGraph.moserSpindleColoringFour_def`, `SimpleGraph.moserSpindleColoringFour_apply`,
  `SimpleGraph.colorable_four_moserSpindle`, `SimpleGraph.chromaticNumber_moserSpindle`,
  `SimpleGraph.moserRotation`, `SimpleGraph.moserRotation_def`, `SimpleGraph.moserRotation_apply`,
  `SimpleGraph.moserRotation_symm_apply`, `SimpleGraph.moserDiamondPoint`,
  `SimpleGraph.moserDiamondPoint_def`, `SimpleGraph.moserDiamondPoint_zero`,
  `SimpleGraph.moserDiamondPoint_one`, `SimpleGraph.moserDiamondPoint_two`,
  `SimpleGraph.moserDiamondPoint_three`, `SimpleGraph.moserSpindlePoint`,
  `SimpleGraph.moserSpindlePoint_def`, `SimpleGraph.moserSpindlePoint_zero`,
  `SimpleGraph.moserSpindlePoint_one`, `SimpleGraph.moserSpindlePoint_two`,
  `SimpleGraph.moserSpindlePoint_three`, `SimpleGraph.moserSpindlePoint_four`,
  `SimpleGraph.moserSpindlePoint_five`, `SimpleGraph.moserSpindlePoint_six`,
  `SimpleGraph.moserSpindlePoint_injective`, `SimpleGraph.moserSpindle_adj_iff_dist_eq_one`,
  `SimpleGraph.moserSpindleStrictEmbeddingPlane`,
  `SimpleGraph.moserSpindleStrictEmbeddingPlane_def`,
  `SimpleGraph.moserSpindleStrictEmbeddingPlane_p_apply`,
  `SimpleGraph.isStrictUnitDistRealizable_moserSpindle_plane`,
  `SimpleGraph.isUnitDistRealizable_moserSpindle_plane`,
  `SimpleGraph.isStrictUnitDistRealizable_moserSpindle_of_rank_eq_two`.
- `cor:sud-hadwiger-nelson-four`: `SimpleGraph.exists_linearIsometry_plane_of_two_le_rank`,
  `SimpleGraph.isStrictUnitDistRealizable_moserSpindle_of_two_le_rank`,
  `SimpleGraph.not_colorable_three_unitDistGraph_of_two_le_rank`,
  `SimpleGraph.four_le_chromaticNumber_unitDistGraph_of_two_le_rank`,
  `SimpleGraph.exists_monochromatic_unit_dist_of_card_le_three`,
  `SimpleGraph.not_colorable_three_unitDistGraph_plane`,
  `SimpleGraph.four_le_chromaticNumber_unitDistGraph_plane`,
  `SimpleGraph.four_le_chromaticNumber_unitDistGraph_euclidean`,
  `SimpleGraph.chromaticNumber_unitDistGraph_euclidean_one`,
  `SimpleGraph.chromaticNumber_unitDistGraph_dim_one_lt_dim_two`.

## References

* Katherine Eng, Timothy Harris, Mike Krebs, Mason Meeks, Claudia Maria Schmidt, *Four plane
  unit vectors generate a $3$-colorable graph*, arXiv:2511.10813 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Definition of Moser's spindle -/

section Definition

/-- Moser's spindle `M_7`: the 7-vertex, 11-edge simple graph on `Fin 7` formed by two diamond
subgraphs `{0, 1, 2, 3}` and `{0, 4, 5, 6}` sharing apex `0` and joined by the bridge edge
`{3, 6}` between their opposite tips. -/
def moserSpindle : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(4, 5) ∨
      s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(3, 6)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless.irrefl u := by revert u; decide

/-- Definitional expansion of `SimpleGraph.moserSpindle`. -/
theorem moserSpindle_def :
    moserSpindle = SimpleGraph.mk
      (fun u v : Fin 7 ↦
        s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
          s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(4, 5) ∨
          s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(3, 6))
      ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
      ⟨fun u ↦ by revert u; decide⟩ := rfl

/-- Adjacency in `moserSpindle` holds iff the unordered pair `s(u, v)` is one of the 11 spindle
edges. -/
@[simp, grind =]
theorem moserSpindle_adj {u v : Fin 7} :
    moserSpindle.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
        s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(4, 5) ∨
        s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(3, 6) := Iff.rfl

/-- Canonical decidable adjacency instance on `SimpleGraph.moserSpindle`. -/
instance instDecidableRelMoserSpindle : DecidableRel moserSpindle.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 3) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(4, 5) ∨
      s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(3, 6)))

end Definition

/-! ### Combinatorial invariants of Moser's spindle -/

section CombinatorialInvariants

/-- Moser's spindle has `11` edges in `edgeFinset`. -/
theorem card_edgeFinset_moserSpindle : moserSpindle.edgeFinset.card = 11 := by decide

/-- Moser's spindle has `11` edges in `edgeSet`. -/
theorem natCard_edgeSet_moserSpindle : Nat.card moserSpindle.edgeSet = 11 := by
  rw [Nat.card_eq_fintype_card, moserSpindle.card_edgeSet, card_edgeFinset_moserSpindle]

/-- Every vertex of Moser's spindle has degree at most `4` (attained uniquely at the shared apex
`0`, while vertices `1..6` have degree `3`). -/
theorem degree_moserSpindle_le_four (v : Fin 7) : moserSpindle.degree v ≤ 4 := by
  revert v; decide

/-- Moser's spindle is `K_4`-free (`CliqueFree 4`). -/
theorem cliqueFree_four_moserSpindle : moserSpindle.CliqueFree 4 := by
  have h : (moserSpindle.cliqueFinset 4).card = 0 := by decide
  rw [Finset.card_eq_zero] at h
  intro s hs
  exact Finset.notMem_empty s (h ▸ moserSpindle.mem_cliqueFinset_iff.mpr hs)

/-- Moser's spindle is `K_{2, 3}`-free: no two distinct vertices share three common neighbors. -/
theorem completeBipartiteGraph_two_three_free_moserSpindle :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free moserSpindle := by
  rintro ⟨⟨f, hf⟩⟩
  have hcheck : ∀ u v : Fin 7, u ≠ v →
      ((Finset.univ : Finset (Fin 7)).filter fun w ↦
        moserSpindle.Adj u w ∧ moserSpindle.Adj v w).card ≤ 2 := by decide
  have hne : f (Sum.inl 0) ≠ f (Sum.inl 1) := fun h ↦ absurd (hf h) (by decide)
  let g : Fin 3 ↪ Fin 7 :=
    ⟨fun j ↦ f (Sum.inr j), fun i j hij ↦ Sum.inr_injective (hf hij)⟩
  have h3 : 3 ≤ ((Finset.univ : Finset (Fin 7)).filter fun w ↦
      moserSpindle.Adj (f (Sum.inl 0)) w ∧ moserSpindle.Adj (f (Sum.inl 1)) w).card := by
    calc 3 = (Finset.univ.map g).card := by simp
      _ ≤ _ := Finset.card_le_card fun w hw ↦ by
        rcases Finset.mem_map.mp hw with ⟨j, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          f.map_rel (by simp), f.map_rel (by simp)⟩
  exact absurd (h3.trans (hcheck _ _ hne)) (by decide)

/-- Moser's spindle contains no 5-spoked wheel (`FiveWheelLikeFree 2 1`), since any hub vertex of
`W_5` would require degree at least `5`, whereas every vertex of `moserSpindle` has degree at most
`4`. -/
theorem fiveWheelLikeFree_two_one_moserSpindle : moserSpindle.FiveWheelLikeFree 2 1 := by
  intro v w₁ w₂ s t hw
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hw.card_inter
  have hcs : c ∈ s := (Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)).1
  have hct : c ∈ t := (Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)).2
  let W : Finset (Fin 7) := {v} ∪ ({w₁} ∪ ({w₂} ∪ (s ∪ t)))
  have hWcard : W.card = 6 := by
    have h := hw.card_left
    have h' := hw.card_right
    have hi := hw.card_inter
    have hv1 := hw.isPathGraph3Compl.ne_fst
    have hv2 := hw.isPathGraph3Compl.ne_snd
    have h12 := hw.isPathGraph3Compl.fst_ne_snd
    have h1 := hw.notMem_left
    have h2 := hw.notMem_right
    have h3 := hw.fst_notMem
    have h4 := hw.snd_notMem
    have h5 := hw.fst_notMem_right
    have h6 := hw.snd_notMem_left
    grind
  have hsub : W.erase c ⊆ moserSpindle.neighborFinset c := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxW⟩
    rw [mem_neighborFinset]
    simp only [W, Finset.mem_union, Finset.mem_singleton] at hxW
    rcases hxW with rfl | rfl | rfl | hxs | hxt
    · exact hw.isNClique_left.isClique (Finset.mem_insert_of_mem hcs)
        (Finset.mem_insert_self _ _) hne.symm
    · exact hw.isNClique_fst_left.isClique (Finset.mem_insert_of_mem hcs)
        (Finset.mem_insert_self _ _) hne.symm
    · exact hw.isNClique_snd_right.isClique (Finset.mem_insert_of_mem hct)
        (Finset.mem_insert_self _ _) hne.symm
    · exact hw.isNClique_left.isClique (Finset.mem_insert_of_mem hcs)
        (Finset.mem_insert_of_mem hxs) hne.symm
    · exact hw.isNClique_right.isClique (Finset.mem_insert_of_mem hct)
        (Finset.mem_insert_of_mem hxt) hne.symm
  have hcW : c ∈ W := by simp [W, hcs]
  have hcard5 : 5 ≤ moserSpindle.degree c := by
    rw [← card_neighborFinset_eq_degree]
    have heq : (W.erase c).card = 5 := by rw [Finset.card_erase_of_mem hcW, hWcard]
    exact heq ▸ Finset.card_le_card hsub
  exact absurd (hcard5.trans (degree_moserSpindle_le_four c)) (by decide)

/-- The opposite-apex pair `{0, 3}` of the first diamond is an independent set in Moser's
spindle. -/
theorem isIndepSet_moserSpindle_zero_three :
    moserSpindle.IsIndepSet ({0, 3} : Set (Fin 7)) := by
  have h : moserSpindle.IsIndepSet ({0, 3} : Finset (Fin 7)) := by decide
  simpa using h

/-- Moser's spindle has no independent set of size `3` (`IndepSetFree 3`). -/
theorem indepSetFree_three_moserSpindle : moserSpindle.IndepSetFree 3 := by
  have h : (moserSpindle.indepSetFinset 3).card = 0 := by decide
  rw [Finset.card_eq_zero] at h
  intro s hs
  exact Finset.notMem_empty s (h ▸ moserSpindle.mem_indepSetFinset_iff.mpr hs)

/-- Every independent set in Moser's spindle has cardinality at most `2`. -/
theorem IsIndepSet.ncard_le_two_moserSpindle {s : Set (Fin 7)}
    (hs : moserSpindle.IsIndepSet s) : s.ncard ≤ 2 := by
  classical
  by_contra! hlt
  have hcard : 3 ≤ s.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hcard
  have hu_sub : (u : Set (Fin 7)) ⊆ s := fun _ hx ↦ Set.mem_toFinset.mp (hus hx)
  exact indepSetFree_three_moserSpindle u ⟨hs.mono hu_sub, hucard⟩

/-- The independence number of Moser's spindle is `2`. -/
theorem indepNum_moserSpindle : moserSpindle.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := moserSpindle.exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← Set.ncard_coe_finset]
    exact IsIndepSet.ncard_le_two_moserSpindle hs.isIndepSet
  · have h : moserSpindle.IsIndepSet ({0, 3} : Finset (Fin 7)) := by decide
    have hcard : ({0, 3} : Finset (Fin 7)).card = 2 := by decide
    exact hcard ▸ h.card_le_indepNum

/-- Diamond forced-equality lemma on Moser's spindle: in any proper coloring of `moserSpindle`
using at most `3` colors, the two diamond subgraphs `{0, 1, 2, 3}` and `{0, 4, 5, 6}` force both
opposite tips `3` and `6` to receive the same color as the shared apex `0`. -/
theorem coloring_moserSpindle_eq_of_card_le_three {α : Type*} [Fintype α]
    (hα : Fintype.card α ≤ 3) (c : moserSpindle.Coloring α) :
    c 3 = c 0 ∧ c 6 = c 0 := by
  have hdiamond : ∀ u v w : Fin 7,
      moserSpindle.Adj 0 u → moserSpindle.Adj 0 v → moserSpindle.Adj u v →
      moserSpindle.Adj u w → moserSpindle.Adj v w → c w = c 0 := by
    intro u v w h0u h0v huv huw hvw
    by_contra hw0
    have h0u' : c 0 ≠ c u := c.valid h0u
    have h0v' : c 0 ≠ c v := c.valid h0v
    have huv' : c u ≠ c v := c.valid huv
    have huw' : c u ≠ c w := c.valid huw
    have hvw' : c v ≠ c w := c.valid hvw
    let g : Fin 4 ↪ α := ⟨![c 0, c u, c v, c w], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
    have hle : 4 ≤ Fintype.card α := by
      simpa using Fintype.card_le_of_embedding g
    omega
  exact ⟨hdiamond 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    hdiamond 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Specialization of the diamond forced-equality lemma to `Fin 3`-colorings of `moserSpindle`
(vacuously true because no such coloring exists). -/
theorem coloring_moserSpindle_fin_three_eq (c : moserSpindle.Coloring (Fin 3)) :
    c 3 = c 0 ∧ c 6 = c 0 :=
  coloring_moserSpindle_eq_of_card_le_three (by simp) c

/-- Moser's spindle is not `3`-colorable: any `3`-coloring forces `c 3 = c 0 = c 6`,
contradicting properness across the bridge edge `{3, 6}`. -/
theorem not_colorable_three_moserSpindle : ¬ moserSpindle.Colorable 3 := by
  rintro ⟨c⟩
  have h := coloring_moserSpindle_fin_three_eq c
  exact c.valid (by decide : moserSpindle.Adj 3 6) (h.1.trans h.2.symm)

/-- Explicit proper `4`-coloring `![0, 1, 2, 0, 1, 2, 3]` of Moser's spindle. -/
def moserSpindleColoringFour : moserSpindle.Coloring (Fin 4) :=
  Coloring.mk ![0, 1, 2, 0, 1, 2, 3] (by
    intro u v hadj
    revert u v hadj
    decide)

/-- Definitional expansion of `SimpleGraph.moserSpindleColoringFour`. -/
theorem moserSpindleColoringFour_def :
    moserSpindleColoringFour = Coloring.mk ![0, 1, 2, 0, 1, 2, 3] (by
      intro u v hadj
      revert u v hadj
      decide) := rfl

/-- Vertex evaluation of the explicit `4`-coloring `SimpleGraph.moserSpindleColoringFour`. -/
@[simp, grind =]
theorem moserSpindleColoringFour_apply (v : Fin 7) :
    moserSpindleColoringFour v = (![0, 1, 2, 0, 1, 2, 3] : Fin 7 → Fin 4) v := rfl

/-- Moser's spindle is `4`-colorable. -/
theorem colorable_four_moserSpindle : moserSpindle.Colorable 4 :=
  ⟨moserSpindleColoringFour⟩

/-- The chromatic number of Moser's spindle is `4`. -/
theorem chromaticNumber_moserSpindle : moserSpindle.chromaticNumber = 4 := by
  have heq : (4 : ℕ∞) = (3 : ℕ) + 1 := rfl
  rw [heq, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_four_moserSpindle, not_colorable_three_moserSpindle⟩

end CombinatorialInvariants

/-! ### Strict planar unit-distance realization of Moser's spindle -/

section PlanarRealization

/-- Orthogonal planar rotation of `EuclideanSpace ℝ (Fin 2)` by the angle `θ` with
`cos θ = 5 / 6` and `sin θ = √11 / 6` (`(5/6)² + (√11/6)² = 1`), mapping the vertical unit diamond
tip `(0, √3)` to `(-√33 / 6, 5√3 / 6)` at unit distance from `(0, √3)`. -/
noncomputable def moserRotation :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun v ↦
        WithLp.toLp 2 ![5 / 6 * v 0 - Real.sqrt 11 / 6 * v 1,
          Real.sqrt 11 / 6 * v 0 + 5 / 6 * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v ↦
        WithLp.toLp 2 ![5 / 6 * v 0 + Real.sqrt 11 / 6 * v 1,
          -(Real.sqrt 11 / 6) * v 0 + 5 / 6 * v 1]
      left_inv := fun v ↦ by
        have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by positivity)
        ext i; fin_cases i <;> simp
        · linear_combination 1 / 36 * v 0 * h11
        · linear_combination 1 / 36 * v 1 * h11
      right_inv := fun v ↦ by
        have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by positivity)
        ext i; fin_cases i <;> simp
        · linear_combination 1 / 36 * v 0 * h11
        · linear_combination 1 / 36 * v 1 * h11 }
  norm_map' v := by
    have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by positivity)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1
    simp only [Fin.isValue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) / 36 * h11

/-- Definitional expansion of `SimpleGraph.moserRotation` via its underlying action on vectors. -/
theorem moserRotation_def :
    (moserRotation : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 ![5 / 6 * v 0 - Real.sqrt 11 / 6 * v 1,
        Real.sqrt 11 / 6 * v 0 + 5 / 6 * v 1] := rfl

/-- Coordinate formula for `SimpleGraph.moserRotation` applied to a planar vector. -/
@[simp, grind =]
theorem moserRotation_apply (v : EuclideanSpace ℝ (Fin 2)) :
    moserRotation v =
      WithLp.toLp 2 ![5 / 6 * v 0 - Real.sqrt 11 / 6 * v 1,
        Real.sqrt 11 / 6 * v 0 + 5 / 6 * v 1] := rfl

/-- Coordinate formula for the inverse rotation `SimpleGraph.moserRotation.symm`. -/
@[simp, grind =]
theorem moserRotation_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    moserRotation.symm v =
      WithLp.toLp 2 ![5 / 6 * v 0 + Real.sqrt 11 / 6 * v 1,
        -(Real.sqrt 11 / 6) * v 0 + 5 / 6 * v 1] := rfl

/-- Standard vertical unit diamond in `EuclideanSpace ℝ (Fin 2)`:
`0 ↦ (0, 0)`, `1 ↦ (-1/2, √3/2)`, `2 ↦ (1/2, √3/2)`, and `3 ↦ (0, √3)`. -/
noncomputable def moserDiamondPoint : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
    WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2],
    WithLp.toLp 2 ![0, Real.sqrt 3]]

/-- Definitional expansion of `SimpleGraph.moserDiamondPoint`. -/
theorem moserDiamondPoint_def :
    moserDiamondPoint =
      ![WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
        WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2],
        WithLp.toLp 2 ![0, Real.sqrt 3]] := rfl

/-- Vertex `0` of the standard vertical unit diamond lies at `(0, 0)`. -/
@[simp, grind =] theorem moserDiamondPoint_zero :
    moserDiamondPoint 0 = WithLp.toLp 2 ![0, 0] := rfl

/-- Vertex `1` of the standard vertical unit diamond lies at `(-1 / 2, √3 / 2)`. -/
@[simp, grind =] theorem moserDiamondPoint_one :
    moserDiamondPoint 1 = WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] := rfl

/-- Vertex `2` of the standard vertical unit diamond lies at `(1 / 2, √3 / 2)`. -/
@[simp, grind =] theorem moserDiamondPoint_two :
    moserDiamondPoint 2 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := rfl

/-- Vertex `3` of the standard vertical unit diamond lies at `(0, √3)`. -/
@[simp, grind =] theorem moserDiamondPoint_three :
    moserDiamondPoint 3 = WithLp.toLp 2 ![0, Real.sqrt 3] := rfl

/-- Explicit 7-point planar unit-distance configuration for Moser's spindle in
`EuclideanSpace ℝ (Fin 2)`, combining the vertical unit diamond on `{0, 1, 2, 3}` with its image
under `moserRotation` on `{4, 5, 6}`. -/
noncomputable def moserSpindlePoint : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  ![moserDiamondPoint 0,
    moserDiamondPoint 1,
    moserDiamondPoint 2,
    moserDiamondPoint 3,
    moserRotation (moserDiamondPoint 1),
    moserRotation (moserDiamondPoint 2),
    moserRotation (moserDiamondPoint 3)]

/-- Definitional expansion of `SimpleGraph.moserSpindlePoint`. -/
theorem moserSpindlePoint_def :
    moserSpindlePoint =
      ![moserDiamondPoint 0,
        moserDiamondPoint 1,
        moserDiamondPoint 2,
        moserDiamondPoint 3,
        moserRotation (moserDiamondPoint 1),
        moserRotation (moserDiamondPoint 2),
        moserRotation (moserDiamondPoint 3)] := rfl

/-- Vertex `0` of Moser's spindle realization is `moserDiamondPoint 0`. -/
@[simp, grind =] theorem moserSpindlePoint_zero :
    moserSpindlePoint 0 = moserDiamondPoint 0 := rfl

/-- Vertex `1` of Moser's spindle realization is `moserDiamondPoint 1`. -/
@[simp, grind =] theorem moserSpindlePoint_one :
    moserSpindlePoint 1 = moserDiamondPoint 1 := rfl

/-- Vertex `2` of Moser's spindle realization is `moserDiamondPoint 2`. -/
@[simp, grind =] theorem moserSpindlePoint_two :
    moserSpindlePoint 2 = moserDiamondPoint 2 := rfl

/-- Vertex `3` of Moser's spindle realization is `moserDiamondPoint 3`. -/
@[simp, grind =] theorem moserSpindlePoint_three :
    moserSpindlePoint 3 = moserDiamondPoint 3 := rfl

/-- Vertex `4` of Moser's spindle realization is `moserRotation (moserDiamondPoint 1)`. -/
@[simp, grind =] theorem moserSpindlePoint_four :
    moserSpindlePoint 4 = moserRotation (moserDiamondPoint 1) := rfl

/-- Vertex `5` of Moser's spindle realization is `moserRotation (moserDiamondPoint 2)`. -/
@[simp, grind =] theorem moserSpindlePoint_five :
    moserSpindlePoint 5 = moserRotation (moserDiamondPoint 2) := rfl

/-- Vertex `6` of Moser's spindle realization is `moserRotation (moserDiamondPoint 3)`. -/
@[simp, grind =] theorem moserSpindlePoint_six :
    moserSpindlePoint 6 = moserRotation (moserDiamondPoint 3) := rfl

private lemma five_lt_sqrt_thirtyThree : (5 : ℝ) < Real.sqrt 33 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_thirtyThree_lt_six : Real.sqrt 33 < 6 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma dist_sq_toLp_two (a₁ b₁ a₂ b₂ : ℝ) :
    Dist.dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![a₂, b₂]) ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma moserDiamondPoint_zero_eq_zero : moserDiamondPoint 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma moserRotation_moserDiamondPoint_zero :
    moserRotation (moserDiamondPoint 0) = moserDiamondPoint 0 := by
  rw [moserDiamondPoint_zero_eq_zero, map_zero]

private lemma dist_sq_moserDiamondPoint (i j : Fin 4) :
    Dist.dist (moserDiamondPoint i) (moserDiamondPoint j) ^ 2 =
      if i = j then 0 else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 3 else 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, and_self, or_self, or_false,
      false_or, and_false, false_and, ↓reduceIte, moserDiamondPoint_zero, moserDiamondPoint_one,
      moserDiamondPoint_two, moserDiamondPoint_three, dist_sq_toLp_two]
  · norm_num
  · linear_combination 1 / 4 * h3
  · linear_combination 1 / 4 * h3
  · linear_combination h3
  · linear_combination 1 / 4 * h3
  · norm_num
  · norm_num
  · linear_combination 1 / 4 * h3
  · linear_combination 1 / 4 * h3
  · norm_num
  · norm_num
  · linear_combination 1 / 4 * h3
  · linear_combination h3
  · linear_combination 1 / 4 * h3
  · linear_combination 1 / 4 * h3
  · norm_num

/-- Exact squared Euclidean distances `‖d_{i+1} - R_θ d_{j+1}‖²` across the nine non-apex pairs
`(i + 1, j + 1) ∈ {1, 2, 3} × {1, 2, 3}`, corresponding to the inner-product evaluations in the
textbook proof:
- for `i, j ∈ {0, 1}` (`1 - 2 * ⟨d, R_θ d'⟩`), `2 - 2 * 5 / 6 = 1 / 3` and
  `2 - 2 * (5 ± √33) / 12 = (7 ∓ √33) / 6`;
- for mixed base/tip pairs (`4 - 2 * ⟨d, R_θ d'⟩`), `4 - 2 * (15 ± √33) / 12 = (9 ∓ √33) / 6`;
- for the opposite tips `(2, 2)`, `‖d_3 - R_θ d_3‖² = 33 / 36 + 3 / 36 = 1`. -/
private lemma dist_sq_cross_moserSpindle (i j : Fin 3) :
    Dist.dist (moserDiamondPoint i.succ) (moserRotation (moserDiamondPoint j.succ)) ^ 2 =
      match i, j with
      | 0, 0 => 1 / 3
      | 0, 1 => (7 - Real.sqrt 33) / 6
      | 0, 2 => (9 - Real.sqrt 33) / 6
      | 1, 0 => (7 + Real.sqrt 33) / 6
      | 1, 1 => 1 / 3
      | 1, 2 => (9 + Real.sqrt 33) / 6
      | 2, 0 => (9 + Real.sqrt 33) / 6
      | 2, 1 => (9 - Real.sqrt 33) / 6
      | 2, 2 => 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by positivity)
  have h3_11 : Real.sqrt 3 ^ 2 * Real.sqrt 11 ^ 2 = 33 := by
    rw [h3, h11]; norm_num
  have h33 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by positivity)]; norm_num
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      moserDiamondPoint_one, moserDiamondPoint_two, moserDiamondPoint_three,
      moserRotation_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, dist_sq_toLp_two]
  · linear_combination 1 / 144 * h3 + 1 / 144 * h11 + 1 / 144 * h3_11
  · linear_combination 1 / 144 * h3 + 1 / 144 * h11 + 1 / 144 * h3_11 - 1 / 6 * h33
  · linear_combination 16 / 144 * h3 + 1 / 36 * h3_11 - 1 / 6 * h33
  · linear_combination 1 / 144 * h3 + 1 / 144 * h11 + 1 / 144 * h3_11 + 1 / 6 * h33
  · linear_combination 1 / 144 * h3 + 1 / 144 * h11 + 1 / 144 * h3_11
  · linear_combination 16 / 144 * h3 + 1 / 36 * h3_11 + 1 / 6 * h33
  · linear_combination 49 / 144 * h3 + 1 / 144 * h11 + 1 / 144 * h3_11 + 1 / 6 * h33
  · linear_combination 49 / 144 * h3 + 1 / 144 * h11 + 1 / 144 * h3_11 - 1 / 6 * h33
  · linear_combination 1 / 36 * h3 + 1 / 36 * h3_11

private def moserDiamondIndex : Fin 4 ↪ Fin 7 :=
  ⟨![0, 1, 2, 3], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩

private def moserRotatedIndex : Fin 4 ↪ Fin 7 :=
  ⟨![0, 4, 5, 6], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩

private lemma moserSpindlePoint_moserDiamondIndex (a : Fin 4) :
    moserSpindlePoint (moserDiamondIndex a) = moserDiamondPoint a := by
  fin_cases a <;> rfl

private lemma moserSpindlePoint_moserRotatedIndex (a : Fin 4) :
    moserSpindlePoint (moserRotatedIndex a) = moserRotation (moserDiamondPoint a) := by
  fin_cases a
  · exact moserRotation_moserDiamondPoint_zero.symm
  · rfl
  · rfl
  · rfl

private lemma moserSpindle_partition (i : Fin 7) :
    i = 0 ∨ (∃ a : Fin 3, i = moserDiamondIndex a.succ) ∨
      (∃ b : Fin 3, i = moserRotatedIndex b.succ) := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨0, rfl⟩)
  · exact Or.inr (Or.inl ⟨1, rfl⟩)
  · exact Or.inr (Or.inl ⟨2, rfl⟩)
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)

/-- The seven planar coordinates `moserSpindlePoint 0, ..., moserSpindlePoint 6` are pairwise
distinct. -/
theorem moserSpindlePoint_injective : Function.Injective moserSpindlePoint := by
  have hlt5 := five_lt_sqrt_thirtyThree
  have hlt6 := sqrt_thirtyThree_lt_six
  have hd0 : ∀ a b : Fin 4, moserDiamondPoint a = moserDiamondPoint b → a = b := by
    intro a b hab
    by_contra hne
    have hsq : Dist.dist (moserDiamondPoint a) (moserDiamondPoint b) ^ 2 = 0 := by
      rw [hab, _root_.dist_self, sq]; ring
    rw [dist_sq_moserDiamondPoint, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hsq
    split_ifs at hsq <;> norm_num at hsq
  have hcross : ∀ a b : Fin 3,
      moserDiamondPoint a.succ ≠ moserRotation (moserDiamondPoint b.succ) := by
    intro a b hab
    have hsq : Dist.dist (moserDiamondPoint a.succ)
        (moserRotation (moserDiamondPoint b.succ)) ^ 2 = 0 := by
      rw [hab, _root_.dist_self, sq]; ring
    rw [dist_sq_cross_moserSpindle] at hsq
    fin_cases a <;> fin_cases b <;> linarith
  intro i j hij
  rcases moserSpindle_partition i with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases moserSpindle_partition j with rfl | ⟨c, rfl⟩ | ⟨d, rfl⟩
  · rfl
  · rw [moserSpindlePoint_zero, moserSpindlePoint_moserDiamondIndex] at hij
    exact absurd (hd0 0 c.succ hij) (Fin.succ_ne_zero c).symm
  · rw [moserSpindlePoint_zero, ← moserRotation_moserDiamondPoint_zero,
      moserSpindlePoint_moserRotatedIndex] at hij
    exact absurd (hd0 0 d.succ (moserRotation.injective hij)) (Fin.succ_ne_zero d).symm
  · rw [moserSpindlePoint_moserDiamondIndex, moserSpindlePoint_zero] at hij
    exact absurd (hd0 a.succ 0 hij) (Fin.succ_ne_zero a)
  · rw [moserSpindlePoint_moserDiamondIndex, moserSpindlePoint_moserDiamondIndex] at hij
    exact congrArg moserDiamondIndex (hd0 a.succ c.succ hij)
  · rw [moserSpindlePoint_moserDiamondIndex, moserSpindlePoint_moserRotatedIndex] at hij
    exact absurd hij (hcross a d)
  · rw [moserSpindlePoint_moserRotatedIndex, moserSpindlePoint_zero,
      ← moserRotation_moserDiamondPoint_zero] at hij
    exact absurd (hd0 b.succ 0 (moserRotation.injective hij)) (Fin.succ_ne_zero b)
  · rw [moserSpindlePoint_moserRotatedIndex, moserSpindlePoint_moserDiamondIndex] at hij
    exact absurd hij.symm (hcross c b)
  · rw [moserSpindlePoint_moserRotatedIndex, moserSpindlePoint_moserRotatedIndex] at hij
    exact congrArg moserRotatedIndex (hd0 b.succ d.succ (moserRotation.injective hij))

/-- Exact unit-distance characterization of `moserSpindlePoint`: two vertices `i, j : Fin 7` are
adjacent in `moserSpindle` if and only if `moserSpindlePoint i` and `moserSpindlePoint j` lie at
Euclidean distance `1`. -/
theorem moserSpindle_adj_iff_dist_eq_one (i j : Fin 7) :
    moserSpindle.Adj i j ↔ Dist.dist (moserSpindlePoint i) (moserSpindlePoint j) = 1 := by
  have hlt5 := five_lt_sqrt_thirtyThree
  have hlt6 := sqrt_thirtyThree_lt_six
  have hd_iff : ∀ u v : EuclideanSpace ℝ (Fin 2),
      Dist.dist u v = 1 ↔ Dist.dist u v ^ 2 = 1 := by
    intro u v
    rw [sq_eq_one_iff]
    refine ⟨Or.inl, fun h ↦ h.resolve_right fun hneg ↦ ?_⟩
    have hnn : 0 ≤ Dist.dist u v := dist_nonneg
    linarith
  rw [hd_iff]
  have hd0 : ∀ a b : Fin 4,
      (moserSpindle.Adj (moserDiamondIndex a) (moserDiamondIndex b) ↔
        Dist.dist (moserDiamondPoint a) (moserDiamondPoint b) ^ 2 = 1) := by
    intro a b
    rw [dist_sq_moserDiamondPoint]
    have hadj : moserSpindle.Adj (moserDiamondIndex a) (moserDiamondIndex b) ↔
        a ≠ b ∧ ¬ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
      revert a b; decide
    rw [hadj]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h1, h2]
    · simp [h1, h2]
  have hdR : ∀ a b : Fin 4,
      (moserSpindle.Adj (moserRotatedIndex a) (moserRotatedIndex b) ↔
        Dist.dist (moserRotation (moserDiamondPoint a))
          (moserRotation (moserDiamondPoint b)) ^ 2 = 1) := by
    intro a b
    rw [moserRotation.isometry.dist_eq, dist_sq_moserDiamondPoint]
    have hadj : moserSpindle.Adj (moserRotatedIndex a) (moserRotatedIndex b) ↔
        a ≠ b ∧ ¬ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
      revert a b; decide
    rw [hadj]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h1, h2]
    · simp [h1, h2]
  have hcross : ∀ a b : Fin 3,
      (moserSpindle.Adj (moserDiamondIndex a.succ) (moserRotatedIndex b.succ) ↔
        Dist.dist (moserDiamondPoint a.succ)
          (moserRotation (moserDiamondPoint b.succ)) ^ 2 = 1) := by
    intro a b
    rw [dist_sq_cross_moserSpindle]
    fin_cases a <;> fin_cases b
    · exact iff_of_false (by decide) (by norm_num)
    · exact iff_of_false (by decide) (by linarith)
    · exact iff_of_false (by decide) (by linarith)
    · exact iff_of_false (by decide) (by linarith)
    · exact iff_of_false (by decide) (by norm_num)
    · exact iff_of_false (by decide) (by linarith)
    · exact iff_of_false (by decide) (by linarith)
    · exact iff_of_false (by decide) (by linarith)
    · exact iff_of_true (by decide) rfl
  rcases moserSpindle_partition i with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases moserSpindle_partition j with rfl | ⟨c, rfl⟩ | ⟨d, rfl⟩
  · change moserSpindle.Adj (moserDiamondIndex 0) (moserDiamondIndex 0) ↔ _
    rw [moserSpindlePoint_zero]
    exact hd0 0 0
  · change moserSpindle.Adj (moserDiamondIndex 0) (moserDiamondIndex c.succ) ↔ _
    rw [moserSpindlePoint_zero, moserSpindlePoint_moserDiamondIndex]
    exact hd0 0 c.succ
  · change moserSpindle.Adj (moserRotatedIndex 0) (moserRotatedIndex d.succ) ↔ _
    rw [moserSpindlePoint_zero, ← moserRotation_moserDiamondPoint_zero,
      moserSpindlePoint_moserRotatedIndex]
    exact hdR 0 d.succ
  · change moserSpindle.Adj (moserDiamondIndex a.succ) (moserDiamondIndex 0) ↔ _
    rw [moserSpindlePoint_moserDiamondIndex, moserSpindlePoint_zero]
    exact hd0 a.succ 0
  · rw [moserSpindlePoint_moserDiamondIndex, moserSpindlePoint_moserDiamondIndex]
    exact hd0 a.succ c.succ
  · rw [moserSpindlePoint_moserDiamondIndex, moserSpindlePoint_moserRotatedIndex]
    exact hcross a d
  · change moserSpindle.Adj (moserRotatedIndex b.succ) (moserRotatedIndex 0) ↔ _
    rw [moserSpindlePoint_moserRotatedIndex, moserSpindlePoint_zero,
      ← moserRotation_moserDiamondPoint_zero]
    exact hdR b.succ 0
  · rw [moserSpindlePoint_moserRotatedIndex, moserSpindlePoint_moserDiamondIndex,
      adj_comm, _root_.dist_comm]
    exact hcross c b
  · rw [moserSpindlePoint_moserRotatedIndex, moserSpindlePoint_moserRotatedIndex]
    exact hdR b.succ d.succ

/-- Bundled strict unit-distance embedding of Moser's spindle into the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def moserSpindleStrictEmbeddingPlane :
    moserSpindle.StrictUnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) where
  p := ⟨moserSpindlePoint, moserSpindlePoint_injective⟩
  adj_iff {u v} := moserSpindle_adj_iff_dist_eq_one u v

/-- Definitional expansion of `SimpleGraph.moserSpindleStrictEmbeddingPlane`. -/
theorem moserSpindleStrictEmbeddingPlane_def :
    moserSpindleStrictEmbeddingPlane =
      { p := ⟨moserSpindlePoint, moserSpindlePoint_injective⟩
        adj_iff := fun {u v} ↦ moserSpindle_adj_iff_dist_eq_one u v } := rfl

/-- Vertex placement of `SimpleGraph.moserSpindleStrictEmbeddingPlane` at vertex `i : Fin 7`. -/
@[simp, grind =]
theorem moserSpindleStrictEmbeddingPlane_p_apply (i : Fin 7) :
    moserSpindleStrictEmbeddingPlane.p i = moserSpindlePoint i := rfl

/-- Moser's spindle is strictly unit-distance realizable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isStrictUnitDistRealizable_moserSpindle_plane :
    moserSpindle.IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  isStrictUnitDistRealizable_iff.mpr ⟨moserSpindleStrictEmbeddingPlane⟩

/-- Moser's spindle is unit-distance realizable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitDistRealizable_moserSpindle_plane :
    moserSpindle.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  isStrictUnitDistRealizable_moserSpindle_plane.isUnitDistRealizable

/-- Moser's spindle is strictly unit-distance realizable in every two-dimensional real inner
product space `E` (`Module.rank ℝ E = 2`). -/
theorem isStrictUnitDistRealizable_moserSpindle_of_rank_eq_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) :
    moserSpindle.IsStrictUnitDistRealizable E := by
  have hfg : Module.Finite ℝ E := Module.finite_of_rank_eq_nat hdim
  have hcast : (Module.finrank ℝ E : Cardinal) = (2 : ℕ) := by
    rw [Module.finrank_eq_rank ℝ E, hdim]
    rfl
  have hfinrank : Module.finrank ℝ E = 2 := Nat.cast_injective hcast
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hfinrank)).repr.symm
  exact isStrictUnitDistRealizable_iff.mpr
    ⟨moserSpindleStrictEmbeddingPlane.mapIsometry e.isometry⟩

end PlanarRealization

/-! ### Moser–Hadwiger–Nelson chromatic lower bound in dimensions at least 2 -/

section HadwigerNelson

/-- Every real inner product space `E` of cardinal dimension at least `2` (`2 ≤ Module.rank ℝ E`)
admits a linear isometry `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E` onto a 2-dimensional subspace. -/
theorem exists_linearIsometry_plane_of_two_le_rank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : (2 : Cardinal) ≤ Module.rank ℝ E) :
    Nonempty (EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E) := by
  obtain ⟨s, hscard, hsli⟩ :=
    (le_rank_iff_exists_linearIndependent_finset (K := ℝ) (V := E) (n := 2)).mp hdim
  let bF := Module.Basis.span hsli
  let F : Submodule ℝ E := Submodule.span ℝ (Set.range ((↑) : ↥(s : Set E) → E))
  have hfin : FiniteDimensional ℝ F := Module.Finite.of_basis bF
  have hfinrank : Module.finrank ℝ F = 2 := by
    rw [Module.finrank_eq_card_basis bF]
    exact (Fintype.card_coe s).trans hscard
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] F :=
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hfinrank)).repr.symm
  exact ⟨F.subtypeₗᵢ.comp e.toLinearIsometry⟩

/-- Moser's spindle is strictly unit-distance realizable in every real inner product space `E` of
cardinal dimension at least `2` (`2 ≤ Module.rank ℝ E`). -/
theorem isStrictUnitDistRealizable_moserSpindle_of_two_le_rank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : (2 : Cardinal) ≤ Module.rank ℝ E) :
    moserSpindle.IsStrictUnitDistRealizable E := by
  obtain ⟨f⟩ := exists_linearIsometry_plane_of_two_le_rank hdim
  exact isStrictUnitDistRealizable_moserSpindle_plane.of_isometry f.isometry

/-- In any real inner product space `E` of cardinal dimension at least `2`, the ambient
unit-distance graph `unitDistGraph E` is not `3`-colorable. -/
theorem not_colorable_three_unitDistGraph_of_two_le_rank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : (2 : Cardinal) ≤ Module.rank ℝ E) :
    ¬ (unitDistGraph E).Colorable 3 := fun hcol ↦
  not_colorable_three_moserSpindle
    ((isStrictUnitDistRealizable_moserSpindle_of_two_le_rank hdim).isUnitDistRealizable.colorable
      hcol)

/-- **Moser–Hadwiger–Nelson chromatic lower bound**: for every real inner product space `E` of
cardinal dimension at least `2` (including `ℝ^m` for `m ≥ 2` and every infinite-dimensional real
inner product space), `4 ≤ (unitDistGraph E).chromaticNumber`. -/
theorem four_le_chromaticNumber_unitDistGraph_of_two_le_rank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : (2 : Cardinal) ≤ Module.rank ℝ E) :
    4 ≤ (unitDistGraph E).chromaticNumber := by
  calc (4 : ℕ∞) = moserSpindle.chromaticNumber := chromaticNumber_moserSpindle.symm
    _ ≤ (unitDistGraph E).chromaticNumber :=
      (isStrictUnitDistRealizable_moserSpindle_of_two_le_rank
        hdim).isUnitDistRealizable.chromaticNumber_le

/-- Monochromatic unit-distance pair form of the Moser–Hadwiger–Nelson bound: for every real inner
product space `E` with `2 ≤ Module.rank ℝ E` and every coloring `c : E → C` into a finite palette
of at most `3` colors, there exist points `x, y : E` at distance `1` with `c x = c y`. -/
theorem exists_monochromatic_unit_dist_of_card_le_three {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : (2 : Cardinal) ≤ Module.rank ℝ E)
    {C : Type*} [Fintype C] (hC : Fintype.card C ≤ 3) (c : E → C) :
    ∃ x y : E, Dist.dist x y = 1 ∧ c x = c y := by
  by_contra! hproper
  let col : (unitDistGraph E).Coloring C :=
    Coloring.mk c fun {x y} hadj ↦ hproper x y (unitDistGraph_adj.mp hadj)
  exact not_colorable_three_unitDistGraph_of_two_le_rank hdim (col.colorable.mono hC)

/-- The planar unit-distance graph `unitDistGraph (EuclideanSpace ℝ (Fin 2))` is not
`3`-colorable. -/
theorem not_colorable_three_unitDistGraph_plane :
    ¬ (unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable 3 := fun hcol ↦
  not_colorable_three_moserSpindle (isUnitDistRealizable_moserSpindle_plane.colorable hcol)

/-- Planar Hadwiger–Nelson lower bound: `4 ≤ χ(unitDistGraph (EuclideanSpace ℝ (Fin 2)))`. -/
theorem four_le_chromaticNumber_unitDistGraph_plane :
    4 ≤ (unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber := by
  calc (4 : ℕ∞) = moserSpindle.chromaticNumber := chromaticNumber_moserSpindle.symm
    _ ≤ (unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber :=
      isUnitDistRealizable_moserSpindle_plane.chromaticNumber_le

/-- Euclidean Hadwiger–Nelson lower bound in all dimensions `m ≥ 2`:
`4 ≤ χ(unitDistGraph (EuclideanSpace ℝ (Fin m)))`. -/
theorem four_le_chromaticNumber_unitDistGraph_euclidean {m : ℕ} (hm : 2 ≤ m) :
    4 ≤ (unitDistGraph (EuclideanSpace ℝ (Fin m))).chromaticNumber := by
  apply four_le_chromaticNumber_unitDistGraph_of_two_le_rank
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin m)), finrank_euclideanSpace_fin]
  exact_mod_cast hm

/-- Exact chromatic number of the one-dimensional Euclidean unit-distance graph:
`χ(unitDistGraph (EuclideanSpace ℝ (Fin 1))) = 2`. -/
theorem chromaticNumber_unitDistGraph_euclidean_one :
    (unitDistGraph (EuclideanSpace ℝ (Fin 1))).chromaticNumber = 2 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm.toIsometryEquiv
  have h1 := chromaticNumber_mono_of_hom e.isometry.unitDistGraphEmbedding.toHom
  have h2 := chromaticNumber_mono_of_hom e.symm.isometry.unitDistGraphEmbedding.toHom
  exact (le_antisymm h1 h2).trans chromaticNumber_unitDistGraph_real

/-- Strict dimensional jump of the Hadwiger–Nelson chromatic number between dimensions `1` and `2`:
`χ(unitDistGraph ℝ¹) = 2 < 4 ≤ χ(unitDistGraph ℝ²)`. -/
theorem chromaticNumber_unitDistGraph_dim_one_lt_dim_two :
    (unitDistGraph (EuclideanSpace ℝ (Fin 1))).chromaticNumber <
      (unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber := by
  rw [chromaticNumber_unitDistGraph_euclidean_one]
  exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 4) four_le_chromaticNumber_unitDistGraph_plane

end HadwigerNelson

end SimpleGraph
