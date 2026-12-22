/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Probability.Percolation.Isoperimetry

/-!
# Edge Isoperimetry of Cartesian Box Products and Largest Component Cuts

Finite-graph edge isoperimetry (`SimpleGraph.edgeIsoperimetricConst`), Cartesian box-product
degree and coordinate slice decompositions on `SimpleGraph.piBoxProd`, the Chung–Tetali product
isoperimetric inequality (`(1 / 2) * inf_i i(G_i) ≤ i(piBoxProd G) ≤ inf_i i(G_i)`), exact
hypercube benchmarks (`i(K_2^{\Box d}) = 1`), and the largest connected component order
`SimpleGraph.largestComponentOrder` with the balanced-cut cluster-merging bound
`(Nat.card V : ℝ) / 3 < (H.largestComponentOrder : ℝ)`.

## Main declarations

- `SimpleGraph.edgeIsoperimetricConst`, `SimpleGraph.edgeIsoperimetricConst_def`,
  `SimpleGraph.two_mul_ncard_le_natCard_iff`, `SimpleGraph.edgeIsoperimetricConst_eq_sInf_le_half`,
  `SimpleGraph.edgeIsoperimetricConst_eq_sInf_fintypeCard`,
  `SimpleGraph.edgeIsoperimetricConst_nonneg`, `SimpleGraph.edgeIsoperimetricConst_of_subsingleton`,
  `SimpleGraph.exists_isLeast_edgeIsoperimetricConst`, `SimpleGraph.isLeast_edgeIsoperimetricConst`,
  `SimpleGraph.edgeIsoperimetricConst_le_of_subset`,
  `SimpleGraph.edgeIsoperimetricConst_mul_ncard_le`, `SimpleGraph.le_edgeIsoperimetricConst_iff`,
  `SimpleGraph.edgeIsoperimetricConst_mul_min_le_ncard_edgeBoundarySet`,
  `SimpleGraph.edgeIsoperimetricConst_mul_ncard_mul_ncard_compl_le`,
  `SimpleGraph.edgeIsoperimetricConst_pos_iff_connected`,
  `SimpleGraph.edgeIsoperimetricConst_eq_zero_iff_not_connected`,
  `SimpleGraph.Iso.edgeIsoperimetricConst_eq`, `SimpleGraph.edgeIsoperimetricConst_mono`,
  `SimpleGraph.edgeIsoperimetricConst_bot`, `SimpleGraph.edgeIsoperimetricConst_top_fin_two`
- `SimpleGraph.ncard_neighborSet_piBoxProd`, `SimpleGraph.degree_piBoxProd`,
  `SimpleGraph.maxDegree_piBoxProd`, `SimpleGraph.maxDegree_piBoxProd_le`,
  `SimpleGraph.averageDegree_piBoxProd`,
  `SimpleGraph.ncard_orderedCrossing_eq_ncard_edgeBoundarySet`,
  `SimpleGraph.piBoxSlice`, `SimpleGraph.ncard_edgeBoundarySet_piBoxProd`,
  `SimpleGraph.ncard_edgeBoundarySet_piBoxProd_cylinder`
- `SimpleGraph.edgeIsoperimetricConst_piBoxProd_le`,
  `SimpleGraph.edgeIsoperimetricConst_piBoxProd_le_inf'`,
  `SimpleGraph.half_mul_inf'_le_edgeIsoperimetricConst_piBoxProd`,
  `SimpleGraph.edgeIsoperimetricConst_boxPower_le`,
  `SimpleGraph.half_mul_le_edgeIsoperimetricConst_boxPower`,
  `SimpleGraph.nontrivial_boxPower_top_fin_two`, `SimpleGraph.maxDegree_boxPower_top_fin_two`,
  `SimpleGraph.averageDegree_boxPower_top_fin_two`,
  `SimpleGraph.edgeIsoperimetricConst_boxPower_top_fin_two`,
  `SimpleGraph.connected_boxPower_top_fin_two`
- `SimpleGraph.largestComponentOrder`, `SimpleGraph.largestComponentOrder_def`,
  `SimpleGraph.largestComponentOrder_of_isEmpty`, `SimpleGraph.ncard_supp_le_largestComponentOrder`,
  `SimpleGraph.ncard_connectedComponentMk_supp_le_largestComponentOrder`,
  `SimpleGraph.exists_connectedComponent_ncard_eq_largestComponentOrder`,
  `SimpleGraph.one_le_largestComponentOrder`, `SimpleGraph.largestComponentOrder_le_natCard`,
  `SimpleGraph.largestComponentOrder_le_fintypeCard`, `SimpleGraph.largestComponentOrder_mono`,
  `SimpleGraph.Iso.largestComponentOrder_eq`, `SimpleGraph.largestComponentOrder_bot`,
  `SimpleGraph.largestComponentOrder_eq_natCard_iff_preconnected`,
  `SimpleGraph.largestComponentOrder_eq_natCard_iff_connected`,
  `SimpleGraph.div_three_lt_largestComponentOrder_of_balanced_cut`

## References

* Lyuben Lichev, *The giant component after percolation of product graphs*, arXiv:2103.07325
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Finite-Graph Edge Isoperimetric (Cheeger) Constant -/

section EdgeIsoperimetricGeneral

variable {V W : Type*}

/-- The unnormalized edge-isoperimetric (Cheeger) constant $i(G)$ of a simple graph `G` on `V`,
defined as the infimum of `((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)` over subsets
`S : Set V` with `1 ≤ S.ncard` and `2 * S.ncard ≤ Nat.card V` (defaulting to `0` when empty). -/
noncomputable def edgeIsoperimetricConst (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
    r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)}

/-- Definitional expansion of `SimpleGraph.edgeIsoperimetricConst`. -/
theorem edgeIsoperimetricConst_def (G : SimpleGraph V) :
    G.edgeIsoperimetricConst =
      sInf {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
        r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)} := rfl

/-- Equivalence between `2 * S.ncard ≤ Nat.card V` and `(S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`. -/
theorem two_mul_ncard_le_natCard_iff (S : Set V) :
    2 * S.ncard ≤ Nat.card V ↔ (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hR : (2 : ℝ) * (S.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h
    linarith
  · have hR : (2 : ℝ) * (S.ncard : ℝ) ≤ (Nat.card V : ℝ) := by linarith
    exact_mod_cast hR

/-- Real half-volume formulation of `SimpleGraph.edgeIsoperimetricConst`. -/
theorem edgeIsoperimetricConst_eq_sInf_le_half (G : SimpleGraph V) :
    G.edgeIsoperimetricConst =
      sInf {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 ∧
        r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)} := by
  rw [edgeIsoperimetricConst_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, two_mul_ncard_le_natCard_iff]

/-- `Fintype.card` formulation of `SimpleGraph.edgeIsoperimetricConst` on a `Fintype` vertex
type. -/
theorem edgeIsoperimetricConst_eq_sInf_fintypeCard [Fintype V] (G : SimpleGraph V) :
    G.edgeIsoperimetricConst =
      sInf {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ (S.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
        r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)} := by
  rw [edgeIsoperimetricConst_eq_sInf_le_half, Nat.card_eq_fintype_card]

private lemma bddBelow_edgeIsoperimetricSet (G : SimpleGraph V) :
    BddBelow {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
      r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)} :=
  ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩

/-- `SimpleGraph.edgeIsoperimetricConst` is always nonnegative. -/
theorem edgeIsoperimetricConst_nonneg (G : SimpleGraph V) :
    0 ≤ G.edgeIsoperimetricConst := by
  rw [edgeIsoperimetricConst_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ by positivity

/-- On a subsingleton vertex type, `SimpleGraph.edgeIsoperimetricConst` vanishes. -/
@[simp]
theorem edgeIsoperimetricConst_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.edgeIsoperimetricConst = 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hle : Nat.card V ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hempty : {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
      r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
  rw [edgeIsoperimetricConst_def, hempty, Real.sInf_empty]

/-- Every subset `S` with `1 ≤ S.ncard` and `2 * S.ncard ≤ Nat.card V` bounds
`G.edgeIsoperimetricConst` from above. -/
theorem edgeIsoperimetricConst_le_of_two_mul_ncard_le (G : SimpleGraph V) {S : Set V}
    (h1 : 1 ≤ S.ncard) (h2 : 2 * S.ncard ≤ Nat.card V) :
    G.edgeIsoperimetricConst ≤ ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ) := by
  rw [edgeIsoperimetricConst_def]
  exact csInf_le (bddBelow_edgeIsoperimetricSet G) ⟨S, h1, h2, rfl⟩

/-- Every subset `S` with `1 ≤ S.ncard` and `(S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2` bounds
`G.edgeIsoperimetricConst` from above. -/
theorem edgeIsoperimetricConst_le_of_subset (G : SimpleGraph V) {S : Set V}
    (h1 : 1 ≤ S.ncard) (h2 : (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) :
    G.edgeIsoperimetricConst ≤ ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ) :=
  G.edgeIsoperimetricConst_le_of_two_mul_ncard_le h1 ((two_mul_ncard_le_natCard_iff S).mpr h2)

/-- Product upper bound `G.edgeIsoperimetricConst * S.ncard ≤ (G.edgeBoundarySet S).ncard` for any
subset `S` with `2 * S.ncard ≤ Nat.card V`. -/
theorem edgeIsoperimetricConst_mul_ncard_le_of_two_mul_le (G : SimpleGraph V) {S : Set V}
    (h2 : 2 * S.ncard ≤ Nat.card V) :
    G.edgeIsoperimetricConst * (S.ncard : ℝ) ≤ ((G.edgeBoundarySet S).ncard : ℝ) := by
  rcases Nat.eq_zero_or_pos S.ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  · exact (le_div_iff₀ (Nat.cast_pos.mpr hpos)).mp
      (G.edgeIsoperimetricConst_le_of_two_mul_ncard_le hpos h2)

/-- Product upper bound `G.edgeIsoperimetricConst * S.ncard ≤ (G.edgeBoundarySet S).ncard` for any
subset `S` with `(S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`. -/
theorem edgeIsoperimetricConst_mul_ncard_le (G : SimpleGraph V) {S : Set V}
    (h2 : (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) :
    G.edgeIsoperimetricConst * (S.ncard : ℝ) ≤ ((G.edgeBoundarySet S).ncard : ℝ) :=
  G.edgeIsoperimetricConst_mul_ncard_le_of_two_mul_le ((two_mul_ncard_le_natCard_iff S).mpr h2)

private lemma ncard_edgeBoundarySet_image_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set V) :
    (H.edgeBoundarySet (φ '' S)).ncard = (G.edgeBoundarySet S).ncard := by
  have himg : Sym2.map φ '' G.edgeBoundarySet S = H.edgeBoundarySet (φ '' S) := by
    ext z; refine Sym2.ind (fun u v ↦ ?_) z
    simp only [Set.mem_image, mem_edgeBoundarySet_mk]
    constructor
    · rintro ⟨w, hw, hmap⟩
      refine Sym2.ind (fun a b hab hmp ↦ ?_) w hw hmap
      rw [mem_edgeBoundarySet_mk] at hab; rw [Sym2.map_mk] at hmp
      have hcr : (φ a ∈ φ '' S ∧ φ b ∉ φ '' S) ∨ (φ b ∈ φ '' S ∧ φ a ∉ φ '' S) :=
        hab.2.imp
          (fun ⟨ha, hb⟩ ↦ ⟨⟨a, ha, rfl⟩, fun ⟨c, hc, hcb⟩ ↦ hb (φ.injective hcb ▸ hc)⟩)
          (fun ⟨hb, ha⟩ ↦ ⟨⟨b, hb, rfl⟩, fun ⟨c, hc, hca⟩ ↦ ha (φ.injective hca ▸ hc)⟩)
      rcases Sym2.eq_iff.mp hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨φ.map_rel_iff.mpr hab.1, hcr⟩
      · exact ⟨(φ.map_rel_iff.mpr hab.1).symm, hcr.symm⟩
    · rintro ⟨hadj, ⟨⟨a, ha, rfl⟩, hv⟩ | ⟨⟨b, hb, rfl⟩, hu⟩⟩
      · obtain ⟨b, rfl⟩ := φ.surjective v
        exact ⟨s(a, b), (mem_edgeBoundarySet_mk _ S a b).mpr
          ⟨φ.map_rel_iff.mp hadj, Or.inl ⟨ha, fun hb ↦ hv ⟨b, hb, rfl⟩⟩⟩, rfl⟩
      · obtain ⟨a, rfl⟩ := φ.surjective u
        exact ⟨s(a, b), (mem_edgeBoundarySet_mk _ S a b).mpr
          ⟨φ.map_rel_iff.mp hadj, Or.inr ⟨hb, fun ha ↦ hu ⟨a, ha, rfl⟩⟩⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)]

/-- Graph isomorphisms preserve `SimpleGraph.edgeIsoperimetricConst`. -/
theorem Iso.edgeIsoperimetricConst_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeIsoperimetricConst = H.edgeIsoperimetricConst := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  rw [edgeIsoperimetricConst_def, edgeIsoperimetricConst_def]
  congr 1; ext r; constructor
  · rintro ⟨S, h1, h2, rfl⟩
    refine ⟨e '' S, by rwa [Set.ncard_image_of_injective S e.injective],
      by rwa [Set.ncard_image_of_injective S e.injective, ← hcard], ?_⟩
    rw [ncard_edgeBoundarySet_image_iso e S, Set.ncard_image_of_injective S e.injective]
  · rintro ⟨T, h1, h2, rfl⟩
    refine ⟨e.symm '' T, by rwa [Set.ncard_image_of_injective T e.symm.injective],
      by rwa [Set.ncard_image_of_injective T e.symm.injective, hcard], ?_⟩
    rw [ncard_edgeBoundarySet_image_iso e.symm T, Set.ncard_image_of_injective T e.symm.injective]

/-- The edgeless graph `⊥` has edge-isoperimetric constant `0`. -/
@[simp]
theorem edgeIsoperimetricConst_bot : (⊥ : SimpleGraph V).edgeIsoperimetricConst = 0 := by
  have hbdry : ∀ S : Set V, ((⊥ : SimpleGraph V).edgeBoundarySet S).ncard = 0 := fun S ↦ by
    have hemp : (⊥ : SimpleGraph V).edgeBoundarySet S = ∅ := by
      ext z; refine Sym2.ind (fun u v ↦ ?_) z; rw [mem_edgeBoundarySet_mk]; simp
    rw [hemp, Set.ncard_empty]
  refine le_antisymm ?_ (⊥ : SimpleGraph V).edgeIsoperimetricConst_nonneg
  rw [edgeIsoperimetricConst_def]
  by_cases hne : ({r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
      r = (((⊥ : SimpleGraph V).edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)}).Nonempty
  · obtain ⟨r, S, h1, h2, rfl⟩ := hne
    refine (csInf_le (bddBelow_edgeIsoperimetricSet (⊥ : SimpleGraph V)) ⟨S, h1, h2, rfl⟩).trans ?_
    simp [hbdry S]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

end EdgeIsoperimetricGeneral

section EdgeIsoperimetricFinite

variable {V : Type*} [Finite V]

private lemma ncard_add_ncard_compl_eq_natCard (S : Set V) :
    S.ncard + Sᶜ.ncard = Nat.card V := by
  have hunion := Set.ncard_union_eq (disjoint_compl_right (a := S)) (Set.toFinite S)
    (Set.toFinite Sᶜ)
  rw [Set.union_compl_self, Set.ncard_univ] at hunion
  exact hunion.symm

/-- Symmetric cut bound valid for all vertex subsets `S : Set V` on a finite graph:
`G.edgeIsoperimetricConst * min S.ncard Sᶜ.ncard ≤ (G.edgeBoundarySet S).ncard`. -/
theorem edgeIsoperimetricConst_mul_min_le_ncard_edgeBoundarySet (G : SimpleGraph V) (S : Set V) :
    G.edgeIsoperimetricConst * ((min S.ncard Sᶜ.ncard : ℕ) : ℝ) ≤
      ((G.edgeBoundarySet S).ncard : ℝ) := by
  have hsum := ncard_add_ncard_compl_eq_natCard S
  by_cases hhalf : 2 * S.ncard ≤ Nat.card V
  · rw [Nat.min_eq_left (by omega)]
    exact G.edgeIsoperimetricConst_mul_ncard_le_of_two_mul_le hhalf
  · rw [Nat.min_eq_right (by omega), ← G.edgeBoundarySet_compl S]
    exact G.edgeIsoperimetricConst_mul_ncard_le_of_two_mul_le (by omega)

/-- Product (variance-form) cut bound valid for all vertex subsets `S : Set V` on a finite graph:
`G.edgeIsoperimetricConst * S.ncard * Sᶜ.ncard ≤ Nat.card V * (G.edgeBoundarySet S).ncard`. -/
theorem edgeIsoperimetricConst_mul_ncard_mul_ncard_compl_le (G : SimpleGraph V) (S : Set V) :
    G.edgeIsoperimetricConst * (S.ncard : ℝ) * (Sᶜ.ncard : ℝ) ≤
      (Nat.card V : ℝ) * ((G.edgeBoundarySet S).ncard : ℝ) := by
  have hsum := ncard_add_ncard_compl_eq_natCard S
  have hprod_nat : S.ncard * Sᶜ.ncard ≤ Nat.card V * min S.ncard Sᶜ.ncard := by
    rcases le_total S.ncard Sᶜ.ncard with hle | hle
    · rw [Nat.min_eq_left hle, mul_comm (Nat.card V)]; exact Nat.mul_le_mul_left _ (by omega)
    · rw [Nat.min_eq_right hle]; exact Nat.mul_le_mul_right _ (by omega)
  have hprod : (S.ncard : ℝ) * (Sᶜ.ncard : ℝ) ≤
      (Nat.card V : ℝ) * ((min S.ncard Sᶜ.ncard : ℕ) : ℝ) := by exact_mod_cast hprod_nat
  calc
    G.edgeIsoperimetricConst * (S.ncard : ℝ) * (Sᶜ.ncard : ℝ)
        = G.edgeIsoperimetricConst * ((S.ncard : ℝ) * (Sᶜ.ncard : ℝ)) := mul_assoc _ _ _
    _ ≤ G.edgeIsoperimetricConst * ((Nat.card V : ℝ) * ((min S.ncard Sᶜ.ncard : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod G.edgeIsoperimetricConst_nonneg
    _ = (Nat.card V : ℝ) * (G.edgeIsoperimetricConst * ((min S.ncard Sᶜ.ncard : ℕ) : ℝ)) := by ring
    _ ≤ (Nat.card V : ℝ) * ((G.edgeBoundarySet S).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left (G.edgeIsoperimetricConst_mul_min_le_ncard_edgeBoundarySet S)
          (Nat.cast_nonneg _)

/-- Spanning-subgraph monotonicity of `SimpleGraph.edgeIsoperimetricConst` on a finite vertex
type. -/
theorem edgeIsoperimetricConst_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.edgeIsoperimetricConst ≤ H.edgeIsoperimetricConst := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · simp
  · let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨u, _, _⟩ := exists_pair_ne V
    have hcard : 2 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hne : ({r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
        r = ((H.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)}).Nonempty :=
      ⟨_, {u}, by simp, by simpa using hcard, rfl⟩
    rw [H.edgeIsoperimetricConst_def]
    refine le_csInf hne fun r ⟨S, h1, h2, hr⟩ ↦ ?_
    rw [hr]
    have hbdry : (G.edgeBoundarySet S).ncard ≤ (H.edgeBoundarySet S).ncard :=
      Set.ncard_le_ncard (edgeBoundarySet_mono_graph h S) (Set.toFinite _)
    exact (G.edgeIsoperimetricConst_le_of_two_mul_ncard_le h1 h2).trans (by gcongr)

end EdgeIsoperimetricFinite

section EdgeIsoperimetricNontrivial

variable {V : Type*} [Finite V] [Nontrivial V]

/-- On a finite nontrivial vertex type, `G.edgeIsoperimetricConst` is attained by some subset
`S : Set V` with `1 ≤ S.ncard` and `2 * S.ncard ≤ Nat.card V`. -/
theorem exists_isLeast_edgeIsoperimetricConst (G : SimpleGraph V) :
    ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
      G.edgeIsoperimetricConst = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Set V) := inferInstance
  obtain ⟨u, _, _⟩ := exists_pair_ne V
  have hcard : 2 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let T : Finset (Set V) :=
    Finset.univ.filter fun S : Set V ↦ 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V
  have hTne : T.Nonempty :=
    ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simpa using hcard⟩⟩
  obtain ⟨S, hST, hSmin⟩ :=
    T.exists_min_image (fun A : Set V ↦ ((G.edgeBoundarySet A).ncard : ℝ) / (A.ncard : ℝ)) hTne
  obtain ⟨hS1, hS2⟩ := (Finset.mem_filter.mp hST).2
  refine ⟨S, hS1, hS2, le_antisymm (G.edgeIsoperimetricConst_le_of_two_mul_ncard_le hS1 hS2) ?_⟩
  rw [edgeIsoperimetricConst_def]
  exact le_csInf ⟨_, S, hS1, hS2, rfl⟩ fun _ ⟨B, hB1, hB2, hr⟩ ↦
    hr ▸ hSmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB1, hB2⟩)

/-- On a finite nontrivial vertex type, `G.edgeIsoperimetricConst` is the least element of the
defining ratio set. -/
theorem isLeast_edgeIsoperimetricConst (G : SimpleGraph V) :
    IsLeast {r : ℝ | ∃ S : Set V, 1 ≤ S.ncard ∧ 2 * S.ncard ≤ Nat.card V ∧
      r = ((G.edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ)} G.edgeIsoperimetricConst := by
  obtain ⟨S, h1, h2, hS⟩ := G.exists_isLeast_edgeIsoperimetricConst
  exact ⟨⟨S, h1, h2, hS⟩, fun _ ⟨_, hB1, hB2, hr⟩ ↦
    hr ▸ G.edgeIsoperimetricConst_le_of_two_mul_ncard_le hB1 hB2⟩

/-- Variational lower-bound characterization of `SimpleGraph.edgeIsoperimetricConst` on a finite
nontrivial vertex type (real half-volume form). -/
theorem le_edgeIsoperimetricConst_iff (G : SimpleGraph V) {c : ℝ} :
    c ≤ G.edgeIsoperimetricConst ↔
      ∀ S : Set V, 1 ≤ S.ncard → (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 →
        c * (S.ncard : ℝ) ≤ ((G.edgeBoundarySet S).ncard : ℝ) := by
  refine ⟨fun hc S _ h2 ↦ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans
    (G.edgeIsoperimetricConst_mul_ncard_le h2), fun h ↦ ?_⟩
  obtain ⟨S, h1, h2, hS⟩ := G.exists_isLeast_edgeIsoperimetricConst
  rw [hS, le_div_iff₀ (Nat.cast_pos.mpr h1)]
  exact h S h1 ((two_mul_ncard_le_natCard_iff S).mp h2)

/-- Variational lower-bound characterization of `SimpleGraph.edgeIsoperimetricConst` on a finite
nontrivial vertex type (`2 * S.ncard ≤ Nat.card V` form). -/
theorem le_edgeIsoperimetricConst_iff_two_mul (G : SimpleGraph V) {c : ℝ} :
    c ≤ G.edgeIsoperimetricConst ↔
      ∀ S : Set V, 1 ≤ S.ncard → 2 * S.ncard ≤ Nat.card V →
        c * (S.ncard : ℝ) ≤ ((G.edgeBoundarySet S).ncard : ℝ) := by
  rw [G.le_edgeIsoperimetricConst_iff]
  simp only [two_mul_ncard_le_natCard_iff]

/-- On a finite nontrivial vertex type, `0 < G.edgeIsoperimetricConst` iff `G` is connected. -/
theorem edgeIsoperimetricConst_pos_iff_connected (G : SimpleGraph V) :
    0 < G.edgeIsoperimetricConst ↔ G.Connected := by
  constructor
  · intro hpos
    refine ⟨fun u v ↦ ?_⟩
    by_contra hnr
    let C : Set V := {w : V | G.Reachable u w}
    have hC1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨u, Reachable.refl u⟩
    have hCc1 : 1 ≤ Cᶜ.ncard := (Set.ncard_pos (Set.toFinite Cᶜ)).mpr ⟨v, hnr⟩
    have hbdry : G.edgeBoundarySet C = ∅ := by
      ext e; refine Sym2.ind (fun a b ↦ ?_) e
      simp only [mem_edgeBoundarySet_mk, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hadj (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact hb (ha.trans hadj.reachable)
      · exact ha (hb.trans hadj.symm.reachable)
    have hcut := G.edgeIsoperimetricConst_mul_min_le_ncard_edgeBoundarySet C
    rw [hbdry, Set.ncard_empty, Nat.cast_zero] at hcut
    have hmin_pos : (0 : ℝ) < ((min C.ncard Cᶜ.ncard : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_min hC1 hCc1)
    linarith [mul_pos hpos hmin_pos]
  · intro hconn
    obtain ⟨S, h1, h2, hS⟩ := G.exists_isLeast_edgeIsoperimetricConst
    rw [hS]
    have hsum := ncard_add_ncard_compl_eq_natCard S
    have hSne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hScne : Sᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hBpos : 0 < (G.edgeBoundarySet S).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr
        (G.edgeBoundarySet_nonempty_of_connected hconn hSne hScne)
    exact div_pos (Nat.cast_pos.mpr hBpos) (Nat.cast_pos.mpr h1)

/-- On a finite nontrivial vertex type, `G.edgeIsoperimetricConst = 0` iff `G` is disconnected. -/
theorem edgeIsoperimetricConst_eq_zero_iff_not_connected (G : SimpleGraph V) :
    G.edgeIsoperimetricConst = 0 ↔ ¬ G.Connected := by
  rw [← G.edgeIsoperimetricConst_pos_iff_connected]
  have hnn := G.edgeIsoperimetricConst_nonneg
  constructor <;> intro h <;> linarith

end EdgeIsoperimetricNontrivial

/-- The complete graph `⊤` on `Fin 2` has edge-isoperimetric constant `1`. -/
theorem edgeIsoperimetricConst_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetricConst = 1 := by
  have hsingle : ∀ x : Fin 2,
      (((⊤ : SimpleGraph (Fin 2)).edgeBoundarySet {x}).ncard : ℝ) = 1 := fun x ↦ by
    have hset : (⊤ : SimpleGraph (Fin 2)).edgeBoundarySet {x} = {s(0, 1)} := by
      ext e; refine Sym2.ind (fun u v ↦ ?_) e
      rw [mem_edgeBoundarySet_mk]; fin_cases x <;> fin_cases u <;> fin_cases v <;> decide
    rw [hset, Set.ncard_singleton, Nat.cast_one]
  refine le_antisymm ?_ ?_
  · simpa [hsingle 0] using (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetricConst_le_of_two_mul_ncard_le
      (S := {(0 : Fin 2)}) (by simp) (by simp)
  · rw [(⊤ : SimpleGraph (Fin 2)).le_edgeIsoperimetricConst_iff_two_mul]
    intro S h1 h2
    have hcard2 : Nat.card (Fin 2) = 2 := by simp
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by omega : S.ncard = 1)
    simp [hsingle x]

/-! ### 2. Degrees and Edge-Boundary Slice Decomposition on `SimpleGraph.piBoxProd` -/

section PiBoxProdDegreesAndSlices

/-- Neighborhood cardinality additivity in a finite Cartesian box product `piBoxProd G`. -/
theorem ncard_neighborSet_piBoxProd {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    ((piBoxProd G).neighborSet x).ncard = ∑ i : ι, ((G i).neighborSet (x i)).ncard := by
  classical
  let _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  let f : (Σ i : ι, (G i).neighborSet (x i)) → (piBoxProd G).neighborSet x :=
    fun ⟨i, u, hu⟩ ↦ ⟨Function.update x i u, i, by simpa using hu, fun j hj ↦ by simp [hj]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨i₁, u₁, hu₁⟩ ⟨i₂, u₂, hu₂⟩ h ↦ ?_, fun ⟨y, i, hi, hj⟩ ↦ ?_⟩
    · have hval : Function.update x i₁ u₁ = Function.update x i₂ u₂ := congrArg Subtype.val h
      have hi : i₁ = i₂ := by
        by_contra hne
        have heq := congrFun hval i₁
        simp only [Function.update_self, Function.update_of_ne hne] at heq
        exact hu₁.ne heq.symm
      subst hi
      have hu : u₁ = u₂ := by simpa using congrFun hval i₁
      subst hu; rfl
    · refine ⟨⟨i, y i, hi⟩, Subtype.ext (funext fun j ↦ ?_)⟩
      dsimp only [f]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hj j hji]
  have hcard : Fintype.card ((piBoxProd G).neighborSet x) =
      Fintype.card (Σ i : ι, (G i).neighborSet (x i)) :=
    (Fintype.card_of_bijective hf).symm
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hcard, Fintype.card_sigma]

/-- Vertex-degree additivity in a finite Cartesian box product `piBoxProd G`. -/
@[simp]
theorem degree_piBoxProd {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] (x : ∀ i, V i) :
    (piBoxProd G).degree x = ∑ i : ι, (G i).degree (x i) := by
  simp only [← ncard_neighborSet, ncard_neighborSet_piBoxProd]

/-- Uniform upper bound on `(piBoxProd G).maxDegree` when every factor has maximum degree at most
`C`. -/
theorem maxDegree_piBoxProd_le {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] {C : ℕ} (hC : ∀ i, (G i).maxDegree ≤ C) :
    (piBoxProd G).maxDegree ≤ Fintype.card ι * C := by
  refine (piBoxProd G).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
  rw [degree_piBoxProd]
  calc
    ∑ i : ι, (G i).degree (x i) ≤ ∑ i : ι, (G i).maxDegree :=
      Finset.sum_le_sum fun i _ ↦ (G i).degree_le_maxDegree (x i)
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ ↦ hC i
    _ = Fintype.card ι * C := by simp

/-- Maximum-degree additivity on a Cartesian box product of nonempty finite simple graphs. -/
theorem maxDegree_piBoxProd {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    (piBoxProd G).maxDegree = ∑ i : ι, (G i).maxDegree := by
  refine le_antisymm ?_ ?_
  · refine (piBoxProd G).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
    rw [degree_piBoxProd]
    exact Finset.sum_le_sum fun i _ ↦ (G i).degree_le_maxDegree (x i)
  · choose v hv using fun i ↦ (G i).exists_maximal_degree_vertex
    calc
      ∑ i : ι, (G i).maxDegree = ∑ i : ι, (G i).degree (v i) :=
        Finset.sum_congr rfl fun i _ ↦ hv i
      _ = (piBoxProd G).degree v := (degree_piBoxProd G v).symm
      _ ≤ (piBoxProd G).maxDegree := (piBoxProd G).degree_le_maxDegree v

/-- Average-degree additivity on a Cartesian box product of nonempty finite simple graphs. -/
theorem averageDegree_piBoxProd {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    (piBoxProd G).averageDegree = ∑ i : ι, (G i).averageDegree := by
  have hne : Nonempty (∀ i, V i) := ⟨fun i ↦ Classical.arbitrary (V i)⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ i, V i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine mul_right_cancel₀ hcard_pos.ne' ?_
  rw [(piBoxProd G).averageDegree_mul_card_eq_sum_degrees]
  simp only [degree_piBoxProd, Nat.cast_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit_sum : (∑ x : (∀ j, V j), ((G i).degree (x i) : ℝ)) =
      ∑ p : V i × (∀ j : {j : ι // j ≠ i}, V j.val), ((G i).degree p.1 : ℝ) :=
    Fintype.sum_equiv (Equiv.piSplitAt i V) _ _ fun _ ↦ rfl
  have hsplit_card : Fintype.card (∀ j, V j) =
      Fintype.card (V i) * Fintype.card (∀ j : {j : ι // j ≠ i}, V j.val) := by
    rw [Fintype.card_congr (Equiv.piSplitAt i V), Fintype.card_prod]
  have hconst : ∀ u : V i,
      (∑ _w : (∀ j : {j : ι // j ≠ i}, V j.val), ((G i).degree u : ℝ)) =
        ((G i).degree u : ℝ) * (Fintype.card (∀ j : {j : ι // j ≠ i}, V j.val) : ℝ) := fun u ↦ by
    simp [mul_comm]
  rw [hsplit_sum, Fintype.sum_prod_type]
  simp_rw [hconst, ← Finset.sum_mul]
  rw [← (G i).averageDegree_mul_card_eq_sum_degrees, hsplit_card]
  push_cast; ring

/-- Bijection identity equating `(H.edgeBoundarySet A).ncard` with the natural cardinality of the
set of ordered adjacent crossing pairs `{(u, v) | H.Adj u v ∧ u ∈ A ∧ v ∉ A}`. -/
theorem ncard_orderedCrossing_eq_ncard_edgeBoundarySet {W : Type*} (H : SimpleGraph W)
    (A : Set W) :
    {p : W × W | H.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A}.ncard =
      (H.edgeBoundarySet A).ncard := by
  let C := {p : W × W | H.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A}
  let g : W × W → Sym2 W := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn g C := fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (h₂.2.2 h₁.2.1)
  have himg : g '' C = H.edgeBoundarySet A := by
    ext z; refine Sym2.ind (fun u v ↦ ?_) z
    simp only [Set.mem_image, mem_edgeBoundarySet_mk, C, g]
    refine ⟨?_, fun ⟨hadj, hcr⟩ ↦ ?_⟩
    · rintro ⟨⟨a, b⟩, ⟨hadj, ha, hb⟩, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨ha, hb⟩⟩
    · rcases hcr with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨(u, v), ⟨hadj, hu, hv⟩, rfl⟩
      · exact ⟨(v, u), ⟨hadj.symm, hv, hu⟩, Sym2.eq_swap⟩
  rw [← himg, Set.ncard_def, Set.ncard_def, hinj.encard_image]

/-- Coordinate slice $S_{i, w} \subseteq V_i$ of a subset $S \subseteq \prod_j V_j$ along
coordinate `i : ι` and complementary fiber `w : ∀ j : {j : ι // j ≠ i}, V j.1`. -/
def piBoxSlice {ι : Type*} {V : ι → Type*} (S : Set (∀ j, V j)) (i : ι)
    (w : ∀ j : {j : ι // j ≠ i}, V j.val) : Set (V i) :=
  {u : V i | ∃ x ∈ S, x i = u ∧ ∀ j : {j : ι // j ≠ i}, x j.val = w j}

/-- Definitional expansion of `SimpleGraph.piBoxSlice`. -/
theorem piBoxSlice_def {ι : Type*} {V : ι → Type*} (S : Set (∀ j, V j)) (i : ι)
    (w : ∀ j : {j : ι // j ≠ i}, V j.val) :
    piBoxSlice S i w =
      {u : V i | ∃ x ∈ S, x i = u ∧ ∀ j : {j : ι // j ≠ i}, x j.val = w j} := rfl

@[simp, grind =]
theorem mem_piBoxSlice_iff {ι : Type*} {V : ι → Type*} {S : Set (∀ j, V j)} {i : ι}
    {w : ∀ j : {j : ι // j ≠ i}, V j.val} {u : V i} :
    u ∈ piBoxSlice S i w ↔ ∃ x ∈ S, x i = u ∧ ∀ j : {j : ι // j ≠ i}, x j.val = w j :=
  Iff.rfl

/-- Under `[DecidableEq ι]`, membership in `piBoxSlice S i w` coincides with membership of
`(Equiv.piSplitAt i V).symm (u, w)` in `S`. -/
theorem mem_piBoxSlice_iff_piSplitAt {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (S : Set (∀ j, V j)) (i : ι) (w : ∀ j : {j : ι // j ≠ i}, V j.val) (u : V i) :
    u ∈ piBoxSlice S i w ↔ (Equiv.piSplitAt i V).symm (u, w) ∈ S := by
  rw [mem_piBoxSlice_iff]
  refine ⟨fun ⟨x, hxS, hxi, hxj⟩ ↦ ?_, fun hx ↦
    ⟨(Equiv.piSplitAt i V).symm (u, w), hx, by simp, fun j ↦ by simp [j.property]⟩⟩
  have hx : (Equiv.piSplitAt i V).symm (u, w) = x := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [hji, hxj ⟨j, hji⟩]
  rwa [hx]

/-- Coordinate slice decomposition of the edge boundary cardinality in `SimpleGraph.piBoxProd`. -/
theorem ncard_edgeBoundarySet_piBoxProd {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) (S : Set (∀ i, V i)) :
    ((piBoxProd G).edgeBoundarySet S).ncard =
      ∑ i : ι, ∑ w : (∀ j : {j : ι // j ≠ i}, V j.val),
        ((G i).edgeBoundarySet (piBoxSlice S i w)).ncard := by
  classical
  rw [← ncard_orderedCrossing_eq_ncard_edgeBoundarySet]
  simp_rw [← ncard_orderedCrossing_eq_ncard_edgeBoundarySet]
  let CrossProd :=
    {p : (∀ i, V i) × (∀ i, V i) | (piBoxProd G).Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S}
  let CrossFiber (i : ι) (w : ∀ j : {j : ι // j ≠ i}, V j.val) :=
    {q : V i × V i | (G i).Adj q.1 q.2 ∧ q.1 ∈ piBoxSlice S i w ∧ q.2 ∉ piBoxSlice S i w}
  let f : (Σ (i : ι) (w : ∀ j : {j : ι // j ≠ i}, V j.val), CrossFiber i w) → CrossProd :=
    fun ⟨i, w, ⟨(u, v), huv, huS, hvS⟩⟩ ↦
      ⟨((Equiv.piSplitAt i V).symm (u, w), (Equiv.piSplitAt i V).symm (v, w)),
        ⟨i, by simpa using huv, fun j hj ↦ by simp [hj]⟩,
        (mem_piBoxSlice_iff_piSplitAt S i w u).mp huS,
        fun hy ↦ hvS ((mem_piBoxSlice_iff_piSplitAt S i w v).mpr hy)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      rcases a with ⟨i₁, w₁, ⟨⟨u₁, v₁⟩, huv₁, _, _⟩⟩
      rcases b with ⟨i₂, w₂, ⟨⟨u₂, v₂⟩, _, _, _⟩⟩
      have hx : (Equiv.piSplitAt i₁ V).symm (u₁, w₁) = (Equiv.piSplitAt i₂ V).symm (u₂, w₂) :=
        congrArg (Prod.fst ∘ Subtype.val) h
      have hy : (Equiv.piSplitAt i₁ V).symm (v₁, w₁) = (Equiv.piSplitAt i₂ V).symm (v₂, w₂) :=
        congrArg (Prod.snd ∘ Subtype.val) h
      have hi : i₁ = i₂ := by
        by_contra hne
        have hx1 := congrFun hx i₁
        have hy1 := congrFun hy i₁
        simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte, hne] at hx1 hy1
        exact huv₁.ne (hx1.trans hy1.symm)
      subst hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Equiv.piSplitAt i₁ V).symm.injective hx)
      obtain ⟨rfl, -⟩ := Prod.mk.inj ((Equiv.piSplitAt i₁ V).symm.injective hy)
      rfl
    · rintro ⟨⟨x, y⟩, ⟨i, hadj, heq⟩, hxS, hyS⟩
      let w : ∀ j : {j : ι // j ≠ i}, V j.val := fun j ↦ x j.val
      have hxw : (Equiv.piSplitAt i V).symm (x i, w) = x := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [w, hji]
      have hyw : (Equiv.piSplitAt i V).symm (y i, w) = y := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [Equiv.piSplitAt_symm_apply, hji, ↓reduceDIte, w]
          exact heq j hji
      refine ⟨⟨i, w, ⟨(x i, y i), hadj, ?_, ?_⟩⟩, Subtype.ext (Prod.ext hxw hyw)⟩
      · rw [mem_piBoxSlice_iff_piSplitAt, hxw]; exact hxS
      · rw [mem_piBoxSlice_iff_piSplitAt, hyw]; exact hyS
  have hcard : Fintype.card CrossProd =
      Fintype.card (Σ (i : ι) (w : ∀ j : {j : ι // j ≠ i}, V j.val), CrossFiber i w) :=
    (Fintype.card_of_bijective hf).symm
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hcard, Fintype.card_sigma]
  simp only [Fintype.card_sigma, CrossFiber]

/-- Edge-boundary cardinality of a coordinate cylinder `{x | x i ∈ A}` in `piBoxProd G`. -/
theorem ncard_edgeBoundarySet_piBoxProd_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) (i : ι) (A : Set (V i)) :
    ((piBoxProd G).edgeBoundarySet {x : ∀ j, V j | x i ∈ A}).ncard =
      Fintype.card (∀ j : {j : ι // j ≠ i}, V j.val) * ((G i).edgeBoundarySet A).ncard := by
  rw [ncard_edgeBoundarySet_piBoxProd, Finset.sum_eq_single i]
  · have hslice : ∀ w : (∀ j : {j : ι // j ≠ i}, V j.val),
        piBoxSlice {x : ∀ j, V j | x i ∈ A} i w = A := fun w ↦ by
      ext u; rw [mem_piBoxSlice_iff_piSplitAt]; simp
    simp [hslice]
  · intro k _ hki
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ⟨i, Ne.symm hki⟩ ∈ A
    · have huniv : piBoxSlice {x : ∀ j, V j | x i ∈ A} k w = Set.univ := by
        ext u; rw [mem_piBoxSlice_iff_piSplitAt]; simp [Ne.symm hki, hw]
      rw [huniv, edgeBoundarySet_univ, Set.ncard_empty]
    · have hemp : piBoxSlice {x : ∀ j, V j | x i ∈ A} k w = ∅ := by
        ext u; rw [mem_piBoxSlice_iff_piSplitAt]; simp [Ne.symm hki, hw]
      rw [hemp, edgeBoundarySet_empty, Set.ncard_empty]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end PiBoxProdDegreesAndSlices

/-! ### 3. Chung–Tetali Product Isoperimetric Theorem and Hypercube Witnesses -/

section ChungTetali

private lemma nontrivial_pi_of_nonempty {ι : Type*} [Nonempty ι] {V : ι → Type*}
    [∀ i, Nontrivial (V i)] : Nontrivial (∀ i, V i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, b, hab⟩ := exists_pair_ne (V i₀)
  let x₀ : ∀ i, V i := fun i ↦ Classical.arbitrary (V i)
  refine ⟨Function.update x₀ i₀ a, Function.update x₀ i₀ b, fun h ↦ hab ?_⟩
  simpa using congrFun h i₀

/-- **Chung–Tetali upper bound (single factor)**: for every coordinate `i : ι`, the edge
isoperimetric constant of `piBoxProd G` is at most `(G i).edgeIsoperimetricConst`. -/
theorem edgeIsoperimetricConst_piBoxProd_le {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ j, Finite (V j)] [∀ j, Nontrivial (V j)] (G : ∀ j, SimpleGraph (V j)) (i : ι) :
    (piBoxProd G).edgeIsoperimetricConst ≤ (G i).edgeIsoperimetricConst := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ j, Fintype (V j) := fun j ↦ Fintype.ofFinite (V j)
  obtain ⟨A, hA1, hA2, hGA⟩ := (G i).exists_isLeast_edgeIsoperimetricConst
  let R := ∀ j : {j : ι // j ≠ i}, V j.val
  have hR_ne : Nonempty R := ⟨fun j ↦ Classical.arbitrary (V j.val)⟩
  let M : ℕ := Fintype.card R
  have hM_pos : 1 ≤ M := Fintype.card_pos
  let S : Set (∀ j, V j) := {x | x i ∈ A}
  have hS_card : S.ncard = A.ncard * M := by
    have himg : Equiv.piSplitAt i V '' S = A ×ˢ (Set.univ : Set R) := by
      ext ⟨u, w⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun ⟨x, hx, heq⟩ ↦ (show x i = u from congrArg Prod.fst heq) ▸ hx,
        fun hu ↦ ⟨(Equiv.piSplitAt i V).symm (u, w), by simp [S, hu], by simp⟩⟩
    rw [← Set.ncard_image_of_injective S (Equiv.piSplitAt i V).injective, himg, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hprod_card : Nat.card (∀ j, V j) = Nat.card (V i) * M := by
    simp only [Nat.card_eq_fintype_card, M, R]
    rw [Fintype.card_congr (Equiv.piSplitAt i V), Fintype.card_prod]
  have hS1 : 1 ≤ S.ncard := hS_card ▸ Nat.mul_pos hA1 hM_pos
  have hS2 : 2 * S.ncard ≤ Nat.card (∀ j, V j) := by
    rw [hS_card, hprod_card, ← mul_assoc]; exact Nat.mul_le_mul_right M hA2
  calc
    (piBoxProd G).edgeIsoperimetricConst
        ≤ (((piBoxProd G).edgeBoundarySet S).ncard : ℝ) / (S.ncard : ℝ) :=
          (piBoxProd G).edgeIsoperimetricConst_le_of_two_mul_ncard_le hS1 hS2
    _ = ((M * ((G i).edgeBoundarySet A).ncard : ℕ) : ℝ) / ((A.ncard * M : ℕ) : ℝ) := by
          rw [ncard_edgeBoundarySet_piBoxProd_cylinder G i A, hS_card]
    _ = (((G i).edgeBoundarySet A).ncard : ℝ) / (A.ncard : ℝ) := by
          have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; rw [mul_comm (A.ncard : ℝ) (M : ℝ)]
          exact mul_div_mul_left _ _ hMR
    _ = (G i).edgeIsoperimetricConst := hGA.symm

/-- **Chung–Tetali upper bound (minimum over factors)**: on a nonempty finite index type `ι`,
`(piBoxProd G).edgeIsoperimetricConst ≤ min_{i ∈ ι} (G i).edgeIsoperimetricConst`. -/
theorem edgeIsoperimetricConst_piBoxProd_le_inf' {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] (G : ∀ i, SimpleGraph (V i)) :
    (piBoxProd G).edgeIsoperimetricConst ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (G i).edgeIsoperimetricConst) :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ edgeIsoperimetricConst_piBoxProd_le G i

private lemma sum_sum_abs_ite_sub {α : Type*} [Fintype α] (A : Set α) [DecidablePred (· ∈ A)] :
    (∑ x : α, ∑ y : α, |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)|) =
      2 * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) := by
  classical
  let B : Finset α := A.toFinset
  have hB : B.card = A.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hBc : Bᶜ.card = Aᶜ.ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_compl, Set.coe_toFinset]
  have hterm : ∀ x y : α,
      |(if x ∈ A then (1 : ℝ) else 0) - (if y ∈ A then 1 else 0)| =
        (if x ∈ B then 1 else 0) * (if y ∈ Bᶜ then 1 else 0) +
          (if x ∈ Bᶜ then 1 else 0) * (if y ∈ B then 1 else 0) := fun x y ↦ by
    have hxB : x ∈ B ↔ x ∈ A := Set.mem_toFinset
    have hyB : y ∈ B ↔ y ∈ A := Set.mem_toFinset
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [Finset.mem_compl, hxB, hyB, hx, hy]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hB, hBc]
  ring

private lemma abs_sub_le_sum_range (g : ℕ → ℝ) (n : ℕ) :
    |g 0 - g n| ≤ ∑ r ∈ Finset.range n, |g r - g (r + 1)| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      |g 0 - g (m + 1)| = |(g 0 - g m) + (g m - g (m + 1))| := by ring_nf
      _ ≤ |g 0 - g m| + |g m - g (m + 1)| := abs_add_le _ _
      _ ≤ (∑ r ∈ Finset.range m, |g r - g (r + 1)|) + |g m - g (m + 1)| := by gcongr

private lemma half_mul_inf'_le_edgeIsoperimetricConst_piBoxProd_fin {n : ℕ} (hn : 1 ≤ n)
    {W : Fin n → Type*} [∀ k, Finite (W k)] [∀ k, Nontrivial (W k)]
    (H : ∀ k, SimpleGraph (W k)) :
    (1 / 2 : ℝ) * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun k ↦ (H k).edgeIsoperimetricConst) ≤
      (piBoxProd H).edgeIsoperimetricConst := by
  classical
  let _ : ∀ k, Fintype (W k) := fun k ↦ Fintype.ofFinite (W k)
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnt_P : Nontrivial (∀ k : Fin n, W k) := nontrivial_pi_of_nonempty
  set i₀ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne_fin)
    (fun k ↦ (H k).edgeIsoperimetricConst)
  have hi₀_nonneg : 0 ≤ i₀ :=
    Finset.le_inf' _ _ fun k _ ↦ (H k).edgeIsoperimetricConst_nonneg
  have hi₀_le : ∀ k : Fin n, i₀ ≤ (H k).edgeIsoperimetricConst :=
    fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
  rw [(piBoxProd H).le_edgeIsoperimetricConst_iff_two_mul]
  intro S _ hS2
  let f : (∀ k : Fin n, W k) → ℝ := fun x ↦ if x ∈ S then 1 else 0
  let hybrid : (∀ k : Fin n, W k) → (∀ k : Fin n, W k) → ℕ → (∀ k : Fin n, W k) :=
    fun x y m j ↦ if (j : ℕ) < m then y j else x j
  have hstep1 : (∑ x : (∀ k, W k), ∑ y : (∀ k, W k), |f x - f y|) =
      2 * (S.ncard : ℝ) * (Sᶜ.ncard : ℝ) := sum_sum_abs_ite_sub S
  have hstep2 : ∀ x y : (∀ k, W k),
      |f x - f y| ≤ ∑ k : Fin n, |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))| := by
    intro x y
    have hx0 : hybrid x y 0 = x := funext fun j ↦ by simp [hybrid]
    have hyn : hybrid x y n = y := funext fun j ↦ by simp [hybrid, j.isLt]
    calc
      |f x - f y| = |f (hybrid x y 0) - f (hybrid x y n)| := by rw [hx0, hyn]
      _ ≤ ∑ r ∈ Finset.range n, |f (hybrid x y r) - f (hybrid x y (r + 1))| :=
          abs_sub_le_sum_range (fun r ↦ f (hybrid x y r)) n
      _ = ∑ k : Fin n, |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))| :=
          (Fin.sum_univ_eq_sum_range _ n).symm
  let R : Fin n → Type _ := fun k ↦ ∀ j : {j : Fin n // j ≠ k}, W j.val
  have hstep34 : ∀ k : Fin n,
      i₀ * (∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
          |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))|) ≤
        2 * (Fintype.card (∀ m, W m) : ℝ) *
          ∑ w : R k, (((H k).edgeBoundarySet (piBoxSlice S k w)).ncard : ℝ) := by
    intro k
    let ek : ((∀ m, W m) × (∀ m, W m)) ≃ (R k × R k) × (W k × W k) :=
      { toFun := fun ⟨x, y⟩ ↦
          ((fun j ↦ if (j.val : ℕ) < (k : ℕ) then y j.val else x j.val,
            fun j ↦ if (j.val : ℕ) < (k : ℕ) then x j.val else y j.val), (x k, y k))
        invFun := fun ⟨⟨w, z⟩, ⟨u, v⟩⟩ ↦
          ((Equiv.piSplitAt k W).symm (u, fun j ↦ if (j.val : ℕ) < (k : ℕ) then z j else w j),
           (Equiv.piSplitAt k W).symm (v, fun j ↦ if (j.val : ℕ) < (k : ℕ) then w j else z j))
        left_inv := fun ⟨x, y⟩ ↦ by
          ext j
          · by_cases hjk : j = k
            · subst hjk; simp
            · simp only [Equiv.piSplitAt_symm_apply, hjk, ↓reduceDIte]; split_ifs <;> rfl
          · by_cases hjk : j = k
            · subst hjk; simp
            · simp only [Equiv.piSplitAt_symm_apply, hjk, ↓reduceDIte]; split_ifs <;> rfl
        right_inv := fun ⟨⟨w, z⟩, ⟨u, v⟩⟩ ↦ by
          refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) (Prod.ext ?_ ?_)
          · simp only [Equiv.piSplitAt_symm_apply, j.property, ↓reduceDIte]; split_ifs <;> rfl
          · simp only [Equiv.piSplitAt_symm_apply, j.property, ↓reduceDIte]; split_ifs <;> rfl
          · simp
          · simp }
    have hz_left : ∀ x y : (∀ m, W m),
        hybrid x y k.val = (Equiv.piSplitAt k W).symm ((ek (x, y)).2.1, (ek (x, y)).1.1) := by
      intro x y; ext j; by_cases hjk : j = k
      · subst hjk; simp [hybrid, ek]
      · simp [hybrid, ek, hjk]
    have hz_right : ∀ x y : (∀ m, W m),
        hybrid x y (k.val + 1) =
          (Equiv.piSplitAt k W).symm ((ek (x, y)).2.2, (ek (x, y)).1.1) := by
      intro x y; ext j; by_cases hjk : j = k
      · subst hjk; simp [hybrid, ek]
      · have hjne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
        have hlt : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by omega
        simp [hybrid, ek, hjk, hlt]
    have hreindex : (∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
          |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))|) =
        (Fintype.card (R k) : ℝ) * ∑ w : R k,
          2 * ((piBoxSlice S k w).ncard : ℝ) * (((piBoxSlice S k w)ᶜ).ncard : ℝ) := by
      rw [← Fintype.sum_prod_type']
      simp_rw [hz_left, hz_right]
      rw [Fintype.sum_equiv ek _
        (fun q : (R k × R k) × (W k × W k) ↦
          |f ((Equiv.piSplitAt k W).symm (q.2.1, q.1.1)) -
            f ((Equiv.piSplitAt k W).symm (q.2.2, q.1.1))|) (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hf_slice : ∀ u : W k,
          f ((Equiv.piSplitAt k W).symm (u, w)) =
            if u ∈ piBoxSlice S k w then (1 : ℝ) else 0 := fun u ↦ by
        simp only [f, mem_piBoxSlice_iff_piSplitAt]
      simp_rw [hf_slice]
      exact sum_sum_abs_ite_sub (piBoxSlice S k w)
    have hcard_split : Fintype.card (R k) * Nat.card (W k) = Fintype.card (∀ m, W m) := by
      rw [Nat.card_eq_fintype_card, mul_comm, ← Fintype.card_prod,
        ← Fintype.card_congr (Equiv.piSplitAt k W)]
    rw [hreindex]
    calc
      i₀ * ((Fintype.card (R k) : ℝ) * ∑ w : R k,
          2 * ((piBoxSlice S k w).ncard : ℝ) * (((piBoxSlice S k w)ᶜ).ncard : ℝ))
          = 2 * (Fintype.card (R k) : ℝ) * ∑ w : R k,
              (i₀ * ((piBoxSlice S k w).ncard : ℝ) * (((piBoxSlice S k w)ᶜ).ncard : ℝ)) := by
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ ≤ 2 * (Fintype.card (R k) : ℝ) * ∑ w : R k,
            ((Nat.card (W k) : ℝ) * (((H k).edgeBoundarySet (piBoxSlice S k w)).ncard : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
            calc
              i₀ * ((piBoxSlice S k w).ncard : ℝ) * (((piBoxSlice S k w)ᶜ).ncard : ℝ)
                  ≤ (H k).edgeIsoperimetricConst *
                      ((piBoxSlice S k w).ncard : ℝ) * (((piBoxSlice S k w)ᶜ).ncard : ℝ) := by
                    have h1 := mul_le_mul_of_nonneg_right (hi₀_le k)
                      (by positivity : (0 : ℝ) ≤
                        ((piBoxSlice S k w).ncard : ℝ) * (((piBoxSlice S k w)ᶜ).ncard : ℝ))
                    linarith
              _ ≤ (Nat.card (W k) : ℝ) *
                    (((H k).edgeBoundarySet (piBoxSlice S k w)).ncard : ℝ) :=
                    (H k).edgeIsoperimetricConst_mul_ncard_mul_ncard_compl_le (piBoxSlice S k w)
      _ = 2 * (Fintype.card (∀ m, W m) : ℝ) *
            ∑ w : R k, (((H k).edgeBoundarySet (piBoxSlice S k w)).ncard : ℝ) := by
            rw [← Finset.mul_sum, ← hcard_split]; push_cast; ring
  have hcomm_sum :
      i₀ * (∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
          ∑ k : Fin n, |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))|) =
        ∑ k : Fin n, i₀ * ∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
          |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))| := by
    have hsw : (∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
          ∑ k : Fin n, |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))|) =
        ∑ k : Fin n, ∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
          |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))| := by
      trans ∑ x : (∀ m, W m), ∑ k : Fin n, ∑ y : (∀ m, W m),
          |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))|
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hsw, Finset.mul_sum]
  have hstep5 : 2 * i₀ * (S.ncard : ℝ) * (Sᶜ.ncard : ℝ) ≤
      2 * (Fintype.card (∀ m, W m) : ℝ) * (((piBoxProd H).edgeBoundarySet S).ncard : ℝ) := by
    calc
      2 * i₀ * (S.ncard : ℝ) * (Sᶜ.ncard : ℝ)
          = i₀ * (∑ x : (∀ m, W m), ∑ y : (∀ m, W m), |f x - f y|) := by rw [hstep1]; ring
      _ ≤ i₀ * ∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
            ∑ k : Fin n, |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))| :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hstep2 x y) hi₀_nonneg
      _ = ∑ k : Fin n, i₀ * ∑ x : (∀ m, W m), ∑ y : (∀ m, W m),
            |f (hybrid x y k.val) - f (hybrid x y (k.val + 1))| := hcomm_sum
      _ ≤ ∑ k : Fin n, 2 * (Fintype.card (∀ m, W m) : ℝ) *
            ∑ w : R k, (((H k).edgeBoundarySet (piBoxSlice S k w)).ncard : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hstep34 k
      _ = 2 * (Fintype.card (∀ m, W m) : ℝ) *
            (((piBoxProd H).edgeBoundarySet S).ncard : ℝ) := by
            rw [← Finset.mul_sum, ncard_edgeBoundarySet_piBoxProd]; push_cast; rfl
  have hsum_P : S.ncard + Sᶜ.ncard = Fintype.card (∀ m, W m) := by
    rw [← Nat.card_eq_fintype_card]; exact ncard_add_ncard_compl_eq_natCard S
  have hSc_ge : Fintype.card (∀ m, W m) ≤ 2 * Sᶜ.ncard := by
    rw [Nat.card_eq_fintype_card] at hS2; omega
  have hSc_ge_R : (Fintype.card (∀ m, W m) : ℝ) ≤ 2 * (Sᶜ.ncard : ℝ) := by exact_mod_cast hSc_ge
  have hP_pos : (0 : ℝ) < (Fintype.card (∀ m, W m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hP_pos
  calc
    (Fintype.card (∀ m, W m) : ℝ) * ((1 / 2 : ℝ) * i₀ * (S.ncard : ℝ))
        = (1 / 2 : ℝ) * (i₀ * (S.ncard : ℝ)) * (Fintype.card (∀ m, W m) : ℝ) := by ring
    _ ≤ (1 / 2 : ℝ) * (i₀ * (S.ncard : ℝ)) * (2 * (Sᶜ.ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hSc_ge_R (by positivity)
    _ = (1 / 2 : ℝ) * (2 * i₀ * (S.ncard : ℝ) * (Sᶜ.ncard : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 * (Fintype.card (∀ m, W m) : ℝ) *
          (((piBoxProd H).edgeBoundarySet S).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep5 (by positivity)
    _ = (Fintype.card (∀ m, W m) : ℝ) * (((piBoxProd H).edgeBoundarySet S).ncard : ℝ) := by ring

/-- **Chung–Tetali product isoperimetric theorem (lower bound)**: for any finite nonempty family of
finite nontrivial simple graphs `G`, `(1 / 2) * min_{i ∈ ι} i(G_i) ≤ i(piBoxProd G)`. -/
theorem half_mul_inf'_le_edgeIsoperimetricConst_piBoxProd {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] (G : ∀ i, SimpleGraph (V i)) :
    (1 / 2 : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (G i).edgeIsoperimetricConst) ≤
      (piBoxProd G).edgeIsoperimetricConst := by
  classical
  let n : ℕ := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let H : ∀ k : Fin n, SimpleGraph (V (e.symm k)) := fun k ↦ G (e.symm k)
  let fP : (∀ i : ι, V i) → (∀ k : Fin n, V (e.symm k)) := fun x k ↦ x (e.symm k)
  have hfP : Function.Bijective fP := by
    refine ⟨fun x y h ↦ funext fun i ↦ ?_, fun z ↦ ⟨fun i ↦ e.symm_apply_apply i ▸ z (e i), ?_⟩⟩
    · have hk := congrFun h (e i)
      dsimp only [fP] at hk
      rwa [e.symm_apply_apply] at hk
    · funext k
      dsimp only [fP]
      have hgen : ∀ (m : Fin n) (hm : m = k) (h1 : e.symm m = e.symm k),
          (h1 ▸ z m : V (e.symm k)) = z k := by
        rintro m rfl h1; rfl
      exact hgen (e (e.symm k)) (e.apply_symm_apply k) (e.symm_apply_apply (e.symm k))
  let φ : piBoxProd G ≃g piBoxProd H :=
    { toEquiv := Equiv.ofBijective fP hfP
      map_rel_iff' := fun {x y} ↦ by
        simp only [piBoxProd_adj, H, Equiv.ofBijective_apply, fP]
        refine ⟨fun ⟨k, hadj, heq⟩ ↦ ⟨e.symm k, hadj, fun j hj ↦ ?_⟩,
          fun ⟨i, hadj, heq⟩ ↦ ⟨e i, ?_, fun m hm ↦ heq (e.symm m) fun h ↦ hm ?_⟩⟩
        · have hne : e j ≠ k := fun h ↦ hj (h ▸ (e.symm_apply_apply j).symm)
          have h := heq (e j) hne
          rwa [e.symm_apply_apply] at h
        · have h : e.symm (e i) = i := e.symm_apply_apply i
          exact h.symm ▸ hadj
        · rw [← h, e.apply_symm_apply] }
  have hinf_eq :
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (G i).edgeIsoperimetricConst) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun k ↦ (H k).edgeIsoperimetricConst) := by
    refine le_antisymm
      (Finset.le_inf' _ _ fun k _ ↦ Finset.inf'_le _ (Finset.mem_univ (e.symm k)))
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    have hi : (G i).edgeIsoperimetricConst = (H (e i)).edgeIsoperimetricConst := by
      dsimp only [H]; rw [e.symm_apply_apply]
    rw [hi]; exact Finset.inf'_le _ (Finset.mem_univ (e i))
  rw [hinf_eq, φ.edgeIsoperimetricConst_eq]
  exact half_mul_inf'_le_edgeIsoperimetricConst_piBoxProd_fin hn H

/-- **Chung–Tetali upper bound for $d$-fold box powers** (`1 ≤ d`). -/
theorem edgeIsoperimetricConst_boxPower_le {d : ℕ} (hd : 1 ≤ d) {V : Type*} [Finite V]
    [Nontrivial V] (G : SimpleGraph V) :
    (boxPower d G).edgeIsoperimetricConst ≤ G.edgeIsoperimetricConst := by
  rw [boxPower_def]
  exact edgeIsoperimetricConst_piBoxProd_le (fun _ : Fin d ↦ G) ⟨0, hd⟩

/-- **Chung–Tetali lower bound for $d$-fold box powers** (`1 ≤ d`):
`(1 / 2) * G.edgeIsoperimetricConst ≤ (boxPower d G).edgeIsoperimetricConst`. -/
theorem half_mul_le_edgeIsoperimetricConst_boxPower {d : ℕ} (hd : 1 ≤ d) {V : Type*} [Finite V]
    [Nontrivial V] (G : SimpleGraph V) :
    (1 / 2 : ℝ) * G.edgeIsoperimetricConst ≤ (boxPower d G).edgeIsoperimetricConst := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [boxPower_def]
  have hle := half_mul_inf'_le_edgeIsoperimetricConst_piBoxProd (fun _ : Fin d ↦ G)
  rwa [Finset.inf'_const] at hle

/-- Nontriviality witness for the vertex set `Fin d → Fin 2` of the $d$-dimensional binary
hypercube (`1 ≤ d`). -/
theorem nontrivial_boxPower_top_fin_two {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (Fin d → Fin 2) :=
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  nontrivial_pi_of_nonempty

/-- Exact maximum degree `d` of `boxPower d (⊤ : SimpleGraph (Fin 2))`. -/
theorem maxDegree_boxPower_top_fin_two (d : ℕ) :
    (boxPower d (⊤ : SimpleGraph (Fin 2))).maxDegree = d := by
  have htop : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  change (piBoxProd fun _ : Fin d ↦ (⊤ : SimpleGraph (Fin 2))).maxDegree = d
  rw [maxDegree_piBoxProd]; simp [htop]

/-- Exact average degree `d` of `boxPower d (⊤ : SimpleGraph (Fin 2))`. -/
theorem averageDegree_boxPower_top_fin_two (d : ℕ) :
    (boxPower d (⊤ : SimpleGraph (Fin 2))).averageDegree = (d : ℝ) := by
  have htop : (⊤ : SimpleGraph (Fin 2)).averageDegree = 1 := by
    simp [averageDegree_top]
    norm_num
  change (piBoxProd fun _ : Fin d ↦ (⊤ : SimpleGraph (Fin 2))).averageDegree = (d : ℝ)
  rw [averageDegree_piBoxProd]; simp [htop]

private lemma ncard_edgeBoundarySet_boxPower_succ_ge {m : ℕ}
    (S : Set (Fin (m + 1) → Fin 2)) :
    ((boxPower m (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet {w | Fin.cons 0 w ∈ S}).ncard +
      ((boxPower m (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet {w | Fin.cons 1 w ∈ S}).ncard +
      (symmDiff {w | Fin.cons 0 w ∈ S} {w | Fin.cons 1 w ∈ S}).ncard ≤
      ((boxPower (m + 1) (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet S).ncard := by
  classical
  let S₀ : Set (Fin m → Fin 2) := {w | Fin.cons 0 w ∈ S}
  let S₁ : Set (Fin m → Fin 2) := {w | Fin.cons 1 w ∈ S}
  let Qm := boxPower m (⊤ : SimpleGraph (Fin 2))
  let Qsucc := boxPower (m + 1) (⊤ : SimpleGraph (Fin 2))
  rw [← ncard_orderedCrossing_eq_ncard_edgeBoundarySet Qm S₀,
    ← ncard_orderedCrossing_eq_ncard_edgeBoundarySet Qm S₁,
    ← ncard_orderedCrossing_eq_ncard_edgeBoundarySet Qsucc S]
  let Csucc := {p : (Fin (m + 1) → Fin 2) × (Fin (m + 1) → Fin 2) |
    Qsucc.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S}
  let C₀ := {p : (Fin m → Fin 2) × (Fin m → Fin 2) | Qm.Adj p.1 p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∉ S₀}
  let C₁ := {p : (Fin m → Fin 2) × (Fin m → Fin 2) | Qm.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁}
  let fc : Fin 2 → (Fin m → Fin 2) × (Fin m → Fin 2) →
      (Fin (m + 1) → Fin 2) × (Fin (m + 1) → Fin 2) :=
    fun b p ↦ (Fin.cons b p.1, Fin.cons b p.2)
  let fΔ : (Fin m → Fin 2) → (Fin (m + 1) → Fin 2) × (Fin (m + 1) → Fin 2) :=
    fun w ↦ if w ∈ S₀ then (Fin.cons 0 w, Fin.cons 1 w) else (Fin.cons 1 w, Fin.cons 0 w)
  have hfc_inj : ∀ b : Fin 2, Function.Injective (fc b) := fun b ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    exact Prod.ext (funext fun k ↦ by simpa [fc] using congrFun h1 k.succ)
      (funext fun k ↦ by simpa [fc] using congrFun h2 k.succ)
  have hfΔ_inj : Function.Injective fΔ := fun w₁ w₂ h ↦ funext fun k ↦ by
    have h1 := congrFun (congrArg Prod.fst h) k.succ
    by_cases hw₁ : w₁ ∈ S₀ <;> by_cases hw₂ : w₂ ∈ S₀ <;> simpa [fΔ, hw₁, hw₂] using h1
  have hsubc : ∀ (b : Fin 2) {A : Set (Fin m → Fin 2)} (hA : ∀ w, w ∈ A ↔ Fin.cons b w ∈ S),
      fc b '' {p | Qm.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A} ⊆ Csucc := by
    rintro b A hA _ ⟨⟨u, v⟩, ⟨⟨k, hk, heq⟩, hu, hv⟩, rfl⟩
    refine ⟨⟨k.succ, by simpa [fc] using hk, fun j hj ↦ ?_⟩, (hA u).mp hu,
      fun hv' ↦ hv ((hA v).mpr hv')⟩
    revert hj
    refine Fin.cases (fun _ ↦ rfl) (fun r hj ↦ ?_) j
    simpa [fc] using heq r fun h ↦ hj (congrArg Fin.succ h)
  have hsubΔ : fΔ '' symmDiff S₀ S₁ ⊆ Csucc := by
    rintro _ ⟨w, hw, rfl⟩
    have hadj01 : Qsucc.Adj (Fin.cons 0 w) (Fin.cons 1 w) := by
      refine ⟨0, by simp, fun j hj ↦ ?_⟩
      revert hj; exact Fin.cases (fun h ↦ False.elim (h rfl)) (fun _ _ ↦ rfl) j
    rcases Set.mem_symmDiff.mp hw with ⟨hw0, hw1⟩ | ⟨hw1, hw0⟩
    · simp only [fΔ, hw0, ↓reduceIte]; exact ⟨hadj01, hw0, hw1⟩
    · simp only [fΔ, hw0, ↓reduceIte]; exact ⟨hadj01.symm, hw1, hw0⟩
  have hdisj₀₁ : Disjoint (fc 0 '' C₀) (fc 1 '' C₁) := by
    refine Set.disjoint_left.mpr fun x ha hb ↦ ?_
    obtain ⟨_, _, h₁⟩ := ha; obtain ⟨_, _, h₂⟩ := hb
    have h0 := congrFun (congrArg Prod.fst (h₁.trans h₂.symm)) 0; simp [fc] at h0
  have hdisj_Δ : Disjoint (fc 0 '' C₀ ∪ fc 1 '' C₁) (fΔ '' symmDiff S₀ S₁) := by
    refine Set.disjoint_left.mpr fun x h01 hw ↦ ?_
    obtain ⟨w, _, h₂⟩ := hw
    rcases h01 with ⟨_, _, h₁⟩ | ⟨_, _, h₁⟩ <;>
      (have h := h₁.trans h₂.symm
       have ha := congrFun (congrArg Prod.fst h) 0
       have hb := congrFun (congrArg Prod.snd h) 0
       by_cases hw0 : w ∈ S₀ <;> simp [fc, fΔ, hw0] at ha hb)
  have hunion_sub : (fc 0 '' C₀ ∪ fc 1 '' C₁) ∪ fΔ '' symmDiff S₀ S₁ ⊆ Csucc :=
    Set.union_subset (Set.union_subset (hsubc 0 fun _ ↦ Iff.rfl) (hsubc 1 fun _ ↦ Iff.rfl)) hsubΔ
  calc
    C₀.ncard + C₁.ncard + (symmDiff S₀ S₁).ncard
        = (fc 0 '' C₀).ncard + (fc 1 '' C₁).ncard + (fΔ '' symmDiff S₀ S₁).ncard := by
          rw [Set.ncard_image_of_injective _ (hfc_inj 0),
            Set.ncard_image_of_injective _ (hfc_inj 1),
            Set.ncard_image_of_injective _ hfΔ_inj]
    _ = ((fc 0 '' C₀ ∪ fc 1 '' C₁) ∪ fΔ '' symmDiff S₀ S₁).ncard := by
          rw [← Set.ncard_union_eq hdisj₀₁ (Set.toFinite _) (Set.toFinite _),
            ← Set.ncard_union_eq hdisj_Δ (Set.toFinite _) (Set.toFinite _)]
    _ ≤ Csucc.ncard := Set.ncard_le_ncard hunion_sub (Set.toFinite _)

/-- Exact edge-isoperimetric constant `1` of the $d$-dimensional binary hypercube
`boxPower d (⊤ : SimpleGraph (Fin 2))` for every `1 ≤ d` (attaining the Chung–Tetali upper
bound). -/
theorem edgeIsoperimetricConst_boxPower_top_fin_two {d : ℕ} (hd : 1 ≤ d) :
    (boxPower d (⊤ : SimpleGraph (Fin 2))).edgeIsoperimetricConst = 1 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    rw [(boxPowerOneIso (⊤ : SimpleGraph (Fin 2))).edgeIsoperimetricConst_eq,
      edgeIsoperimetricConst_top_fin_two]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hm2 : 1 ≤ m + 1 + 1 := Nat.succ_pos (m + 1)
    have hle : (boxPower (m + 1 + 1) (⊤ : SimpleGraph (Fin 2))).edgeIsoperimetricConst ≤ 1 := by
      simpa [edgeIsoperimetricConst_top_fin_two] using
        edgeIsoperimetricConst_boxPower_le hm2 (⊤ : SimpleGraph (Fin 2))
    refine le_antisymm hle ?_
    have hih := ih hm1
    have hnt : Nontrivial (Fin (m + 1 + 1) → Fin 2) := nontrivial_boxPower_top_fin_two hm2
    rw [(boxPower (m + 1 + 1) (⊤ : SimpleGraph (Fin 2))).le_edgeIsoperimetricConst_iff_two_mul]
    intro S _ hS2
    rw [one_mul]
    have hcard_succ : Nat.card (Fin (m + 1 + 1) → Fin 2) =
        2 * Nat.card (Fin (m + 1) → Fin 2) := by
      simp [Nat.card_eq_fintype_card, pow_succ']
    rw [hcard_succ] at hS2
    have hS_split : S.ncard =
        ({w : Fin (m + 1) → Fin 2 | Fin.cons 0 w ∈ S}).ncard +
          ({w : Fin (m + 1) → Fin 2 | Fin.cons 1 w ∈ S}).ncard := by
      let eqv : (Fin 2 × (Fin (m + 1) → Fin 2)) ≃ (Fin (m + 1 + 1) → Fin 2) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun x ↦ (x 0, Fin.tail x)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun x ↦ Fin.cons_self_tail x }
      have hpre : eqv.symm '' S =
          ({0} ×ˢ {w | Fin.cons 0 w ∈ S}) ∪ ({1} ×ˢ {w | Fin.cons 1 w ∈ S}) := by
        ext ⟨b, w⟩
        simp only [Set.mem_image, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, eqv,
          Equiv.coe_fn_symm_mk, Set.mem_ofPred_eq]
        refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hb : x 0 = b := congrArg Prod.fst heq
          have hw : Fin.tail x = w := congrArg Prod.snd heq
          have hx_eq : Fin.cons b w = x := by rw [← hb, ← hw, Fin.cons_self_tail]
          rw [← hx_eq] at hx
          fin_cases b
          · exact Or.inl ⟨rfl, hx⟩
          · exact Or.inr ⟨rfl, hx⟩
        · rcases h with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
          · exact ⟨Fin.cons 0 w, hw, by simp⟩
          · exact ⟨Fin.cons 1 w, hw, by simp⟩
      have hdisj : Disjoint (({0} : Set (Fin 2)) ×ˢ {w : Fin (m + 1) → Fin 2 | Fin.cons 0 w ∈ S})
          (({1} : Set (Fin 2)) ×ˢ {w : Fin (m + 1) → Fin 2 | Fin.cons 1 w ∈ S}) :=
        Set.disjoint_left.mpr fun ⟨b, _⟩ h0 h1 ↦ by simp at h0 h1; omega
      rw [← Set.ncard_image_of_injective S eqv.symm.injective, hpre,
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, Set.ncard_singleton, one_mul, one_mul]
    have hbdry := ncard_edgeBoundarySet_boxPower_succ_ge S
    have hQm_bound : ∀ A : Set (Fin (m + 1) → Fin 2),
        2 * A.ncard ≤ Nat.card (Fin (m + 1) → Fin 2) →
          A.ncard ≤ ((boxPower (m + 1) (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet A).ncard := by
      intro A hA
      have hR := (boxPower (m + 1) (⊤ : SimpleGraph (Fin 2)))
        |>.edgeIsoperimetricConst_mul_ncard_le_of_two_mul_le hA
      rw [hih, one_mul] at hR; exact_mod_cast hR
    have hsym : ∀ A B : Set (Fin (m + 1) → Fin 2), A.ncard ≤ B.ncard + (symmDiff A B).ncard := by
      intro A B
      have hsub : A ⊆ B ∪ symmDiff A B := fun w hw ↦
        if hwB : w ∈ B then Or.inl hwB else Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hw, hwB⟩))
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le B _)
    have hsym₀ := hsym {w | Fin.cons 1 w ∈ S} {w | Fin.cons 0 w ∈ S}
    have hsym₁ := hsym {w | Fin.cons 0 w ∈ S} {w | Fin.cons 1 w ∈ S}
    rw [symmDiff_comm] at hsym₀
    suffices hnat : S.ncard ≤
        ((boxPower (m + 1 + 1) (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet S).ncard from
      Nat.cast_le.mpr hnat
    by_cases h0 : 2 * ({w : Fin (m + 1) → Fin 2 | Fin.cons 0 w ∈ S}).ncard ≤
        Nat.card (Fin (m + 1) → Fin 2)
    · by_cases h1 : 2 * ({w : Fin (m + 1) → Fin 2 | Fin.cons 1 w ∈ S}).ncard ≤
          Nat.card (Fin (m + 1) → Fin 2)
      · have b0 := hQm_bound _ h0; have b1 := hQm_bound _ h1; omega
      · have hsum₁ := ncard_add_ncard_compl_eq_natCard {w : Fin (m + 1) → Fin 2 | Fin.cons 1 w ∈ S}
        have b0 := hQm_bound _ h0
        have b1 := hQm_bound ({w : Fin (m + 1) → Fin 2 | Fin.cons 1 w ∈ S}ᶜ) (by omega)
        rw [(boxPower (m + 1) (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet_compl] at b1
        omega
    · have h1 : 2 * ({w : Fin (m + 1) → Fin 2 | Fin.cons 1 w ∈ S}).ncard ≤
          Nat.card (Fin (m + 1) → Fin 2) := by omega
      have hsum₀ := ncard_add_ncard_compl_eq_natCard {w : Fin (m + 1) → Fin 2 | Fin.cons 0 w ∈ S}
      have b1 := hQm_bound _ h1
      have b0 := hQm_bound ({w : Fin (m + 1) → Fin 2 | Fin.cons 0 w ∈ S}ᶜ) (by omega)
      rw [(boxPower (m + 1) (⊤ : SimpleGraph (Fin 2))).edgeBoundarySet_compl] at b0
      omega

/-- Connectedness of the $d$-dimensional binary hypercube `boxPower d (⊤ : SimpleGraph (Fin 2))`
for every `1 ≤ d`. -/
theorem connected_boxPower_top_fin_two {d : ℕ} (hd : 1 ≤ d) :
    (boxPower d (⊤ : SimpleGraph (Fin 2))).Connected := by
  have hnt : Nontrivial (Fin d → Fin 2) := nontrivial_boxPower_top_fin_two hd
  rw [← (boxPower d (⊤ : SimpleGraph (Fin 2))).edgeIsoperimetricConst_pos_iff_connected,
    edgeIsoperimetricConst_boxPower_top_fin_two hd]
  exact zero_lt_one

end ChungTetali

/-! ### 4. Largest Connected Component Order and Balanced-Cut Criterion -/

section LargestComponentOrder

variable {V W : Type*}

/-- The largest connected component order $L_1(G)$ of a simple graph `G`, defined as the supremum
of `c.supp.ncard` over all connected components `c : G.ConnectedComponent` (defaulting to `0` on
an empty vertex type). -/
noncomputable def largestComponentOrder (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ c : G.ConnectedComponent, m = c.supp.ncard}

/-- Definitional expansion of `SimpleGraph.largestComponentOrder`. -/
theorem largestComponentOrder_def (G : SimpleGraph V) :
    G.largestComponentOrder = sSup {m : ℕ | ∃ c : G.ConnectedComponent, m = c.supp.ncard} := rfl

/-- On an empty vertex type, `SimpleGraph.largestComponentOrder` vanishes. -/
@[simp]
theorem largestComponentOrder_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.largestComponentOrder = 0 := by
  have hemp : {m : ℕ | ∃ c : G.ConnectedComponent, m = c.supp.ncard} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, _⟩ ↦ by
      obtain ⟨v, -⟩ := c.exists_rep; exact isEmptyElim v
  rw [largestComponentOrder_def, hemp, sSup_empty]; rfl

private lemma ncard_connectedComponentMk_supp_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x : V) :
    (H.connectedComponentMk (φ x)).supp.ncard = (G.connectedComponentMk x).supp.ncard := by
  have himg : φ '' (G.connectedComponentMk x).supp = (H.connectedComponentMk (φ x)).supp := by
    ext y
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    refine ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ Reachable.map φ.toHom hz, fun hy ↦ ?_⟩
    obtain ⟨z, rfl⟩ := φ.surjective y
    exact ⟨z, by simpa using Reachable.map φ.symm.toHom hy, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- Graph isomorphisms preserve `SimpleGraph.largestComponentOrder`. -/
theorem Iso.largestComponentOrder_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.largestComponentOrder = H.largestComponentOrder := by
  rw [largestComponentOrder_def, largestComponentOrder_def]
  congr 1; ext m; constructor
  · rintro ⟨c, rfl⟩; obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨H.connectedComponentMk (e v), (ncard_connectedComponentMk_supp_iso e v).symm⟩
  · rintro ⟨d, rfl⟩; obtain ⟨w, rfl⟩ := d.exists_rep
    exact ⟨G.connectedComponentMk (e.symm w), (ncard_connectedComponentMk_supp_iso e.symm w).symm⟩

/-- On a nonempty vertex type, the edgeless graph `⊥` has largest connected component order `1`. -/
@[simp]
theorem largestComponentOrder_bot [Nonempty V] :
    (⊥ : SimpleGraph V).largestComponentOrder = 1 := by
  have hsupp : ∀ c : (⊥ : SimpleGraph V).ConnectedComponent, c.supp.ncard = 1 := fun c ↦ by
    induction c using ConnectedComponent.ind with | h v =>
    have hset : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
      ext w; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; simp
    rw [hset, Set.ncard_singleton]
  have hset_eq : {m : ℕ | ∃ c : (⊥ : SimpleGraph V).ConnectedComponent, m = c.supp.ncard} =
      {1} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨c, hm⟩ ↦ hm.trans (hsupp c), fun hm ↦ ?_⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨(⊥ : SimpleGraph V).connectedComponentMk v, hm.trans (hsupp _).symm⟩
  rw [largestComponentOrder_def, hset_eq, csSup_singleton]

end LargestComponentOrder

section LargestComponentOrderFinite

variable {V : Type*} [Finite V]

private lemma bddAbove_componentCardSet (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ c : G.ConnectedComponent, m = c.supp.ncard} :=
  ⟨Nat.card V, fun _ ⟨c, hm⟩ ↦ hm ▸
    (Set.ncard_le_ncard (Set.subset_univ c.supp) Set.finite_univ).trans
      (Set.ncard_univ V).le⟩

/-- On a finite vertex type, every connected component has cardinality at most
`G.largestComponentOrder`. -/
theorem ncard_supp_le_largestComponentOrder (G : SimpleGraph V) (c : G.ConnectedComponent) :
    c.supp.ncard ≤ G.largestComponentOrder :=
  le_csSup (bddAbove_componentCardSet G) ⟨c, rfl⟩

/-- On a finite vertex type, the connected component of any vertex `v` has cardinality at most
`G.largestComponentOrder`. -/
theorem ncard_connectedComponentMk_supp_le_largestComponentOrder (G : SimpleGraph V) (v : V) :
    (G.connectedComponentMk v).supp.ncard ≤ G.largestComponentOrder :=
  G.ncard_supp_le_largestComponentOrder (G.connectedComponentMk v)

/-- On a finite vertex type, `G.largestComponentOrder` is at most `Nat.card V`. -/
theorem largestComponentOrder_le_natCard (G : SimpleGraph V) :
    G.largestComponentOrder ≤ Nat.card V := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    rw [largestComponentOrder_def]
    exact csSup_le ⟨_, G.connectedComponentMk v, rfl⟩ fun _ ⟨c, hm⟩ ↦ hm ▸
      (Set.ncard_le_ncard (Set.subset_univ c.supp) Set.finite_univ).trans (Set.ncard_univ V).le
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    simp

/-- On a finite nonempty vertex type, some connected component attains
`G.largestComponentOrder`. -/
theorem exists_connectedComponent_ncard_eq_largestComponentOrder [Nonempty V]
    (G : SimpleGraph V) :
    ∃ c : G.ConnectedComponent, c.supp.ncard = G.largestComponentOrder := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨c, hc⟩ := Nat.sSup_mem
    (s := {m : ℕ | ∃ c : G.ConnectedComponent, m = c.supp.ncard})
    ⟨_, G.connectedComponentMk v, rfl⟩ (bddAbove_componentCardSet G)
  exact ⟨c, hc.symm⟩

/-- On a finite nonempty vertex type, `1 ≤ G.largestComponentOrder`. -/
theorem one_le_largestComponentOrder [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.largestComponentOrder := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : 1 ≤ (G.connectedComponentMk v).supp.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, by simp⟩
  exact hv.trans (G.ncard_connectedComponentMk_supp_le_largestComponentOrder v)

/-- Spanning-subgraph monotonicity of `SimpleGraph.largestComponentOrder` on a finite vertex
type. -/
theorem largestComponentOrder_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.largestComponentOrder ≤ H.largestComponentOrder := by
  by_cases hne : Nonempty V
  · obtain ⟨c, hc⟩ := G.exists_connectedComponent_ncard_eq_largestComponentOrder
    obtain ⟨v, rfl⟩ := c.exists_rep
    have hsub : (G.connectedComponentMk v).supp ⊆ (H.connectedComponentMk v).supp := fun w hw ↦ by
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
      exact hw.mono h
    rw [← hc]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (H.ncard_connectedComponentMk_supp_le_largestComponentOrder v)
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    simp

/-- On a finite vertex type, `G.largestComponentOrder = Nat.card V` iff `G` is preconnected. -/
theorem largestComponentOrder_eq_natCard_iff_preconnected (G : SimpleGraph V) :
    G.largestComponentOrder = Nat.card V ↔ G.Preconnected := by
  by_cases hne : Nonempty V
  · constructor
    · intro heq u v
      obtain ⟨c, hc⟩ := G.exists_connectedComponent_ncard_eq_largestComponentOrder
      rw [heq, ← Set.ncard_univ V] at hc
      have huniv : c.supp = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hc.ge Set.finite_univ
      have hu : G.connectedComponentMk u = c := by
        simpa [ConnectedComponent.mem_supp_iff] using (huniv ▸ Set.mem_univ u : u ∈ c.supp)
      have hv : G.connectedComponentMk v = c := by
        simpa [ConnectedComponent.mem_supp_iff] using (huniv ▸ Set.mem_univ v : v ∈ c.supp)
      exact ConnectedComponent.eq.mp (hu.trans hv.symm)
    · intro hpre
      obtain ⟨v⟩ := hne
      have huniv : (G.connectedComponentMk v).supp = Set.univ := by
        ext w
        simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true, ConnectedComponent.eq]
        exact hpre w v
      refine le_antisymm G.largestComponentOrder_le_natCard ?_
      have hle := G.ncard_connectedComponentMk_supp_le_largestComponentOrder v
      rwa [huniv, Set.ncard_univ] at hle
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    simp [Preconnected]

/-- On a finite nonempty vertex type, `G.largestComponentOrder = Nat.card V` iff `G` is
connected. -/
theorem largestComponentOrder_eq_natCard_iff_connected [Nonempty V] (G : SimpleGraph V) :
    G.largestComponentOrder = Nat.card V ↔ G.Connected := by
  rw [G.largestComponentOrder_eq_natCard_iff_preconnected]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

/-- **Balanced-cut component lower bound**: if `V` is partitioned into finitely many nonempty
pairwise disjoint `H`-connected clusters `C : ι → Set V` such that every union over `J : Set ι`
with volume between `Nat.card V / 3` and `2 * Nat.card V / 3` sends an edge of `H` to its
complement `⋃ j ∈ Jᶜ, C j`, then `(Nat.card V : ℝ) / 3 < (H.largestComponentOrder : ℝ)`. -/
theorem div_three_lt_largestComponentOrder_of_balanced_cut {ι : Type*} [Finite ι]
    (H : SimpleGraph V) (C : ι → Set V) (hC_ne : ∀ j, (C j).Nonempty)
    (hC_disj : (Set.univ : Set ι).PairwiseDisjoint C) (hC_union : ⋃ j, C j = Set.univ)
    (hC_conn : ∀ j, (H.induce (C j)).Connected)
    (hcut : ∀ J : Set ι,
      (Nat.card V : ℝ) / 3 ≤ ((⋃ j ∈ J, C j).ncard : ℝ) →
      ((⋃ j ∈ J, C j).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 →
      ∃ u ∈ ⋃ j ∈ J, C j, ∃ v ∈ ⋃ j ∈ Jᶜ, C j, H.Adj u v) :
    (Nat.card V : ℝ) / 3 < (H.largestComponentOrder : ℝ) := by
  classical
  by_contra hle_not
  push Not at hle_not
  have hne_V : Nonempty V := by
    by_contra hnot
    have hemp : IsEmpty V := not_nonempty_iff.mp hnot
    obtain ⟨u, _, _⟩ := hcut ∅ (by simp) (by simp)
    exact isEmptyElim u
  have hh_ge : (3 : ℝ) ≤ (Nat.card V : ℝ) := by
    have hL_R : (1 : ℝ) ≤ (H.largestComponentOrder : ℝ) := by
      exact_mod_cast H.one_le_largestComponentOrder
    linarith
  let Q : SimpleGraph ι :=
    { Adj := fun i j ↦ i ≠ j ∧ ∃ u ∈ C i, ∃ v ∈ C j, H.Adj u v
      symm.symm := fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩
      loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
  have hwalk_lift : ∀ {i j : ι}, Q.Walk i j → ∀ x ∈ C i, ∀ y ∈ C j, H.Reachable x y := by
    intro i j p
    induction p with
    | nil =>
      intro x hx y hy
      exact ((hC_conn _).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (Embedding.induce _).toHom
    | @cons a _ _ hadj _ ih =>
      intro x hx y hy
      obtain ⟨_, u, hu, v, hv, huv⟩ := hadj
      exact (((hC_conn a).preconnected ⟨x, hx⟩ ⟨u, hu⟩).map (Embedding.induce _).toHom
        |>.trans huv.reachable).trans (ih v hv y hy)
  have hcomp_le : ∀ d : Q.ConnectedComponent,
      ((⋃ j ∈ d.supp, C j).ncard : ℝ) ≤ (Nat.card V : ℝ) / 3 := fun d ↦ by
    obtain ⟨j₀, rfl⟩ := d.exists_rep
    obtain ⟨v₀, hv₀⟩ := hC_ne j₀
    have hsub : (⋃ j ∈ (Q.connectedComponentMk j₀).supp, C j) ⊆
        (H.connectedComponentMk v₀).supp := by
      rintro y ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, hy⟩
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hj ⊢
      obtain ⟨p⟩ := hj.symm
      exact (hwalk_lift p v₀ hv₀ y hy).symm
    have hncard : (⋃ j ∈ (Q.connectedComponentMk j₀).supp, C j).ncard ≤
        H.largestComponentOrder :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (H.ncard_connectedComponentMk_supp_le_largestComponentOrder v₀)
    exact (Nat.cast_le.mpr hncard).trans hle_not
  have hfin_Q : Finite Q.ConnectedComponent :=
    Finite.of_surjective Q.connectedComponentMk fun d ↦ d.exists_rep
  let _ : Fintype Q.ConnectedComponent := Fintype.ofFinite Q.ConnectedComponent
  let Jof : Finset Q.ConnectedComponent → Set ι :=
    fun S ↦ {j : ι | Q.connectedComponentMk j ∈ (S : Set Q.ConnectedComponent)}
  let Uof : Finset Q.ConnectedComponent → Set V := fun S ↦ ⋃ j ∈ Jof S, C j
  have hU_insert : ∀ (d : Q.ConnectedComponent) (T : Finset Q.ConnectedComponent), d ∉ T →
      (Uof (insert d T)).ncard = (⋃ j ∈ d.supp, C j).ncard + (Uof T).ncard := by
    intro d T hd
    have hunion_eq : Uof (insert d T) = (⋃ j ∈ d.supp, C j) ∪ Uof T := by
      ext v; simp [Uof, Jof, ConnectedComponent.mem_supp_iff, or_and_right, exists_or]
    have hdisj : Disjoint (⋃ j ∈ d.supp, C j) (Uof T) := by
      refine Set.disjoint_left.mpr ?_
      rintro v ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, hvi⟩ ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, hvj⟩
      have hij : i ≠ j := fun h ↦ by
        subst h
        have hi_eq : Q.connectedComponentMk i = d := by
          simpa [ConnectedComponent.mem_supp_iff] using hi
        exact hd (hi_eq ▸ hj)
      exact Set.disjoint_left.mp (hC_disj (Set.mem_univ i) (Set.mem_univ j) hij) hvi hvj
    rw [hunion_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hdichot : ∀ T : Finset Q.ConnectedComponent,
      ((Uof T).ncard : ℝ) < (Nat.card V : ℝ) / 3 ∨
        ∃ S ⊆ T, (Nat.card V : ℝ) / 3 ≤ ((Uof S).ncard : ℝ) ∧
          ((Uof S).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      left
      have hemp : Uof ∅ = ∅ := by simp [Uof, Jof]
      rw [hemp, Set.ncard_empty, Nat.cast_zero]; linarith
    | @insert d T hd ih =>
      rcases ih with hlt | ⟨S, hST, hS1, hS2⟩
      · by_cases hins : ((Uof (insert d T)).ncard : ℝ) < (Nat.card V : ℝ) / 3
        · exact Or.inl hins
        · right
          refine ⟨insert d T, Finset.Subset.refl _, le_of_not_gt hins, ?_⟩
          have hadd : ((Uof (insert d T)).ncard : ℝ) =
              ((⋃ j ∈ d.supp, C j).ncard : ℝ) + ((Uof T).ncard : ℝ) := by
            exact_mod_cast hU_insert d T hd
          linarith [hcomp_le d]
      · exact Or.inr ⟨S, hST.trans (Finset.subset_insert d T), hS1, hS2⟩
  have huniv_card : ((Uof Finset.univ).ncard : ℝ) = (Nat.card V : ℝ) := by
    have huniv_eq : Uof Finset.univ = Set.univ := by simpa [Uof, Jof] using hC_union
    rw [huniv_eq, Set.ncard_univ]
  rcases hdichot Finset.univ with hlt_univ | ⟨S, -, hS1, hS2⟩
  · rw [huniv_card] at hlt_univ; linarith
  · obtain ⟨u, hu, v, hv, hadj⟩ := hcut (Jof S) hS1 hS2
    rcases Set.mem_iUnion₂.mp hu with ⟨i, hiS, hui⟩
    rcases Set.mem_iUnion₂.mp hv with ⟨j, hjSc, hvj⟩
    have hQadj : Q.Adj i j := ⟨fun h ↦ hjSc (h ▸ hiS), u, hui, v, hvj, hadj⟩
    have hcomp_eq : Q.connectedComponentMk i = Q.connectedComponentMk j :=
      ConnectedComponent.eq.mpr hQadj.reachable
    exact hjSc (show Q.connectedComponentMk j ∈ (S : Set Q.ConnectedComponent) from
      hcomp_eq ▸ hiS)

end LargestComponentOrderFinite

/-- `Fintype.card` upper bound on `SimpleGraph.largestComponentOrder`. -/
theorem largestComponentOrder_le_fintypeCard {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.largestComponentOrder ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact G.largestComponentOrder_le_natCard

end SimpleGraph
