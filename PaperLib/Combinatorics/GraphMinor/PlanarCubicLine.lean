module

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Connectivity, Planarity, and Topological Minors for Cubic Line Graphs

This module establishes connectivity, triangle-freeness, truncation-planarity, $K_{3,3}$-subdivision
extraction, and line-graph minor functoriality for finite $3$-regular cyclically $4$-connected
simple graphs and their line graphs.

## Main declarations

* `isVertexConnected_three_of_cubic_isCyclicallyFourConnected`,
  `six_le_natCard_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph`,
  `cliqueFree_three_of_cubic_isCyclicallyFourConnected`.
* `isTopologicallyPlanar_lineGraph_of_cubic_isWagnerPlanar`,
  `isTopologicalMinor_k33_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph`,
  `isMinor_lineGraph_of_isTopologicalMinor`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

/-! ### 1. Edge-Cut Identities and Cyclic 4-Connectivity Helpers -/

section CubicCutHelpers

private def cutEdgeSet {W : Type*} (R : SimpleGraph W) (A : Set W) : Set (Sym2 W) :=
  {e ∈ R.edgeSet | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)}

private lemma cutEdgeSet_sub {W : Type*} (R : SimpleGraph W) (A : Set W) :
    cutEdgeSet R A ⊆ R.edgeSet :=
  fun _ he ↦ he.1

private lemma cutEdgeSet_compl {W : Type*} (R : SimpleGraph W) (A : Set W) :
    cutEdgeSet R Aᶜ = cutEdgeSet R A := by
  ext e
  refine ⟨fun ⟨he, x, hx, y, hy, hxy⟩ ↦ ⟨he, y, not_not.mp hy, x, hx, hxy.trans Sym2.eq_swap⟩,
    fun ⟨he, x, hx, y, hy, hxy⟩ ↦ ⟨he, y, hy, x, not_not.mpr hx, hxy.trans Sym2.eq_swap⟩⟩

private lemma not_deleteEdges_cutEdgeSet_adj {W : Type*} {R : SimpleGraph W} {A : Set W}
    {x y : W} (hx : x ∈ A) (hy : y ∉ A) :
    ¬ (R.deleteEdges (cutEdgeSet R A)).Adj x y := by
  rw [deleteEdges_adj]
  rintro ⟨hadj, hnot⟩
  exact hnot ⟨R.mem_edgeSet.mpr hadj, x, hx, y, hy, rfl⟩

private lemma connectedComponentMk_ne_of_cutEdgeSet {W : Type*} {R : SimpleGraph W} {A : Set W}
    {x y : W} (hx : x ∈ A) (hy : y ∉ A) :
    (R.deleteEdges (cutEdgeSet R A)).connectedComponentMk x ≠
      (R.deleteEdges (cutEdgeSet R A)).connectedComponentMk y := by
  rw [ne_eq, ConnectedComponent.eq]
  rintro ⟨p⟩
  have hwalk : ∀ {u v : W}, (R.deleteEdges (cutEdgeSet R A)).Walk u v → (u ∈ A → v ∈ A) := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro ha
      exact ih (by by_contra hb; exact not_deleteEdges_cutEdgeSet_adj ha hb hab)
  exact hy (hwalk p hx)

private lemma walk_lift_to_connectedComponent {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {a b : V} (p : G.Walk a b) (ha : a ∈ C) :
    ∃ hb : b ∈ C, ∃ q : C.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩,
      q.map C.toSimpleGraph_hom = p := by
  induction p with
  | nil => exact ⟨ha, .nil, rfl⟩
  | @cons x y _ hxy rest ih =>
    have hy : y ∈ C := by
      have hmk : G.connectedComponentMk x = C := (C.mem_supp_iff x).mp ha
      exact (C.mem_supp_iff y).mpr ((ConnectedComponent.eq.mpr hxy.symm.reachable).trans hmk)
    obtain ⟨hz, q, hq⟩ := ih hy
    have hxyC : C.toSimpleGraph.Adj ⟨x, ha⟩ ⟨y, hy⟩ := (C.toSimpleGraph_adj ha hy).mpr hxy
    refine ⟨hz, .cons hxyC q, ?_⟩
    rw [Walk.map_cons, hq]
    rfl

private lemma isCycle_of_map {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (f : G₁ →g G₂) {u : U} {c : G₁.Walk u u} (hc : (c.map f).IsCycle) : c.IsCycle :=
  { edges_nodup := by
      have hnd := hc.edges_nodup
      rw [Walk.edges_map] at hnd
      exact hnd.of_map _
    ne_nil := by
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons _ _ => rintro ⟨⟩
    support_nodup := by
      have hnd := hc.support_nodup
      rw [Walk.support_map, ← List.map_tail] at hnd
      exact hnd.of_map _ }

private lemma exists_not_isAcyclic_component_of_induce {W : Type*} {R : SimpleGraph W}
    {F : Set (Sym2 W)} {A : Set W}
    (hno : ∀ ⦃x y : W⦄, x ∈ A → y ∈ A → R.Adj x y → s(x, y) ∉ F)
    (hcycA : ¬ (R.induce A).IsAcyclic) :
    ∃ x ∈ A, ¬ ((R.deleteEdges F).connectedComponentMk x).toSimpleGraph.IsAcyclic := by
  rw [not_isAcyclic_iff_exists_isCycle] at hcycA
  obtain ⟨u, c, hc⟩ := hcycA
  refine ⟨u.val, u.property, fun hacyc ↦ ?_⟩
  let H := R.deleteEdges F
  let C := H.connectedComponentMk u.val
  let liftH : R.induce A →g H :=
    { toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, hno a.property b.property hab⟩ }
  have hcH : (c.map liftH).IsCycle := hc.map Subtype.val_injective
  have huC : u.val ∈ C := (C.mem_supp_iff u.val).mpr rfl
  obtain ⟨_, q, hq⟩ := walk_lift_to_connectedComponent C (c.map liftH) huC
  exact hacyc q (isCycle_of_map C.toSimpleGraph_hom (hq.symm ▸ hcH))

private lemma false_of_cycles_across_small_cut {W : Type*} {R : SimpleGraph W}
    (hcyc : R.IsCyclicallyFourConnected) {A : Set W}
    (hcut : (cutEdgeSet R A).ncard < 4)
    (hA : ¬ (R.induce A).IsAcyclic) (hAc : ¬ (R.induce Aᶜ).IsAcyclic) : False := by
  have hnoA : ∀ ⦃x y : W⦄, x ∈ A → y ∈ A → R.Adj x y → s(x, y) ∉ cutEdgeSet R A := by
    rintro x y hx hy _ ⟨_, a, _, b, hb, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb hy
    · exact hb hx
  have hnoAc : ∀ ⦃x y : W⦄, x ∈ Aᶜ → y ∈ Aᶜ → R.Adj x y → s(x, y) ∉ cutEdgeSet R A := by
    rintro x y hx hy _ ⟨_, a, ha, b, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx ha
    · exact hy ha
  obtain ⟨x, hxA, hxC⟩ := exists_not_isAcyclic_component_of_induce hnoA hA
  obtain ⟨y, hyAc, hyC⟩ := exists_not_isAcyclic_component_of_induce hnoAc hAc
  have hne := connectedComponentMk_ne_of_cutEdgeSet (R := R) hxA hyAc
  rcases (isCyclicallyFourConnected_iff.mp hcyc).2 (cutEdgeSet R A)
    (cutEdgeSet_sub R A) hcut _ _ hne with h1 | h2
  · exact hxC h1
  · exact hyC h2

/-- Degree-sum identity across a vertex subset `A` of a finite `3`-regular simple graph:
`3 * A.ncard = 2 * (R.induce A).edgeSet.ncard + (cutEdgeSet R A).ncard`. -/
private lemma three_mul_ncard_eq_two_mul_induce_edges_add_cut {W : Type*} [Finite W]
    {R : SimpleGraph W} (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (A : Set W) :
    3 * A.ncard = 2 * (R.induce A).edgeSet.ncard + (cutEdgeSet R A).ncard := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have hdeg_split : ∀ x : ↥A,
      3 = (R.induce A).degree x + ({y : W | y ∉ A ∧ R.Adj x.val y} : Set W).ncard := by
    intro x
    have hunion : R.neighborSet x.val =
        (Subtype.val '' (R.induce A).neighborSet x) ∪ {y : W | y ∉ A ∧ R.Adj x.val y} := by
      ext y
      simp only [mem_neighborSet, Set.mem_union, Set.mem_image]
      constructor
      · intro hxy
        by_cases hy : y ∈ A
        · exact Or.inl ⟨⟨y, hy⟩, hxy, rfl⟩
        · exact Or.inr ⟨hy, hxy⟩
      · rintro (⟨⟨z, _⟩, hxz, rfl⟩ | ⟨_, hxy⟩)
        · exact hxz
        · exact hxy
    have hdisj : Disjoint (Subtype.val '' (R.induce A).neighborSet x)
        {y : W | y ∉ A ∧ R.Adj x.val y} :=
      Set.disjoint_left.mpr fun _ ⟨z, _, hzy⟩ ⟨hny, _⟩ ↦ hny (hzy ▸ z.property)
    have h1 := hreg x.val
    rw [hunion, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Subtype.val_injective,
      ← (R.induce A).coe_neighborFinset x, Set.ncard_coe_finset,
      card_neighborFinset_eq_degree] at h1
    exact h1.symm
  let Bnd := Σ x : ↥A, {y : W // y ∉ A ∧ R.Adj x.val y}
  let φ : Bnd → cutEdgeSet R A := fun ⟨x, y⟩ ↦
    ⟨s(x.val, y.val), R.mem_edgeSet.mpr y.property.2, x.val, x.property, y.val, y.property.1, rfl⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁, hy₁A, _⟩ ⟨x₂, y₂, _, _⟩ heq
      have hsym : s(x₁.val, y₁) = s(x₂.val, y₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨_, hyx⟩
      · have hx' : x₁ = x₂ := Subtype.ext hx
        subst hx'; subst hy; rfl
      · exact (hy₁A (hyx ▸ x₂.property)).elim
    · rintro ⟨e, he, x, hx, y, hy, rfl⟩
      exact ⟨⟨⟨x, hx⟩, ⟨y, hy, R.mem_edgeSet.mp he⟩⟩, rfl⟩
  have hcut_card : (cutEdgeSet R A).ncard =
      ∑ x : ↥A, ({y : W | y ∉ A ∧ R.Adj x.val y} : Set W).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.card_eq_nat_card]
    exact Nat.card_coe_set_eq {y : W | y ∉ A ∧ R.Adj x.val y}
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ ↦ hdeg_split x
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq, Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges] at hsum
  have hedge_eq : (R.induce A).edgeFinset.card = (R.induce A).edgeSet.ncard := by
    rw [← (R.induce A).coe_edgeFinset, Set.ncard_coe_finset]
  omega

private lemma not_isAcyclic_induce_of_cubic_cut_le_three {W : Type*} [Finite W]
    {R : SimpleGraph W} (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    {A : Set W} (hA2 : 2 ≤ A.ncard) (hcut : (cutEdgeSet R A).ncard ≤ 3) :
    ¬ (R.induce A).IsAcyclic := by
  intro hacyc
  have hne : A.Nonempty := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
  have _ : Nonempty ↥A := hne.to_subtype
  have htree := hacyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq] at htree
  have hdeg := three_mul_ncard_eq_two_mul_induce_edges_add_cut hreg A
  omega

private lemma false_of_cubic_cut_le_three_and_cards_ge_two {W : Type*} [Finite W]
    {R : SimpleGraph W} (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected) {A : Set W}
    (hcut : (cutEdgeSet R A).ncard ≤ 3) (hA : 2 ≤ A.ncard) (hAc : 2 ≤ Aᶜ.ncard) : False := by
  have hcut_c : (cutEdgeSet R Aᶜ).ncard ≤ 3 := by rwa [cutEdgeSet_compl]
  exact false_of_cycles_across_small_cut hcyc (by omega)
    (not_isAcyclic_induce_of_cubic_cut_le_three hreg hA hcut)
    (not_isAcyclic_induce_of_cubic_cut_le_three hreg hAc hcut_c)

end CubicCutHelpers

/-! ### 2. Three-Connectivity and Triangle-Freeness -/

section ConnectivityAndGirth

/-- Every finite `3`-regular cyclically `4`-connected simple graph on at least `4` vertices is
`3`-vertex-connected. -/
theorem isVertexConnected_three_of_cubic_isCyclicallyFourConnected
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected)
    (hcard : 4 ≤ Nat.card W) :
    R.IsVertexConnected 3 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs_lt ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  · by_contra hnot_reach
    have hs_le : s.ncard ≤ 2 := by
      rw [← (Set.toFinite s).cast_ncard_eq] at hs_lt
      have : s.ncard < 3 := by exact_mod_cast hs_lt
      omega
    let X : Set W := {w : W | ∃ hw : w ∈ sᶜ, (R.induce sᶜ).Reachable ⟨u₀, hu₀⟩ ⟨w, hw⟩}
    let Y : Set W := sᶜ \ X
    have hu₀X : u₀ ∈ X := ⟨hu₀, .rfl⟩
    have hv₀Y : v₀ ∈ Y := ⟨hv₀, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩
    have hX_sub : X ⊆ sᶜ := fun _ ⟨hw, _⟩ ↦ hw
    have hXY_disj : Disjoint X Y := Set.disjoint_sdiff_right
    have hno_XY : ∀ ⦃x y : W⦄, x ∈ X → y ∈ Y → ¬ R.Adj x y := by
      rintro x y ⟨hx, hrx⟩ ⟨hy, hny⟩ hxy
      exact hny ⟨hy,
        hrx.trans (Adj.reachable (G := R.induce sᶜ) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy)⟩
    have hcut_sub_s : ∀ {Z : Set W}, Z ⊆ sᶜ →
        (∀ ⦃z w : W⦄, z ∈ Z → w ∈ sᶜ \ Z → ¬ R.Adj z w) →
        cutEdgeSet R Z ⊆ {e ∈ R.edgeSet | ∃ z ∈ Z, ∃ a ∈ s, e = s(z, a)} := by
      rintro Z _ hno e ⟨he, z, hz, w, hw, rfl⟩
      refine ⟨he, z, hz, w, ?_, rfl⟩
      by_contra hws
      exact hno hz ⟨hws, hw⟩ (R.mem_edgeSet.mp he)
    have hYX_no : ∀ ⦃y z : W⦄, y ∈ Y → z ∈ sᶜ \ Y → ¬ R.Adj y z := by
      rintro y z hy ⟨hzs, hny⟩ hyz
      have hzX : z ∈ X := by by_contra hzX; exact hny ⟨hzs, hzX⟩
      exact hno_XY hzX hy hyz.symm
    let Es : Set (Sym2 W) := ⋃ a ∈ s, (fun w ↦ s(a, w)) '' R.neighborSet a
    have hEs_card : Es.ncard ≤ 6 := by
      classical
      have _ : Fintype W := Fintype.ofFinite W
      let Ef : Finset (Sym2 W) := s.toFinset.biUnion fun a ↦
        (R.neighborFinset a).image fun w ↦ s(a, w)
      have hsub : Es ⊆ (Ef : Set (Sym2 W)) := fun _ ht ↦ by
        obtain ⟨a, has, w, haw, rfl⟩ := Set.mem_iUnion₂.mp ht
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, Set.mem_toFinset.mpr has,
          Finset.mem_image.mpr ⟨w, (R.mem_neighborFinset a w).mpr haw, rfl⟩⟩)
      have hle1 : Es.ncard ≤ Ef.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub
      have hle2 : Ef.card ≤ ∑ _a ∈ s.toFinset, 3 := Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun a _ ↦ Finset.card_image_le.trans <| by
          rw [← Set.ncard_coe_finset, coe_neighborFinset, hreg a]
      rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card' s] at hle2
      omega
    have hdisj_cuts : Disjoint (cutEdgeSet R X) (cutEdgeSet R Y) := by
      refine Set.disjoint_left.mpr fun e heX heY ↦ ?_
      obtain ⟨_, x, hxX, a, _, rfl⟩ := hcut_sub_s hX_sub hno_XY heX
      obtain ⟨_, y, hyY, b, hbs, hsym⟩ := hcut_sub_s Set.sdiff_subset hYX_no heY
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.mp hXY_disj hxX hyY
      · exact hX_sub hxX hbs
    have hunion_sub : cutEdgeSet R X ∪ cutEdgeSet R Y ⊆ Es := by
      have hone : ∀ {Z : Set W},
          {e ∈ R.edgeSet | ∃ z ∈ Z, ∃ a ∈ s, e = s(z, a)} ⊆ Es := by
        rintro Z e ⟨he, z, _, a, has, rfl⟩
        exact Set.mem_biUnion has ⟨z, (R.mem_edgeSet.mp he).symm, Sym2.eq_swap⟩
      exact Set.union_subset ((hcut_sub_s hX_sub hno_XY).trans hone)
        ((hcut_sub_s Set.sdiff_subset hYX_no).trans hone)
    have hsum_cuts : (cutEdgeSet R X).ncard + (cutEdgeSet R Y).ncard ≤ 6 := by
      rw [← Set.ncard_union_eq hdisj_cuts]
      exact (Set.ncard_le_ncard hunion_sub).trans hEs_card
    have h4_insert : ∀ w : W, (insert w (R.neighborSet w)).ncard = 4 := fun w ↦ by
      rw [Set.ncard_insert_of_notMem (fun h ↦ R.loopless.irrefl w h), hreg w]
    have hsub_Zs : ∀ {Z : Set W} {z : W}, z ∈ Z →
        (∀ ⦃a b : W⦄, a ∈ Z → b ∈ sᶜ \ Z → ¬ R.Adj a b) →
        insert z (R.neighborSet z) ⊆ Z ∪ s := by
      intro Z z hz hno w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hzw
      · exact Or.inl hz
      · by_cases hws : w ∈ s
        · exact Or.inr hws
        · refine Or.inl ?_
          by_contra hwZ
          exact hno hz ⟨hws, hwZ⟩ hzw
    have hX_ge2 : 2 ≤ X.ncard := by
      have hle := Set.ncard_le_ncard (hsub_Zs hu₀X hno_XY)
      have hun := Set.ncard_union_le X s
      rw [h4_insert u₀] at hle
      omega
    have hY_ge2 : 2 ≤ Y.ncard := by
      have hle := Set.ncard_le_ncard (hsub_Zs hv₀Y hYX_no)
      have hun := Set.ncard_union_le Y s
      rw [h4_insert v₀] at hle
      omega
    have hXc_ge2 : 2 ≤ Xᶜ.ncard := hY_ge2.trans (Set.ncard_le_ncard fun _ hy ↦ hy.2)
    have hYc_ge2 : 2 ≤ Yᶜ.ncard := hX_ge2.trans (Set.ncard_le_ncard fun _ hx hy ↦ hy.2 hx)
    rcases (by omega : (cutEdgeSet R X).ncard ≤ 3 ∨ (cutEdgeSet R Y).ncard ≤ 3) with hcX | hcY
    · exact false_of_cubic_cut_le_three_and_cards_ge_two hreg hcyc hcX hX_ge2 hXc_ge2
    · exact false_of_cubic_cut_le_three_and_cards_ge_two hreg hcyc hcY hY_ge2 hYc_ge2

/-- Every finite `3`-regular cyclically `4`-connected simple graph on at least `6` vertices is
triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_of_cubic_isCyclicallyFourConnected
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected)
    (hcard : 6 ≤ Nat.card W) :
    R.CliqueFree 3 := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  intro T ⟨hclique, hTcard⟩
  let A : Set W := (T : Set W)
  have hAncard : A.ncard = 3 := by rw [Set.ncard_coe_finset, hTcard]
  have hAc_ncard : 2 ≤ Aᶜ.ncard := by have := Set.ncard_add_ncard_compl A; omega
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
  let va : ↥A := ⟨a, by simp [A]⟩
  let vb : ↥A := ⟨b, by simp [A]⟩
  let vc : ↥A := ⟨c, by simp [A]⟩
  let E3 : Set (Sym2 ↥A) := {s(va, vb), s(va, vc), s(vb, vc)}
  have hE3_sub : E3 ⊆ (R.induce A).edgeSet := by
    rintro e (rfl | rfl | rfl) <;> refine (R.induce A).mem_edgeSet.mpr (hclique ?_ ?_ ?_) <;>
      first | exact va.property | exact vb.property | exact vc.property | exact hab | exact hac |
          exact hbc
  have hE3_card : E3.ncard = 3 := by
    dsimp only [E3]
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        [exact hab (Subtype.mk.inj h1); exact hac (Subtype.mk.inj h1)]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
      exact ⟨⟨fun ⟨_, h⟩ ↦ hbc (Subtype.mk.inj h), fun ⟨h, _⟩ ↦ hac (Subtype.mk.inj h)⟩,
        ⟨fun ⟨h, _⟩ ↦ hab (Subtype.mk.inj h), fun ⟨h, _⟩ ↦ hac (Subtype.mk.inj h)⟩⟩
  have hedges_ge3 : 3 ≤ (R.induce A).edgeSet.ncard := hE3_card ▸ Set.ncard_le_ncard hE3_sub
  have hdeg := three_mul_ncard_eq_two_mul_induce_edges_add_cut hreg A
  exact false_of_cubic_cut_le_three_and_cards_ge_two hreg hcyc (by omega) (by omega) hAc_ncard

end ConnectivityAndGirth

/-! ### 3. Truncation Planarity, $K_{3,3}$-Subdivisions, and Line-Graph Minors -/

section TruncationAndLineGraph

private lemma walk_edges_connected_in_lineGraph {W : Type*} {G : SimpleGraph W}
    {B : Set G.edgeSet} {x y : W} (p : G.Walk x y)
    (hsub : ∀ e ∈ p.edges, ∃ he : e ∈ G.edgeSet, (⟨e, he⟩ : G.edgeSet) ∈ B)
    {e₁ e₂ : G.edgeSet} (he₁ : e₁.val ∈ p.edges) (he₂ : e₂.val ∈ p.edges)
    (hB₁ : e₁ ∈ B) (hB₂ : e₂ ∈ B) :
    (G.lineGraph.induce B).Reachable ⟨e₁, hB₁⟩ ⟨e₂, hB₂⟩ := by
  suffices hstart : ∀ {a b : W} (q : G.Walk a b),
      (∀ e ∈ q.edges, ∃ he : e ∈ G.edgeSet, (⟨e, he⟩ : G.edgeSet) ∈ B) →
      ∀ (e₀ : G.edgeSet) (he₀B : e₀ ∈ B), a ∈ (e₀ : Sym2 W) →
      ∀ {e' : G.edgeSet}, e'.val ∈ q.edges → ∀ (he'B : e' ∈ B),
        (G.lineGraph.induce B).Reachable ⟨e₀, he₀B⟩ ⟨e', he'B⟩ by
    cases p with
    | nil => simp at he₁
    | @cons _ b _ hab q =>
      obtain ⟨he_ab, hheadB⟩ := hsub s(x, b) (by simp)
      let e_head : G.edgeSet := ⟨s(x, b), he_ab⟩
      have hsub_q : ∀ e ∈ q.edges, ∃ he : e ∈ G.edgeSet, (⟨e, he⟩ : G.edgeSet) ∈ B :=
        fun e he ↦ hsub e (List.mem_cons_of_mem _ he)
      have hreach_head : ∀ {e' : G.edgeSet}, e'.val ∈ (Walk.cons hab q).edges →
          ∀ (he'B : e' ∈ B), (G.lineGraph.induce B).Reachable ⟨e_head, hheadB⟩ ⟨e', he'B⟩ := by
        intro e' he' he'B
        rw [Walk.edges_cons, List.mem_cons] at he'
        rcases he' with h_eq | h_tail
        · have hsub_eq : (⟨e_head, hheadB⟩ : ↥B) = ⟨e', he'B⟩ := by
            apply Subtype.ext; apply Subtype.ext; exact h_eq.symm
          rw [hsub_eq]
        · exact hstart q hsub_q e_head hheadB (Sym2.mem_iff.mpr (Or.inr rfl)) h_tail he'B
      exact (hreach_head he₁ hB₁).symm.trans (hreach_head he₂ hB₂)
  intro a b q
  induction q with
  | nil => intro _ _ _ _ _ he; simp at he
  | @cons u d _ had rest ih =>
    intro hq e₀ he₀B hu₀ e' he' he'B
    obtain ⟨he_ud, hudB⟩ := hq s(u, d) (by simp)
    let e_ud : G.edgeSet := ⟨s(u, d), he_ud⟩
    have hstep₀ : (G.lineGraph.induce B).Reachable ⟨e₀, he₀B⟩ ⟨e_ud, hudB⟩ := by
      by_cases heq : e₀ = e_ud
      · have hsub_eq : (⟨e₀, he₀B⟩ : ↥B) = ⟨e_ud, hudB⟩ := Subtype.ext heq
        rw [hsub_eq]
      · exact Adj.reachable (lineGraph_adj_iff_exists.mpr
          ⟨heq, u, hu₀, Sym2.mem_iff.mpr (Or.inl rfl)⟩)
    rw [Walk.edges_cons, List.mem_cons] at he'
    rcases he' with h_eq | h_tail
    · have hsub_eq : (⟨e_ud, hudB⟩ : ↥B) = ⟨e', he'B⟩ := by
        apply Subtype.ext; apply Subtype.ext; exact h_eq.symm
      rwa [← hsub_eq]
    · have hrest : ∀ e ∈ rest.edges, ∃ he : e ∈ G.edgeSet, (⟨e, he⟩ : G.edgeSet) ∈ B :=
        fun e he ↦ hq e (List.mem_cons_of_mem _ he)
      exact hstep₀.trans (ih hrest e_ud hudB (Sym2.mem_iff.mpr (Or.inr rfl)) h_tail he'B)

private lemma two_mul_natCard_edgeSet_eq_natCard_dart {V : Type*} [Finite V]
    (G : SimpleGraph V) : 2 * Nat.card G.edgeSet = Nat.card G.Dart := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let φ : G.Dart ≃ Σ v : V, G.neighborFinset v :=
    { toFun := fun d ↦ ⟨d.fst, d.snd, (G.mem_neighborFinset _ _).mpr d.adj⟩
      invFun := fun ⟨u, v, h⟩ ↦ ⟨(u, v), (G.mem_neighborFinset _ _).mp h⟩
      left_inv := fun _ ↦ Dart.ext _ _ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hD : Nat.card G.Dart = ∑ v : V, G.degree v := by
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Fintype.card_coe, card_neighborFinset_eq_degree]
  have hE : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hD, hE, sum_degrees_eq_twice_card_edges]

private lemma two_mul_natCard_edgeSet_of_cubic {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) :
    2 * Nat.card R.edgeSet = 3 * Nat.card W := by
  have hsum := three_mul_ncard_eq_two_mul_induce_edges_add_cut hreg Set.univ
  have hcut0 : cutEdgeSet R Set.univ = ∅ := by
    ext e; simp [cutEdgeSet]
  have heqv : (R.induce (Set.univ : Set W)).edgeSet ≃ R.edgeSet :=
    { toFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map Subtype.val s, by
        induction s using Sym2.ind with | _ x y => exact hs⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map (fun w ↦ ⟨w, trivial⟩) s, by
        induction s using Sym2.ind with | _ x y => exact hs⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by induction s using Sym2.ind with | _ _ _ => rfl)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by induction s using Sym2.ind with | _ _ _ => rfl) }
  have hE : (R.induce (Set.univ : Set W)).edgeSet.ncard = Nat.card R.edgeSet := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr heqv]
  rw [Set.ncard_univ, hcut0, Set.ncard_empty, add_zero, hE] at hsum
  exact hsum.symm

private lemma isVertexConnected_three_lineGraph_of_cubic {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (h3 : R.IsVertexConnected 3) :
    R.lineGraph.IsVertexConnected 3 := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨hcard4_e, hpre3⟩ := isVertexConnected_iff.mp h3
  have h4W : 4 ≤ Nat.card W := by
    rw [ENat.card_eq_coe_natCard] at hcard4_e; exact_mod_cast hcard4_e
  have _ : Nonempty W := (Nat.card_pos_iff.mp (by omega)).1
  have h2E := two_mul_natCard_edgeSet_of_cubic hreg
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs_lt e₁ e₂ ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard]; exact_mod_cast (show 4 ≤ Nat.card R.edgeSet by omega)
  · have hs_le : s.ncard ≤ 2 := by
      rw [← (Set.toFinite s).cast_ncard_eq] at hs_lt
      have : s.ncard < 3 := by exact_mod_cast hs_lt
      omega
    let F : Set (Sym2 W) := Subtype.val '' s
    have hF_le : F.ncard ≤ 2 := (Set.ncard_image_le (Set.toFinite s)).trans hs_le
    let H := R.deleteEdges F
    have hH_conn : H.Connected := by
      refine ⟨fun u₀ v₀ ↦ ?_⟩
      by_contra hnot_reach
      let X : Set W := {w : W | H.Reachable u₀ w}
      have hu₀X : u₀ ∈ X := .rfl
      have hv₀Xc : v₀ ∈ Xᶜ := hnot_reach
      have hcut_sub : cutEdgeSet R X ⊆ F := fun e ⟨he, x, hx, y, hy, heq⟩ ↦ by
        by_contra hnF
        exact hy (hx.trans (Adj.reachable (deleteEdges_adj.mpr
          ⟨R.mem_edgeSet.mp (heq ▸ he), heq ▸ hnF⟩)))
      have hcut_le : (cutEdgeSet R X).ncard ≤ 2 :=
        (Set.ncard_le_ncard hcut_sub (Set.toFinite F)).trans hF_le
      have hX3 : 3 ≤ X.ncard := by
        have hdegX := three_mul_ncard_eq_two_mul_induce_edges_add_cut hreg X
        have hX1 : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr ⟨u₀, hu₀X⟩
        have hmaxE : 2 * (R.induce X).edgeSet.ncard ≤ X.ncard * (X.ncard - 1) := by
          have hsum := (R.induce X).sum_degrees_eq_twice_card_edges
          have hle_deg : ∑ x : ↥X, (R.induce X).degree x ≤ ∑ _x : ↥X, (Fintype.card ↥X - 1) :=
            Finset.sum_le_sum fun x _ ↦ Nat.le_sub_one_of_lt ((R.induce X).degree_lt_card_verts x)
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
            Nat.card_coe_set_eq] at hle_deg
          have hEf : (R.induce X).edgeFinset.card = (R.induce X).edgeSet.ncard := by
            rw [← (R.induce X).coe_edgeFinset, Set.ncard_coe_finset]
          omega
        by_contra hlt3
        rcases (by omega : X.ncard = 1 ∨ X.ncard = 2) with h1 | h2 <;>
          [rw [h1] at hdegX hmaxE; rw [h2] at hdegX hmaxE] <;> omega
      let S : Set W := {x ∈ X | ∃ y ∉ X, R.Adj x y}
      have hS_le : S.ncard ≤ 2 := by
        let g : ↥S → ↥(cutEdgeSet R X) := fun x ↦
          ⟨s(x.val, x.property.2.choose), R.mem_edgeSet.mpr x.property.2.choose_spec.2,
            x.val, x.property.1, x.property.2.choose, x.property.2.choose_spec.1, rfl⟩
        have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ by
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact Subtype.ext hx
          · exact (x₂.property.2.choose_spec.1 (hx ▸ x₁.property.1)).elim
        have hle := Fintype.card_le_of_injective g hg_inj
        simp only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at hle
        exact hle.trans hcut_le
      have hdiff_pos : 0 < (X \ S).ncard := by
        have := Set.ncard_sdiff_add_ncard_of_subset (fun _ hx ↦ hx.1 : S ⊆ X) (Set.toFinite X)
        omega
      obtain ⟨x₀, hx₀X, hx₀nS⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
      have hS_lt3 : S.encard < 3 := by
        rw [← (Set.toFinite S).cast_ncard_eq]; exact_mod_cast (show S.ncard < 3 by omega)
      obtain ⟨p⟩ := hpre3 hS_lt3 ⟨x₀, hx₀nS⟩ ⟨v₀, fun h ↦ hv₀Xc h.1⟩
      have hwalk : ∀ {a b : ↥Sᶜ}, (R.induce Sᶜ).Walk a b → a.val ∈ X → b.val ∈ X := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          exact fun haX ↦ ih (by by_contra hbX; exact a.property ⟨haX, b.val, hbX, hab⟩)
      exact hv₀Xc (hwalk p hx₀X)
    obtain ⟨⟨s₁, hs₁⟩, he₁_sc⟩ := e₁
    obtain ⟨⟨s₂, hs₂⟩, he₂_sc⟩ := e₂
    induction s₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction s₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hnF₁ : s(a₁, b₁) ∉ F := fun ⟨e', he's, heq⟩ ↦
          he₁_sc ((Subtype.ext heq : e' = ⟨s(a₁, b₁), hs₁⟩) ▸ he's)
        have hnF₂ : s(a₂, b₂) ∉ F := fun ⟨e', he's, heq⟩ ↦
          he₂_sc ((Subtype.ext heq : e' = ⟨s(a₂, b₂), hs₂⟩) ▸ he's)
        have hadj₁ : H.Adj b₁ a₁ :=
          deleteEdges_adj.mpr ⟨(R.mem_edgeSet.mp hs₁).symm, Sym2.eq_swap ▸ hnF₁⟩
        have hadj₂ : H.Adj a₂ b₂ := deleteEdges_adj.mpr ⟨R.mem_edgeSet.mp hs₂, hnF₂⟩
        obtain ⟨p⟩ := hH_conn.preconnected a₁ a₂
        let q : H.Walk b₁ b₂ := Walk.cons hadj₁ (p.append (Walk.cons hadj₂ .nil))
        let homHR : H →g R := Hom.ofLE (deleteEdges_le F)
        let qR : R.Walk b₁ b₂ := q.map homHR
        have hqR_sub : ∀ e ∈ qR.edges, ∃ he : e ∈ R.edgeSet, (⟨e, he⟩ : R.edgeSet) ∈ sᶜ := by
          intro e he
          rw [Walk.edges_map, List.mem_map] at he
          obtain ⟨e', he'q, rfl⟩ := he
          have h1 : Sym2.map homHR e' = e' := by induction e' using Sym2.ind with | _ _ _ => rfl
          rw [h1]
          have he'H : e' ∈ R.edgeSet \ F := by
            rw [← edgeSet_deleteEdges]; exact q.edges_subset_edgeSet he'q
          exact ⟨he'H.1, fun hs_mem ↦ he'H.2 ⟨⟨_, he'H.1⟩, hs_mem, rfl⟩⟩
        have hm₁ : s(a₁, b₁) ∈ qR.edges := by
          rw [show qR = Walk.cons (R.mem_edgeSet.mp hs₁).symm
            ((p.append (Walk.cons hadj₂ .nil)).map homHR) from rfl, Walk.edges_cons]
          exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
        have hm₂ : s(a₂, b₂) ∈ qR.edges := by
          simp only [qR, q, Walk.map_cons, Walk.map_append, Walk.map_nil, Walk.edges_cons,
            Walk.edges_append]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        exact walk_edges_connected_in_lineGraph qR hqR_sub hm₁ hm₂ he₁_sc he₂_sc

private lemma exists_connected_compl_singleton {U : Type*} [Finite U] {G : SimpleGraph U}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card U) :
    ∃ v : U, (G.induce ({v}ᶜ : Set U)).Connected := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  obtain ⟨u₀⟩ := hconn.nonempty
  have hr : ∀ w : U, ∃ n : ℕ, ∃ p : G.Walk u₀ w, p.length = n :=
    fun w ↦ let ⟨p⟩ := hconn.preconnected u₀ w; ⟨p.length, p, rfl⟩
  let d : U → ℕ := fun w ↦ Nat.find (hr w)
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ d ⟨u₀, Finset.mem_univ u₀⟩
  have hdu₀ : d u₀ = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hr u₀) ⟨.nil, rfl⟩)
  have hex_ne : ∃ w₁ : U, w₁ ≠ u₀ := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set U) ⊆ {u₀} := fun w _ ↦ hall w
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_univ, Set.ncard_singleton] at hle; omega
  obtain ⟨w₁, hw₁_ne⟩ := hex_ne
  have hdw₁_pos : 0 < d w₁ := by
    by_contra h0
    obtain ⟨p, hp0⟩ := Nat.find_spec (hr w₁)
    change p.length = d w₁ at hp0
    cases p with
    | nil => exact hw₁_ne rfl
    | cons _ _ => simp at hp0; omega
  have hv_ne : v ≠ u₀ := fun hv ↦ by
    have := hv_max w₁ (Finset.mem_univ w₁); rw [hv, hdu₀] at this; omega
  have hu₀_c : u₀ ∈ ({v}ᶜ : Set U) := hv_ne.symm
  have hshort_prefix : ∀ {a b : U} (q : G.Walk a b), v ∈ q.support → v ≠ b →
      ∃ q' : G.Walk a v, q'.length < q.length := by
    intro a b q; induction q with
    | nil => intro hv hne; rw [Walk.support_nil, List.mem_singleton] at hv; exact (hne hv).elim
    | @cons x y _ hxy rest ih =>
      intro hv hne
      rcases List.mem_cons.mp hv with rfl | htl
      · exact ⟨.nil, by simp⟩
      · obtain ⟨q', hq'⟩ := ih htl hne
        exact ⟨.cons hxy q', Nat.succ_lt_succ hq'⟩
  have hto_u₀ : ∀ z : ↥({v}ᶜ : Set U), (G.induce ({v}ᶜ : Set U)).Reachable ⟨u₀, hu₀_c⟩ z := by
    intro z
    obtain ⟨p, hp_len⟩ := Nat.find_spec (hr z.val)
    change p.length = d z.val at hp_len
    have hp_av : ∀ x ∈ p.support, x ∈ ({v}ᶜ : Set U) := by
      intro x hx hxv
      rw [Set.mem_singleton_iff] at hxv; subst hxv
      obtain ⟨q', hq'⟩ := hshort_prefix p hx (fun h ↦ z.property h.symm)
      have hdv : d z.val ≤ d x := hv_max z.val (Finset.mem_univ _)
      exact Nat.find_min (hr x) (by omega : q'.length < d x) ⟨q', rfl⟩
    have hlift : ∀ {a b : U} (q : G.Walk a b) (ha : a ∈ ({v}ᶜ : Set U))
        (hb : b ∈ ({v}ᶜ : Set U)), (∀ x ∈ q.support, x ∈ ({v}ᶜ : Set U)) →
        (G.induce ({v}ᶜ : Set U)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q; induction q with
      | nil => exact fun _ _ _ ↦ .rfl
      | @cons x y _ hxy rest ih =>
        intro hx hz hav
        have hy : y ∈ ({v}ᶜ : Set U) := hav y (List.mem_cons_of_mem _ rest.start_mem_support)
        exact (Adj.reachable (G := G.induce ({v}ᶜ : Set U)) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy).trans
          (ih hy hz fun w hw ↦ hav w (List.mem_cons_of_mem _ hw))
    exact hlift p hu₀_c z.property hp_av
  exact ⟨v, (connected_iff _).mpr ⟨fun z₁ z₂ ↦ (hto_u₀ z₁).symm.trans (hto_u₀ z₂), ⟨⟨u₀, hu₀_c⟩⟩⟩⟩

private lemma isMinor_k33_of_cubic_isMinor_k5 {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (h5 : IsMinor (completeGraph (Fin 5)) R) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) R := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have hex : ∃ n : ℕ, ∃ B : Fin 5 → Set W,
      IsMinorModel (completeGraph (Fin 5)) R B ∧ (B 0).ncard = n := by
    obtain ⟨B₀, hB₀⟩ := (isMinor_iff _ _).mp h5
    exact ⟨(B₀ 0).ncard, B₀, hB₀, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨B, hB, hn₀⟩ := Nat.find_spec hex
  change (B 0).ncard = n₀ at hn₀
  have hmin : ∀ B' : Fin 5 → Set W, IsMinorModel (completeGraph (Fin 5)) R B' →
      n₀ ≤ (B' 0).ncard := fun B' hB' ↦ Nat.find_min' hex ⟨B', hB', rfl⟩
  obtain ⟨hB_ne, hB_conn, hB_disj, hB_adj⟩ := (isMinorModel_iff _ _ B).mp hB
  have hn₀_ge2 : 2 ≤ n₀ := by
    have hpos : 1 ≤ n₀ := by rw [← hn₀]; exact (Set.ncard_pos (Set.toFinite _)).mpr (hB_ne 0)
    by_contra hlt2
    obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp (show (B 0).ncard = 1 by omega)
    have hnb : ∀ k : Fin 4, ∃ y ∈ B k.succ, R.Adj x₀ y := fun k ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := hB_adj (Fin.succ_ne_zero k).symm
      rw [hx₀, Set.mem_singleton_iff] at hx; subst hx; exact ⟨y, hy, hxy⟩
    let g : Fin 4 → R.neighborSet x₀ := fun k ↦ ⟨(hnb k).choose, (hnb k).choose_spec.2⟩
    have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hB_disj ((Fin.succ_injective _).ne hne))
        (hnb k₁).choose_spec.1 (Subtype.mk.inj h ▸ (hnb k₂).choose_spec.1)
    have hle := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hreg x₀] at hle
    omega
  have hcard_B0 : 2 ≤ Nat.card ↥(B 0) := by rw [Nat.card_coe_set_eq]; omega
  obtain ⟨v₀, hv₀_conn⟩ := exists_connected_compl_singleton (hB_conn 0) hcard_B0
  let v : W := v₀.val
  let A' : Set W := B 0 \ {v}
  have hA'_card : A'.ncard + 1 = n₀ := by
    have := Set.ncard_sdiff_singleton_add_one v₀.property (Set.toFinite (B 0))
    dsimp only [A', v]; omega
  have hA'_ne : A'.Nonempty :=
    (Set.ncard_pos (Set.toFinite A')).mp (by omega)
  have hA'_conn : (R.induce A').Connected := by
    let eqv : ((R.induce (B 0)).induce ({v₀}ᶜ : Set ↥(B 0))) ≃g R.induce A' :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.val.val, x.val.property, fun h ↦ x.property (Subtype.ext h)⟩
            invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 (congrArg Subtype.val h)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact hv₀_conn.map eqv.toHom eqv.surjective
  have hex_w₀ : ∃ w₀ ∈ A', R.Adj v w₀ := by
    have hfirst : ∀ {x y : ↥(B 0)} (_q : (R.induce (B 0)).Walk x y),
        x ≠ y → ∃ u : ↥(B 0), u ≠ x ∧ R.Adj x.val u.val := fun q hne ↦ by
      cases q with
      | nil => exact (hne rfl).elim
      | @cons _ u _ hxu _ => exact ⟨u, hxu.ne.symm, hxu⟩
    obtain ⟨a₀, ha₀⟩ := hA'_ne
    obtain ⟨p⟩ := (hB_conn 0).preconnected v₀ ⟨a₀, ha₀.1⟩
    obtain ⟨u, hu_ne, hvu⟩ := hfirst p (fun h ↦ ha₀.2 (congrArg Subtype.val h).symm)
    exact ⟨u.val, ⟨u.property, fun h ↦ hu_ne (Subtype.ext h)⟩, hvu⟩
  obtain ⟨w₀, hw₀A, hvw₀⟩ := hex_w₀
  have hex_j₁ : ∃ j₁ : Fin 5, j₁ ≠ 0 ∧ ¬ ∃ x ∈ A', ∃ y ∈ B j₁, R.Adj x y := by
    by_contra hall; push Not at hall
    let B₁ : Fin 5 → Set W := fun i ↦ if i = 0 then A' else B i
    have hB₁_0 : B₁ 0 = A' := rfl
    have hB₁_ne : ∀ i, i ≠ 0 → B₁ i = B i := fun i h ↦ by simp [B₁, h]
    have hm₁ : IsMinorModel (completeGraph (Fin 5)) R B₁ := by
      refine (isMinorModel_iff _ _ B₁).mpr ⟨fun i ↦ ?_, fun i ↦ ?_,
        fun i₁ i₂ hne ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
      · by_cases h0 : i = 0 <;> [rw [h0, hB₁_0]; rw [hB₁_ne i h0]]
        · exact hA'_ne
        · exact hB_ne i
      · by_cases h0 : i = 0 <;> [rw [h0, hB₁_0]; rw [hB₁_ne i h0]]
        · exact hA'_conn
        · exact hB_conn i
      · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        have hsub : ∀ i, B₁ i ⊆ B i := fun i ↦ by
          by_cases h0 : i = 0
          · rw [h0, hB₁_0]; exact Set.sdiff_subset
          · rw [hB₁_ne i h0]
        exact Set.disjoint_left.mp (hB_disj hne) (hsub i₁ hz₁) (hsub i₂ hz₂)
      · by_cases h1 : i₁ = 0
        · rw [h1, hB₁_0, hB₁_ne i₂ (h1 ▸ hne).symm]; exact hall i₂ (h1 ▸ hne).symm
        · by_cases h2 : i₂ = 0
          · rw [h2, hB₁_0, hB₁_ne i₁ h1]
            obtain ⟨x, hx, y, hy, hxy⟩ := hall i₁ h1; exact ⟨y, hy, x, hx, hxy.symm⟩
          · rw [hB₁_ne i₁ h1, hB₁_ne i₂ h2]; exact hB_adj hne
    have hle := hmin B₁ hm₁
    rw [hB₁_0] at hle; omega
  obtain ⟨j₁, hj₁_ne0, hno_j₁⟩ := hex_j₁
  have hex_y₁ : ∃ y₁ ∈ B j₁, R.Adj v y₁ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB_adj hj₁_ne0.symm
    exact if hxv : x = v then ⟨y, hy, hxv ▸ hxy⟩ else (hno_j₁ ⟨x, ⟨hx, hxv⟩, y, hy, hxy⟩).elim
  obtain ⟨y₁, hy₁B, hvy₁⟩ := hex_y₁
  have hex_j₂ : ∃ j₂ : Fin 5, j₂ ≠ 0 ∧ j₂ ≠ j₁ ∧ ¬ ∃ x ∈ A', ∃ y ∈ B j₂, R.Adj x y := by
    by_contra hall; push Not at hall
    let B₂ : Fin 5 → Set W :=
      fun i ↦ if i = 0 then A' else if i = j₁ then insert v (B j₁) else B i
    have hB₂_0 : B₂ 0 = A' := rfl
    have hB₂_1 : B₂ j₁ = insert v (B j₁) := by simp [B₂, hj₁_ne0]
    have hB₂_oth : ∀ i, i ≠ 0 → i ≠ j₁ → B₂ i = B i := fun i h0 h1 ↦ by simp [B₂, h0, h1]
    have hm₂ : IsMinorModel (completeGraph (Fin 5)) R B₂ := by
      refine (isMinorModel_iff _ _ B₂).mpr ⟨fun i ↦ ?_, fun i ↦ ?_,
        fun i₁ i₂ hne ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
      · by_cases h0 : i = 0
        · rw [h0, hB₂_0]; exact hA'_ne
        · by_cases h1 : i = j₁
          · rw [h1, hB₂_1]; exact ⟨v, Or.inl rfl⟩
          · rw [hB₂_oth i h0 h1]; exact hB_ne i
      · by_cases h0 : i = 0
        · rw [h0, hB₂_0]; exact hA'_conn
        · by_cases h1 : i = j₁
          · rw [h1, hB₂_1]
            let y₀ : ↥(insert v (B j₁)) := ⟨y₁, Or.inr hy₁B⟩
            let hom : R.induce (B j₁) →g R.induce (insert v (B j₁)) :=
              ⟨fun u ↦ ⟨u.val, Or.inr u.property⟩, fun h ↦ h⟩
            have hto : ∀ z : ↥(insert v (B j₁)),
                (R.induce (insert v (B j₁))).Reachable y₀ z := by
              rintro ⟨z, rfl | hzB⟩
              · exact Adj.reachable hvy₁.symm
              · obtain ⟨p⟩ := (hB_conn j₁).preconnected ⟨y₁, hy₁B⟩ ⟨z, hzB⟩
                exact ⟨p.map hom⟩
            exact (connected_iff _).mpr ⟨fun z₁ z₂ ↦ (hto z₁).symm.trans (hto z₂), ⟨y₀⟩⟩
          · rw [hB₂_oth i h0 h1]; exact hB_conn i
      · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        have hcls : ∀ i, z ∈ B₂ i → (i = 0 ∧ z ∈ A') ∨ (i = j₁ ∧ z = v) ∨ (i ≠ 0 ∧ z ∈ B i) := by
          intro i hz; dsimp only [B₂] at hz; split_ifs at hz with h0 h1
          · exact Or.inl ⟨h0, hz⟩
          · exact hz.elim (fun hv ↦ Or.inr (Or.inl ⟨h1, hv⟩))
              (fun hB' ↦ Or.inr (Or.inr ⟨h1 ▸ hj₁_ne0, h1 ▸ hB'⟩))
          · exact Or.inr (Or.inr ⟨h0, hz⟩)
        rcases hcls i₁ hz₁ with ⟨rfl, hzA₁⟩ | ⟨rfl, rfl⟩ | ⟨h1_ne0, hzB₁⟩ <;>
        rcases hcls i₂ hz₂ with ⟨rfl, hzA₂⟩ | ⟨rfl, hzv₂⟩ | ⟨h2_ne0, hzB₂⟩
        · exact hne rfl
        · exact hzA₁.2 hzv₂
        · exact Set.disjoint_left.mp (hB_disj hne) hzA₁.1 hzB₂
        · exact hzA₂.2 rfl
        · exact hne rfl
        · exact Set.disjoint_left.mp (hB_disj h2_ne0.symm) v₀.property hzB₂
        · exact Set.disjoint_left.mp (hB_disj hne) hzB₁ hzA₂.1
        · exact Set.disjoint_left.mp (hB_disj h1_ne0) hzB₁ (hzv₂ ▸ v₀.property)
        · exact Set.disjoint_left.mp (hB_disj hne) hzB₁ hzB₂
      · have hsym_edge : ∀ b : Fin 5, b ≠ 0 → ∃ x ∈ B₂ 0, ∃ y ∈ B₂ b, R.Adj x y := fun b hb0 ↦ by
          rw [hB₂_0]
          by_cases hb1 : b = j₁
          · rw [hb1, hB₂_1]; exact ⟨w₀, hw₀A, v, Or.inl rfl, hvw₀.symm⟩
          · rw [hB₂_oth b hb0 hb1]; exact hall b hb0 hb1
        by_cases hi1 : i₁ = 0
        · subst hi1; exact hsym_edge i₂ hne.symm
        · by_cases hi2 : i₂ = 0
          · subst hi2
            obtain ⟨x, hx, y, hy, hxy⟩ := hsym_edge i₁ hne
            exact ⟨y, hy, x, hx, hxy.symm⟩
          · have hsub : ∀ k, k ≠ 0 → B k ⊆ B₂ k := fun k hk z hz ↦ by
              by_cases hk1 : k = j₁
              · rw [hk1, hB₂_1]; exact Or.inr (hk1 ▸ hz)
              · rw [hB₂_oth k hk hk1]; exact hz
            obtain ⟨x, hx, y, hy, hxy⟩ := hB_adj hne
            exact ⟨x, hsub i₁ hi1 hx, y, hsub i₂ hi2 hy, hxy⟩
    have hle := hmin B₂ hm₂
    rw [hB₂_0] at hle; omega
  obtain ⟨j₂, hj₂_ne0, hj₂_ne1, hno_j₂⟩ := hex_j₂
  have hex_y₂ : ∃ y₂ ∈ B j₂, R.Adj v y₂ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB_adj hj₂_ne0.symm
    exact if hxv : x = v then ⟨y, hy, hxv ▸ hxy⟩ else (hno_j₂ ⟨x, ⟨hx, hxv⟩, y, hy, hxy⟩).elim
  obtain ⟨y₂, hy₂B, hvy₂⟩ := hex_y₂
  have hwy1 : w₀ ≠ y₁ := fun h ↦ Set.disjoint_left.mp (hB_disj hj₁_ne0.symm) hw₀A.1 (h ▸ hy₁B)
  have hwy2 : w₀ ≠ y₂ := fun h ↦ Set.disjoint_left.mp (hB_disj hj₂_ne0.symm) hw₀A.1 (h ▸ hy₂B)
  have hy12 : y₁ ≠ y₂ := fun h ↦ Set.disjoint_left.mp (hB_disj hj₂_ne1.symm) hy₁B (h ▸ hy₂B)
  have hnb_v : R.neighborSet v = {w₀, y₁, y₂} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro z (rfl | rfl | rfl) <;> assumption
    · rw [Set.ncard_insert_of_notMem (by simp [hwy1, hwy2]), Set.ncard_pair hy12, hreg v]
  have hA'_edge_other : ∀ j : Fin 5, j ≠ 0 → j ≠ j₁ → j ≠ j₂ →
      ∃ x ∈ A', ∃ y ∈ B j, R.Adj x y := fun j hj0 hj1 hj2 ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB_adj hj0.symm
    by_cases hxv : x = v
    · exfalso
      rcases hnb_v ▸ (show y ∈ R.neighborSet v from hxv ▸ hxy) with rfl | rfl | rfl
      · exact Set.disjoint_left.mp (hB_disj hj0) hy hw₀A.1
      · exact Set.disjoint_left.mp (hB_disj hj1) hy hy₁B
      · exact Set.disjoint_left.mp (hB_disj hj2) hy hy₂B
    · exact ⟨x, ⟨hx, hxv⟩, y, hy, hxy⟩
  let remFin : Finset (Fin 5) := Finset.univ \ {0, j₁, j₂}
  have hrem_card : remFin.card = 2 := by
    have hc3 : ({0, j₁, j₂} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj₁_ne0.symm, hj₂_ne0.symm]),
        Finset.card_pair hj₂_ne1.symm]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hc3]
  obtain ⟨j₃, j₄, hj34, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hj₃_not : j₃ ≠ 0 ∧ j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    simpa [remFin] using (hrem_eq ▸ Finset.mem_insert_self j₃ {j₄} : j₃ ∈ remFin)
  have hj₄_not : j₄ ≠ 0 ∧ j₄ ≠ j₁ ∧ j₄ ≠ j₂ := by
    simpa [remFin] using
      (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₄) : j₄ ∈ remFin)
  let BK : Fin 3 ⊕ Fin 3 → Set W := fun u ↦
    match u with
    | .inl 0 => {v} | .inl 1 => B j₃ | .inl 2 => B j₄
    | .inr 0 => A' | .inr 1 => B j₁ | .inr 2 => B j₂
  rw [isMinor_iff]
  refine ⟨BK, (isMinorModel_iff _ _ BK).mpr ⟨fun u ↦ ?_, fun u ↦ ?_,
    fun u₁ u₂ hne ↦ ?_, fun u₁ u₂ hadj ↦ ?_⟩⟩
  · rcases u with i | j <;> [fin_cases i; fin_cases j] <;>
      first | exact Set.singleton_nonempty v | exact hA'_ne | exact hB_ne _
  · rcases u with i | j <;> [fin_cases i; fin_cases j] <;>
      first | exact (connected_iff _).mpr
                ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ by subst h1; subst h2; exact .rfl, ⟨⟨v, rfl⟩⟩⟩
            | exact hA'_conn | exact hB_conn _
  · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    let idx4 : Fin 4 → Fin 5 := ![j₃, j₄, j₁, j₂]
    have hidx_ne0 : ∀ t : Fin 4, idx4 t ≠ 0 := fun t ↦ by
      fin_cases t <;>
        first | exact hj₃_not.1 | exact hj₄_not.1 | exact hj₁_ne0 | exact hj₂_ne0
    have hidx_inj : Function.Injective idx4 := by
      intro t₁ t₂ h; fin_cases t₁ <;> fin_cases t₂ <;> dsimp [idx4] at h <;>
        first | rfl | exact (hj34 h).elim | exact (hj34 h.symm).elim
              | exact (hj₃_not.2.1 h).elim | exact (hj₃_not.2.2 h).elim
              | exact (hj₄_not.2.1 h).elim | exact (hj₄_not.2.2 h).elim
              | exact (hj₃_not.2.1 h.symm).elim | exact (hj₃_not.2.2 h.symm).elim
              | exact (hj₄_not.2.1 h.symm).elim | exact (hj₄_not.2.2 h.symm).elim
              | exact (hj₂_ne1 h.symm).elim | exact (hj₂_ne1 h).elim
    let toCat : Fin 3 ⊕ Fin 3 → Option (Fin 4)
      | .inl 0 => none | .inr 0 => none
      | .inl 1 => some 0 | .inl 2 => some 1 | .inr 1 => some 2 | .inr 2 => some 3
    have hcls : ∀ u, z ∈ BK u → (u = .inl 0 ∧ z = v) ∨ (u = .inr 0 ∧ z ∈ A') ∨
        ∃ t : Fin 4, toCat u = some t ∧ z ∈ B (idx4 t) := fun u hzu ↦ by
      rcases u with i | j <;> [fin_cases i; fin_cases j] <;>
        first | exact Or.inl ⟨rfl, hzu⟩ | exact Or.inr (Or.inl ⟨rfl, hzu⟩)
              | exact Or.inr (Or.inr ⟨_, rfl, hzu⟩)
    rcases hcls u₁ hz₁ with ⟨rfl, rfl⟩ | ⟨rfl, hzA₁⟩ | ⟨t₁, hc₁, hzt₁⟩ <;>
    rcases hcls u₂ hz₂ with ⟨rfl, hzv₂⟩ | ⟨rfl, hzA₂⟩ | ⟨t₂, hc₂, hzt₂⟩
    · exact hne rfl
    · exact hzA₂.2 rfl
    · exact Set.disjoint_left.mp (hB_disj (hidx_ne0 t₂).symm) v₀.property hzt₂
    · exact hzA₁.2 hzv₂
    · exact hne rfl
    · exact Set.disjoint_left.mp (hB_disj (hidx_ne0 t₂).symm) hzA₁.1 hzt₂
    · exact Set.disjoint_left.mp (hB_disj (hidx_ne0 t₁)) hzt₁ (hzv₂ ▸ v₀.property)
    · exact Set.disjoint_left.mp (hB_disj (hidx_ne0 t₁)) hzt₁ hzA₂.1
    · refine Set.disjoint_left.mp (hB_disj fun hk ↦ ?_) hzt₁ hzt₂
      have ht := hidx_inj hk; subst ht
      clear hz₁ hz₂ hzt₁ hzt₂ hk; revert u₁ u₂ t₁ hc₁ hc₂ hne; decide
  · have hbipart : ∀ i j : Fin 3, ∃ x ∈ BK (.inl i), ∃ y ∈ BK (.inr j), R.Adj x y := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact ⟨v, rfl, w₀, hw₀A, hvw₀⟩
      · exact ⟨v, rfl, y₁, hy₁B, hvy₁⟩
      · exact ⟨v, rfl, y₂, hy₂B, hvy₂⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := hA'_edge_other j₃ hj₃_not.1 hj₃_not.2.1 hj₃_not.2.2
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · exact hB_adj hj₃_not.2.1
      · exact hB_adj hj₃_not.2.2
      · obtain ⟨x, hx, y, hy, hxy⟩ := hA'_edge_other j₄ hj₄_not.1 hj₄_not.2.1 hj₄_not.2.2
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · exact hB_adj hj₄_not.2.1
      · exact hB_adj hj₄_not.2.2
    rcases u₁ with i | j <;> rcases u₂ with i' | j'
    · simp [completeBipartiteGraph] at hadj
    · exact hbipart i j'
    · obtain ⟨x, hx, y, hy, hxy⟩ := hbipart i' j; exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp [completeBipartiteGraph] at hadj

private def truncGraph {W : Type*} (R : SimpleGraph W) : SimpleGraph R.Dart where
  Adj d₁ d₂ := (d₁ ≠ d₂ ∧ d₁.fst = d₂.fst) ∨ d₂ = d₁.symm
  symm := ⟨fun d₁ d₂ h ↦ by
    rcases h with ⟨hne, hfst⟩ | rfl
    · exact Or.inl ⟨hne.symm, hfst.symm⟩
    · exact Or.inr d₁.symm_symm.symm⟩
  loopless := ⟨fun d h ↦ by
    rcases h with ⟨hne, _⟩ | heq
    · exact hne rfl
    · exact d.symm_ne heq.symm⟩

private lemma dart_fiber_three_rot {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (P : PlanarMap R) (d : R.Dart) :
    P.rot d ≠ d ∧ P.rot.symm d ≠ d ∧ P.rot.symm d ≠ P.rot d ∧
      P.rot (P.rot (P.rot d)) = d ∧
      ∀ d' : R.Dart, (d' ≠ d ∧ d'.fst = d.fst) ↔ d' = P.rot d ∨ d' = P.rot.symm d := by
  classical
  have _ : Finite R.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let F : Set R.Dart := {d' : R.Dart | d'.fst = d.fst}
  have hF_card : F.ncard = 3 := by
    let φ : R.neighborSet d.fst → F := fun u ↦ ⟨⟨(d.fst, u.val), u.property⟩, rfl⟩
    have hbij : Function.Bijective φ :=
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun x : F ↦ x.val.snd) h),
        fun ⟨d', hd'⟩ ↦
          ⟨⟨d'.snd, hd' ▸ d'.adj⟩, Subtype.ext (Dart.ext _ _ (Prod.ext hd'.symm rfl))⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij),
      Nat.card_coe_set_eq, hreg d.fst]
  have hdF : d ∈ F := rfl
  have h1F : P.rot d ∈ F := P.rot_fst d
  have h2F : P.rot (P.rot d) ∈ F := (P.rot_fst (P.rot d)).trans (P.rot_fst d)
  have hne1 : P.rot d ≠ d := by
    intro hfix
    have hsub : F ⊆ {d} := fun d' hd' ↦ by
      rw [Set.mem_singleton_iff]
      exact ((P.sameCycle_of_fst_eq d d' hd'.symm).eq_of_left hfix).symm
    have := Set.ncard_le_ncard hsub
    rw [hF_card, Set.ncard_singleton] at this
    omega
  have hne2 : P.rot (P.rot d) ≠ d := by
    intro h2
    have hsub : F ⊆ {d, P.rot d} := fun d' hd' ↦ by
      obtain ⟨k, hk⟩ := (P.sameCycle_of_fst_eq d d' hd'.symm).exists_nat_pow_eq
      have hmod : ∀ n : ℕ, (P.rot ^ n) d = d ∨ (P.rot ^ n) d = P.rot d := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl h2
      rcases hmod k with h | h <;> rw [← hk, h] <;> simp
    have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
    rw [hF_card, Set.ncard_singleton] at hle
    omega
  have hne12 : P.rot (P.rot d) ≠ P.rot d := fun h ↦ hne1 (P.rot.injective h)
  have h3_eq : F = {d, P.rot d, P.rot (P.rot d)} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite F)).symm
    · rintro x (rfl | rfl | rfl) <;> assumption
    · rw [Set.ncard_insert_of_notMem (by simp [hne1.symm, hne2.symm]),
        Set.ncard_pair hne12.symm, hF_card]
  have hpow3 : P.rot (P.rot (P.rot d)) = d := by
    have h3F : P.rot (P.rot (P.rot d)) ∈ F := (P.rot_fst _).trans h2F
    rw [h3_eq] at h3F
    rcases h3F with h | h | h
    · exact h
    · exact (hne2 (P.rot.injective h)).elim
    · exact (hne1 (P.rot.injective (P.rot.injective h))).elim
  have hsymm_eq : P.rot.symm d = P.rot (P.rot d) :=
    P.rot.injective (by rw [P.rot.apply_symm_apply, hpow3])
  refine ⟨hne1, hsymm_eq ▸ hne2, hsymm_eq ▸ hne12, hpow3, fun d' ↦ ?_⟩
  rw [hsymm_eq]
  change (d' ≠ d ∧ d' ∈ F) ↔ d' = P.rot d ∨ d' = P.rot (P.rot d)
  rw [h3_eq]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hne1, Or.inr (Or.inl rfl)⟩
    · exact ⟨hne2, Or.inr (Or.inr rfl)⟩

/-- If `R` is a finite `3`-regular, `3`-vertex-connected, Wagner-planar simple graph, then its line
graph `R.lineGraph` is topologically planar. -/
theorem isTopologicallyPlanar_lineGraph_of_cubic_isWagnerPlanar
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (h3 : R.IsVertexConnected 3)
    (hplan : R.IsWagnerPlanar) :
    R.lineGraph.IsTopologicallyPlanar := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have _ : Finite R.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype R.Dart := Fintype.ofFinite R.Dart
  obtain ⟨P⟩ := hplan.exists_planarMap_of_isVertexConnected_three h3
  let T := truncGraph R
  have _ : Finite T.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype T.Dart := Fintype.ofFinite T.Dart
  have hout_dart : ∀ w : W, ∃ d : R.Dart, d.fst = w := fun w ↦ by
    obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hreg w]; omega)
    exact ⟨⟨(w, u), hu⟩, rfl⟩
  have hfst_symm : ∀ x : R.Dart, (P.rot.symm x).fst = x.fst := fun x ↦ by
    have h := P.rot_fst (P.rot.symm x)
    rw [P.rot.apply_symm_apply] at h
    exact h.symm
  let toTDart : R.Dart × Fin 3 → T.Dart := fun ⟨x, i⟩ ↦
    match i with
    | 0 => ⟨(x, x.symm), Or.inr rfl⟩
    | 1 => ⟨(x, P.rot x), Or.inl ⟨(dart_fiber_three_rot hreg P x).1.symm, (P.rot_fst x).symm⟩⟩
    | 2 => ⟨(x, P.rot.symm x),
        Or.inl ⟨(dart_fiber_three_rot hreg P x).2.1.symm, (hfst_symm x).symm⟩⟩
  have htf : ∀ p : R.Dart × Fin 3, (toTDart p).fst = p.1 :=
    fun ⟨_, i⟩ ↦ by fin_cases i <;> rfl
  have hbij_TD : Function.Bijective toTDart := by
    refine ⟨fun ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h ↦ ?_, fun δ ↦ ?_⟩
    · have hx : x₁ = x₂ :=
        (htf (x₁, i₁)).symm.trans ((congrArg (fun δ : T.Dart ↦ δ.fst) h).trans (htf (x₂, i₂)))
      subst hx
      have hsnd : (toTDart (x₁, i₁)).snd = (toTDart (x₁, i₂)).snd :=
        congrArg (fun δ : T.Dart ↦ δ.snd) h
      have hfib := dart_fiber_three_rot hreg P x₁
      have hsr : x₁.symm ≠ P.rot x₁ := fun heq ↦
        x₁.snd_ne_fst ((congrArg (fun d : R.Dart ↦ d.fst) heq).trans (P.rot_fst x₁))
      have hsi : x₁.symm ≠ P.rot.symm x₁ := fun heq ↦
        x₁.snd_ne_fst ((congrArg (fun d : R.Dart ↦ d.fst) heq).trans (hfst_symm x₁))
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact (hsr hsnd).elim
      · exact (hsi hsnd).elim
      · exact (hsr hsnd.symm).elim
      · rfl
      · exact (hfib.2.2.1 hsnd.symm).elim
      · exact (hsi hsnd.symm).elim
      · exact (hfib.2.2.1 hsnd).elim
      · rfl
    · rcases δ.adj with ⟨hne, hfst⟩ | hsym
      · exact (((dart_fiber_three_rot hreg P δ.fst).2.2.2.2 δ.snd).mp ⟨hne.symm, hfst.symm⟩).elim
          (fun h1 ↦ ⟨(δ.fst, 1), Dart.ext _ _ (Prod.ext rfl h1.symm)⟩)
          (fun h2 ↦ ⟨(δ.fst, 2), Dart.ext _ _ (Prod.ext rfl h2.symm)⟩)
      · exact ⟨(δ.fst, 0), Dart.ext _ _ (Prod.ext rfl hsym.symm)⟩
  let eTD : T.Dart ≃ R.Dart × Fin 3 := (Equiv.ofBijective toTDart hbij_TD).symm
  let stepFin3 : Equiv.Perm (Fin 3) :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  let rotProd : Equiv.Perm (R.Dart × Fin 3) := Equiv.prodCongr (Equiv.refl R.Dart) stepFin3
  let rotT : Equiv.Perm T.Dart := eTD.symm.permCongr rotProd
  have hfst_rotT : ∀ δ : T.Dart, (rotT δ).fst = δ.fst := by
    intro δ
    obtain ⟨⟨x, i⟩, rfl⟩ := eTD.symm.surjective δ
    change (eTD.symm (rotProd (eTD (eTD.symm (x, i))))).fst = (toTDart (x, i)).fst
    rw [eTD.apply_symm_apply]
    fin_cases i <;> rfl
  have hsc_rotT : ∀ {δ₁ δ₂ : T.Dart}, δ₁.fst = δ₂.fst → rotT.SameCycle δ₁ δ₂ := by
    intro δ₁ δ₂ hfst
    obtain ⟨⟨x₁, i₁⟩, rfl⟩ := eTD.symm.surjective δ₁
    obtain ⟨⟨x₂, i₂⟩, rfl⟩ := eTD.symm.surjective δ₂
    have hx : x₁ = x₂ := by
      have h1 : (toTDart (x₁, i₁)).fst = x₁ := by fin_cases i₁ <;> rfl
      have h2 : (toTDart (x₂, i₂)).fst = x₂ := by fin_cases i₂ <;> rfl
      exact h1.symm.trans (hfst.trans h2)
    subst hx
    have hsc3 : stepFin3.SameCycle i₁ i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;>
        first | exact ⟨(0 : ℕ), rfl⟩ | exact ⟨(1 : ℕ), by decide⟩ | exact ⟨(2 : ℕ), by decide⟩
    obtain ⟨n, hn⟩ := hsc3.exists_nat_pow_eq
    have hrot_pow : ∀ m : ℕ, (rotProd ^ m) (x₁, i₁) = (x₁, (stepFin3 ^ m) i₁) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
    have hsc : rotProd.SameCycle (x₁, i₁) (x₁, i₂) :=
      ⟨(n : ℕ), by rw [zpow_natCast, hrot_pow n, hn]⟩
    obtain ⟨k, hk⟩ := hsc
    refine ⟨k, ?_⟩
    have hpow : rotT ^ k = eTD.symm.permCongr (rotProd ^ k) :=
      (map_zpow (Equiv.permCongrHom eTD.symm) rotProd k).symm
    simp only [hpow, Equiv.permCongr_apply, Equiv.symm_symm, eTD.apply_symm_apply, hk]
  let facePermT : Equiv.Perm T.Dart := rotT * T.dartSymmPerm
  let ψR : Equiv.Perm R.Dart := P.facePerm
  let φ : Equiv.Perm (R.Dart × Fin 3) := eTD.permCongr facePermT
  have hφ_eval : ∀ x : R.Dart,
      φ (x, 0) = (x.symm, 1) ∧ φ (x, 1) = (P.rot x, 0) ∧ φ (x, 2) = (P.rot.symm x, 2) := by
    intro x
    have happly : ∀ y : R.Dart, ∀ i : Fin 3, φ (y, i) = rotProd (eTD (toTDart (y, i)).symm) :=
      fun y i ↦ by
        change eTD (eTD.symm (rotProd (eTD (eTD.symm (y, i)).symm))) = _
        rw [eTD.apply_symm_apply]; rfl
    have heTD_to : ∀ y : R.Dart, ∀ i : Fin 3, eTD (toTDart (y, i)) = (y, i) :=
      fun y i ↦ eTD.apply_symm_apply (y, i)
    refine ⟨?_, ?_, ?_⟩
    · rw [happly x 0]
      have hs : (toTDart (x, 0)).symm = toTDart (x.symm, 0) := Dart.ext _ _ rfl
      rw [hs, heTD_to x.symm 0]; rfl
    · rw [happly x 1]
      have hs : (toTDart (x, 1)).symm = toTDart (P.rot x, 2) :=
        Dart.ext _ _ (Prod.ext rfl (P.rot.symm_apply_apply x).symm)
      rw [hs, heTD_to (P.rot x) 2]; rfl
    · rw [happly x 2]
      have hs : (toTDart (x, 2)).symm = toTDart (P.rot.symm x, 1) :=
        Dart.ext _ _ (Prod.ext rfl (P.rot.apply_symm_apply x).symm)
      rw [hs, heTD_to (P.rot.symm x) 1]; rfl
  have hφ_pow_two : ∀ (n : ℕ) (x : R.Dart),
      (φ ^ n) (x, 2) = (((P.rot⁻¹) ^ n) x, 2) ∧ ((φ⁻¹) ^ n) (x, 2) = ((P.rot ^ n) x, 2) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨rfl, rfl⟩
    | succ n ih =>
      intro x
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Equiv.Perm.mul_apply, (ih x).1, (hφ_eval _).2.2, pow_succ',
          Equiv.Perm.mul_apply]
        rfl
      · have hinv2 : ∀ y : R.Dart, φ⁻¹ (y, 2) = (P.rot y, 2) := fun y ↦
          φ.injective (by
            change φ (φ.symm (y, 2)) = φ (P.rot y, 2)
            rw [φ.apply_symm_apply, (hφ_eval (P.rot y)).2.2, P.rot.symm_apply_apply])
        rw [pow_succ', Equiv.Perm.mul_apply, (ih x).2, hinv2, pow_succ', Equiv.Perm.mul_apply]
  have hφ_pow_zero : ∀ (k : ℕ) (x : R.Dart),
      (φ ^ (2 * k)) (x, 0) = ((ψR ^ k) x, 0) ∧
      (φ ^ (2 * k + 1)) (x, 0) = (((ψR ^ k) x).symm, 1) := by
    intro k
    induction k with
    | zero => exact fun x ↦ ⟨rfl, (hφ_eval x).1⟩
    | succ k ih =>
      intro x
      have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hstep : (φ ^ (2 * (k + 1))) (x, 0) = ((ψR ^ (k + 1)) x, 0) := by
        rw [heven, pow_succ', Equiv.Perm.mul_apply, (ih x).2, (hφ_eval _).2.1,
          pow_succ', Equiv.Perm.mul_apply]
        rfl
      refine ⟨hstep, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, (hφ_eval _).1]
  have hφ_zpow_2 : ∀ (z : ℤ) (x : R.Dart),
      ((φ ^ z) (x, 2)).2 = 2 ∧ ((φ ^ z) (x, 2)).1.fst = x.fst := by
    intro z x
    cases z with
    | ofNat n =>
      change ((φ ^ n) (x, 2)).2 = 2 ∧ ((φ ^ n) (x, 2)).1.fst = x.fst
      rw [(hφ_pow_two n x).1]
      refine ⟨rfl, ?_⟩
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hfst_symm _).trans ih
    | negSucc n =>
      change (((φ⁻¹) ^ (n + 1)) (x, 2)).2 = 2 ∧ (((φ⁻¹) ^ (n + 1)) (x, 2)).1.fst = x.fst
      rw [(hφ_pow_two (n + 1) x).2]
      refine ⟨rfl, ?_⟩
      induction n with
      | zero => exact P.rot_fst x
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (P.rot_fst _).trans ih
  have hφ_not_2 : ∀ (z : ℤ) (x : R.Dart), ((φ ^ z) (x, 0)).2 ≠ 2 := by
    intro z x h2
    have hrev : ((φ ^ (-z)) ((φ ^ z) (x, 0))).2 = 2 := by
      obtain ⟨y, hy⟩ : ∃ y, (φ ^ z) (x, 0) = (y, 2) := ⟨((φ ^ z) (x, 0)).1, Prod.ext rfl h2⟩
      rw [hy]; exact (hφ_zpow_2 (-z) y).1
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at hrev
    change (0 : Fin 3) = 2 at hrev
    exact absurd hrev (by decide)
  have hφ_sc_zero : ∀ x y : R.Dart, φ.SameCycle (x, 0) (y, 0) ↔ ψR.SameCycle x y := by
    intro x y
    constructor
    · intro hsc
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rw [hdiv] at hn
      rcases Nat.mod_two_eq_zero_or_one n with hm0 | hm1
      · rw [hm0, add_zero, (hφ_pow_zero (n / 2) x).1] at hn
        exact ⟨(n / 2 : ℕ), congrArg Prod.fst hn⟩
      · rw [hm1, (hφ_pow_zero (n / 2) x).2] at hn
        have hsnd : (1 : Fin 3) = 0 := congrArg Prod.snd hn
        exact absurd hsnd (by decide)
    · intro hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      refine ⟨((2 * k : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, (hφ_pow_zero k x).1, hk]
  let Qφ := Quotient (Equiv.Perm.SameCycle.setoid φ)
  let QF := Quotient (Equiv.Perm.SameCycle.setoid ψR)
  let orbMap : W ⊕ QF → Qφ := Sum.elim
    (fun w ↦ ⟦((hout_dart w).choose, 2)⟧)
    (Quotient.map' (fun x : R.Dart ↦ (x, (0 : Fin 3))) fun x y h ↦ (hφ_sc_zero x y).mpr h)
  have horb_bij : Function.Bijective orbMap := by
    refine ⟨?_, ?_⟩
    · rintro (w₁ | q₁) (w₂ | q₂) h
      · obtain ⟨z, hz⟩ := Quotient.exact h
        have hfst := (hφ_zpow_2 z (hout_dart w₁).choose).2
        rw [hz, (hout_dart w₁).choose_spec, (hout_dart w₂).choose_spec] at hfst
        exact congrArg Sum.inl hfst.symm
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        obtain ⟨z, hz⟩ := (Quotient.exact hy).symm
        exact (hφ_not_2 z y (by rw [hz])).elim
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        obtain ⟨z, hz⟩ := Quotient.exact hx
        exact (hφ_not_2 z x (by rw [hz])).elim
      · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
        exact congrArg Sum.inr
          (Quotient.sound ((hφ_sc_zero x y).mp (Quotient.exact hxy)))
    · intro q
      refine Quotient.inductionOn q fun ⟨x, i⟩ ↦ ?_
      fin_cases i
      · exact ⟨Sum.inr ⟦x⟧, rfl⟩
      · refine ⟨Sum.inr ⟦x.symm⟧, Quotient.sound ⟨1, ?_⟩⟩
        simpa using (hφ_eval x.symm).1
      · refine ⟨Sum.inl x.fst, Quotient.sound ?_⟩
        have hd0 := (hout_dart x.fst).choose_spec
        obtain ⟨n, hn⟩ := (Equiv.Perm.sameCycle_inv.mpr
          (P.sameCycle_of_fst_eq _ _ hd0)).exists_nat_pow_eq
        refine ⟨((n : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, (hφ_pow_two n (hout_dart x.fst).choose).1, hn]
        rfl
  have horb_faceT :
      TauCeti.orbitCount facePermT = Nat.card W + TauCeti.orbitCount P.facePerm := by
    rw [← Equiv.orbitCount_permCongr eTD facePermT]
    change TauCeti.orbitCount φ = Nat.card W + TauCeti.orbitCount ψR
    rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def,
      ← Nat.card_congr (Equiv.ofBijective orbMap horb_bij), Nat.card_sum]
  have hR_conn : R.Connected := by
    obtain ⟨hcard4, hpre⟩ := isVertexConnected_iff.mp h3
    have _ : Nonempty W := by
      rw [ENat.card_eq_coe_natCard] at hcard4
      have h4 : 4 ≤ Nat.card W :=
        Nat.cast_le.mp (show ((4 : ℕ) : ENat) ≤ (Nat.card W : ENat) from hcard4)
      exact (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) h4)).1
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := hpre (by simp : (∅ : Set W).encard < 3)
      ⟨u, Set.notMem_empty u⟩ ⟨v, Set.notMem_empty v⟩
    exact ⟨p.map (Copy.induce R _).toHom⟩
  obtain ⟨w₀⟩ := hR_conn.nonempty
  obtain ⟨d₀, _⟩ := hout_dart w₀
  have hT_conn : T.Connected := by
    have _ : Nonempty R.Dart := ⟨d₀⟩
    have hsame_fst : ∀ x y : R.Dart, x.fst = y.fst → T.Reachable x y := fun x y hxy ↦ by
      by_cases h : x = y
      · subst h; exact .rfl
      · exact Adj.reachable (Or.inl ⟨h, hxy⟩)
    refine ⟨fun d₁ d₂ ↦ ?_⟩
    obtain ⟨p⟩ := hR_conn.preconnected d₁.fst d₂.fst
    have hwalk : ∀ {u v : W} (_ : R.Walk u v) (x y : R.Dart),
        x.fst = u → y.fst = v → T.Reachable x y := by
      intro u v q
      induction q with
      | nil => exact fun x y hx hy ↦ hsame_fst x y (hx.trans hy.symm)
      | @cons a b _ hab _ ih =>
        intro x y hx hy
        let dab : R.Dart := ⟨(a, b), hab⟩
        exact ((hsame_fst x dab hx).trans (Adj.reachable (Or.inr rfl))).trans
          (ih dab.symm y rfl hy)
    exact hwalk p d₁ d₂ rfl rfl
  have hcard_TDart : Nat.card T.Dart = 3 * Nat.card R.Dart := by
    rw [Nat.card_congr eTD, Nat.card_prod, Nat.card_fin, mul_comm]
  have horb_rotR : TauCeti.orbitCount P.rot = Nat.card W := by
    rw [Nat.card_eq_fintype_card]
    exact P.orbitCount_rot_eq_card fun w ↦ let ⟨d, hd⟩ := hout_dart w; ⟨d.snd, hd ▸ d.adj⟩
  have horb_rotT : TauCeti.orbitCount rotT = Nat.card R.Dart := by
    have hfst_zpow : ∀ (k : ℤ) (δ : T.Dart), ((rotT ^ k) δ).fst = δ.fst := fun k ↦
      Int.induction_on k (fun _ ↦ by simp)
        (fun _ ih δ ↦ by rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hfst_rotT])
        (fun _ ih δ ↦ by
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
          simpa using (hfst_rotT (rotT⁻¹ δ)).symm)
    let qRot : Quotient (Equiv.Perm.SameCycle.setoid rotT) → R.Dart :=
      Quotient.lift (fun δ : T.Dart ↦ δ.fst) fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
    have hbij_rot : Function.Bijective qRot :=
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy ↦ Quotient.sound (hsc_rotT hxy)) h,
       fun x ↦ ⟨⟦⟨(x, x.symm), Or.inr rfl⟩⟧, rfl⟩⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective qRot hbij_rot)]
  have hpmR := (R.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have hpmT := (T.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have heuR := P.euler_eq_two
  rw [TauCeti.orbitCount_mul_comm R.dartSymmPerm P.rot] at heuR
  change (TauCeti.orbitCount P.rot : ℤ) + TauCeti.orbitCount R.dartSymmPerm +
    TauCeti.orbitCount P.facePerm = (Nat.card R.Dart : ℤ) + 2 at heuR
  have heuT : (TauCeti.orbitCount rotT : ℤ) + TauCeti.orbitCount (dartRev T) +
      TauCeti.orbitCount (dartRev T * rotT) = (Nat.card T.Dart : ℤ) + 2 := by
    change (TauCeti.orbitCount rotT : ℤ) + TauCeti.orbitCount T.dartSymmPerm +
      TauCeti.orbitCount (T.dartSymmPerm * rotT) = (Nat.card T.Dart : ℤ) + 2
    rw [TauCeti.orbitCount_mul_comm T.dartSymmPerm rotT]
    change (TauCeti.orbitCount rotT : ℤ) + TauCeti.orbitCount T.dartSymmPerm +
      TauCeti.orbitCount facePermT = (Nat.card T.Dart : ℤ) + 2
    rw [horb_rotT, horb_faceT, hcard_TDart]
    rw [horb_rotR] at heuR
    omega
  let PRT : PlanarRotation T := ⟨rotT, hfst_rotT, fun _ _ h ↦ hsc_rotT h, heuT⟩
  have hT_wagner : T.IsWagnerPlanar :=
    PRT.isWagnerPlanar hT_conn ⟨⟨(d₀, d₀.symm), Or.inr rfl⟩⟩
  -- Contract matching `{d, d.symm}` to exhibit `R.lineGraph` as a minor of `T`.
  have hmin : IsMinor R.lineGraph T := by
    rw [isMinor_iff]
    let B : R.edgeSet → Set R.Dart := fun e ↦ {d : R.Dart | d.edge = e.val}
    refine ⟨B, (isMinorModel_iff R.lineGraph T B).mpr ⟨fun e ↦ ?_, fun e ↦ ?_,
      fun e₁ e₂ hne ↦ ?_, fun e₁ e₂ hadj ↦ ?_⟩⟩
    · obtain ⟨s, hs⟩ := e
      induction s using Sym2.ind with
      | _ u v => exact ⟨⟨(u, v), R.mem_edgeSet.mp hs⟩, rfl⟩
    · obtain ⟨s, hs⟩ := e
      induction s using Sym2.ind with
      | _ u v =>
        let d₁ : R.Dart := ⟨(u, v), R.mem_edgeSet.mp hs⟩
        rw [connected_iff]
        refine ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_, ⟨⟨d₁, rfl⟩⟩⟩
        by_cases h : x₁ = x₂
        · subst h; exact .rfl
        · refine Adj.reachable (Or.inr ?_)
          have heq : s(x₁.fst, x₁.snd) = s(x₂.fst, x₂.snd) := hx₁.trans hx₂.symm
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (h (Dart.ext _ _ (Prod.ext h1 h2))).elim
          · exact Dart.ext _ _ (Prod.ext h2.symm h1.symm)
    · exact Set.disjoint_left.mpr fun _ hd₁ hd₂ ↦ hne (Subtype.ext (hd₁.symm.trans hd₂))
    · rw [lineGraph_adj_iff_exists] at hadj
      obtain ⟨hne, w, hw₁, hw₂⟩ := hadj
      obtain ⟨s₁, hs₁⟩ := e₁; obtain ⟨s₂, hs₂⟩ := e₂
      have hex_u : ∀ {s : Sym2 W}, w ∈ s → ∃ u, s(w, u) = s := fun {s} ↦
        Sym2.ind (fun a b hw ↦ (Sym2.mem_iff.mp hw).elim (fun h ↦ ⟨b, h ▸ rfl⟩)
          (fun h ↦ ⟨a, h ▸ Sym2.eq_swap⟩)) s
      obtain ⟨u₁, heq₁⟩ := hex_u (show w ∈ s₁ from hw₁)
      obtain ⟨u₂, heq₂⟩ := hex_u (show w ∈ s₂ from hw₂)
      let d₁ : R.Dart := ⟨(w, u₁), R.mem_edgeSet.mp (heq₁.symm ▸ hs₁)⟩
      let d₂ : R.Dart := ⟨(w, u₂), R.mem_edgeSet.mp (heq₂.symm ▸ hs₂)⟩
      exact ⟨d₁, heq₁, d₂, heq₂, Or.inl
        ⟨fun h ↦ hne (Subtype.ext (heq₁.symm.trans ((congrArg Dart.edge h).trans heq₂))), rfl⟩⟩
  have _ : Finite R.edgeSet := Set.toFinite _
  exact (isTopologicallyPlanar_iff_isWagnerPlanar R.lineGraph).mpr (hT_wagner.of_isMinor hmin)

/-- Every finite `3`-regular cyclically `4`-connected simple graph whose line graph is not
topologically planar has at least `6` vertices. -/
theorem six_le_natCard_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected)
    (hnonplan : ¬ R.lineGraph.IsTopologicallyPlanar) :
    6 ≤ Nat.card W := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨w₀⟩ := (isCyclicallyFourConnected_iff.mp hcyc).1.nonempty
  have h4 : 4 ≤ Nat.card W := by
    have hcard_ins : (insert w₀ (R.neighborSet w₀)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (fun h ↦ R.loopless.irrefl w₀ h), hreg w₀]
    rw [← Set.ncard_univ, ← hcard_ins]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have heven := two_mul_natCard_edgeSet_of_cubic hreg
  by_contra hlt6
  have hle4 : Fintype.card W ≤ 4 := by rw [Fintype.card_eq_nat_card]; omega
  have h3 : R.IsVertexConnected 3 :=
    isVertexConnected_three_of_cubic_isCyclicallyFourConnected hreg hcyc h4
  have hplan : R.IsWagnerPlanar := isWagnerPlanar_of_card_le_four R hle4
  exact hnonplan (isTopologicallyPlanar_lineGraph_of_cubic_isWagnerPlanar hreg h3 hplan)

/-- Every finite `3`-regular cyclically `4`-connected simple graph whose line graph is not
topologically planar contains `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$) as a topological
minor. -/
theorem isTopologicalMinor_k33_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph
    {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3)
    (hcyc : R.IsCyclicallyFourConnected)
    (hnonplan : ¬ R.lineGraph.IsTopologicallyPlanar) :
    SimpleGraph.IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) R := by
  have h6 : 6 ≤ Nat.card W :=
    six_le_natCard_of_cubic_isCyclicallyFourConnected_not_planar_lineGraph hreg hcyc hnonplan
  have h3 : R.IsVertexConnected 3 :=
    isVertexConnected_three_of_cubic_isCyclicallyFourConnected hreg hcyc (by omega)
  have hnotW : ¬ R.IsWagnerPlanar :=
    fun hw ↦ hnonplan (isTopologicallyPlanar_lineGraph_of_cubic_isWagnerPlanar hreg h3 hw)
  have hdeg : ∀ w : Fin 3 ⊕ Fin 3,
      ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet w).ncard ≤ 3 := by
    rintro (i | j)
    · refine (Set.ncard_le_ncard (t := Set.range Sum.inr) fun x hx ↦ ?_).trans
        (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
      rcases x with _ | j
      · simp [mem_neighborSet] at hx
      · exact ⟨j, rfl⟩
    · refine (Set.ncard_le_ncard (t := Set.range Sum.inl) fun x hx ↦ ?_).trans
        (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
      rcases x with i | _
      · exact ⟨i, rfl⟩
      · simp [mem_neighborSet] at hx
  rw [← isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun _ ↦ Set.toFinite _) hdeg]
  by_contra hnot33
  exact hnotW ⟨fun h5 ↦ hnot33 (isMinor_k33_of_cubic_isMinor_k5 hreg h5), hnot33⟩

private lemma walk_snd_edge_mem {W : Type*} {G : SimpleGraph W} {x y : W}
    (p : G.Walk x y) (hp : ¬ p.Nil) : s(x, p.snd) ∈ p.edges := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons _ _ => simp [Walk.snd]

/-- Functoriality of line graphs from topological minors to minors: if `H` is a topological minor
of `G`, then `H.lineGraph` is a minor of `G.lineGraph`. -/
theorem isMinor_lineGraph_of_isTopologicalMinor
    {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (h : SimpleGraph.IsTopologicalMinor H G) :
    SimpleGraph.IsMinor H.lineGraph G.lineGraph := by
  rw [isTopologicalMinor_iff] at h
  obtain ⟨f, hf⟩ := h
  obtain ⟨hf_inj, P, hP_symm, _, _, hP_disj⟩ := (isTopologicalMinorModel_iff H G f).mp hf
  let B : H.edgeSet → Set G.edgeSet := fun e ↦
    {e' : G.edgeSet | ∃ (u v : U) (huv : H.Adj u v), s(u, v) = e.val ∧ e'.val ∈ (P huv).edges}
  have hB_iff : ∀ {u v : U} (huv : H.Adj u v) (e : H.edgeSet),
      s(u, v) = e.val → ∀ e' : G.edgeSet, e' ∈ B e ↔ e'.val ∈ (P huv).edges := by
    intro u v huv e he e'
    refine ⟨fun ⟨u', v', _huv', he', hmem⟩ ↦ ?_, fun hmem ↦ ⟨u, v, huv, he, hmem⟩⟩
    rcases Sym2.eq_iff.mp (he'.trans he.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem
    · rw [hP_symm huv, Walk.edges_reverse, List.mem_reverse] at hmem
      exact hmem
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff H.lineGraph G.lineGraph B).mpr
    ⟨fun e ↦ ?_, fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_, fun e₁ e₂ hadj ↦ ?_⟩⟩
  · obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.mp hs
      have hnot_nil : ¬ (P huv).Nil := fun hnil ↦ hf_inj.ne huv.ne hnil.eq
      exact ⟨⟨s(f u, (P huv).snd), G.mem_edgeSet.mpr (Walk.adj_snd hnot_nil)⟩,
        u, v, huv, rfl, walk_snd_edge_mem (P huv) hnot_nil⟩
  · obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.mp hs
      have hnot_nil : ¬ (P huv).Nil := fun hnil ↦ hf_inj.ne huv.ne hnil.eq
      have hsub : ∀ e' ∈ (P huv).edges,
          ∃ he' : e' ∈ G.edgeSet, (⟨e', he'⟩ : G.edgeSet) ∈ B ⟨s(u, v), hs⟩ :=
        fun e' he' ↦ ⟨Walk.edges_subset_edgeSet (P huv) he', u, v, huv, rfl, he'⟩
      let e₀ : G.edgeSet := ⟨s(f u, (P huv).snd), G.mem_edgeSet.mpr (Walk.adj_snd hnot_nil)⟩
      have he₀B : e₀ ∈ B ⟨s(u, v), hs⟩ := ⟨u, v, huv, rfl, walk_snd_edge_mem (P huv) hnot_nil⟩
      rw [connected_iff]
      refine ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_, ⟨⟨e₀, he₀B⟩⟩⟩
      exact walk_edges_connected_in_lineGraph (P huv) hsub
        ((hB_iff huv ⟨s(u, v), hs⟩ rfl x₁).mp hx₁)
        ((hB_iff huv ⟨s(u, v), hs⟩ rfl x₂).mp hx₂) hx₁ hx₂
  · refine Set.disjoint_left.mpr fun e' he₁ he₂ ↦ ?_
    obtain ⟨u₁, v₁, h₁, hs₁, hm₁⟩ := he₁
    obtain ⟨u₂, v₂, h₂, hs₂, hm₂⟩ := he₂
    have hs_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ hne (Subtype.ext (hs₁.symm.trans (h.trans hs₂)))
    obtain ⟨s', hs'G⟩ := e'
    induction s' using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp hs'G
      obtain ⟨ha_e₁, ha_e₂⟩ := hP_disj h₁ h₂ hs_ne a
        ((P h₁).fst_mem_support_of_mem_edges hm₁) ((P h₂).fst_mem_support_of_mem_edges hm₂)
      obtain ⟨hb_e₁, hb_e₂⟩ := hP_disj h₁ h₂ hs_ne b
        ((P h₁).snd_mem_support_of_mem_edges hm₁) ((P h₂).snd_mem_support_of_mem_edges hm₂)
      rcases ha_e₁ with rfl | rfl <;> rcases hb_e₁ with hbe | hbe
      · exact hab.ne hbe.symm
      · subst hbe
        rcases ha_e₂ with ha2 | ha2 <;> rcases hb_e₂ with hb2 | hb2 <;>
          first | exact hab.ne (hb2.trans ha2.symm).symm
                | exact hs_ne (Sym2.eq_iff.mpr (Or.inl ⟨hf_inj ha2, hf_inj hb2⟩))
                | exact hs_ne (Sym2.eq_iff.mpr (Or.inr ⟨hf_inj ha2, hf_inj hb2⟩))
      · subst hbe
        rcases ha_e₂ with ha2 | ha2 <;> rcases hb_e₂ with hb2 | hb2 <;>
          first | exact hab.ne (hb2.trans ha2.symm).symm
                | exact hs_ne (Sym2.eq_iff.mpr (Or.inr ⟨hf_inj hb2, hf_inj ha2⟩))
                | exact hs_ne (Sym2.eq_iff.mpr (Or.inl ⟨hf_inj hb2, hf_inj ha2⟩))
      · exact hab.ne hbe.symm
  · rw [lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, u, hu₁, hu₂⟩ := hadj
    obtain ⟨s₁, hs₁⟩ := e₁; obtain ⟨s₂, hs₂⟩ := e₂
    have hex_other : ∀ {s : Sym2 U}, u ∈ s → ∃ v, s(u, v) = s := fun {s} ↦
      Sym2.ind (fun a b hu ↦ (Sym2.mem_iff.mp hu).elim (fun h ↦ ⟨b, h ▸ rfl⟩)
        (fun h ↦ ⟨a, h ▸ Sym2.eq_swap⟩)) s
    obtain ⟨v₁, hv₁⟩ := hex_other (show u ∈ s₁ from hu₁)
    obtain ⟨v₂, hv₂⟩ := hex_other (show u ∈ s₂ from hu₂)
    have huv₁ : H.Adj u v₁ := H.mem_edgeSet.mp (hv₁.symm ▸ hs₁)
    have huv₂ : H.Adj u v₂ := H.mem_edgeSet.mp (hv₂.symm ▸ hs₂)
    have hnn₁ : ¬ (P huv₁).Nil := fun hnil ↦ hf_inj.ne huv₁.ne hnil.eq
    have hnn₂ : ¬ (P huv₂).Nil := fun hnil ↦ hf_inj.ne huv₂.ne hnil.eq
    let g₁ : G.edgeSet := ⟨s(f u, (P huv₁).snd), G.mem_edgeSet.mpr (Walk.adj_snd hnn₁)⟩
    let g₂ : G.edgeSet := ⟨s(f u, (P huv₂).snd), G.mem_edgeSet.mpr (Walk.adj_snd hnn₂)⟩
    refine ⟨g₁, ⟨u, v₁, huv₁, hv₁, walk_snd_edge_mem _ hnn₁⟩,
      g₂, ⟨u, v₂, huv₂, hv₂, walk_snd_edge_mem _ hnn₂⟩,
      lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_, f u,
        Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
    have hs_ne : s(u, v₁) ≠ s(u, v₂) := fun h ↦ hne (Subtype.ext (hv₁.symm.trans (h.trans hv₂)))
    have hsnd_eq : (P huv₁).snd = (P huv₂).snd := by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact ((Walk.adj_snd hnn₂).ne h1).elim
    obtain ⟨he₁_end, he₂_end⟩ := hP_disj huv₁ huv₂ hs_ne (P huv₁).snd
      ((P huv₁).getVert_mem_support 1) (hsnd_eq ▸ (P huv₂).getVert_mem_support 1)
    exact hs_ne (congrArg (fun z ↦ s(u, z)) (hf_inj
      ((he₁_end.resolve_left (Walk.adj_snd hnn₁).ne.symm).symm.trans
        (he₂_end.resolve_left (Walk.adj_snd hnn₁).ne.symm))))

end TruncationAndLineGraph

end PaperLib.Combinatorics.GraphMinor
