/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Finite.CommutingGraph.Noncommuting
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Automorphism.QuotientCenter
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Degree Formulas, Finite Order Bounds, and Benchmark Noncommuting Graphs

This module establishes the finite centralizer degree formulas and sharp order/degree inequalities
for `PaperLib.Group.noncommutingGraph G` on finite groups `G`, together with explicit evaluations on
`QuaternionGroup 2` ($Q_8$) and `Equiv.Perm (Fin 3)` ($S_3$), all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Centralizer degree formulas and finite order bounds**: proves
   `Nat.card (PaperLib.Group.Noncentral G) + Nat.card (Subgroup.center G) = Nat.card G`, the
   centralizer degree identity
   `((PaperLib.Group.noncommutingGraph G).neighborSet x).ncard = Nat.card G - Nat.card C_G(x)` (and
   its `SimpleGraph.degree` counterpart), the index and degree inequalities
   `Nat.card G ≤ 2 * deg(x)` and `Nat.card (PaperLib.Group.Noncentral G) < 2 * deg(x)`,
   abelianness of groups of order at most `5` (`6 ≤ Nat.card G` for finite non-commutative `G`),
   `3 ≤ deg(x)`, and `5 ≤ Nat.card (PaperLib.Group.Noncentral G)`.
2. **Explicit benchmarks on `QuaternionGroup 2` ($Q_8$) and `Equiv.Perm (Fin 3)` ($S_3$)**:
   computes vertex count `6`, `4`-regularity, and edge count `12` on $Q_8$ (reusing
   `QuaternionGroup.card_center_two` from `PaperLib.GroupTheory.Automorphism.QuotientCenter`),
   together with vertex count `5`, sharp vertex degrees `3` and `4`, and edge count `9` on $S_3$.

## Main definitions

None (operates on `PaperLib.Group.Noncentral` and `PaperLib.Group.noncommutingGraph` from
`PaperLib.GroupTheory.Finite.CommutingGraph.Noncommuting`).

## Main results

- `PaperLib.Group.ncard_noncentral_add_card_center`,
  `PaperLib.Group.card_noncentral_eq_sub_card_center`,
  `PaperLib.Group.ncard_neighborSet_noncommutingGraph`,
  `PaperLib.Group.degree_noncommutingGraph_eq`,
  `PaperLib.Group.two_le_index_centralizer_noncentral`,
  `PaperLib.Group.two_mul_card_centralizer_le_card`,
  `PaperLib.Group.card_le_two_mul_ncard_neighborSet_noncommutingGraph`,
  `PaperLib.Group.card_le_two_mul_degree_noncommutingGraph`,
  `PaperLib.Group.card_noncentral_lt_two_mul_ncard_neighborSet_noncommutingGraph`,
  `PaperLib.Group.card_noncentral_lt_two_mul_degree_noncommutingGraph`,
  `PaperLib.Group.isMulCommutative_of_card_le_five`,
  `PaperLib.Group.six_le_card_of_not_isMulCommutative`,
  `PaperLib.Group.three_le_ncard_neighborSet_noncommutingGraph`,
  `PaperLib.Group.three_le_degree_noncommutingGraph`,
  `PaperLib.Group.five_le_card_noncentral_of_not_isMulCommutative`.
- `PaperLib.QuaternionGroup.card_noncentral_two`,
  `PaperLib.QuaternionGroup.fintypeCard_noncentral_two`,
  `PaperLib.QuaternionGroup.isRegularOfDegree_noncommutingGraph_two`,
  `PaperLib.QuaternionGroup.card_edgeFinset_noncommutingGraph_two`,
  `PaperLib.QuaternionGroup.ncard_edgeSet_noncommutingGraph_two`.
- `PaperLib.Equiv.Perm.card_noncentral_fin_three`,
  `PaperLib.Equiv.Perm.exists_degree_noncommutingGraph_fin_three_eq_three`,
  `PaperLib.Equiv.Perm.exists_degree_noncommutingGraph_fin_three_eq_four`,
  `PaperLib.Equiv.Perm.ncard_edgeSet_noncommutingGraph_fin_three`.

## References

* A. Abdollahi, S. Akbari, and H. R. Maimani, *Non-commuting graph of a group*, J. Algebra
  (2006), `doi:10.1016/j.jalgebra.2006.02.015`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).

## Tags

noncommuting graph, finite groups, centralizer, vertex degree, quaternion group, symmetric group
-/

public section

namespace PaperLib

namespace Group

/-! ### Degree Formulas and Order Bounds in Finite Groups -/

section FiniteBounds

variable {G : Type*} [Group G]

/-- In a finite group `G`, the number of noncentral elements plus the order of the center equals
the order of `G`. -/
theorem ncard_noncentral_add_card_center [Finite G] :
    Nat.card (Noncentral G) + Nat.card (Subgroup.center G) = Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card]
  have hnc : Fintype.card (Noncentral G) =
      (Finset.univ.filter fun x : G ↦ x ∉ Subgroup.center G).card :=
    Fintype.card_of_subtype _ fun _ ↦ Finset.mem_filter_univ _
  have hc : Fintype.card (Subgroup.center G) =
      (Finset.univ.filter fun x : G ↦ x ∈ Subgroup.center G).card :=
    Fintype.card_of_subtype _ fun _ ↦ Finset.mem_filter_univ _
  rw [hnc, hc, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- In a finite group `G`, the number of noncentral elements equals
`Nat.card G - Nat.card (Subgroup.center G)`. -/
theorem card_noncentral_eq_sub_card_center [Finite G] :
    Nat.card (Noncentral G) = Nat.card G - Nat.card (Subgroup.center G) := by
  have h := ncard_noncentral_add_card_center (G := G)
  omega

/-- In a finite group `G`, the open neighborhood of a noncentral element `x` in
`PaperLib.Group.noncommutingGraph G` has cardinality
`Nat.card G - Nat.card (Subgroup.centralizer {x.1})`. -/
theorem ncard_neighborSet_noncommutingGraph [Finite G] (x : Noncentral G) :
    ((noncommutingGraph G).neighborSet x).ncard =
      Nat.card G - Nat.card (Subgroup.centralizer {x.val}) := by
  let f : Noncentral G → G := fun y ↦ y.val
  have hf : Function.Injective f := fun _ _ h ↦ Noncentral.ext h
  have himg : f '' (noncommutingGraph G).neighborSet x =
      (Subgroup.centralizer {x.val} : Set G)ᶜ := by
    ext g
    constructor
    · rintro ⟨y, hxy, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact fun hc ↦ hxy ((commute_iff_eq x.val y.val).mpr hc.symm)
    · intro hg
      rw [Set.mem_compl_iff, SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hg
      have hgnc : g ∉ Subgroup.center G :=
        fun hz ↦ hg (Subgroup.mem_center_iff.mp hz x.val).symm
      exact ⟨⟨g, hgnc⟩, fun hc ↦ hg hc.symm.eq, rfl⟩
  rw [← Set.ncard_image_of_injective _ hf, himg,
    Set.ncard_compl (Subgroup.centralizer {x.val} : Set G)]
  rfl

/-- In a finite group `G` with locally finite noncommuting graph, the degree of a vertex `x` in
`PaperLib.Group.noncommutingGraph G` equals
`Nat.card G - Nat.card (Subgroup.centralizer {x.1})`. -/
theorem degree_noncommutingGraph_eq [Finite G] [(noncommutingGraph G).LocallyFinite]
    (x : Noncentral G) :
    (noncommutingGraph G).degree x = Nat.card G - Nat.card (Subgroup.centralizer {x.val}) := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_noncommutingGraph]

/-- In a finite group `G`, the centralizer of any noncentral element `x` has index at least `2`
in `G`. -/
theorem two_le_index_centralizer_noncentral [Finite G] (x : Noncentral G) :
    2 ≤ (Subgroup.centralizer {x.val}).index := by
  have hmul := Subgroup.card_mul_index (Subgroup.centralizer {x.val})
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hne0 : (Subgroup.centralizer {x.val}).index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have hne1 : (Subgroup.centralizer {x.val}).index ≠ 1 := by
    rw [ne_eq, Subgroup.index_eq_one, Subgroup.centralizer_eq_top_iff_subset,
      Set.singleton_subset_iff]
    exact x.property
  omega

/-- In a finite group `G`, twice the order of the centralizer of any noncentral element `x` is at
most `Nat.card G`. -/
theorem two_mul_card_centralizer_le_card [Finite G] (x : Noncentral G) :
    2 * Nat.card (Subgroup.centralizer {x.val}) ≤ Nat.card G := by
  calc
    2 * Nat.card (Subgroup.centralizer {x.val})
      ≤ (Subgroup.centralizer {x.val}).index * Nat.card (Subgroup.centralizer {x.val}) :=
        Nat.mul_le_mul_right _ (two_le_index_centralizer_noncentral x)
    _ = Nat.card G := by
        rw [mul_comm, Subgroup.card_mul_index]

/-- In a finite group `G`, the order of `G` is at most twice the neighborhood cardinality of any
noncentral element `x` in `PaperLib.Group.noncommutingGraph G`. -/
theorem card_le_two_mul_ncard_neighborSet_noncommutingGraph [Finite G] (x : Noncentral G) :
    Nat.card G ≤ 2 * ((noncommutingGraph G).neighborSet x).ncard := by
  have hdeg := ncard_neighborSet_noncommutingGraph x
  have hle := two_mul_card_centralizer_le_card x
  omega

/-- In a finite group `G` with locally finite noncommuting graph, `Nat.card G` is at most twice
the degree of any vertex `x` in `PaperLib.Group.noncommutingGraph G`. -/
theorem card_le_two_mul_degree_noncommutingGraph [Finite G] [(noncommutingGraph G).LocallyFinite]
    (x : Noncentral G) :
    Nat.card G ≤ 2 * (noncommutingGraph G).degree x := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact card_le_two_mul_ncard_neighborSet_noncommutingGraph x

/-- In a finite group `G`, the number of noncentral elements is strictly less than twice the
neighborhood cardinality of any vertex `x` in `PaperLib.Group.noncommutingGraph G`. -/
theorem card_noncentral_lt_two_mul_ncard_neighborSet_noncommutingGraph [Finite G]
    (x : Noncentral G) :
    Nat.card (Noncentral G) < 2 * ((noncommutingGraph G).neighborSet x).ncard := by
  have hsum := ncard_noncentral_add_card_center (G := G)
  have hcpos : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
  have hle := card_le_two_mul_ncard_neighborSet_noncommutingGraph x
  omega

/-- In a finite group `G` with locally finite noncommuting graph,
`Nat.card (PaperLib.Group.Noncentral G)` is strictly less than twice the degree of any vertex `x`
in `PaperLib.Group.noncommutingGraph G`. -/
theorem card_noncentral_lt_two_mul_degree_noncommutingGraph [Finite G]
    [(noncommutingGraph G).LocallyFinite] (x : Noncentral G) :
    Nat.card (Noncentral G) < 2 * (noncommutingGraph G).degree x := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact card_noncentral_lt_two_mul_ncard_neighborSet_noncommutingGraph x

private lemma isMulCommutative_of_forall_sq_eq_one_aux (hsq : ∀ g : G, g ^ 2 = 1) :
    IsMulCommutative G := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  calc
    a * b = (a * b)⁻¹ := (hinv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b, hinv a]

/-- Every finite group of order at most `5` is multiplicatively commutative. -/
theorem isMulCommutative_of_card_le_five [Finite G] (h : Nat.card G ≤ 5) :
    IsMulCommutative G := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  interval_cases hcard : Nat.card G
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card hcard
    infer_instance
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic G := isCyclic_of_prime_card hcard
    infer_instance
  · by_cases hex : ∃ g : G, orderOf g = 4
    · obtain ⟨g, hg⟩ := hex
      have : IsCyclic G := isCyclic_of_orderOf_eq_card g (hg.trans hcard.symm)
      infer_instance
    · push Not at hex
      refine isMulCommutative_of_forall_sq_eq_one_aux fun g ↦ ?_
      have hdvd : orderOf g ∣ 4 := hcard ▸ orderOf_dvd_natCard g
      have hog_pos : 0 < orderOf g := orderOf_pos g
      have hog_le : orderOf g ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      have hog_ne : orderOf g ≠ 4 := hex g
      have hdvd2 : orderOf g ∣ 2 := by
        interval_cases orderOf g <;> omega
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : IsCyclic G := isCyclic_of_prime_card hcard
    infer_instance

/-- Every finite non-commutative group has order at least `6`. -/
theorem six_le_card_of_not_isMulCommutative [Finite G] (hG : ¬ IsMulCommutative G) :
    6 ≤ Nat.card G := by
  by_contra hlt
  exact hG (isMulCommutative_of_card_le_five (by omega))

/-- In a finite group `G`, every vertex `x` of `PaperLib.Group.noncommutingGraph G` has at least
`3` neighbors. -/
theorem three_le_ncard_neighborSet_noncommutingGraph [Finite G] (x : Noncentral G) :
    3 ≤ ((noncommutingGraph G).neighborSet x).ncard := by
  have hG : ¬ IsMulCommutative G := nonempty_noncentral_iff.mp ⟨x⟩
  have h6 : 6 ≤ Nat.card G := six_le_card_of_not_isMulCommutative hG
  have h2 := card_le_two_mul_ncard_neighborSet_noncommutingGraph x
  omega

/-- In a finite group `G` with locally finite noncommuting graph, every vertex `x` of
`PaperLib.Group.noncommutingGraph G` has degree at least `3`. -/
theorem three_le_degree_noncommutingGraph [Finite G] [(noncommutingGraph G).LocallyFinite]
    (x : Noncentral G) :
    3 ≤ (noncommutingGraph G).degree x := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact three_le_ncard_neighborSet_noncommutingGraph x

/-- Every finite non-commutative group has at least `5` noncentral elements. -/
theorem five_le_card_noncentral_of_not_isMulCommutative [Finite G] (hG : ¬ IsMulCommutative G) :
    5 ≤ Nat.card (Noncentral G) := by
  obtain ⟨x, y, hne, hcomm⟩ := exists_ne_and_commute_noncentral hG
  have hdisj : Disjoint ((noncommutingGraph G).neighborSet x) ({x, y} : Set (Noncentral G)) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro z hz w (rfl | rfl)
    · exact ((noncommutingGraph G).ne_of_adj hz).symm
    · rintro rfl
      exact not_noncommutingGraph_adj.mpr hcomm hz
  have hpair : ({x, y} : Set (Noncentral G)).ncard = 2 := Set.ncard_pair hne
  have hdeg : 3 ≤ ((noncommutingGraph G).neighborSet x).ncard :=
    three_le_ncard_neighborSet_noncommutingGraph x
  have hunion :
      (((noncommutingGraph G).neighborSet x) ∪ {x, y}).ncard =
        ((noncommutingGraph G).neighborSet x).ncard + ({x, y} : Set (Noncentral G)).ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hle : (((noncommutingGraph G).neighborSet x) ∪ {x, y}).ncard ≤ Nat.card (Noncentral G) := by
    simpa using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  omega

end FiniteBounds

end Group

/-! ### Explicit Evaluation on the Quaternion Group $Q_8$ (`QuaternionGroup 2`) -/

namespace QuaternionGroup

/-- `QuaternionGroup 2` has exactly `6` noncentral elements (`Nat.card` form). -/
theorem card_noncentral_two : Nat.card (Group.Noncentral (QuaternionGroup 2)) = 6 := by
  have h := Group.ncard_noncentral_add_card_center (G := QuaternionGroup 2)
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, _root_.QuaternionGroup.card]
  rw [_root_.QuaternionGroup.card_center_two, hcard] at h
  omega

/-- `QuaternionGroup 2` has exactly `6` noncentral elements (`Fintype.card` form). -/
theorem fintypeCard_noncentral_two : Fintype.card (Group.Noncentral (QuaternionGroup 2)) = 6 := by
  rw [← Nat.card_eq_fintype_card, card_noncentral_two]

/-- The noncommuting graph of `QuaternionGroup 2` is regular of degree `4` (isomorphic to the
octahedral graph $K_{2, 2, 2}$). -/
theorem isRegularOfDegree_noncommutingGraph_two :
    (Group.noncommutingGraph (QuaternionGroup 2)).IsRegularOfDegree 4 := by
  intro v
  revert v
  decide

/-- The noncommuting graph of `QuaternionGroup 2` has `12` edges (`edgeFinset` form). -/
theorem card_edgeFinset_noncommutingGraph_two :
    (Group.noncommutingGraph (QuaternionGroup 2)).edgeFinset.card = 12 := by
  have hsum :=
    (Group.noncommutingGraph (QuaternionGroup 2)).sum_degrees_eq_twice_card_edges
  have hreg :
      ∑ v : Group.Noncentral (QuaternionGroup 2),
          (Group.noncommutingGraph (QuaternionGroup 2)).degree v = 24 := by
    simp [isRegularOfDegree_noncommutingGraph_two.degree_eq, fintypeCard_noncentral_two]
  omega

/-- The noncommuting graph of `QuaternionGroup 2` has `12` edges (`Set.ncard` form). -/
theorem ncard_edgeSet_noncommutingGraph_two :
    (Group.noncommutingGraph (QuaternionGroup 2)).edgeSet.ncard = 12 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_noncommutingGraph_two]

end QuaternionGroup

/-! ### Explicit Evaluation on the Symmetric Group $S_3$ (`Equiv.Perm (Fin 3)`) -/

namespace Equiv.Perm

/-- `Equiv.Perm (Fin 3)` has `5` noncentral elements, showing that the lower bound `5 ≤
Nat.card (PaperLib.Group.Noncentral G)` of
`PaperLib.Group.five_le_card_noncentral_of_not_isMulCommutative` is sharp. -/
theorem card_noncentral_fin_three : Nat.card (Group.Noncentral (Equiv.Perm (Fin 3))) = 5 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- In `PaperLib.Group.noncommutingGraph (Equiv.Perm (Fin 3))`, there exists a vertex of degree `3`
(attained by the two `3`-cycles), showing that `PaperLib.Group.three_le_degree_noncommutingGraph`
is sharp. -/
theorem exists_degree_noncommutingGraph_fin_three_eq_three :
    ∃ x : Group.Noncentral (Equiv.Perm (Fin 3)),
      (Group.noncommutingGraph (Equiv.Perm (Fin 3))).degree x = 3 := by
  decide

/-- In `PaperLib.Group.noncommutingGraph (Equiv.Perm (Fin 3))`, there exists a vertex of degree `4`
(attained by the three transpositions, which are universal vertices). -/
theorem exists_degree_noncommutingGraph_fin_three_eq_four :
    ∃ x : Group.Noncentral (Equiv.Perm (Fin 3)),
      (Group.noncommutingGraph (Equiv.Perm (Fin 3))).degree x = 4 := by
  decide

/-- The noncommuting graph of `Equiv.Perm (Fin 3)` has `9` edges (isomorphic to $K_5$ minus a
single edge). -/
theorem ncard_edgeSet_noncommutingGraph_fin_three :
    (Group.noncommutingGraph (Equiv.Perm (Fin 3))).edgeSet.ncard = 9 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  decide

end Equiv.Perm

end PaperLib
