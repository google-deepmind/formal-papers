module

public import PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Nearest Weight Centers, Centroid Ancestors, Branches, and Distance Decomposition

This module builds the canonical centroid-rooted structure and distance decomposition on finite
trees `hT : T.IsTree`, extending `PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Defs`:

1. **Canonical nearest weight center (`PaperLib.SimpleGraph.IsTree.nearestWeightCenter`)**: proves
   that every vertex `u` of a finite tree admits a unique weight center realizing
   `centroidDist T u`, and provides `_mem`, `dist_nearestWeightCenter_eq_centroidDist`, `_eq_iff`,
   `_eq_self_of_mem`, `dist_lt_of_nearestWeightCenter_ne`, and bridge-reachability / singleton
   identification lemmas.
2. **Centroid ancestors (`PaperLib.SimpleGraph.IsTree.IsCentroidAncestor`)**: defines
   `IsTree.IsCentroidAncestor hT t u` as
   `t ∈ (hT.uniquePath (IsTree.nearestWeightCenter hT u) u).support`, proves reflexivity, root
   property, transitivity, antisymmetry, and the metric characterization
   `IsTree.IsCentroidAncestor hT t u ↔ IsTree.nearestWeightCenter hT t =
   IsTree.nearestWeightCenter hT u ∧ centroidDist T t + T.dist t u = centroidDist T u`.
3. **Common ancestor level, weight-center-edge crossing, and branches**: defines
   `PaperLib.SimpleGraph.IsTree.commonAncestorLevel`,
   `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge`,
   `PaperLib.SimpleGraph.IsTree.IsBranchRoot`, `PaperLib.SimpleGraph.IsTree.branchSet`,
   `PaperLib.SimpleGraph.IsTree.InSameBranch`, `PaperLib.SimpleGraph.IsTree.InDifferentBranches`,
   `PaperLib.SimpleGraph.IsTree.InOppositeBranches`, and
   `PaperLib.SimpleGraph.IsTree.InOppositeSides`.
4. **Exact branch characterizations and distance decomposition**: establishes
   `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_eq_zero_iff_not_inSameBranch`,
   `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_eq_zero_iff_of_not_mem_weightCenterSet`,
   `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_eq_one_iff_inOppositeSides`,
   `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_eq_one_iff_of_not_mem_weightCenterSet`, and
   the exact tree distance decomposition identity `T.dist u v + 2 * IsTree.commonAncestorLevel hT
   u v = centroidDist T u + centroidDist T v + IsTree.crossesWeightCenterEdge hT u v` (together
   with its integer subtraction form).
5. **Concrete witnesses**: verifies the 1-center decomposition on `pathGraph 3`, the 2-center
   opposite-branch decomposition on `pathGraph 4`, and the non-tree counterexample `cycleGraph 3`
   whose weight-center set is all of `Set.univ` (cardinality `3 > 2`).

## Main declarations

* `PaperLib.SimpleGraph.IsTree.existsUnique_mem_weightCenterSet_dist_eq_centroidDist`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter_mem`,
  `PaperLib.SimpleGraph.IsTree.dist_nearestWeightCenter_eq_centroidDist`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter_eq_iff`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter_eq_self_of_mem`,
  `PaperLib.SimpleGraph.IsTree.dist_lt_of_nearestWeightCenter_ne`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet`,
  `PaperLib.SimpleGraph.IsTree.mem_bridgeReachSet_of_nearestWeightCenter_eq`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton`,
  `PaperLib.SimpleGraph.IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet_adj`
* `PaperLib.SimpleGraph.IsTree.IsCentroidAncestor`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_def`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_iff`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_refl`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_nearestWeightCenter`,
  `PaperLib.SimpleGraph.IsTree.IsCentroidAncestor.nearestWeightCenter_eq`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_trans`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_antisymm`,
  `PaperLib.SimpleGraph.IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_iff_nearestWeightCenter_eq_and_dist_add`,
  `PaperLib.SimpleGraph.IsTree.isCentroidAncestor_iff_centroidDist_add`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_def`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_comm`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_self`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_le_left`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_le_right`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_eq_zero_of_nearest_ne`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_def`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_comm`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_le_one`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_eq_zero_of_ncard_eq_one`
* `PaperLib.SimpleGraph.IsTree.IsBranchRoot`, `PaperLib.SimpleGraph.IsTree.isBranchRoot_def`,
  `PaperLib.SimpleGraph.IsTree.branchSet`, `PaperLib.SimpleGraph.IsTree.branchSet_def`,
  `PaperLib.SimpleGraph.IsTree.InSameBranch`, `PaperLib.SimpleGraph.IsTree.inSameBranch_def`,
  `PaperLib.SimpleGraph.IsTree.InDifferentBranches`,
  `PaperLib.SimpleGraph.IsTree.inDifferentBranches_def`,
  `PaperLib.SimpleGraph.IsTree.InOppositeBranches`,
  `PaperLib.SimpleGraph.IsTree.inOppositeBranches_def`,
  `PaperLib.SimpleGraph.IsTree.InOppositeSides`, `PaperLib.SimpleGraph.IsTree.inOppositeSides_def`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_eq_zero_iff_not_inSameBranch`,
  `PaperLib.SimpleGraph.IsTree.commonAncestorLevel_eq_zero_iff_of_not_mem_weightCenterSet`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_eq_one_iff_inOppositeSides`,
  `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge_eq_one_iff_of_not_mem_weightCenterSet`,
  `PaperLib.SimpleGraph.IsTree.dist_add_two_mul_commonAncestorLevel`,
  `PaperLib.SimpleGraph.IsTree.int_cast_dist_eq_centroidDist_add_sub`
* `PaperLib.SimpleGraph.pathGraph_three_weightCenterSet`,
  `PaperLib.SimpleGraph.pathGraph_four_weightCenterSet`,
  `PaperLib.SimpleGraph.cycleGraph_three_not_isTree`,
  `PaperLib.SimpleGraph.cycleGraph_three_weightCenterSet`,
  `PaperLib.SimpleGraph.cycleGraph_three_ncard_weightCenterSet`

## References

* C. Jordan, *Sur les assemblages de lignes*, J. Reine Angew. Math. (Crelle's Journal) (1869),
  doi:10.1515/crll.1869.70.185.
* A. N. C. Kang and D. A. Ault, *Some properties of a centroid of a free tree*, Inform. Process.
  Lett. (1975), doi:10.1016/0020-0190(75)90055-1.
* S. L. Mitchell, *Another characterization of the centroid of a tree*, Discrete Math. (1978),
  doi:10.1016/0012-365x(78)90098-5.
* J.-P. Serre, *Trees*, Springer (1980), doi:10.1007/978-3-642-61856-7.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer (2017),
  doi:10.1007/978-3-662-53622-3.
* Devsi Bantva, Samir Vaidya, *Hamiltonian chromatic number of trees*, arXiv:2012.07375 (2020)
  (source licensed under CC BY 4.0).
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### Nearest Weight Centers -/

section NearestWeightCenter

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- Every vertex `u` in a finite tree admits a unique weight center realizing `centroidDist T u`.
-/
theorem IsTree.existsUnique_mem_weightCenterSet_dist_eq_centroidDist (hT : T.IsTree) (u : V) :
    ∃! w : V, w ∈ weightCenterSet T ∧ T.dist u w = centroidDist T u := by
  obtain ⟨w, hw, hdist⟩ := exists_mem_weightCenterSet_dist_eq_centroidDist T u
  refine ⟨w, ⟨hw, hdist⟩, fun w' ⟨hw', _hdist'⟩ ↦ ?_⟩
  by_contra hne
  have hadj : T.Adj w' w := IsTree.adj_of_mem_weightCenterSet hT hw' hw hne
  rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap w' w u with hu | hu
  · have hd := (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj hu
      (T.self_mem_bridgeReachSet w w')
    rw [dist_self, add_zero] at hd; omega
  · have hd := (hT.isBridge_of_adj hadj.symm).dist_eq_add_one_add_of_adj hadj.symm hu
      (T.self_mem_bridgeReachSet w' w)
    rw [dist_self, add_zero] at hd; omega

/-- The canonical nearest weight center to `u` in a finite tree `T`. -/
noncomputable def IsTree.nearestWeightCenter (hT : T.IsTree) (u : V) : V :=
  Classical.choose (IsTree.existsUnique_mem_weightCenterSet_dist_eq_centroidDist hT u)

/-- `IsTree.nearestWeightCenter hT u` always belongs to `weightCenterSet T`. -/
theorem IsTree.nearestWeightCenter_mem (hT : T.IsTree) (u : V) :
    IsTree.nearestWeightCenter hT u ∈ weightCenterSet T :=
  (Classical.choose_spec
    (IsTree.existsUnique_mem_weightCenterSet_dist_eq_centroidDist hT u)).1.1

/-- The distance from `u` to `IsTree.nearestWeightCenter hT u` equals `centroidDist T u`. -/
@[simp]
theorem IsTree.dist_nearestWeightCenter_eq_centroidDist (hT : T.IsTree) (u : V) :
    T.dist u (IsTree.nearestWeightCenter hT u) = centroidDist T u :=
  (Classical.choose_spec
    (IsTree.existsUnique_mem_weightCenterSet_dist_eq_centroidDist hT u)).1.2

/-- Characterization of `IsTree.nearestWeightCenter hT u = w`. -/
theorem IsTree.nearestWeightCenter_eq_iff (hT : T.IsTree) {u w : V} :
    IsTree.nearestWeightCenter hT u = w ↔
      w ∈ weightCenterSet T ∧ T.dist u w = centroidDist T u := by
  refine ⟨?_, fun hw ↦ ((Classical.choose_spec
    (IsTree.existsUnique_mem_weightCenterSet_dist_eq_centroidDist hT u)).2 w hw).symm⟩
  rintro rfl
  exact ⟨IsTree.nearestWeightCenter_mem hT u,
    IsTree.dist_nearestWeightCenter_eq_centroidDist hT u⟩

/-- Every weight center is its own nearest weight center. -/
@[simp]
theorem IsTree.nearestWeightCenter_eq_self_of_mem (hT : T.IsTree) {w : V}
    (hw : w ∈ weightCenterSet T) : IsTree.nearestWeightCenter hT w = w :=
  (IsTree.nearestWeightCenter_eq_iff hT).mpr ⟨hw, by simp [hw]⟩

/-- Any weight center other than `IsTree.nearestWeightCenter hT u` is strictly farther from `u`.
-/
theorem IsTree.dist_lt_of_nearestWeightCenter_ne (hT : T.IsTree) {u w : V}
    (hw : w ∈ weightCenterSet T) (hne : IsTree.nearestWeightCenter hT u ≠ w) :
    T.dist u (IsTree.nearestWeightCenter hT u) < T.dist u w := by
  rw [IsTree.dist_nearestWeightCenter_eq_centroidDist hT u]
  exact lt_of_le_of_ne (centroidDist_le_dist u hw)
    fun heq ↦ hne ((IsTree.nearestWeightCenter_eq_iff hT).mpr ⟨hw, heq.symm⟩)

private theorem IsTree.mem_weightCenterSet_eq_or_eq (hT : T.IsTree) {w₁ w₂ z : V}
    (hw₁ : w₁ ∈ weightCenterSet T) (hw₂ : w₂ ∈ weightCenterSet T) (hne : w₁ ≠ w₂)
    (hz : z ∈ weightCenterSet T) : z = w₁ ∨ z = w₂ := by
  by_contra hnot
  push Not at hnot
  have h12 : T.Adj w₁ w₂ := IsTree.adj_of_mem_weightCenterSet hT hw₁ hw₂ hne
  have h2z : T.Adj w₂ z := IsTree.adj_of_mem_weightCenterSet hT hw₂ hz (Ne.symm hnot.2)
  have hconv := IsTree.two_mul_distWeight_lt_of_adj_of_adj hT h12 h2z (Ne.symm hnot.1)
  rw [mem_weightCenterSet_iff.mp hw₁, mem_weightCenterSet_iff.mp hw₂,
    mem_weightCenterSet_iff.mp hz] at hconv
  omega

/-- When a tree has two distinct weight centers `w ≠ w'`, every vertex on the `w`-side of
`s(w, w')` has `w` as its nearest weight center. -/
theorem IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet (hT : T.IsTree) {w w' u : V}
    (hw : w ∈ weightCenterSet T) (hw' : w' ∈ weightCenterSet T) (hne : w ≠ w')
    (hu : u ∈ T.bridgeReachSet w w') : IsTree.nearestWeightCenter hT u = w := by
  by_contra hnu
  rcases IsTree.mem_weightCenterSet_eq_or_eq hT hw hw' hne
      (IsTree.nearestWeightCenter_mem hT u) with rfl | heq
  · exact hnu rfl
  · have hadj : T.Adj w w' := IsTree.adj_of_mem_weightCenterSet hT hw hw' hne
    have hd := (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj hu
      (T.self_mem_bridgeReachSet w' w)
    rw [dist_self, add_zero] at hd
    have hlt := IsTree.dist_lt_of_nearestWeightCenter_ne hT hw hnu
    rw [heq] at hlt
    omega

/-- When a tree has two distinct weight centers `w ≠ w'`, any vertex with nearest weight center
`w` lies in `T.bridgeReachSet w w'`. -/
theorem IsTree.mem_bridgeReachSet_of_nearestWeightCenter_eq (hT : T.IsTree) {w w' u : V}
    (hw : w ∈ weightCenterSet T) (hw' : w' ∈ weightCenterSet T) (hne : w ≠ w')
    (hu : IsTree.nearestWeightCenter hT u = w) : u ∈ T.bridgeReachSet w w' := by
  rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap w w' u with hside | hside
  · exact hside
  · have hother := IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet hT hw' hw hne.symm hside
    exact absurd (hu.symm.trans hother) hne

/-- If `weightCenterSet T = {w}`, every vertex has `w` as its nearest weight center. -/
theorem IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton (hT : T.IsTree) {w : V}
    (hw : weightCenterSet T = {w}) (u : V) : IsTree.nearestWeightCenter hT u = w := by
  have hmem := IsTree.nearestWeightCenter_mem hT u
  rwa [hw, Set.mem_singleton_iff] at hmem

private theorem exists_ne_mem_weightCenterSet_of_eq_pair {w w₁ w₂ : V}
    (hpair : weightCenterSet T = {w₁, w₂}) (hne : w₁ ≠ w₂) (hw : w ∈ weightCenterSet T) :
    ∃ w' ∈ weightCenterSet T, w ≠ w' := by
  have hmem : w ∈ ({w₁, w₂} : Set V) := hpair ▸ hw
  rcases Set.mem_insert_iff.mp hmem with rfl | hmem₂
  · exact ⟨w₂, hpair ▸ by simp, hne⟩
  · rw [Set.mem_singleton_iff] at hmem₂
    exact ⟨w₁, hpair ▸ by simp, hmem₂ ▸ hne.symm⟩

/-- Every vertex in a branch `T.bridgeReachSet c w` attached at a non-center neighbor `c` of a
weight center `w` has `w` as its nearest weight center. -/
theorem IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet_adj (hT : T.IsTree) {w c u : V}
    (hw : w ∈ weightCenterSet T) (hc : c ∉ weightCenterSet T) (hwc : T.Adj w c)
    (hu : u ∈ T.bridgeReachSet c w) : IsTree.nearestWeightCenter hT u = w := by
  rcases IsTree.exists_eq_singleton_or_pair_weightCenterSet hT with
      ⟨w₀, hsing⟩ | ⟨w₁, w₂, hne, _, hpair⟩
  · have hww₀ : w = w₀ := by simpa [hsing] using hw
    subst hww₀
    exact IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT hsing u
  · obtain ⟨w', hw', hww'⟩ := exists_ne_mem_weightCenterSet_of_eq_pair hpair hne hw
    have hcw' : c ≠ w' := fun heq ↦ hc (heq ▸ hw')
    have hc_supp : c ∈ (hT.uniquePath w u).support :=
      hT.mem_sector_iff.mp ((hT.bridgeReachSet_eq_sector hwc).symm ▸ hu)
    have hu_side : u ∈ T.bridgeReachSet w w' := by
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap w w' u with hside | hside
      · exact hside
      · exfalso
        have hww'_adj : T.Adj w w' := IsTree.adj_of_mem_weightCenterSet hT hw hw' hww'
        have hw'_supp : w' ∈ (hT.uniquePath w u).support :=
          hT.mem_sector_iff.mp ((hT.bridgeReachSet_eq_sector hww'_adj).symm ▸ hside)
        exact hcw' ((hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath w u) hwc hc_supp).trans
          (hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath w u) hww'_adj hw'_supp).symm)
    exact IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet hT hw hw' hww' hu_side

end NearestWeightCenter

/-! ### Centroid Ancestors, Common Ancestor Level, and Centroid-Edge Crossing -/

section CentroidAncestors

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- In a finite tree `T`, vertex `t` is a *centroid ancestor* of `u` if `t` lies on the unique
path from `IsTree.nearestWeightCenter hT u` to `u`. -/
def IsTree.IsCentroidAncestor (hT : T.IsTree) (t u : V) : Prop :=
  t ∈ (hT.uniquePath (IsTree.nearestWeightCenter hT u) u).support

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.IsCentroidAncestor`. -/
theorem IsTree.isCentroidAncestor_def (hT : T.IsTree) (t u : V) :
    IsTree.IsCentroidAncestor hT t u ↔
      t ∈ (hT.uniquePath (IsTree.nearestWeightCenter hT u) u).support := Iff.rfl

/-- Equivalence between `PaperLib.SimpleGraph.IsTree.IsCentroidAncestor` and rooted
`SimpleGraph.IsTree.IsAncestor` relative to `IsTree.nearestWeightCenter hT u`. -/
theorem IsTree.isCentroidAncestor_iff (hT : T.IsTree) (t u : V) :
    IsTree.IsCentroidAncestor hT t u ↔
      hT.IsAncestor (IsTree.nearestWeightCenter hT u) t u := Iff.rfl

/-- Every vertex is a centroid ancestor of itself. -/
@[simp]
theorem IsTree.isCentroidAncestor_refl (hT : T.IsTree) (u : V) :
    IsTree.IsCentroidAncestor hT u u :=
  hT.isAncestor_refl (IsTree.nearestWeightCenter hT u) u

/-- The nearest weight center of `u` is a centroid ancestor of `u`. -/
@[simp]
theorem IsTree.isCentroidAncestor_nearestWeightCenter (hT : T.IsTree) (u : V) :
    IsTree.IsCentroidAncestor hT (IsTree.nearestWeightCenter hT u) u :=
  hT.isAncestor_root (IsTree.nearestWeightCenter hT u) u

/-- Any centroid ancestor `t` of `u` has the same nearest weight center as `u`. -/
theorem IsTree.IsCentroidAncestor.nearestWeightCenter_eq (hT : T.IsTree) {t u : V}
    (ht : IsTree.IsCentroidAncestor hT t u) :
    IsTree.nearestWeightCenter hT t = IsTree.nearestWeightCenter hT u := by
  rcases IsTree.exists_eq_singleton_or_pair_weightCenterSet hT with
      ⟨w₀, hsing⟩ | ⟨w₁, w₂, hne, _, hpair⟩
  · rw [IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT hsing t,
      IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT hsing u]
  · set w := IsTree.nearestWeightCenter hT u
    have hw : w ∈ weightCenterSet T := IsTree.nearestWeightCenter_mem hT u
    obtain ⟨w', hw', hww'⟩ := exists_ne_mem_weightCenterSet_of_eq_pair hpair hne hw
    have hadj : T.Adj w w' := IsTree.adj_of_mem_weightCenterSet hT hw hw' hww'
    have hu_side : u ∈ T.bridgeReachSet w w' :=
      IsTree.mem_bridgeReachSet_of_nearestWeightCenter_eq hT hw hw' hww' rfl
    have ht_side : t ∈ T.bridgeReachSet w w' :=
      (hT.isBridge_of_adj hadj).mem_bridgeReachSet_of_mem_support_of_isPath
        (hT.uniquePath_isPath w u) (T.self_mem_bridgeReachSet w w') hu_side ht
    exact IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet hT hw hw' hww' ht_side

/-- The centroid-ancestor relation is transitive. -/
theorem IsTree.isCentroidAncestor_trans (hT : T.IsTree) {s t u : V}
    (hst : IsTree.IsCentroidAncestor hT s t) (htu : IsTree.IsCentroidAncestor hT t u) :
    IsTree.IsCentroidAncestor hT s u := by
  have heq : IsTree.nearestWeightCenter hT t = IsTree.nearestWeightCenter hT u :=
    IsTree.IsCentroidAncestor.nearestWeightCenter_eq hT htu
  rw [isCentroidAncestor_iff] at hst htu ⊢
  rw [heq] at hst
  exact hT.isAncestor_trans hst htu

/-- The centroid-ancestor relation is antisymmetric. -/
theorem IsTree.isCentroidAncestor_antisymm (hT : T.IsTree) {t u : V}
    (htu : IsTree.IsCentroidAncestor hT t u) (hut : IsTree.IsCentroidAncestor hT u t) : t = u := by
  have heq : IsTree.nearestWeightCenter hT t = IsTree.nearestWeightCenter hT u :=
    IsTree.IsCentroidAncestor.nearestWeightCenter_eq hT htu
  rw [isCentroidAncestor_iff] at htu hut
  rw [heq] at hut
  exact hT.isAncestor_antisymm htu hut

/-- If `t` is a centroid ancestor of `u`, then `centroidDist T t + T.dist t u = centroidDist T u`.
-/
theorem IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor (hT : T.IsTree) {t u : V}
    (ht : IsTree.IsCentroidAncestor hT t u) :
    centroidDist T t + T.dist t u = centroidDist T u := by
  rw [← IsTree.dist_nearestWeightCenter_eq_centroidDist hT t,
    ← IsTree.dist_nearestWeightCenter_eq_centroidDist hT u,
    IsTree.IsCentroidAncestor.nearestWeightCenter_eq hT ht,
    dist_comm (u := t) (v := IsTree.nearestWeightCenter hT u),
    dist_comm (u := u) (v := IsTree.nearestWeightCenter hT u)]
  exact hT.dist_add_dist_eq_of_mem_uniquePath_support ht

/-- Metric characterization of `PaperLib.SimpleGraph.IsTree.IsCentroidAncestor` with explicit
nearest-center equality. -/
theorem IsTree.isCentroidAncestor_iff_nearestWeightCenter_eq_and_dist_add (hT : T.IsTree)
    {t u : V} :
    IsTree.IsCentroidAncestor hT t u ↔
      IsTree.nearestWeightCenter hT t = IsTree.nearestWeightCenter hT u ∧
        centroidDist T t + T.dist t u = centroidDist T u := by
  refine ⟨fun ht ↦
    ⟨IsTree.IsCentroidAncestor.nearestWeightCenter_eq hT ht,
      IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT ht⟩, ?_⟩
  rintro ⟨heq, hadd⟩
  rw [isCentroidAncestor_iff, hT.isAncestor_iff_dist_add_dist_eq]
  rw [← IsTree.dist_nearestWeightCenter_eq_centroidDist hT t,
    ← IsTree.dist_nearestWeightCenter_eq_centroidDist hT u, heq,
    dist_comm (u := t) (v := IsTree.nearestWeightCenter hT u),
    dist_comm (u := u) (v := IsTree.nearestWeightCenter hT u)] at hadd
  exact hadd

private theorem IsTree.dist_eq_centroidDist_add_one_add_of_ne (hT : T.IsTree) {t u : V}
    (hne : IsTree.nearestWeightCenter hT t ≠ IsTree.nearestWeightCenter hT u) :
    T.dist t u = centroidDist T t + 1 + centroidDist T u := by
  set wt := IsTree.nearestWeightCenter hT t
  set wu := IsTree.nearestWeightCenter hT u
  have hadj : T.Adj wt wu :=
    IsTree.adj_of_mem_weightCenterSet hT
      (IsTree.nearestWeightCenter_mem hT t) (IsTree.nearestWeightCenter_mem hT u) hne
  have ht_side : t ∈ T.bridgeReachSet wt wu :=
    IsTree.mem_bridgeReachSet_of_nearestWeightCenter_eq hT
      (IsTree.nearestWeightCenter_mem hT t) (IsTree.nearestWeightCenter_mem hT u) hne rfl
  have hu_side : u ∈ T.bridgeReachSet wu wt :=
    IsTree.mem_bridgeReachSet_of_nearestWeightCenter_eq hT
      (IsTree.nearestWeightCenter_mem hT u) (IsTree.nearestWeightCenter_mem hT t) (Ne.symm hne) rfl
  have hd := (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj ht_side hu_side
  rwa [dist_comm (u := wu) (v := u), IsTree.dist_nearestWeightCenter_eq_centroidDist hT t,
    IsTree.dist_nearestWeightCenter_eq_centroidDist hT u] at hd

/-- Purely metric characterization of `PaperLib.SimpleGraph.IsTree.IsCentroidAncestor`: `t` is a
centroid ancestor of `u` if and only if `centroidDist T t + T.dist t u = centroidDist T u`. -/
theorem IsTree.isCentroidAncestor_iff_centroidDist_add (hT : T.IsTree) {t u : V} :
    IsTree.IsCentroidAncestor hT t u ↔ centroidDist T t + T.dist t u = centroidDist T u := by
  refine ⟨IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT, fun hadd ↦ ?_⟩
  refine (IsTree.isCentroidAncestor_iff_nearestWeightCenter_eq_and_dist_add hT).mpr ⟨?_, hadd⟩
  by_contra hne
  have hd := IsTree.dist_eq_centroidDist_add_one_add_of_ne hT hne
  omega

/-- The maximum centroid distance of a common centroid ancestor of `u` and `v` in a finite tree
`T` (returning `0` when `u` and `v` lie on opposite sides of a 2-centroid edge). -/
noncomputable def IsTree.commonAncestorLevel (hT : T.IsTree) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun t ↦
    IsTree.IsCentroidAncestor hT t u ∧ IsTree.IsCentroidAncestor hT t v).sup (centroidDist T)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTree.commonAncestorLevel`. -/
theorem IsTree.commonAncestorLevel_def (hT : T.IsTree) (u v : V)
    [DecidablePred fun t ↦ IsTree.IsCentroidAncestor hT t u ∧ IsTree.IsCentroidAncestor hT t v] :
    IsTree.commonAncestorLevel hT u v =
      (Finset.univ.filter fun t ↦
        IsTree.IsCentroidAncestor hT t u ∧ IsTree.IsCentroidAncestor hT t v).sup
        (centroidDist T) := by
  dsimp only [IsTree.commonAncestorLevel]
  congr 1
  ext t
  simp

/-- `IsTree.commonAncestorLevel hT` is symmetric in `u` and `v`. -/
theorem IsTree.commonAncestorLevel_comm (hT : T.IsTree) (u v : V) :
    IsTree.commonAncestorLevel hT u v = IsTree.commonAncestorLevel hT v u := by
  classical
  rw [IsTree.commonAncestorLevel_def, IsTree.commonAncestorLevel_def]
  congr 1; ext t; simp [and_comm]

/-- `IsTree.commonAncestorLevel hT u u = centroidDist T u`. -/
@[simp]
theorem IsTree.commonAncestorLevel_self (hT : T.IsTree) (u : V) :
    IsTree.commonAncestorLevel hT u u = centroidDist T u := by
  classical
  rw [IsTree.commonAncestorLevel_def]
  refine le_antisymm (Finset.sup_le fun t ht ↦ ?_)
    (Finset.le_sup (f := centroidDist T) (by simp))
  have hadd := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT
    (Finset.mem_filter.mp ht).2.1
  omega

/-- `IsTree.commonAncestorLevel hT u v ≤ centroidDist T u`. -/
theorem IsTree.commonAncestorLevel_le_left (hT : T.IsTree) (u v : V) :
    IsTree.commonAncestorLevel hT u v ≤ centroidDist T u := by
  classical
  rw [IsTree.commonAncestorLevel_def]
  refine Finset.sup_le fun t ht ↦ ?_
  have hadd := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT
    (Finset.mem_filter.mp ht).2.1
  omega

/-- `IsTree.commonAncestorLevel hT u v ≤ centroidDist T v`. -/
theorem IsTree.commonAncestorLevel_le_right (hT : T.IsTree) (u v : V) :
    IsTree.commonAncestorLevel hT u v ≤ centroidDist T v := by
  rw [IsTree.commonAncestorLevel_comm]; exact IsTree.commonAncestorLevel_le_left hT v u

/-- When `u` and `v` have distinct nearest weight centers,
`IsTree.commonAncestorLevel hT u v = 0`. -/
theorem IsTree.commonAncestorLevel_eq_zero_of_nearest_ne (hT : T.IsTree) {u v : V}
    (hne : IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v) :
    IsTree.commonAncestorLevel hT u v = 0 := by
  classical
  rw [IsTree.commonAncestorLevel_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ False.elim ?_)
  rcases (Finset.mem_filter.mp ht).2 with ⟨htu, htv⟩
  exact hne ((IsTree.IsCentroidAncestor.nearestWeightCenter_eq hT htu).symm.trans
    (IsTree.IsCentroidAncestor.nearestWeightCenter_eq hT htv))

/-- Indicator `1` if `u` and `v` have distinct nearest weight centers (i.e., the path between
them crosses the weight-center edge) and `0` otherwise. -/
noncomputable def IsTree.crossesWeightCenterEdge (hT : T.IsTree) (u v : V) : ℕ := by
  classical
  exact if IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v then 1 else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTree.crossesWeightCenterEdge`. -/
theorem IsTree.crossesWeightCenterEdge_def (hT : T.IsTree) (u v : V)
    [Decidable (IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v)] :
    IsTree.crossesWeightCenterEdge hT u v =
      if IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v then 1 else 0 := by
  dsimp only [IsTree.crossesWeightCenterEdge]
  by_cases h : IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v <;> simp [h]

/-- `IsTree.crossesWeightCenterEdge hT` is symmetric in `u` and `v`. -/
theorem IsTree.crossesWeightCenterEdge_comm (hT : T.IsTree) (u v : V) :
    IsTree.crossesWeightCenterEdge hT u v = IsTree.crossesWeightCenterEdge hT v u := by
  classical
  simp [IsTree.crossesWeightCenterEdge_def, ne_comm]

/-- `IsTree.crossesWeightCenterEdge hT u v` is always at most `1`. -/
theorem IsTree.crossesWeightCenterEdge_le_one (hT : T.IsTree) (u v : V) :
    IsTree.crossesWeightCenterEdge hT u v ≤ 1 := by
  classical
  rw [IsTree.crossesWeightCenterEdge_def]
  split_ifs <;> omega

/-- If `T` has a unique weight center, `IsTree.crossesWeightCenterEdge hT u v = 0` for all `u, v`.
-/
theorem IsTree.crossesWeightCenterEdge_eq_zero_of_ncard_eq_one (hT : T.IsTree)
    (hcard : (weightCenterSet T).ncard = 1) (u v : V) :
    IsTree.crossesWeightCenterEdge hT u v = 0 := by
  classical
  rw [IsTree.crossesWeightCenterEdge_def, ite_eq_right_iff]
  intro hne
  exfalso
  rcases IsTree.ncard_weightCenterSet_eq_one_or_two hT with h1 | h2
  · rw [← card_weightCenterFinset_eq_ncard, Finset.card_eq_one] at h1
    obtain ⟨w, hw⟩ := h1
    have hsing : weightCenterSet T = {w} := by
      rw [← coe_weightCenterFinset, hw, Finset.coe_singleton]
    rw [IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT hsing u,
      IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT hsing v] at hne
    exact hne rfl
  · omega

end CentroidAncestors

/-! ### Branches, Separation Predicates, and Distance Decomposition -/

section BranchesAndDecomposition

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- A vertex `c` is a *branch root* of a finite tree `T` if `c ∉ weightCenterSet T` and `c` is
adjacent to a weight center of `T`. -/
def IsTree.IsBranchRoot (_hT : T.IsTree) (c : V) : Prop :=
  c ∉ weightCenterSet T ∧ ∃ w ∈ weightCenterSet T, T.Adj w c

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.IsBranchRoot`. -/
theorem IsTree.isBranchRoot_def (hT : T.IsTree) (c : V) :
    IsTree.IsBranchRoot hT c ↔ c ∉ weightCenterSet T ∧ ∃ w ∈ weightCenterSet T, T.Adj w c :=
  Iff.rfl

/-- The *branch set* rooted at `c`: the bridge reachability set `T.bridgeReachSet c
(IsTree.nearestWeightCenter hT c)`. -/
noncomputable def IsTree.branchSet (hT : T.IsTree) (c : V) : Set V :=
  T.bridgeReachSet c (IsTree.nearestWeightCenter hT c)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTree.branchSet`. -/
theorem IsTree.branchSet_def (hT : T.IsTree) (c : V) :
    IsTree.branchSet hT c = T.bridgeReachSet c (IsTree.nearestWeightCenter hT c) := by
  rfl

/-- Every branch root lies outside `weightCenterSet T`. -/
theorem IsTree.IsBranchRoot.notMem_weightCenterSet {hT : T.IsTree} {c : V}
    (hc : IsTree.IsBranchRoot hT c) : c ∉ weightCenterSet T :=
  hc.1

/-- Every branch root `c` is adjacent to `IsTree.nearestWeightCenter hT c`. -/
theorem IsTree.IsBranchRoot.adj_nearestWeightCenter {hT : T.IsTree} {c : V}
    (hc : IsTree.IsBranchRoot hT c) : T.Adj (IsTree.nearestWeightCenter hT c) c := by
  obtain ⟨w, hw, hwc⟩ := hc.2
  have heq : IsTree.nearestWeightCenter hT c = w :=
    IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet_adj hT hw hc.1 hwc
      (T.self_mem_bridgeReachSet c w)
  rwa [heq]

/-- Every branch root has centroid distance `1`. -/
theorem IsTree.IsBranchRoot.centroidDist_eq_one {hT : T.IsTree} {c : V}
    (hc : IsTree.IsBranchRoot hT c) : centroidDist T c = 1 := by
  rw [← IsTree.dist_nearestWeightCenter_eq_centroidDist hT c, dist_eq_one_iff_adj]
  exact hc.adj_nearestWeightCenter.symm

/-- Every vertex in `IsTree.branchSet hT c` (for a branch root `c`) has nearest weight center
`IsTree.nearestWeightCenter hT c`. -/
theorem IsTree.IsBranchRoot.nearestWeightCenter_eq_of_mem_branchSet {hT : T.IsTree} {c u : V}
    (hc : IsTree.IsBranchRoot hT c) (hu : u ∈ IsTree.branchSet hT c) :
    IsTree.nearestWeightCenter hT u = IsTree.nearestWeightCenter hT c :=
  IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet_adj hT
    (IsTree.nearestWeightCenter_mem hT c) hc.1 hc.adj_nearestWeightCenter hu

/-- No vertex of `IsTree.branchSet hT c` (for a branch root `c`) belongs to `weightCenterSet T`.
-/
theorem IsTree.IsBranchRoot.notMem_weightCenterSet_of_mem_branchSet {hT : T.IsTree} {c u : V}
    (hc : IsTree.IsBranchRoot hT c) (hu : u ∈ IsTree.branchSet hT c) :
    u ∉ weightCenterSet T := by
  intro hu_mem
  have heq := hc.nearestWeightCenter_eq_of_mem_branchSet hu
  rw [IsTree.nearestWeightCenter_eq_self_of_mem hT hu_mem] at heq
  have hbr : T.IsBridge s(IsTree.nearestWeightCenter hT c, c) :=
    hT.isBridge_of_adj hc.adj_nearestWeightCenter
  rw [branchSet_def] at hu
  exact hbr.notMem_bridgeReachSet_swap
    (Eq.subst (motive := fun x ↦ x ∈ T.bridgeReachSet c (IsTree.nearestWeightCenter hT c))
      heq hu)

/-- A branch root `c` is a centroid ancestor of every vertex in `IsTree.branchSet hT c`. -/
theorem IsTree.IsBranchRoot.isCentroidAncestor_of_mem_branchSet {hT : T.IsTree} {c u : V}
    (hc : IsTree.IsBranchRoot hT c) (hu : u ∈ IsTree.branchSet hT c) :
    IsTree.IsCentroidAncestor hT c u := by
  rw [isCentroidAncestor_iff, hc.nearestWeightCenter_eq_of_mem_branchSet hu]
  rwa [branchSet_def, hT.bridgeReachSet_eq_sector hc.adj_nearestWeightCenter] at hu

/-- Distinct branch roots have disjoint branch sets. -/
theorem IsTree.disjoint_branchSet_of_ne (hT : T.IsTree) {c₁ c₂ : V}
    (hc₁ : IsTree.IsBranchRoot hT c₁) (hc₂ : IsTree.IsBranchRoot hT c₂) (hne : c₁ ≠ c₂) :
    Disjoint (IsTree.branchSet hT c₁) (IsTree.branchSet hT c₂) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  by_cases hnear : IsTree.nearestWeightCenter hT c₁ = IsTree.nearestWeightCenter hT c₂
  · have hadj₁ := hc₁.adj_nearestWeightCenter
    have hadj₂ := hnear ▸ hc₂.adj_nearestWeightCenter
    have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet
      (IsTree.nearestWeightCenter hT c₁) (i := ⟨c₁, hadj₁⟩) (j := ⟨c₂, hadj₂⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
    rw [branchSet_def] at hu₁ hu₂; rw [← hnear] at hu₂
    exact Set.disjoint_left.mp hdisj hu₁ hu₂
  · exact hnear ((hc₁.nearestWeightCenter_eq_of_mem_branchSet hu₁).symm.trans
      (hc₂.nearestWeightCenter_eq_of_mem_branchSet hu₂))

/-- Every vertex outside `weightCenterSet T` lies in the branch set of a unique branch root. -/
theorem IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem (hT : T.IsTree) {u : V}
    (hu : u ∉ weightCenterSet T) :
    ∃! c : V, IsTree.IsBranchRoot hT c ∧ u ∈ IsTree.branchSet hT c := by
  set w := IsTree.nearestWeightCenter hT u
  have hw : w ∈ weightCenterSet T := IsTree.nearestWeightCenter_mem hT u
  have huw : u ≠ w := fun h ↦ hu (h ▸ hw)
  set p := hT.uniquePath w u
  set c := p.snd
  have hwc : T.Adj w c := p.adj_snd (Walk.not_nil_of_ne huw.symm)
  have hc_supp : c ∈ p.support := p.getVert_mem_support 1
  have hc_not : c ∉ weightCenterSet T := fun hc_mem ↦ by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hc_supp
    rw [dist_eq_one_iff_adj.mpr hwc, dist_comm (u := w) (v := u),
      IsTree.dist_nearestWeightCenter_eq_centroidDist hT u] at hadd
    have hle := centroidDist_le_dist u hc_mem
    rw [dist_comm (u := u) (v := c)] at hle; omega
  have hc_root : IsTree.IsBranchRoot hT c := ⟨hc_not, w, hw, hwc⟩
  have hcw : IsTree.nearestWeightCenter hT c = w :=
    IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet_adj hT hw hc_not hwc
      (T.self_mem_bridgeReachSet c w)
  have hu_mem : u ∈ IsTree.branchSet hT c := by
    rwa [branchSet_def, hcw, hT.bridgeReachSet_eq_sector hwc]
  exact ⟨c, ⟨hc_root, hu_mem⟩, fun c' ⟨hc', hu'⟩ ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (IsTree.disjoint_branchSet_of_ne hT hc' hc_root hne) hu' hu_mem⟩

/-- Two vertices `u` and `v` lie in the *same branch* if they belong to `IsTree.branchSet hT c` for
a common branch root `c`. -/
def IsTree.InSameBranch (hT : T.IsTree) (u v : V) : Prop :=
  ∃ c : V, IsTree.IsBranchRoot hT c ∧ u ∈ IsTree.branchSet hT c ∧ v ∈ IsTree.branchSet hT c

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.InSameBranch`. -/
theorem IsTree.inSameBranch_def (hT : T.IsTree) (u v : V) :
    IsTree.InSameBranch hT u v ↔
      ∃ c : V, IsTree.IsBranchRoot hT c ∧
        u ∈ IsTree.branchSet hT c ∧ v ∈ IsTree.branchSet hT c := Iff.rfl

/-- Two vertices `u` and `v` lie in *different branches* if they belong to branches at two
distinct branch roots attached to the same weight center. -/
def IsTree.InDifferentBranches (hT : T.IsTree) (u v : V) : Prop :=
  ∃ c₁ c₂ : V, IsTree.IsBranchRoot hT c₁ ∧ IsTree.IsBranchRoot hT c₂ ∧ c₁ ≠ c₂ ∧
    IsTree.nearestWeightCenter hT c₁ = IsTree.nearestWeightCenter hT c₂ ∧
    u ∈ IsTree.branchSet hT c₁ ∧ v ∈ IsTree.branchSet hT c₂

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.InDifferentBranches`. -/
theorem IsTree.inDifferentBranches_def (hT : T.IsTree) (u v : V) :
    IsTree.InDifferentBranches hT u v ↔
      ∃ c₁ c₂ : V, IsTree.IsBranchRoot hT c₁ ∧ IsTree.IsBranchRoot hT c₂ ∧ c₁ ≠ c₂ ∧
        IsTree.nearestWeightCenter hT c₁ = IsTree.nearestWeightCenter hT c₂ ∧
        u ∈ IsTree.branchSet hT c₁ ∧ v ∈ IsTree.branchSet hT c₂ := Iff.rfl

/-- Two vertices `u` and `v` lie in *opposite branches* if they belong to branches at branch
roots attached to two distinct weight centers. -/
def IsTree.InOppositeBranches (hT : T.IsTree) (u v : V) : Prop :=
  ∃ c₁ c₂ : V, IsTree.IsBranchRoot hT c₁ ∧ IsTree.IsBranchRoot hT c₂ ∧
    IsTree.nearestWeightCenter hT c₁ ≠ IsTree.nearestWeightCenter hT c₂ ∧
    u ∈ IsTree.branchSet hT c₁ ∧ v ∈ IsTree.branchSet hT c₂

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.InOppositeBranches`. -/
theorem IsTree.inOppositeBranches_def (hT : T.IsTree) (u v : V) :
    IsTree.InOppositeBranches hT u v ↔
      ∃ c₁ c₂ : V, IsTree.IsBranchRoot hT c₁ ∧ IsTree.IsBranchRoot hT c₂ ∧
        IsTree.nearestWeightCenter hT c₁ ≠ IsTree.nearestWeightCenter hT c₂ ∧
        u ∈ IsTree.branchSet hT c₁ ∧ v ∈ IsTree.branchSet hT c₂ := Iff.rfl

/-- Two vertices `u` and `v` lie on *opposite sides* of the weight-center edge if they have
distinct nearest weight centers. -/
def IsTree.InOppositeSides (hT : T.IsTree) (u v : V) : Prop :=
  IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.InOppositeSides`. -/
theorem IsTree.inOppositeSides_def (hT : T.IsTree) (u v : V) :
    IsTree.InOppositeSides hT u v ↔
      IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v := Iff.rfl

omit [Fintype V] in
private theorem mem_sector_snd_of_mem_uniquePath_support {hT : T.IsTree} {w x t c : V}
    (ht : t ∈ (hT.uniquePath w x).support) (htw : t ≠ w)
    (hwc : T.Adj w c) (hx_sec : x ∈ hT.sector w c) : t ∈ hT.sector w c := by
  have hc_eq : c = (hT.uniquePath w x).getVert 1 :=
    hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath w x) hwc hx_sec
  have happ : (hT.uniquePath w t).append (hT.uniquePath t x) = hT.uniquePath w x :=
    hT.uniquePath_append_of_mem_support ht
  have hlen : 1 ≤ (hT.uniquePath w t).length :=
    (hT.uniquePath_length_eq_dist w t).symm ▸ hT.connected.pos_dist_of_ne htw.symm
  have h1 : (hT.uniquePath w t).getVert 1 = (hT.uniquePath w x).getVert 1 := by
    rw [← happ, Walk.getVert_append]
    split_ifs with hlt
    · rfl
    · have hlen1 : (hT.uniquePath w t).length = 1 := by omega
      rw [hlen1, Nat.sub_self, Walk.getVert_zero, ← hlen1, Walk.getVert_length]
  rw [← h1] at hc_eq; rw [hT.mem_sector_iff, hT.isAncestor_def, hc_eq]
  exact (hT.uniquePath w t).getVert_mem_support 1

/-- In any finite tree `T`, `IsTree.commonAncestorLevel hT u v = 0` if and only if `u` and `v` do
not lie in the same branch. -/
theorem IsTree.commonAncestorLevel_eq_zero_iff_not_inSameBranch (hT : T.IsTree) (u v : V) :
    IsTree.commonAncestorLevel hT u v = 0 ↔ ¬IsTree.InSameBranch hT u v := by
  classical
  constructor
  · rintro hzero ⟨c, hc, hu, hv⟩
    have hanc_u : IsTree.IsCentroidAncestor hT c u := hc.isCentroidAncestor_of_mem_branchSet hu
    have hanc_v : IsTree.IsCentroidAncestor hT c v := hc.isCentroidAncestor_of_mem_branchSet hv
    have hle : centroidDist T c ≤ IsTree.commonAncestorLevel hT u v := by
      rw [IsTree.commonAncestorLevel_def]
      exact Finset.le_sup (f := centroidDist T) (by simp [hanc_u, hanc_v])
    rw [hc.centroidDist_eq_one, hzero] at hle
    omega
  · intro hnot
    by_cases hnear : IsTree.nearestWeightCenter hT u ≠ IsTree.nearestWeightCenter hT v
    · exact IsTree.commonAncestorLevel_eq_zero_of_nearest_ne hT hnear
    · push Not at hnear
      rw [IsTree.commonAncestorLevel_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun t ht ↦ ?_)
      rw [Finset.mem_filter] at ht
      rcases ht.2 with ⟨htu, htv⟩
      by_cases htw : t = IsTree.nearestWeightCenter hT u
      · rw [htw, centroidDist_eq_zero_of_mem (IsTree.nearestWeightCenter_mem hT u)]
      · exfalso
        have hu_not : u ∉ weightCenterSet T := fun hu_mem ↦ htw <| by
          have hmem : t ∈ (hT.uniquePath u u).support := by
            rwa [isCentroidAncestor_def,
              IsTree.nearestWeightCenter_eq_self_of_mem hT hu_mem] at htu
          simpa [IsTree.nearestWeightCenter_eq_self_of_mem hT hu_mem] using hmem
        have hv_not : v ∉ weightCenterSet T := fun hv_mem ↦ htw <| by
          have hmem : t ∈ (hT.uniquePath v v).support := by
            rwa [isCentroidAncestor_def,
              IsTree.nearestWeightCenter_eq_self_of_mem hT hv_mem] at htv
          rw [hnear, IsTree.nearestWeightCenter_eq_self_of_mem hT hv_mem]
          simpa using hmem
        obtain ⟨c₁, ⟨hc₁, hu₁⟩, _⟩ :=
          IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem hT hu_not
        obtain ⟨c₂, ⟨hc₂, hv₂⟩, _⟩ :=
          IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem hT hv_not
        have hc₁_w : IsTree.nearestWeightCenter hT c₁ = IsTree.nearestWeightCenter hT u :=
          (hc₁.nearestWeightCenter_eq_of_mem_branchSet hu₁).symm
        have hc₂_w : IsTree.nearestWeightCenter hT c₂ = IsTree.nearestWeightCenter hT u :=
          (hc₂.nearestWeightCenter_eq_of_mem_branchSet hv₂).symm.trans hnear.symm
        have hwc₁ : T.Adj (IsTree.nearestWeightCenter hT u) c₁ :=
          hc₁_w ▸ hc₁.adj_nearestWeightCenter
        have hwc₂ : T.Adj (IsTree.nearestWeightCenter hT u) c₂ :=
          hc₂_w ▸ hc₂.adj_nearestWeightCenter
        have hc₁_sec : u ∈ hT.sector (IsTree.nearestWeightCenter hT u) c₁ := by
          rw [← hT.bridgeReachSet_eq_sector hwc₁, ← hc₁_w]; exact hu₁
        have hc₂_sec : v ∈ hT.sector (IsTree.nearestWeightCenter hT u) c₂ := by
          rw [← hT.bridgeReachSet_eq_sector hwc₂, ← hc₂_w]; exact hv₂
        have ht_sec₁ := mem_sector_snd_of_mem_uniquePath_support htu htw hwc₁ hc₁_sec
        have htv' : t ∈ (hT.uniquePath (IsTree.nearestWeightCenter hT u) v).support := by
          rwa [isCentroidAncestor_def, ← hnear] at htv
        have ht_sec₂ := mem_sector_snd_of_mem_uniquePath_support htv' htw hwc₂ hc₂_sec
        have hc_eq : c₁ = c₂ := by
          by_contra hcne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
            ⟨hwc₁, hT.isAncestor_root _ c₁⟩ ⟨hwc₂, hT.isAncestor_root _ c₂⟩ hcne) ht_sec₁ ht_sec₂
        exact hnot ⟨c₁, hc₁, hu₁, hc_eq ▸ hv₂⟩

/-- For any two non-center vertices `u, v ∉ weightCenterSet T`,
`IsTree.commonAncestorLevel hT u v = 0` if and only if `u` and `v` lie in different branches or
opposite branches. -/
theorem IsTree.commonAncestorLevel_eq_zero_iff_of_not_mem_weightCenterSet (hT : T.IsTree)
    {u v : V} (hu : u ∉ weightCenterSet T) (hv : v ∉ weightCenterSet T) :
    IsTree.commonAncestorLevel hT u v = 0 ↔
      IsTree.InDifferentBranches hT u v ∨ IsTree.InOppositeBranches hT u v := by
  rw [IsTree.commonAncestorLevel_eq_zero_iff_not_inSameBranch]
  obtain ⟨c₁, ⟨hc₁, hu₁⟩, huniq₁⟩ :=
    IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem hT hu
  obtain ⟨c₂, ⟨hc₂, hv₂⟩, huniq₂⟩ :=
    IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem hT hv
  constructor
  · intro hnot
    have hcne : c₁ ≠ c₂ := fun heq ↦ hnot ⟨c₁, hc₁, hu₁, heq ▸ hv₂⟩
    by_cases hnear : IsTree.nearestWeightCenter hT c₁ = IsTree.nearestWeightCenter hT c₂
    · exact Or.inl ⟨c₁, c₂, hc₁, hc₂, hcne, hnear, hu₁, hv₂⟩
    · exact Or.inr ⟨c₁, c₂, hc₁, hc₂, hnear, hu₁, hv₂⟩
  · rintro (⟨c₁', c₂', hc₁', hc₂', hcne', _, hu₁', hv₂'⟩ |
      ⟨c₁', c₂', hc₁', hc₂', hnear', hu₁', hv₂'⟩) ⟨c, hc, hu_c, hv_c⟩
    · have h1 : c = c₁' := by
        rw [huniq₁ c ⟨hc, hu_c⟩, ← huniq₁ c₁' ⟨hc₁', hu₁'⟩]
      have h2 : c = c₂' := by
        rw [huniq₂ c ⟨hc, hv_c⟩, ← huniq₂ c₂' ⟨hc₂', hv₂'⟩]
      exact hcne' (h1.symm.trans h2)
    · have h1 := hc₁'.nearestWeightCenter_eq_of_mem_branchSet hu₁'
      have h2 := hc₂'.nearestWeightCenter_eq_of_mem_branchSet hv₂'
      have hc1 := hc.nearestWeightCenter_eq_of_mem_branchSet hu_c
      have hc2 := hc.nearestWeightCenter_eq_of_mem_branchSet hv_c
      exact hnear' (h1.symm.trans (hc1.trans (hc2.symm.trans h2)))

/-- `IsTree.crossesWeightCenterEdge hT u v = 1` if and only if `u` and `v` lie on opposite sides
of the weight-center edge. -/
theorem IsTree.crossesWeightCenterEdge_eq_one_iff_inOppositeSides (hT : T.IsTree) (u v : V) :
    IsTree.crossesWeightCenterEdge hT u v = 1 ↔ IsTree.InOppositeSides hT u v := by
  classical
  rw [IsTree.crossesWeightCenterEdge_def, inOppositeSides_def]
  split_ifs with h <;> simp [h]

/-- For non-center vertices `u, v ∉ weightCenterSet T`,
`IsTree.crossesWeightCenterEdge hT u v = 1` if and only if `T` has two weight centers and `u` and
`v` lie in opposite branches. -/
theorem IsTree.crossesWeightCenterEdge_eq_one_iff_of_not_mem_weightCenterSet (hT : T.IsTree)
    {u v : V} (hu : u ∉ weightCenterSet T) (hv : v ∉ weightCenterSet T) :
    IsTree.crossesWeightCenterEdge hT u v = 1 ↔
      (weightCenterSet T).ncard = 2 ∧ IsTree.InOppositeBranches hT u v := by
  rw [IsTree.crossesWeightCenterEdge_eq_one_iff_inOppositeSides, inOppositeSides_def]
  obtain ⟨c₁, ⟨hc₁, hu₁⟩, _⟩ := IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem hT hu
  obtain ⟨c₂, ⟨hc₂, hv₂⟩, _⟩ := IsTree.existsUnique_isBranchRoot_mem_branchSet_of_notMem hT hv
  refine ⟨fun hne ↦ ?_, fun ⟨_, c₁', c₂', hc₁', hc₂', hne', hu₁', hv₂'⟩ ↦ ?_⟩
  · have h2 : (weightCenterSet T).ncard = 2 := by
      rcases IsTree.ncard_weightCenterSet_eq_one_or_two hT with h1 | h2
      · have h0 := IsTree.crossesWeightCenterEdge_eq_zero_of_ncard_eq_one hT h1 u v
        have h1' := (IsTree.crossesWeightCenterEdge_eq_one_iff_inOppositeSides hT u v).mpr hne
        omega
      · exact h2
    rw [hc₁.nearestWeightCenter_eq_of_mem_branchSet hu₁,
      hc₂.nearestWeightCenter_eq_of_mem_branchSet hv₂] at hne
    exact ⟨h2, c₁, c₂, hc₁, hc₂, hne, hu₁, hv₂⟩
  · rw [hc₁'.nearestWeightCenter_eq_of_mem_branchSet hu₁',
      hc₂'.nearestWeightCenter_eq_of_mem_branchSet hv₂']
    exact hne'

omit [Fintype V] in
private lemma walk_support_eq_cons_tail {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by cases p <;> rfl

/-- **Exact Centroid-Level Tree Distance Decomposition**: for any vertices `u, v` of a finite
tree `T`,
`T.dist u v + 2 * IsTree.commonAncestorLevel hT u v = centroidDist T u + centroidDist T v +
IsTree.crossesWeightCenterEdge hT u v`. -/
theorem IsTree.dist_add_two_mul_commonAncestorLevel (hT : T.IsTree) (u v : V) :
    T.dist u v + 2 * IsTree.commonAncestorLevel hT u v =
      centroidDist T u + centroidDist T v + IsTree.crossesWeightCenterEdge hT u v := by
  classical
  by_cases hnear : IsTree.nearestWeightCenter hT u = IsTree.nearestWeightCenter hT v
  · have hcross : IsTree.crossesWeightCenterEdge hT u v = 0 := by
      rw [IsTree.crossesWeightCenterEdge_def, ite_eq_right_iff]
      exact fun hne ↦ (hne hnear).elim
    set w := IsTree.nearestWeightCenter hT u
    let S : Finset V :=
      Finset.univ.filter fun t ↦
        IsTree.IsCentroidAncestor hT t u ∧ IsTree.IsCentroidAncestor hT t v
    have hw_mem : w ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨IsTree.isCentroidAncestor_nearestWeightCenter hT u, ?_⟩
      simp [w, hnear]
    obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image S (centroidDist T) ⟨w, hw_mem⟩
    have hlevel : IsTree.commonAncestorLevel hT u v = centroidDist T c := by
      rw [IsTree.commonAncestorLevel_def]
      exact le_antisymm (Finset.sup_le fun t ht ↦ hc_max t ht) (Finset.le_sup hc_mem)
    obtain ⟨hcu, hcv⟩ := (Finset.mem_filter.mp hc_mem).2
    have hcu_add := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT hcu
    have hcv_add := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT hcv
    let p₁ : T.Walk c u := hT.uniquePath c u
    let p₂ : T.Walk c v := hT.uniquePath c v
    have hmem_anc : ∀ {x y : V}, IsTree.IsCentroidAncestor hT c y →
        x ∈ (hT.uniquePath c y).support →
        IsTree.IsCentroidAncestor hT c x ∧ IsTree.IsCentroidAncestor hT x y :=
      fun {x y} hcy hx ↦ by
      have hxy : IsTree.IsCentroidAncestor hT x y := by
        rw [isCentroidAncestor_def, ← hT.uniquePath_append_of_mem_support hcy]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
      have hd1 := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT hcy
      have hd2 := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT hxy
      have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
      exact ⟨(IsTree.isCentroidAncestor_iff_centroidDist_add hT).mpr (by omega), hxy⟩
    have hpath : (p₁.reverse.append p₂).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      have hnodup₂ := (hT.uniquePath_isPath c v).support_nodup
      have hsupp₂ := walk_support_eq_cons_tail p₂
      rw [hsupp₂, List.nodup_cons] at hnodup₂
      refine List.nodup_append.mpr
        ⟨(hT.uniquePath_isPath c u).reverse.support_nodup, hnodup₂.2, fun x hx₁ y hy₂ hxy ↦ ?_⟩
      subst hxy
      obtain ⟨hcx_u, hxu⟩ := hmem_anc hcu
        (by simpa [Walk.support_reverse, List.mem_reverse] using hx₁)
      obtain ⟨_, hxv⟩ := hmem_anc hcv (by rw [hsupp₂]; exact List.mem_cons_of_mem c hy₂)
      have hx_le := hc_max x (by simp [S, hxu, hxv])
      have hcx_add := IsTree.centroidDist_add_dist_eq_of_isCentroidAncestor hT hcx_u
      have hpos : 0 < T.dist c x := hT.connected.pos_dist_of_ne (fun h ↦ hnodup₂.1 (h.symm ▸ hy₂))
      omega
    have hlen : T.dist u v = T.dist c u + T.dist c v := by
      rw [← hT.uniquePath_length_eq_dist u v, ← hT.uniquePath_eq_of_isPath hpath,
        Walk.length_append, Walk.length_reverse, hT.uniquePath_length_eq_dist c u,
        hT.uniquePath_length_eq_dist c v]
    rw [hlevel, hcross, hlen]; omega
  · have hcross : IsTree.crossesWeightCenterEdge hT u v = 1 := by
      rw [IsTree.crossesWeightCenterEdge_def, ite_eq_left_iff]
      exact fun heq ↦ (heq hnear).elim
    have hlevel := IsTree.commonAncestorLevel_eq_zero_of_nearest_ne hT hnear
    have hdist := IsTree.dist_eq_centroidDist_add_one_add_of_ne hT hnear
    rw [hlevel, hcross, hdist]; omega

/-- Integer form of the centroid-level tree distance decomposition identity:
`(T.dist u v : ℤ) = centroidDist T u + centroidDist T v - 2 * IsTree.commonAncestorLevel hT u v +
IsTree.crossesWeightCenterEdge hT u v`. -/
theorem IsTree.int_cast_dist_eq_centroidDist_add_sub (hT : T.IsTree) (u v : V) :
    (T.dist u v : ℤ) =
      (centroidDist T u : ℤ) + (centroidDist T v : ℤ) -
        2 * (IsTree.commonAncestorLevel hT u v : ℤ) +
        (IsTree.crossesWeightCenterEdge hT u v : ℤ) := by
  have h := IsTree.dist_add_two_mul_commonAncestorLevel hT u v
  omega

end BranchesAndDecomposition

/-! ### Concrete Positive and Negative Benchmark Witnesses -/

section Witnesses

private theorem isBridgeCut_pathGraph_three_zero_one :
    (pathGraph 3).IsBridgeCut ({0} : Set (Fin 3)) 0 1 := by
  refine ⟨by decide, rfl, by decide, fun u v huv hu hv ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu
  fin_cases v <;> first | exact (hv rfl).elim | exact ⟨rfl, rfl⟩ | (exfalso; revert huv; decide)

private theorem isBridgeCut_pathGraph_three_two_one :
    (pathGraph 3).IsBridgeCut ({2} : Set (Fin 3)) 2 1 := by
  refine ⟨by decide, rfl, by decide, fun u v huv hu hv ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu
  fin_cases v <;> first | exact (hv rfl).elim | exact ⟨rfl, rfl⟩ | (exfalso; revert huv; decide)

/-- Positive 1-center witness: the 3-vertex path `pathGraph 3` has unique weight center `{1}`.
-/
theorem pathGraph_three_weightCenterSet :
    weightCenterSet (pathGraph 3) = ({1} : Set (Fin 3)) := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  refine IsTree.weightCenterSet_eq_singleton_of_forall_adj_lt htree fun v hv ↦ ?_
  have hcut0 : (pathGraph 3).bridgeReachSet 0 1 = ({0} : Set (Fin 3)) :=
    isBridgeCut_pathGraph_three_zero_one.bridgeReachSet_eq (connected_pathGraph_add_one 2)
  have hcut2 : (pathGraph 3).bridgeReachSet 2 1 = ({2} : Set (Fin 3)) :=
    isBridgeCut_pathGraph_three_two_one.bridgeReachSet_eq (connected_pathGraph_add_one 2)
  fin_cases v
  · simp [← Set.ncard_coe_finset, coe_edgeSide_eq_bridgeReachSet, hcut0]
  · exfalso; revert hv; decide
  · simp [← Set.ncard_coe_finset, coe_edgeSide_eq_bridgeReachSet, hcut2]

-- Positive branch-decomposition witness on `pathGraph 3`: leaves `0` and `2` lie in different
-- branches at weight center `1`, satisfy `commonAncestorLevel 0 2 = 0`,
-- `crossesWeightCenterEdge 0 2 = 0`, and realize `dist 0 2 = 2`.
example :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
    (weightCenterSet (pathGraph 3)).ncard = 1 ∧
      IsTree.InDifferentBranches hT 0 2 ∧ IsTree.commonAncestorLevel hT 0 2 = 0 ∧
      IsTree.crossesWeightCenterEdge hT 0 2 = 0 ∧ centroidDist (pathGraph 3) 0 = 1 ∧
      centroidDist (pathGraph 3) 2 = 1 ∧ (pathGraph 3).dist 0 2 = 2 := by
  intro hT
  have h1 : (1 : Fin 3) ∈ weightCenterSet (pathGraph 3) := by
    rw [pathGraph_three_weightCenterSet]; rfl
  have h0_not : (0 : Fin 3) ∉ weightCenterSet (pathGraph 3) := by
    rw [pathGraph_three_weightCenterSet]; decide
  have h2_not : (2 : Fin 3) ∉ weightCenterSet (pathGraph 3) := by
    rw [pathGraph_three_weightCenterSet]; decide
  have hbr0 : IsTree.IsBranchRoot hT 0 := ⟨h0_not, 1, h1, by decide⟩
  have hbr2 : IsTree.IsBranchRoot hT 2 := ⟨h2_not, 1, h1, by decide⟩
  have hdiff : IsTree.InDifferentBranches hT 0 2 := by
    refine ⟨0, 2, hbr0, hbr2, by decide, ?_,
      (pathGraph 3).self_mem_bridgeReachSet 0 _, (pathGraph 3).self_mem_bridgeReachSet 2 _⟩
    rw [IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT
        pathGraph_three_weightCenterSet 0,
      IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hT
        pathGraph_three_weightCenterSet 2]
  have hcard : (weightCenterSet (pathGraph 3)).ncard = 1 := by
    rw [pathGraph_three_weightCenterSet, Set.ncard_singleton]
  exact ⟨hcard, hdiff,
    (IsTree.commonAncestorLevel_eq_zero_iff_of_not_mem_weightCenterSet hT h0_not h2_not).mpr
      (Or.inl hdiff),
    IsTree.crossesWeightCenterEdge_eq_zero_of_ncard_eq_one hT hcard 0 2,
    hbr0.centroidDist_eq_one, hbr2.centroidDist_eq_one, by simp [dist_pathGraph]⟩

private theorem isBridgeCut_pathGraph_four_one_two :
    (pathGraph 4).IsBridgeCut ({0, 1} : Set (Fin 4)) 1 2 := by
  refine ⟨by decide, by simp, by decide, fun u v huv hu hv ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
  rcases hu with rfl | rfl <;> fin_cases v <;>
    first | exact (hv.1 rfl).elim | exact (hv.2 rfl).elim | exact ⟨rfl, rfl⟩ |
      (exfalso; revert huv; decide)

/-- Positive 2-center witness: the 4-vertex path `pathGraph 4` has two adjacent weight centers
`{1, 2}`. -/
theorem pathGraph_four_weightCenterSet :
    weightCenterSet (pathGraph 4) = ({1, 2} : Set (Fin 4)) := by
  have htree : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hcut : (pathGraph 4).bridgeReachSet 1 2 = ({0, 1} : Set (Fin 4)) :=
    isBridgeCut_pathGraph_four_one_two.bridgeReachSet_eq (connected_pathGraph_add_one 3)
  have hcard12 : ((pathGraph 4).edgeSide 1 2).card = 2 := by
    rw [← Set.ncard_coe_finset, coe_edgeSide_eq_bridgeReachSet, hcut, Set.ncard_pair (by decide)]
  have hsum := htree.connected.card_edgeSide_add_swap
    (htree.isBridge_of_adj (by decide : (pathGraph 4).Adj 1 2))
  have hcard21 : ((pathGraph 4).edgeSide 2 1).card = 2 := by
    simp only [Fintype.card_fin] at hsum; omega
  exact IsTree.weightCenterSet_eq_pair_of_adj_card_eq htree
    (by decide) (hcard12.trans hcard21.symm)

-- Positive opposite-branch witness on `pathGraph 4`: leaves `0` and `3` lie in opposite
-- branches, cross the weight-center edge `s(1, 2)` (`crossesWeightCenterEdge 0 3 = 1`), satisfy
-- `commonAncestorLevel 0 3 = 0`, and realize `dist 0 3 = 3`.
example :
    let hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
    (weightCenterSet (pathGraph 4)).ncard = 2 ∧
      IsTree.InOppositeBranches hT 0 3 ∧ IsTree.commonAncestorLevel hT 0 3 = 0 ∧
      IsTree.crossesWeightCenterEdge hT 0 3 = 1 ∧ centroidDist (pathGraph 4) 0 = 1 ∧
      centroidDist (pathGraph 4) 3 = 1 ∧ (pathGraph 4).dist 0 3 = 3 := by
  intro hT
  have hcard : (weightCenterSet (pathGraph 4)).ncard = 2 := by
    rw [pathGraph_four_weightCenterSet, Set.ncard_pair (by decide)]
  have h1 : (1 : Fin 4) ∈ weightCenterSet (pathGraph 4) := by
    rw [pathGraph_four_weightCenterSet]; simp
  have h2 : (2 : Fin 4) ∈ weightCenterSet (pathGraph 4) := by
    rw [pathGraph_four_weightCenterSet]; simp
  have h0_not : (0 : Fin 4) ∉ weightCenterSet (pathGraph 4) := by
    rw [pathGraph_four_weightCenterSet]; decide
  have h3_not : (3 : Fin 4) ∉ weightCenterSet (pathGraph 4) := by
    rw [pathGraph_four_weightCenterSet]; decide
  have hcut : (pathGraph 4).bridgeReachSet 1 2 = ({0, 1} : Set (Fin 4)) :=
    isBridgeCut_pathGraph_four_one_two.bridgeReachSet_eq (connected_pathGraph_add_one 3)
  have hnear0 : IsTree.nearestWeightCenter hT 0 = 1 :=
    IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet hT h1 h2 (by decide) (by rw [hcut]; simp)
  have hnear3 : IsTree.nearestWeightCenter hT 3 = 2 := by
    refine IsTree.nearestWeightCenter_eq_of_mem_bridgeReachSet hT h2 h1 (by decide) ?_
    have hcomp := (connected_pathGraph_add_one 3).preconnected.compl_bridgeReachSet
      (hT.isBridge_of_adj (by decide : (pathGraph 4).Adj 1 2))
    rw [← hcomp, Set.mem_compl_iff, hcut]; decide
  have hbr0 : IsTree.IsBranchRoot hT 0 := ⟨h0_not, 1, h1, by decide⟩
  have hbr3 : IsTree.IsBranchRoot hT 3 := ⟨h3_not, 2, h2, by decide⟩
  have hopp : IsTree.InOppositeBranches hT 0 3 :=
    ⟨0, 3, hbr0, hbr3, by rw [hnear0, hnear3]; decide,
      (pathGraph 4).self_mem_bridgeReachSet 0 _, (pathGraph 4).self_mem_bridgeReachSet 3 _⟩
  exact ⟨hcard, hopp,
    (IsTree.commonAncestorLevel_eq_zero_iff_of_not_mem_weightCenterSet hT h0_not h3_not).mpr
      (Or.inr hopp),
    (IsTree.crossesWeightCenterEdge_eq_one_iff_of_not_mem_weightCenterSet hT h0_not h3_not).mpr
      ⟨hcard, hopp⟩,
    hbr0.centroidDist_eq_one, hbr3.centroidDist_eq_one, by simp [dist_pathGraph]⟩

/-- Negative sharpness witness: `cycleGraph 3` is not a tree. -/
theorem cycleGraph_three_not_isTree : ¬(cycleGraph 3).IsTree := fun htree ↦
  htree.isAcyclic (cycleGraph.cycle 0) (cycleGraph.isCycle_cycle)

/-- Negative sharpness witness: in `cycleGraph 3`, every vertex is a weight center. -/
theorem cycleGraph_three_weightCenterSet : weightCenterSet (cycleGraph 3) = Set.univ := by
  rw [cycleGraph_three_eq_top, weightCenterSet_top]

/-- Negative sharpness witness: `cycleGraph 3` has `3 > 2` weight centers, showing the tree
hypothesis in Liu's two-centroid bound is sharp. -/
theorem cycleGraph_three_ncard_weightCenterSet : (weightCenterSet (cycleGraph 3)).ncard = 3 := by
  rw [cycleGraph_three_weightCenterSet, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Witnesses

end PaperLib.SimpleGraph
