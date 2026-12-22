/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.Frontier

/-!
# Topological Frontiers, Product Distances, and Length-Space Boundaries

This module develops general-topological and metric-geometric results relating topological
frontiers (`frontier`), extended infimum distances (`Metric.infEDist`), finite products and
subspaces, length spaces (`TauCeti.IsLengthSpace`), and real normed vector spaces. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Topology.interior_union_eq_of_disjoint_closure`,
  `Topology.frontier_union_eq_of_disjoint_closure`,
  `Topology.frontier_biUnion_eq_of_pairwise_disjoint_closure`: preservation of interiors and
  frontiers across separated binary and finite unions.
* `Topology.frontier_univ_pi_eq`, `Topology.frontier_subtype_val_subset`: characterization of the
  frontier of a finite product box and subspace inclusion of frontiers.
* `Metric.infEDist_compl_eq_infEDist_compl_interior`,
  `Metric.infEDist_compl_le_infEDist_frontier`, `Metric.infEDist_univ_pi`,
  `Metric.infEDist_frontier_univ_pi`: extended infimum distances to complements, interiors, finite
  product boxes (in the supremum metric), and finite product frontiers.
* `Metric.nonempty_frontier_of_isLengthSpace`, `Metric.infEDist_frontier_eq_infEDist_compl`,
  `Metric.infEDist_compl_eq_of_connectedComponentIn`,
  `Metric.infEDist_frontier_eq_of_connectedComponentIn`: equality of distances to the boundary
  and to the complement in length spaces, and invariance across connected components.
* `NormedSpace.two_mul_infEDist_compl_le_ediam`: diameter lower bound
  `2 * Metric.infEDist a Aᶜ ≤ Metric.ediam A` in nontrivial real normed vector spaces.

## References

* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, 2001, doi:10.1090/gsm/033.
* Akhilesh Badra, Hemant Kumar Singh, *Center and radius of a subset of metric space*,
  arXiv:2406.15772 (2024) (source licensed under CC BY 4.0).

## Tags

frontier, boundary, separated sets, infEDist, product metric, length space, diameter
-/

public section

open Filter Set Topology
open scoped ENNReal

private lemma exists_pos_real_btwn_of_lt {a b : ℝ≥0∞} (h : a < b) :
    ∃ s : ℝ, 0 < s ∧ a < ENNReal.ofReal s ∧ ENNReal.ofReal s < b := by
  obtain ⟨s, _, hs1, hs2⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  exact ⟨s, ENNReal.ofReal_pos.mp (bot_le.trans_lt hs1), hs1, hs2⟩

/-! ### Separated Unions, Finite Products, and Subspaces -/

namespace Topology

section TopologicalFrontier

variable {X : Type*} [TopologicalSpace X]

private lemma mem_interior_left_of_disjoint_closure {s t : Set X} {x : X}
    (hts : Disjoint s (closure t)) (hx : x ∈ interior (s ∪ t)) (hxs : x ∈ s) :
    x ∈ interior s := by
  refine mem_interior.mpr ⟨interior (s ∪ t) ∩ (closure t)ᶜ, ?_,
    isOpen_interior.inter isClosed_closure.isOpen_compl, ⟨hx, hts.notMem_of_mem_left hxs⟩⟩
  rintro y ⟨hy1, hy2⟩
  rcases interior_subset hy1 with hys | hyt
  · exact hys
  · exact False.elim (hy2 (subset_closure hyt))

/-- If `s` and `t` are separated in `X` (`Disjoint (closure s) t` and `Disjoint s (closure t)`),
then the interior of `s ∪ t` equals the union of their interiors. -/
theorem interior_union_eq_of_disjoint_closure {s t : Set X}
    (hst : Disjoint (closure s) t) (hts : Disjoint s (closure t)) :
    interior (s ∪ t) = interior s ∪ interior t := by
  refine subset_antisymm ?_ (union_subset (interior_mono subset_union_left)
    (interior_mono subset_union_right))
  intro x hx
  rcases interior_subset hx with hxs | hxt
  · exact Or.inl (mem_interior_left_of_disjoint_closure hts hx hxs)
  · exact Or.inr (mem_interior_left_of_disjoint_closure hst.symm (union_comm s t ▸ hx) hxt)

/-- If `s` and `t` are separated (`Disjoint (closure s) t` and `Disjoint s (closure t)`), then
the frontier of `s ∪ t` equals `frontier s ∪ frontier t`. -/
theorem frontier_union_eq_of_disjoint_closure {s t : Set X}
    (hst : Disjoint (closure s) t) (hts : Disjoint s (closure t)) :
    frontier (s ∪ t) = frontier s ∪ frontier t := by
  have hint := interior_union_eq_of_disjoint_closure hst hts
  ext x
  simp only [frontier, Set.mem_sdiff, closure_union, mem_union, hint]
  constructor
  · rintro ⟨hxs | hxt, hnot⟩
    · exact Or.inl ⟨hxs, fun hi ↦ hnot (Or.inl hi)⟩
    · exact Or.inr ⟨hxt, fun hi ↦ hnot (Or.inr hi)⟩
  · rintro (⟨hxs, hni⟩ | ⟨hxt, hni⟩)
    · refine ⟨Or.inl hxs, ?_⟩
      rintro (hi | hi)
      · exact hni hi
      · exact hst.notMem_of_mem_left hxs (interior_subset hi)
    · refine ⟨Or.inr hxt, ?_⟩
      rintro (hi | hi)
      · exact hts.notMem_of_mem_right hxt (interior_subset hi)
      · exact hni hi

/-- For a finite family `A` indexed by `I : Finset ι` whose members are pairwise separated
(`Disjoint (closure (A i)) (A j)` for `i ≠ j`), the frontier of `⋃ i ∈ I, A i` is the union of
the frontiers `frontier (A i)`. -/
theorem frontier_biUnion_eq_of_pairwise_disjoint_closure {ι : Type*} (I : Finset ι)
    (A : ι → Set X) (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j)) :
    frontier (⋃ i ∈ I, A i) = ⋃ i ∈ I, frontier (A i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsep_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (closure (A i)) (A j) :=
      fun i hi j hj hij ↦ hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have h1 : Disjoint (closure (A a)) (⋃ j ∈ s, A j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hsep a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj))
    have h2 : Disjoint (A a) (closure (⋃ j ∈ s, A j)) := by
      have hcl : closure (⋃ j ∈ s, A j) = ⋃ j ∈ s, closure (A j) :=
        s.finite_toSet.closure_biUnion A
      rw [hcl, Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact (hsep j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a s)
        (fun h ↦ ha (h ▸ hj))).symm
    simp_rw [Finset.set_biUnion_insert]
    rw [frontier_union_eq_of_disjoint_closure h1 h2, ih hsep_s]

/-- The frontier of a finite product box `Set.univ.pi A` is the union over `i : ι` of the
cylinder sets where coordinate `i` lies in `frontier (A i)` and all other coordinates `j ≠ i` lie
in `closure (A j)`. -/
theorem frontier_univ_pi_eq {ι : Type*} [Finite ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (A : ∀ i, Set (Y i)) :
    frontier (Set.univ.pi A) =
      ⋃ i : ι, {x : ∀ j, Y j | x i ∈ frontier (A i) ∧ ∀ j, j ≠ i → x j ∈ closure (A j)} := by
  classical
  ext x
  simp only [frontier, Set.mem_sdiff, closure_pi_set, interior_pi_set finite_univ, Set.mem_pi,
    mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hnot' : ∃ i, x i ∉ interior (A i) := by
      by_contra h
      push Not at h
      exact hnot fun i _ ↦ h i
    obtain ⟨i, hi_not⟩ := hnot'
    exact ⟨i, ⟨hcl i (mem_univ i), hi_not⟩, fun j _ ↦ hcl j (mem_univ j)⟩
  · rintro ⟨i, ⟨hi_cl, hi_not⟩, hrest⟩
    refine ⟨fun j _ ↦ ?_, fun h_int ↦ hi_not (h_int i (mem_univ i))⟩
    by_cases hji : j = i
    · subst hji; exact hi_cl
    · exact hrest j hji

/-- The image of the frontier of `Subtype.val ⁻¹' A` in a subspace `Y : Set X` under `Subtype.val`
is contained in `frontier A`. -/
theorem frontier_subtype_val_subset (Y A : Set X) :
    Subtype.val '' frontier ((Subtype.val : Y → X) ⁻¹' A) ⊆ frontier A := by
  rintro _ ⟨y, ⟨hy_cl, hy_nint⟩, rfl⟩
  refine ⟨?_, fun hy_int ↦ hy_nint ?_⟩
  · have hmem : (y : X) ∈ Subtype.val '' closure ((Subtype.val : Y → X) ⁻¹' A) :=
      ⟨y, hy_cl, rfl⟩
    have hcl := image_closure_subset_closure_image (f := (Subtype.val : Y → X))
      continuous_subtypeVal hmem
    exact closure_mono (image_preimage_subset _ _) hcl
  · exact mem_interior.mpr ⟨Subtype.val ⁻¹' interior A, preimage_mono interior_subset,
      isOpen_interior.preimage continuous_subtypeVal, hy_int⟩

end TopologicalFrontier

end Topology

/-! ### Metric Distance to Complements, Product Frontiers, and Length Spaces -/

namespace Metric

section InfEDistProduct

/-- The extended infimum distance from a point `x` to `Aᶜ` coincides with its extended infimum
distance to `(interior A)ᶜ`. -/
theorem infEDist_compl_eq_infEDist_compl_interior {X : Type*} [PseudoEMetricSpace X]
    (x : X) (A : Set X) : infEDist x Aᶜ = infEDist x (interior A)ᶜ := by
  rw [← infEDist_closure, closure_compl]

/-- The extended infimum distance to `Aᶜ` is at most the extended infimum distance to
`frontier A`. -/
theorem infEDist_compl_le_infEDist_frontier {X : Type*} [PseudoEMetricSpace X]
    (x : X) (A : Set X) : infEDist x Aᶜ ≤ infEDist x (frontier A) := by
  rw [← infEDist_closure (s := Aᶜ), closure_compl]
  exact infEDist_anti fun _ hx ↦ hx.2

/-- In a finite product of pseudo-extended metric spaces equipped with the supremum metric, the
extended infimum distance from `x` to a product box `Set.univ.pi B` is the supremum of the
coordinate extended infimum distances `infEDist (x i) (B i)`. -/
theorem infEDist_univ_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoEMetricSpace (X i)] (x : ∀ i, X i) (B : ∀ i, Set (X i)) :
    infEDist x (Set.univ.pi B) = ⨆ i : ι, infEDist (x i) (B i) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun r hr ↦ ?_
    have hex : ∀ i : ι, ∃ y ∈ B i, edist (x i) y < r := fun i ↦
      infEDist_lt_iff.mp (lt_of_le_of_lt (le_iSup (fun j ↦ infEDist (x j) (B j)) i) hr)
    choose y hyB hy_lt using hex
    have hy_mem : y ∈ Set.univ.pi B := fun i _ ↦ hyB i
    have hr_pos : 0 < r := bot_le.trans_lt hr
    have h_ed : edist x y < r := by
      rw [edist_pi_def, Finset.sup_lt_iff hr_pos]
      intro i _
      exact hy_lt i
    exact (infEDist_le_edist_of_mem hy_mem).trans_lt h_ed
  · refine iSup_le fun i ↦ le_infEDist.mpr fun y hy ↦ ?_
    refine (infEDist_le_edist_of_mem (hy i (mem_univ i))).trans ?_
    rw [edist_pi_def]
    exact Finset.le_sup (f := fun b ↦ edist (x b) (y b)) (Finset.mem_univ i)

/-- For a point `x` in a product box `Set.univ.pi A` in a finite product of pseudometric spaces
(with the supremum metric), the extended infimum distance from `x` to `frontier (Set.univ.pi A)` is
the infimum of the coordinate frontier distances `infEDist (x i) (frontier (A i))`. -/
theorem infEDist_frontier_univ_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {A : ∀ i, Set (X i)}
    {x : ∀ i, X i} (hx : x ∈ Set.univ.pi A) :
    infEDist x (frontier (Set.univ.pi A)) = ⨅ i : ι, infEDist (x i) (frontier (A i)) := by
  classical
  rw [Topology.frontier_univ_pi_eq, infEDist_iUnion]
  refine iInf_congr fun i ↦ ?_
  let S : Set (∀ j, X j) :=
    {y : ∀ j, X j | y i ∈ frontier (A i) ∧ ∀ j, j ≠ i → y j ∈ closure (A j)}
  change infEDist x S = infEDist (x i) (frontier (A i))
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨yi, hyi_fr, hyi_lt⟩ := infEDist_lt_iff.mp hr
    let y : ∀ j, X j := Function.update x i yi
    have hyS : y ∈ S := by
      refine ⟨by simpa [y] using hyi_fr, fun j hji ↦ ?_⟩
      simpa [y, Function.update_of_ne hji] using subset_closure (hx j (mem_univ j))
    have hr_pos : 0 < r := bot_le.trans_lt hr
    have hed : edist x y < r := by
      rw [edist_pi_def, Finset.sup_lt_iff hr_pos]
      intro j _
      by_cases hji : j = i
      · subst hji; simpa [y] using hyi_lt
      · simp only [y, Function.update_of_ne hji, edist_self, hr_pos]
    exact (infEDist_le_edist_of_mem hyS).trans_lt hed
  · refine le_infEDist.mpr fun y hyS ↦ ?_
    refine (infEDist_le_edist_of_mem hyS.1).trans ?_
    rw [edist_pi_def]
    exact Finset.le_sup (f := fun b ↦ edist (x b) (y b)) (Finset.mem_univ i)

end InfEDistProduct

section IsLengthSpaceFrontier

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsLengthSpace X]

/-- In a length space with finite distances, every nonempty proper subset has nonempty frontier. -/
theorem nonempty_frontier_of_isLengthSpace {A : Set X}
    (hne : A.Nonempty) (hproper : A ≠ Set.univ) :
    (frontier A).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  have hcompl : Aᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦
    hproper (Set.compl_empty_iff.mp h)
  obtain ⟨b, hb⟩ := hcompl
  obtain ⟨γ⟩ := TauCeti.IsLengthSpace.joined_of_edist_ne_top (edist_ne_top a b)
  have hconn : IsPreconnected (Set.range γ) := by
    simpa using isConnected_univ.isPreconnected.image γ γ.continuous.continuousOn
  have h1 : (Set.range γ ∩ A).Nonempty := ⟨a, ⟨0, γ.source⟩, ha⟩
  have h2 : (Set.range γ \ A).Nonempty := ⟨b, ⟨1, γ.target⟩, hb⟩
  exact (hconn.inter_frontier_nonempty h1 h2).mono Set.inter_subset_right

/-- In a length space, the extended infimum distance from any point `a ∈ A` to the frontier
`frontier A` equals the extended infimum distance from `a` to the complement `Aᶜ`. -/
theorem infEDist_frontier_eq_infEDist_compl {A : Set X} {a : X} (ha : a ∈ A) :
    infEDist a (frontier A) = infEDist a Aᶜ := by
  refine le_antisymm ?_ (infEDist_compl_le_infEDist_frontier a A)
  rw [le_infEDist]
  intro b hb
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨s, hs_pos, hs1, hs_lt⟩ := exists_pos_real_btwn_of_lt hr
  have hs_gt : dist a b < s := by
    rw [edist_dist] at hs1
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hs1
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hs_gt
  have hconn : IsPreconnected (γ '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).isPreconnected.image γ hγ.continuousOn
  have hmeetA : ((γ '' Icc 0 1) ∩ A).Nonempty :=
    ⟨a, ⟨0, left_mem_Icc.mpr zero_le_one, hγ.source⟩, ha⟩
  have hmeetAc : ((γ '' Icc 0 1) \ A).Nonempty :=
    ⟨b, ⟨1, right_mem_Icc.mpr zero_le_one, hγ.target⟩, hb⟩
  obtain ⟨c, ⟨t, ht, rfl⟩, hc_fr⟩ := hconn.inter_frontier_nonempty hmeetA hmeetAc
  have hed : edist a (γ t) ≤ eVariationOn γ (Icc 0 1) := by
    rw [← hγ.source]
    exact eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) ht
  exact ((infEDist_le_edist_of_mem hc_fr).trans hed).trans_lt (hlen.trans hs_lt)

/-- In a length space, the extended infimum distance from `x` to the complement of its connected
component `connectedComponentIn A x` equals the extended infimum distance from `x` to `Aᶜ`. -/
theorem infEDist_compl_eq_of_connectedComponentIn (A : Set X) (x : X) :
    infEDist x (connectedComponentIn A x)ᶜ = infEDist x Aᶜ := by
  refine le_antisymm (infEDist_anti (Set.compl_subset_compl.mpr
    (connectedComponentIn_subset A x))) ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨s, hs_pos, hs_gt, hs_lt⟩ := exists_pos_real_btwn_of_lt hr
  -- Step 1: The open ball `ball x s` is contained in `A`.
  have hball_sub : ball x s ⊆ A := by
    intro y hy
    by_contra hyA
    rw [mem_ball, dist_comm, ← ENNReal.ofReal_lt_ofReal_iff hs_pos, ← edist_dist] at hy
    exact (infEDist_le_edist_of_mem hyA).not_gt (hy.trans hs_lt)
  -- Step 2: Every open ball in a length space is path-connected, hence preconnected.
  have hball_conn : IsPreconnected (ball x s) := by
    refine (IsPathConnected.isConnected
      ⟨x, mem_ball_self hs_pos, fun {y} hy ↦ ?_⟩).isPreconnected
    have hdist : dist x y < s := by rwa [mem_ball, dist_comm] at hy
    obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hdist
    refine ⟨{
      toFun := (Icc (0 : ℝ) 1).domRestrict γ
      continuous_toFun := hγ.continuousOn.domRestrict
      source' := hγ.source
      target' := hγ.target
    }, fun t ↦ ?_⟩
    rw [mem_ball, dist_comm]
    change dist x (γ t) < s
    rw [← hγ.source]
    have hed : edist (γ 0) (γ t) < ENNReal.ofReal s :=
      (eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) t.property).trans_lt hlen
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hed
  -- Step 3: `ball x s ⊆ connectedComponentIn A x` forces `ENNReal.ofReal s` below the distance.
  have hcompl_sub : (connectedComponentIn A x)ᶜ ⊆ (ball x s)ᶜ :=
    Set.compl_subset_compl.mpr
      (hball_conn.subset_connectedComponentIn (mem_ball_self hs_pos) hball_sub)
  have hball_le : ENNReal.ofReal s ≤ infEDist x (ball x s)ᶜ := by
    rw [le_infEDist]
    intro y hy
    rw [Set.mem_compl_iff, mem_ball, not_lt, dist_comm] at hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hy
  exact hs_gt.trans_le (hball_le.trans (infEDist_anti hcompl_sub))

/-- In a length space, for any point `x ∈ A`, the extended infimum distance from `x` to
`frontier (connectedComponentIn A x)` equals the extended infimum distance from `x` to
`frontier A`. -/
theorem infEDist_frontier_eq_of_connectedComponentIn {A : Set X} {x : X}
    (hx : x ∈ A) :
    infEDist x (frontier (connectedComponentIn A x)) = infEDist x (frontier A) := by
  rw [infEDist_frontier_eq_infEDist_compl (mem_connectedComponentIn hx),
    infEDist_frontier_eq_infEDist_compl hx,
    infEDist_compl_eq_of_connectedComponentIn A x]

end IsLengthSpaceFrontier

end Metric

/-! ### Normed-Space Diameter Lower Bound -/

namespace NormedSpace

/-- In a nontrivial real normed vector space, for any subset `A` and any point `a`, twice the
extended distance from `a` to `Aᶜ` is at most the extended diameter of `A`. -/
theorem two_mul_infEDist_compl_le_ediam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (A : Set E) (a : E) :
    2 * Metric.infEDist a Aᶜ ≤ Metric.ediam A := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hgoal : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Metric.infEDist a Aᶜ →
      2 * ENNReal.ofReal t ≤ Metric.ediam A := by
    intro t ht0 ht_lt
    have hmem (w : E) (hw : ‖w‖ = t) : a + w ∈ A := by
      by_contra hc
      have hlt : edist a (a + w) < Metric.infEDist a Aᶜ := by
        rwa [edist_dist, dist_self_add_right, hw]
      exact (Metric.infEDist_le_edist_of_mem hc).not_gt hlt
    have htv : ‖t • v‖ = t := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hplus : a + t • v ∈ A := hmem (t • v) htv
    have hminus : a - t • v ∈ A := by
      rw [sub_eq_add_neg]
      exact hmem (-(t • v)) (by rw [norm_neg, htv])
    have hdiam := Metric.edist_le_ediam_of_mem hplus hminus
    have hed : edist (a + t • v) (a - t • v) = 2 * ENNReal.ofReal t := by
      rw [edist_dist, dist_eq_norm, show (a + t • v) - (a - t • v) = (2 * t) • v by module,
        norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two ht0),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact hed ▸ hdiam
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ Metric.infEDist a Aᶜ) with h0 | _
  · simp [← h0]
  · refine le_of_forall_lt fun r hr ↦ ?_
    have hr_half : r / 2 < Metric.infEDist a Aᶜ := by
      rwa [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    obtain ⟨t, ht_pos, ht1, ht2⟩ := exists_pos_real_btwn_of_lt hr_half
    have ht1' : r < 2 * ENNReal.ofReal t := by
      calc
        r = (r / 2) * 2 :=
          (ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
        _ < ENNReal.ofReal t * 2 :=
          ENNReal.mul_lt_mul_left (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top ht1
        _ = 2 * ENNReal.ofReal t := mul_comm _ _
    exact lt_of_lt_of_le ht1' (hgoal t ht_pos.le ht2)

end NormedSpace
