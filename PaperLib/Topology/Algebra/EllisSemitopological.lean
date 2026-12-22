/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.Algebra.Group.Basic
import PaperLib.Topology.Algebra.LawsonJointContinuity

/-!
# Ellis's Theorem on Compact Hausdorff Semitopological Groups

This module proves **Numakura's theorem** for compact Hausdorff paratopological groups and
exposes compact-metric and compact Hausdorff specializations of **Namioka's** and **Ellis's**
theorems factored through `PaperLib.Topology.Algebra.LawsonJointContinuity`.

## Main results

- `ContinuousInv.of_compactSpace_t2_continuousMul`,
  `IsTopologicalGroup.of_compactSpace_t2_continuousMul`: every compact Hausdorff paratopological
  group is a topological group (Numakura's theorem via compactness of `{(x, y) | x * y = 1}`).
- `TopologicalSpace.exists_jointContinuousAt_of_separatelyContinuous_metric`: every separately
  continuous real-valued function on a product of nonempty compact metric spaces admits a point of
  joint continuity.
- `IsTopologicalGroup.of_compactSpace_metricSpace_separatelyContinuousMul`: every compact metric
  semitopological group is a topological group.
- `IsTopologicalGroup.of_compactSpace_t2_separatelyContinuousMul`: **Ellis's theorem**, proving
  that every compact Hausdorff semitopological group is a topological group.

## References

- [R. Ellis, *Locally compact transformation groups*][ellis1957], *Duke Math. J.* **24** (1957),
  119–125, doi:10.1215/S0012-7094-57-02417-1.
- [I. Namioka, *Separate continuity and joint continuity*][namioka1974], *Pacific J. Math.* **51**
  (1974), 515–531, doi:10.2140/pjm.1974.51.515.
- [A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*][at2008]
  (2008), Atlantis Studies in Mathematics, doi:10.2991/978-94-91216-35-0.
- [J. F. Berglund, H. D. Junghenn, and P. Milnes, *Compact Right Topological Semigroups and
  Generalizations of Almost Periodicity*][bjm1978] (1978), Lecture Notes in Mathematics 663,
  Springer, doi:10.1007/BFb0061381.
* Evgenii Reznichenko, *Almost paratopological groups*, arXiv:2306.06241 (2023) (source licensed
  under CC BY 4.0).

## Tags

semitopological group, paratopological group, topological group, Ellis's theorem, joint continuity
-/

public section

open Filter Set Topology

/-! ### Compact Hausdorff paratopological groups are topological groups -/

/-- Every compact Hausdorff group with jointly continuous multiplication has continuous
inversion. -/
theorem ContinuousInv.of_compactSpace_t2_continuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [ContinuousMul G] : ContinuousInv G := by
  let S : Set (G × G) := {p | p.1 * p.2 = 1}
  have hSclosed : IsClosed S := isClosed_eq continuous_mul continuous_const
  have hScomp : IsCompact S := hSclosed.isCompact
  have _ : CompactSpace S := isCompact_iff_compactSpace.1 hScomp
  let π : S ≃ G :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, x⁻¹), mul_inv_cancel x⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl
        (mul_left_cancel (p.property.trans (mul_inv_cancel p.val.1).symm)).symm)
      right_inv := fun _ ↦ rfl }
  have hπcont : Continuous π := continuous_fst.comp continuous_subtypeVal
  let e : S ≃ₜ G := hπcont.homeoOfEquivCompactToT2
  have hinv_eq : (fun x : G ↦ x⁻¹) = Prod.snd ∘ Subtype.val ∘ e.symm := by
    ext x
    have hprod : (e.symm x).val.1 * (e.symm x).val.2 = 1 := (e.symm x).property
    have hfst : π (e.symm x) = x := e.apply_symm_apply x
    change (e.symm x).val.1 = x at hfst
    rw [hfst] at hprod
    exact mul_left_cancel ((mul_inv_cancel x).trans hprod.symm)
  refine ⟨?_⟩
  rw [hinv_eq]
  exact continuous_snd.comp (continuous_subtypeVal.comp e.symm.continuous)

/-- Every compact Hausdorff paratopological group is a topological group. -/
theorem IsTopologicalGroup.of_compactSpace_t2_continuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G] : IsTopologicalGroup G :=
  have _ : ContinuousInv G := ContinuousInv.of_compactSpace_t2_continuousMul G
  { continuous_mul := continuous_mul
    continuous_inv := continuous_inv }

/-! ### Joint continuity on compact metric spaces and Ellis's theorem -/

/-- Every separately continuous real-valued function on a product of nonempty compact metric
spaces admits a point of joint continuity. -/
theorem TopologicalSpace.exists_jointContinuousAt_of_separatelyContinuous_metric {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (f : X → Y → ℝ) (hfX : ∀ y, Continuous (fun x ↦ f x y)) (hfY : ∀ x, Continuous (f x)) :
    ∃ p : X × Y, ContinuousAt (Function.uncurry f) p := by
  obtain ⟨x, hx⟩ := (TopologicalSpace.dense_setOf_forall_continuousAt_prod hfX hfY).nonempty
  exact ⟨(x, Classical.arbitrary Y), hx (Classical.arbitrary Y)⟩

/-- Every compact metric semitopological group is a topological group. -/
theorem IsTopologicalGroup.of_compactSpace_metricSpace_separatelyContinuousMul (M : Type*)
    [Group M] [MetricSpace M] [CompactSpace M] [SeparatelyContinuousMul M] :
    IsTopologicalGroup M :=
  IsTopologicalGroup.of_compactSpace_t2Space_separatelyContinuousMul M

/-- **Ellis's theorem** (Ellis, *Duke Math. J.* 24, 1957, Theorem 2): every compact Hausdorff
semitopological group is a topological group. -/
theorem IsTopologicalGroup.of_compactSpace_t2_separatelyContinuousMul (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G :=
  IsTopologicalGroup.of_compactSpace_t2Space_separatelyContinuousMul G

end
