module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Metrizable.Real
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.GDelta.MetrizableSpace
import PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection
import PaperLib.Topology.Maps.Proper
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Separation Axioms and Paracompactness of Compact Orbit Spaces

This module (`PaperLib.Topology.Algebra.OrbitSpaceCompact.Separation`) establishes sharp transfer
theorems for topological separation properties and paracompactness along closed, proper, and open
proper surjections, applies them to orbit quotients `MulAction.orbitRel.Quotient G X` of continuous
actions of compact groups `G` without assuming continuity of group inversion `[ContinuousInv G]`,
characterizes the $T_1$ and $R_0$ axioms on general orbit spaces in terms of closed orbits and
symmetric orbit-closure membership, and records domain-authentic positive and negative witnesses on
$\mathbb{R}$.

## Main declarations

- `PaperLib.IsClosedMap.r0Space`, `PaperLib.IsClosedMap.t1Space`,
  `PaperLib.IsClosedMap.normalSpace`, `PaperLib.IsClosedMap.t4Space`,
  `PaperLib.IsClosedMap.completelyNormalSpace`, `PaperLib.IsClosedMap.t5Space`,
  `PaperLib.IsClosedMap.perfectlyNormalSpace`, `PaperLib.IsClosedMap.t6Space`: transfer of $R_0$,
  $T_1$, normality, $T_4$, complete normality, $T_5$, perfect normality, and $T_6$ along
  continuous closed surjections (`PaperLib.IsClosedMap.t1Space` without continuity).
- `PaperLib.IsProperMap.paracompactSpace_of_isOpenMap` (together with `IsProperMap.regularSpace`
  and `IsProperMap.t3Space` from `PaperLib.Topology.Maps.Proper`): transfer of regularity and
  $T_3$ along proper surjections, and transfer of paracompactness along open proper surjections
  without separation axioms.
- `PaperLib.MulAction.t1Space_orbitRelQuotient_iff`,
  `PaperLib.MulAction.mem_closure_singleton_orbitRelQuotient_iff`,
  `PaperLib.MulAction.r0Space_orbitRelQuotient_iff`: characterizations of $T_1$ and $R_0$ on
  general orbit spaces `MulAction.orbitRel.Quotient G X`.
- `PaperLib.MulAction.isClosed_orbit_of_t1Space`, `PaperLib.MulAction.r0Space_orbitRelQuotient`,
  `PaperLib.MulAction.t1Space_orbitRelQuotient`, `PaperLib.MulAction.t2Space_orbitRelQuotient`,
  `PaperLib.MulAction.regularSpace_orbitRelQuotient`, `PaperLib.MulAction.t3Space_orbitRelQuotient`,
  `PaperLib.MulAction.normalSpace_orbitRelQuotient`, `PaperLib.MulAction.t4Space_orbitRelQuotient`,
  `PaperLib.MulAction.completelyNormalSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t5Space_orbitRelQuotient`,
  `PaperLib.MulAction.perfectlyNormalSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t6Space_orbitRelQuotient`,
  `PaperLib.MulAction.paracompactSpace_orbitRelQuotient`: closed orbits, Hausdorffness, separation
  hierarchy, and paracompactness of `MulAction.orbitRel.Quotient G X` under continuous actions of
  compact groups without `[ContinuousInv G]`.
- `PaperLib.MulAction.t6Space_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.paracompactSpace_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.nontrivial_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_isClosed_orbit_units_real_one`,
  `PaperLib.MulAction.t0Space_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_r0Space_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_t1Space_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_t2Space_orbitRelQuotient_units_real`: domain-authentic positive and
  negative separation witnesses for `ℤˣ` and `ℝˣ` acting on `ℝ`.

## Source correspondence

- `PaperLib.IsClosedMap.normalSpace`,
  `PaperLib.IsClosedMap.completelyNormalSpace`, `PaperLib.IsClosedMap.perfectlyNormalSpace`,
  `IsProperMap.regularSpace` (from `PaperLib.Topology.Maps.Proper`),
  `PaperLib.IsProperMap.paracompactSpace_of_isOpenMap`,
  `PaperLib.MulAction.t2Space_orbitRelQuotient`, `PaperLib.MulAction.t6Space_orbitRelQuotient`,
  `PaperLib.MulAction.paracompactSpace_orbitRelQuotient`
- `PaperLib.IsClosedMap.r0Space`,
  `PaperLib.IsClosedMap.t1Space`, `PaperLib.IsClosedMap.normalSpace`,
  `PaperLib.IsClosedMap.t4Space`, `PaperLib.IsClosedMap.completelyNormalSpace`,
  `PaperLib.IsClosedMap.t5Space`, `PaperLib.IsClosedMap.perfectlyNormalSpace`,
  `PaperLib.IsClosedMap.t6Space`, `IsProperMap.regularSpace` and `IsProperMap.t3Space` (from
  `PaperLib.Topology.Maps.Proper`), `PaperLib.IsProperMap.paracompactSpace_of_isOpenMap`
-
  `PaperLib.MulAction.t1Space_orbitRelQuotient_iff`,
  `PaperLib.MulAction.mem_closure_singleton_orbitRelQuotient_iff`,
  `PaperLib.MulAction.r0Space_orbitRelQuotient_iff`,
  `PaperLib.MulAction.isClosed_orbit_of_t1Space`, `PaperLib.MulAction.r0Space_orbitRelQuotient`,
  `PaperLib.MulAction.t1Space_orbitRelQuotient`, `PaperLib.MulAction.t2Space_orbitRelQuotient`,
  `PaperLib.MulAction.regularSpace_orbitRelQuotient`, `PaperLib.MulAction.t3Space_orbitRelQuotient`,
  `PaperLib.MulAction.normalSpace_orbitRelQuotient`, `PaperLib.MulAction.t4Space_orbitRelQuotient`,
  `PaperLib.MulAction.completelyNormalSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t5Space_orbitRelQuotient`,
  `PaperLib.MulAction.perfectlyNormalSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t6Space_orbitRelQuotient`,
  `PaperLib.MulAction.paracompactSpace_orbitRelQuotient`
-
  `PaperLib.MulAction.t6Space_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.paracompactSpace_orbitRelQuotient_units_int_real`,
  `PaperLib.MulAction.nontrivial_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_isClosed_orbit_units_real_one`,
  `PaperLib.MulAction.t0Space_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_r0Space_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_t1Space_orbitRelQuotient_units_real`,
  `PaperLib.MulAction.not_t2Space_orbitRelQuotient_units_real`
-/

public section

open Filter Function Set Topology
open scoped Pointwise

namespace PaperLib.IsClosedMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- A continuous closed surjection from an $R_0$ space has an $R_0$ codomain. -/
theorem r0Space [R0Space X] (hf : IsClosedMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : R0Space Y where
  specializes_symm.symm y₁ y₂ hy := by
    obtain ⟨x₁, rfl⟩ := hf_surj y₁
    have hy₂ : y₂ ∈ f '' closure ({x₁} : Set X) := by
      have hsub := hf.closure_image_subset {x₁}
      rw [image_singleton] at hsub
      exact hsub (specializes_iff_mem_closure.mp hy)
    obtain ⟨x₂, hx₂, rfl⟩ := hy₂
    exact ((specializes_iff_mem_closure.mpr hx₂).symm).map hf_cont

/-- A closed surjection from a $T_1$ space has a $T_1$ codomain. -/
theorem t1Space [T1Space X] (hf : IsClosedMap f) (hf_surj : Surjective f) : T1Space Y where
  t1 y := by
    obtain ⟨x, rfl⟩ := hf_surj y
    rw [← image_singleton]
    exact hf {x} isClosed_singleton

/-- A continuous closed surjection from a normal space has a normal codomain. -/
theorem normalSpace [NormalSpace X] (hf : IsClosedMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : NormalSpace Y where
  normal s t hs ht hst := separatedNhds_iff_disjoint.mpr <| by
    rw [← disjoint_comap_iff hf_surj, hf.comap_nhdsSet_eq hf_cont, hf.comap_nhdsSet_eq hf_cont]
    exact disjoint_nhdsSet_nhdsSet (hs.preimage hf_cont) (ht.preimage hf_cont) (hst.preimage f)

/-- A continuous closed surjection from a $T_4$ space has a $T_4$ codomain. -/
theorem t4Space [T4Space X] (hf : IsClosedMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : T4Space Y where
  toT1Space := t1Space hf hf_surj
  toNormalSpace := normalSpace hf hf_cont hf_surj

/-- A continuous closed surjection from a completely normal space has a completely normal
codomain. -/
theorem completelyNormalSpace [CompletelyNormalSpace X] (hf : IsClosedMap f)
    (hf_cont : Continuous f) (hf_surj : Surjective f) : CompletelyNormalSpace Y where
  completely_normal s t hst hts := by
    rw [← disjoint_comap_iff hf_surj, hf.comap_nhdsSet_eq hf_cont, hf.comap_nhdsSet_eq hf_cont]
    exact completely_normal
      ((hst.preimage f).mono_left (hf_cont.closure_preimage_subset s))
      ((hts.preimage f).mono_right (hf_cont.closure_preimage_subset t))

/-- A continuous closed surjection from a $T_5$ space has a $T_5$ codomain. -/
theorem t5Space [T5Space X] (hf : IsClosedMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : T5Space Y where
  toT1Space := t1Space hf hf_surj
  toCompletelyNormalSpace := completelyNormalSpace hf hf_cont hf_surj

/-- A continuous closed surjection from a perfectly normal space has a perfectly normal
codomain. -/
theorem perfectlyNormalSpace [PerfectlyNormalSpace X] (hf : IsClosedMap f)
    (hf_cont : Continuous f) (hf_surj : Surjective f) : PerfectlyNormalSpace Y where
  toNormalSpace := normalSpace hf hf_cont hf_surj
  closed_gdelta s hs := by
    obtain ⟨W, hWo, hWs⟩ := (hs.preimage hf_cont).isGδ.eq_iInter_nat
    refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ kernImage f (W n),
      fun n ↦ isClosedMap_iff_kernImage.mp hf (hWo n), ?_⟩
    change s = ⨅ n, kernImage f (W n)
    rw [← Set.preimage_kernImage.u_iInf]
    change s = kernImage f (⋂ n, W n)
    rw [← hWs, kernImage_preimage_eq_iff.mpr (by simp [hf_surj.range_eq])]

/-- A continuous closed surjection from a $T_6$ space has a $T_6$ codomain. -/
theorem t6Space [T6Space X] (hf : IsClosedMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : T6Space Y where
  toT0Space := (t1Space hf hf_surj).t0Space
  toPerfectlyNormalSpace := perfectlyNormalSpace hf hf_cont hf_surj

end PaperLib.IsClosedMap

namespace PaperLib.IsProperMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- An open proper surjection from a paracompact space has a paracompact codomain, without any
separation hypotheses on `X` or `Y`. -/
theorem paracompactSpace_of_isOpenMap [ParacompactSpace X] (hf : IsProperMap f)
    (hf_open : IsOpenMap f) (hf_surj : Surjective f) : ParacompactSpace Y where
  locallyFinite_refinement α s hso hscov := by
    have hcovX : (⋃ a, f ⁻¹' s a) = univ := by
      rw [← preimage_iUnion, hscov, preimage_univ]
    obtain ⟨v, hvo, hvcov, hvlf, hvref⟩ :=
      precise_refinement (fun a ↦ f ⁻¹' s a) (fun a ↦ (hso a).preimage hf.continuous) hcovX
    refine ⟨α, fun a ↦ f '' v a, fun a ↦ hf_open (v a) (hvo a), ?_, ?_,
      fun a ↦ ⟨a, image_subset_iff.mpr (hvref a)⟩⟩
    · rw [← image_iUnion, hvcov, image_univ, hf_surj.range_eq]
    · intro y
      have hK : IsCompact (f ⁻¹' {y}) := hf.isCompact_preimage isCompact_singleton
      have hloc : ∀ x : X, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ {a | (v a ∩ N).Nonempty}.Finite := by
        intro x
        obtain ⟨t, htx, htfin⟩ := hvlf x
        obtain ⟨N, hNt, hNo, hxN⟩ := mem_nhds_iff.mp htx
        exact ⟨N, hNo, hxN, htfin.subset fun a ha ↦ ha.mono (inter_subset_inter_right _ hNt)⟩
      choose N hNo hxN hNfin using hloc
      obtain ⟨T, hTcov⟩ := hK.elim_finite_subcover N hNo fun x _ ↦ mem_iUnion.mpr ⟨x, hxN x⟩
      set M : Set X := ⋃ x ∈ T, N x
      have hMo : IsOpen M := isOpen_biUnion fun x _ ↦ hNo x
      refine ⟨kernImage f M, (isClosedMap_iff_kernImage.mp hf.isClosedMap hMo).mem_nhds
        (singleton_subset_iff.mp (subset_kernImage_iff.mpr hTcov)), ?_⟩
      refine (T.finite_toSet.biUnion fun x _ ↦ hNfin x).subset ?_
      rintro a ⟨z, ⟨w, hwv, rfl⟩, hzM⟩
      have hwM : w ∈ M := subset_kernImage_iff.mp (singleton_subset_iff.mpr hzM) rfl
      obtain ⟨x, hxT, hwx⟩ := mem_iUnion₂.mp hwM
      exact mem_iUnion₂.mpr ⟨x, hxT, ⟨w, hwv, hwx⟩⟩

end PaperLib.IsProperMap

namespace PaperLib.MulAction

open _root_.MulAction

section GeneralOrbitSeparation

variable {G X : Type*} [Group G] [_root_.MulAction G X]

private lemma preimage_quotientMk_singleton (x : X) :
    Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x} = orbit G x := by
  ext y
  simp [Quotient.eq, orbitRel_apply]

variable [TopologicalSpace X]

/-- The orbit quotient `MulAction.orbitRel.Quotient G X` of a group action on a topological space
`X` is a $T_1$ space if and only if every `G`-orbit is closed in `X`. -/
theorem t1Space_orbitRelQuotient_iff :
    T1Space (orbitRel.Quotient G X) ↔ ∀ x : X, IsClosed (orbit G x) := by
  refine ⟨fun _ x ↦ preimage_quotientMk_singleton (G := G) x ▸
      isClosed_singleton.preimage continuous_quotient_mk',
    fun h ↦ ⟨Quotient.ind fun x ↦ ?_⟩⟩
  rw [isClosed_coinduced]
  exact (preimage_quotientMk_singleton (G := G) x).symm ▸ h x

variable [ContinuousConstSMul G X]

/-- When `G` acts on `X` by homeomorphisms, the orbit class of `y` lies in the closure of the
singleton `{[x]}` in `MulAction.orbitRel.Quotient G X` if and only if `y` lies in the closure of
`MulAction.orbit G x` in `X`. -/
theorem mem_closure_singleton_orbitRelQuotient_iff (x y : X) :
    Quotient.mk (orbitRel G X) y ∈ closure {Quotient.mk (orbitRel G X) x} ↔
      y ∈ closure (orbit G x) := by
  rw [← mem_preimage,
    isOpenQuotientMap_quotientMk.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_quotient_mk',
    preimage_quotientMk_singleton]

/-- When `G` acts on `X` by homeomorphisms, the orbit quotient `MulAction.orbitRel.Quotient G X`
is an $R_0$ space if and only if orbit-closure membership `y ∈ closure (MulAction.orbit G x)` is
symmetric on `X`. -/
theorem r0Space_orbitRelQuotient_iff :
    R0Space (orbitRel.Quotient G X) ↔
      ∀ x y : X, y ∈ closure (orbit G x) → x ∈ closure (orbit G y) := by
  rw [r0Space_iff]
  constructor
  · intro h x y hy
    rw [← mem_closure_singleton_orbitRelQuotient_iff] at hy ⊢
    exact specializes_iff_mem_closure.mp (h.symm _ _ (specializes_iff_mem_closure.mpr hy))
  · refine fun h ↦ ⟨Quotient.ind₂ fun x y hxy ↦ ?_⟩
    rw [specializes_iff_mem_closure, mem_closure_singleton_orbitRelQuotient_iff] at hxy ⊢
    exact h x y hxy

end GeneralOrbitSeparation

section CompactGroupOrbitSeparation

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [_root_.MulAction G X] [ContinuousSMul G X]

/-- Under a continuous action of a compact group `G` on a $T_1$ space `X` (without assuming
continuity of inversion on `G`), every orbit `MulAction.orbit G x` is closed in `X`. -/
theorem isClosed_orbit_of_t1Space [T1Space X] (x : X) : IsClosed (orbit G x) := by
  have heq : orbit G x = ⋃ g : G, g • ({x} : Set X) := by
    ext y
    simp [mem_orbit_iff]
  rw [heq]
  exact isClosed_biUnion_smul_of_compactSpace isClosed_singleton

/-- Under a continuous action of a compact group `G` on an $R_0$ space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is an $R_0$ space. -/
theorem r0Space_orbitRelQuotient [R0Space X] : R0Space (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.r0Space isClosedMap_quotientMk_of_compactSpace continuous_quotient_mk'
    Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a $T_1$ space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is a $T_1$ space. -/
theorem t1Space_orbitRelQuotient [T1Space X] : T1Space (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.t1Space isClosedMap_quotientMk_of_compactSpace Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a Hausdorff ($T_2$) space `X`, the action
is proper and the orbit space `MulAction.orbitRel.Quotient G X` is Hausdorff ($T_2$). -/
theorem t2Space_orbitRelQuotient [T2Space X] : T2Space (orbitRel.Quotient G X) :=
  let _ := TauCeti.properSMul_of_compactSpace G X
  t2Space_quotient_mulAction_of_properSMul

/-- Under a continuous action of a compact group `G` on a regular space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is regular. -/
theorem regularSpace_orbitRelQuotient [RegularSpace X] : RegularSpace (orbitRel.Quotient G X) :=
  isProperMap_quotientMk_of_compactSpace.regularSpace Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a $T_3$ space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is a $T_3$ space. -/
theorem t3Space_orbitRelQuotient [T3Space X] : T3Space (orbitRel.Quotient G X) :=
  isProperMap_quotientMk_of_compactSpace.t3Space Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a normal space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is normal. -/
theorem normalSpace_orbitRelQuotient [NormalSpace X] : NormalSpace (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.normalSpace isClosedMap_quotientMk_of_compactSpace continuous_quotient_mk'
    Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a $T_4$ space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is a $T_4$ space. -/
theorem t4Space_orbitRelQuotient [T4Space X] : T4Space (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.t4Space isClosedMap_quotientMk_of_compactSpace continuous_quotient_mk'
    Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a completely normal space `X`, the orbit
space `MulAction.orbitRel.Quotient G X` is completely normal. -/
theorem completelyNormalSpace_orbitRelQuotient [CompletelyNormalSpace X] :
    CompletelyNormalSpace (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.completelyNormalSpace isClosedMap_quotientMk_of_compactSpace
    continuous_quotient_mk' Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a $T_5$ space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is a $T_5$ space. -/
theorem t5Space_orbitRelQuotient [T5Space X] : T5Space (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.t5Space isClosedMap_quotientMk_of_compactSpace continuous_quotient_mk'
    Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a perfectly normal space `X`, the orbit
space `MulAction.orbitRel.Quotient G X` is perfectly normal. -/
theorem perfectlyNormalSpace_orbitRelQuotient [PerfectlyNormalSpace X] :
    PerfectlyNormalSpace (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.perfectlyNormalSpace isClosedMap_quotientMk_of_compactSpace
    continuous_quotient_mk' Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a $T_6$ space `X`, the orbit space
`MulAction.orbitRel.Quotient G X` is a $T_6$ space. -/
theorem t6Space_orbitRelQuotient [T6Space X] : T6Space (orbitRel.Quotient G X) :=
  PaperLib.IsClosedMap.t6Space isClosedMap_quotientMk_of_compactSpace continuous_quotient_mk'
    Quotient.mk_surjective

/-- Under a continuous action of a compact group `G` on a paracompact space `X` (without any
separation hypotheses on `X` or `G`), the orbit space `MulAction.orbitRel.Quotient G X` is
paracompact. -/
theorem paracompactSpace_orbitRelQuotient [ParacompactSpace X] :
    ParacompactSpace (orbitRel.Quotient G X) :=
  PaperLib.IsProperMap.paracompactSpace_of_isOpenMap isProperMap_quotientMk_of_compactSpace
    isOpenMap_quotient_mk'_mul Quotient.mk_surjective

end CompactGroupOrbitSeparation

section SeparationWitnesses

/-- Positive separation witness: the nontrivial orbit space `MulAction.orbitRel.Quotient ℤˣ ℝ` of
the compact sign group `ℤˣ` acting continuously on `ℝ` is a $T_6$ space. -/
theorem t6Space_orbitRelQuotient_units_int_real : T6Space (orbitRel.Quotient ℤˣ ℝ) :=
  t6Space_orbitRelQuotient

/-- Positive paracompactness witness: the nontrivial orbit space `MulAction.orbitRel.Quotient ℤˣ ℝ`
of the compact sign group `ℤˣ` acting continuously on `ℝ` is paracompact. -/
theorem paracompactSpace_orbitRelQuotient_units_int_real :
    ParacompactSpace (orbitRel.Quotient ℤˣ ℝ) :=
  paracompactSpace_orbitRelQuotient

/-- The orbit space `MulAction.orbitRel.Quotient ℝˣ ℝ` of the multiplicative scaling action of `ℝˣ`
on `ℝ` is nontrivial (with distinct zero and nonzero orbits). -/
theorem nontrivial_orbitRelQuotient_units_real : Nontrivial (orbitRel.Quotient ℝˣ ℝ) := by
  refine ⟨Quotient.mk (orbitRel ℝˣ ℝ) 0, Quotient.mk (orbitRel ℝˣ ℝ) 1, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := Quotient.exact h
  simp only [Units.smul_def, smul_eq_mul, mul_one] at hu
  exact u.ne_zero hu

/-- Negative witness: under the noncompact scaling action of `ℝˣ` on `ℝ`, the nonzero orbit
`MulAction.orbit ℝˣ (1 : ℝ) = ℝ \ {0}` is not closed in `ℝ`. -/
theorem not_isClosed_orbit_units_real_one : ¬ IsClosed (orbit ℝˣ (1 : ℝ)) := by
  have horb : orbit ℝˣ (1 : ℝ) = {(0 : ℝ)}ᶜ := by
    ext x
    simp only [mem_orbit_iff, Units.smul_def, smul_eq_mul, mul_one, mem_compl_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
  rw [horb, isClosed_compl_iff]
  intro hop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop 0 (mem_singleton 0)
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hzero : ε / 2 = 0 := mem_singleton_iff.mp (hball hmem)
  linarith

private lemma mk_mem_compl_mk_zero_units_real_iff (z : ℝ) :
    Quotient.mk (orbitRel ℝˣ ℝ) z ∈
      ({Quotient.mk (orbitRel ℝˣ ℝ) (0 : ℝ)}ᶜ : Set (orbitRel.Quotient ℝˣ ℝ)) ↔ z ≠ 0 := by
  simp only [mem_compl_iff, mem_singleton_iff, Quotient.eq, orbitRel_apply, mem_orbit_iff,
    Units.smul_def, smul_eq_mul, mul_zero]
  exact not_congr ⟨fun ⟨_, hu⟩ ↦ hu.symm, fun hz ↦ ⟨1, hz.symm⟩⟩

private lemma isOpen_compl_singleton_mk_zero_units_real :
    IsOpen ({Quotient.mk (orbitRel ℝˣ ℝ) (0 : ℝ)}ᶜ : Set (orbitRel.Quotient ℝˣ ℝ)) := by
  rw [← isOpenQuotientMap_quotientMk.isQuotientMap.isOpen_preimage]
  have hpre : Quotient.mk (orbitRel ℝˣ ℝ) ⁻¹'
      ({Quotient.mk (orbitRel ℝˣ ℝ) (0 : ℝ)}ᶜ) = {(0 : ℝ)}ᶜ := by
    ext z
    exact mk_mem_compl_mk_zero_units_real_iff z
  rw [hpre]
  exact isOpen_compl_singleton

/-- Although `ℝˣ` is noncompact, the two-point Sierpiński orbit space
`MulAction.orbitRel.Quotient ℝˣ ℝ` is a $T_0$ space. -/
theorem t0Space_orbitRelQuotient_units_real : T0Space (orbitRel.Quotient ℝˣ ℝ) := by
  refine ⟨Quotient.ind₂ fun x y hxy ↦ ?_⟩
  have hiff : x ≠ 0 ↔ y ≠ 0 := by
    rw [← mk_mem_compl_mk_zero_units_real_iff x, ← mk_mem_compl_mk_zero_units_real_iff y]
    exact hxy.mem_open_iff isOpen_compl_singleton_mk_zero_units_real
  by_cases hx : x = 0
  · have hy : y = 0 := not_ne_iff.mp (mt hiff.mpr (not_not.mpr hx))
    rw [hx, hy]
  · have hy : y ≠ 0 := hiff.mp hx
    exact Quotient.sound ⟨Units.mk0 x hx * (Units.mk0 y hy)⁻¹, by simp [Units.smul_def, hy]⟩

/-- Negative separation witness: for the noncompact group `ℝˣ` acting by homeomorphisms on the
$T_6$ paracompact space `ℝ`, the orbit space `MulAction.orbitRel.Quotient ℝˣ ℝ` is not $T_1$. -/
theorem not_t1Space_orbitRelQuotient_units_real : ¬ T1Space (orbitRel.Quotient ℝˣ ℝ) :=
  fun h ↦ not_isClosed_orbit_units_real_one (t1Space_orbitRelQuotient_iff.mp h 1)

/-- Negative separation witness: for the noncompact group `ℝˣ` acting by homeomorphisms on the
$T_6$ paracompact space `ℝ`, the orbit space `MulAction.orbitRel.Quotient ℝˣ ℝ` is not $R_0$. -/
theorem not_r0Space_orbitRelQuotient_units_real : ¬ R0Space (orbitRel.Quotient ℝˣ ℝ) := by
  intro _
  have := t0Space_orbitRelQuotient_units_real
  exact not_t1Space_orbitRelQuotient_units_real inferInstance

/-- Negative separation witness: for the noncompact group `ℝˣ` acting by homeomorphisms on the
$T_6$ paracompact space `ℝ`, the orbit space `MulAction.orbitRel.Quotient ℝˣ ℝ` is not Hausdorff
($T_2$). -/
theorem not_t2Space_orbitRelQuotient_units_real : ¬ T2Space (orbitRel.Quotient ℝˣ ℝ) :=
  fun _ ↦ not_t1Space_orbitRelQuotient_units_real inferInstance

end SeparationWitnesses

end PaperLib.MulAction
