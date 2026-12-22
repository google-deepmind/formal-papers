/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid

/-!
# Open, Clopen, and Invariant Subgroupoids of Étale Groupoids

This module develops the topological and étale groupoid theory of subgroupoids
`H : CategoryTheory.Subgroupoid G` and invariant object subsets `U : Set G`:

1. **Arrow sets and open/clopen subgroupoids**: `CategoryTheory.Subgroupoid.arrowSet` realizes
   the arrows of `H` inside `Quiver.Total G`, with `IsOpenSubgroupoid` and `IsClopenSubgroupoid`
   and full closure under `gunit`, `ginv`, `gmul`, and `Subgroupoid.discrete`.
2. **Induced subgroupoid topologies and étale structure**: `scoped` subspace topology and
   `TauCeti.IsTopologicalGroupoid` instances on `Quiver.Total H.objs`, together with
   `IsOpenSubgroupoid.isEtaleGroupoid` and local-compactness inheritance.
3. **Invariant object sets and restrictions**: `IsInvariant`, `IsInvariant.compl`,
   `IsInvariant.mem_left_iff_mem_right`, and `invariantSubgroupoid` (`G_U`), establishing
   openness/closedness of `(invariantSubgroupoid U hU).arrowSet` and `IsEtaleGroupoid` for
   arbitrary (even closed) invariant subsets.
4. **Non-vacuity**: concrete checks on `ActionCategory (Multiplicative ℤ) Bool` exhibiting both
   non-invariant singletons under the parity-flip action and complementary nontrivial clopen
   invariant subgroupoids under the trivial action.

## Main declarations

* `CategoryTheory.Subgroupoid.arrowSet`,
  `CategoryTheory.Subgroupoid.arrowSet_def`,
  `CategoryTheory.Subgroupoid.mem_arrowSet_iff`,
  `CategoryTheory.Subgroupoid.gunit_mem_arrowSet_iff`,
  `CategoryTheory.Subgroupoid.ginv_mem_arrowSet_iff`,
  `CategoryTheory.Subgroupoid.gmul_mem_arrowSet`,
  `CategoryTheory.Subgroupoid.range_mapTotal_hom`,
  `CategoryTheory.Subgroupoid.arrowSet_discrete`.
* `CStarAlgebra.EtaleGroupoid.IsOpenSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.IsClopenSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.instTopologicalSpaceTotalSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.instIsTopologicalGroupoidSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.IsOpenSubgroupoid.isEtaleGroupoid`,
  `CStarAlgebra.EtaleGroupoid.isClopenSubgroupoid_discrete`.
* `CStarAlgebra.EtaleGroupoid.IsInvariant`,
  `CStarAlgebra.EtaleGroupoid.IsInvariant.compl`,
  `CStarAlgebra.EtaleGroupoid.IsInvariant.mem_left_iff_mem_right`,
  `CStarAlgebra.EtaleGroupoid.invariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.isOpenSubgroupoid_invariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.isClosed_arrowSet_invariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.isClopenSubgroupoid_invariantSubgroupoid`,
  `CStarAlgebra.EtaleGroupoid.isEtaleGroupoid_invariantSubgroupoid`.

## References

* Adam H. Fuller, Pradyut Karmakar, *Fourier coefficients and rapid decay in reduced groupoid
  C*-algebras*, arXiv:2412.05410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Set Topology

namespace CategoryTheory.Subgroupoid

open CStarAlgebra.EtaleGroupoid

section ArrowSet

variable {G : Type*} [Groupoid G]

/-- The set of total arrows belonging to a subgroupoid `H : Subgroupoid G`. -/
def arrowSet (H : Subgroupoid G) : Set (Quiver.Total G) :=
  {γ | γ.hom ∈ H.arrows γ.left γ.right}

/-- Definitional formula for `Subgroupoid.arrowSet`. -/
theorem arrowSet_def (H : Subgroupoid G) :
    H.arrowSet = {γ | γ.hom ∈ H.arrows γ.left γ.right} := rfl

/-- Membership characterization for `Subgroupoid.arrowSet`. -/
@[simp, grind =] theorem mem_arrowSet_iff {H : Subgroupoid G} {γ : Quiver.Total G} :
    γ ∈ H.arrowSet ↔ γ.hom ∈ H.arrows γ.left γ.right := Iff.rfl

/-- Unit membership in `Subgroupoid.arrowSet`. -/
theorem gunit_mem_arrowSet_iff {H : Subgroupoid G} {x : G} :
    gunit x ∈ H.arrowSet ↔ x ∈ H.objs := by
  rw [mem_arrowSet_iff, gunit_def]
  exact ⟨fun hx ↦ ⟨𝟙 x, hx⟩, fun hx ↦ H.id_mem_of_nonempty_isotropy x hx⟩

/-- Inversion preserves membership in `Subgroupoid.arrowSet`. -/
theorem ginv_mem_arrowSet_iff {H : Subgroupoid G} {γ : Quiver.Total G} :
    ginv γ ∈ H.arrowSet ↔ γ ∈ H.arrowSet := by
  simp only [mem_arrowSet_iff, ginv_left, ginv_right, ginv_hom, ← Groupoid.inv_eq_inv]
  exact H.inv_mem_iff γ.hom

/-- The total arrow set of a subgroupoid is closed under geometric multiplication. -/
theorem gmul_mem_arrowSet {H : Subgroupoid G} {α β : Quiver.Total G}
    (hα : α ∈ H.arrowSet) (hβ : β ∈ H.arrowSet) (h : α.left = β.right) :
    gmul α β h ∈ H.arrowSet := by
  obtain ⟨x, y, g⟩ := β; obtain ⟨y', z, f⟩ := α; dsimp only at h; subst h
  simpa [gmul_mk] using H.mul hβ hα

/-- The range of `H.hom.toPrefunctor.mapTotal` is `H.arrowSet`. -/
theorem range_mapTotal_hom (H : Subgroupoid G) :
    Set.range H.hom.toPrefunctor.mapTotal = H.arrowSet := by
  ext ⟨x, y, f⟩
  refine ⟨?_, fun hf ↦ ⟨⟨⟨x, H.mem_objs_of_src hf⟩, ⟨y, H.mem_objs_of_tgt hf⟩, ⟨f, hf⟩⟩, rfl⟩⟩
  rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, g⟩, h⟩
  simp only [Prefunctor.mapTotal_mk, hom, Quiver.Total.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h; obtain rfl := eq_of_heq h; exact g.property

/-- The total arrow set of `Subgroupoid.discrete` is `unitSpace G`. -/
@[simp] theorem arrowSet_discrete :
    (Subgroupoid.discrete : Subgroupoid G).arrowSet = unitSpace G := by
  ext ⟨x, y, f⟩
  simp only [mem_arrowSet_iff, discrete, Set.mem_ofPred_eq, mem_unitSpace_iff]
  constructor
  · intro h; obtain ⟨rfl, rfl⟩ := (mem_discrete_iff f).mp h; exact ⟨x, (gunit_def x).symm⟩
  · rintro ⟨z, hz⟩
    rw [gunit_def] at hz
    obtain ⟨rfl, rfl, h⟩ := Quiver.Total.mk.inj hz
    rw [eq_of_heq h.symm]; constructor

end ArrowSet

end CategoryTheory.Subgroupoid

namespace CStarAlgebra.EtaleGroupoid

section Subgroupoids

variable {G : Type*} [Groupoid G]

section Topology

variable [TopologicalSpace (Quiver.Total G)]

/-- Equip `Quiver.Total H.objs` with the subspace topology induced from `Quiver.Total G`. -/
scoped instance instTopologicalSpaceTotalSubgroupoid (H : CategoryTheory.Subgroupoid G) :
    TopologicalSpace (Quiver.Total H.objs) :=
  TopologicalSpace.induced H.hom.toPrefunctor.mapTotal inferInstance

/-- The inclusion `H.hom.toPrefunctor.mapTotal : Quiver.Total H.objs → Quiver.Total G` is an
embedding. -/
theorem isEmbedding_mapTotal_subgroupoid (H : CategoryTheory.Subgroupoid G) :
    IsEmbedding H.hom.toPrefunctor.mapTotal := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨f, hf⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨f', hf'⟩⟩ h
  simp only [Prefunctor.mapTotal_mk, CategoryTheory.Subgroupoid.hom, Quiver.Total.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h; obtain rfl := eq_of_heq h; rfl

/-- Total arrows of a subgroupoid of a Hausdorff topological groupoid are Hausdorff. -/
scoped instance instT2SpaceTotalSubgroupoid [T2Space (Quiver.Total G)]
    (H : CategoryTheory.Subgroupoid G) : T2Space (Quiver.Total H.objs) :=
  (isEmbedding_mapTotal_subgroupoid H).t2Space

/-- Total arrows of a subgroupoid of a second-countable topological groupoid are second
countable. -/
scoped instance instSecondCountableTopologyTotalSubgroupoid
    [SecondCountableTopology (Quiver.Total G)] (H : CategoryTheory.Subgroupoid G) :
    SecondCountableTopology (Quiver.Total H.objs) :=
  (isEmbedding_mapTotal_subgroupoid H).isInducing.secondCountableTopology

/-- The canonical homeomorphism between `Quiver.Total H.objs` and `H.arrowSet`. -/
noncomputable def subgroupoidTotalHomeomorph (H : CategoryTheory.Subgroupoid G) :
    Quiver.Total H.objs ≃ₜ H.arrowSet :=
  (isEmbedding_mapTotal_subgroupoid H).toHomeomorph.trans
    (Homeomorph.setCongr H.range_mapTotal_hom)

/-- Forward application of `subgroupoidTotalHomeomorph`. -/
@[simp] theorem subgroupoidTotalHomeomorph_apply (H : CategoryTheory.Subgroupoid G)
    (γ : Quiver.Total H.objs) :
    (subgroupoidTotalHomeomorph H γ).val = H.hom.toPrefunctor.mapTotal γ := rfl

/-- A subgroupoid `H` is **open** if `H.arrowSet` is open in `Quiver.Total G`. -/
def IsOpenSubgroupoid (H : CategoryTheory.Subgroupoid G) : Prop := IsOpen H.arrowSet

/-- Definitional formula for `IsOpenSubgroupoid`. -/
theorem isOpenSubgroupoid_def (H : CategoryTheory.Subgroupoid G) :
    IsOpenSubgroupoid H ↔ IsOpen H.arrowSet := Iff.rfl

/-- Characterization of `IsOpenSubgroupoid`. -/
@[simp, grind =] theorem isOpenSubgroupoid_iff (H : CategoryTheory.Subgroupoid G) :
    IsOpenSubgroupoid H ↔ IsOpen H.arrowSet := Iff.rfl

/-- The arrow set of an open subgroupoid is open. -/
theorem IsOpenSubgroupoid.isOpen_arrowSet {H : CategoryTheory.Subgroupoid G}
    (hH : IsOpenSubgroupoid H) : IsOpen H.arrowSet := hH

/-- A subgroupoid `H` is **clopen** if `H.arrowSet` is clopen in `Quiver.Total G`. -/
def IsClopenSubgroupoid (H : CategoryTheory.Subgroupoid G) : Prop := IsClopen H.arrowSet

/-- Definitional formula for `IsClopenSubgroupoid`. -/
theorem isClopenSubgroupoid_def (H : CategoryTheory.Subgroupoid G) :
    IsClopenSubgroupoid H ↔ IsClopen H.arrowSet := Iff.rfl

/-- Characterization of `IsClopenSubgroupoid`. -/
@[simp, grind =] theorem isClopenSubgroupoid_iff (H : CategoryTheory.Subgroupoid G) :
    IsClopenSubgroupoid H ↔ IsClopen H.arrowSet := Iff.rfl

/-- Every clopen subgroupoid is open. -/
theorem IsClopenSubgroupoid.isOpenSubgroupoid {H : CategoryTheory.Subgroupoid G}
    (hH : IsClopenSubgroupoid H) : IsOpenSubgroupoid H := hH.isOpen

/-- The arrow set of a clopen subgroupoid is closed. -/
theorem IsClopenSubgroupoid.isClosed_arrowSet {H : CategoryTheory.Subgroupoid G}
    (hH : IsClopenSubgroupoid H) : IsClosed H.arrowSet := hH.isClosed

/-- If `H` is open, `H.hom.toPrefunctor.mapTotal` is an open embedding. -/
theorem IsOpenSubgroupoid.isOpenEmbedding_mapTotal {H : CategoryTheory.Subgroupoid G}
    (hH : IsOpenSubgroupoid H) : IsOpenEmbedding H.hom.toPrefunctor.mapTotal :=
  ⟨isEmbedding_mapTotal_subgroupoid H, H.range_mapTotal_hom ▸ hH.isOpen_arrowSet⟩

/-- If `H.arrowSet` is closed, `H.hom.toPrefunctor.mapTotal` is a closed embedding. -/
theorem isClosedEmbedding_mapTotal_subgroupoid {H : CategoryTheory.Subgroupoid G}
    (hH : IsClosed H.arrowSet) : IsClosedEmbedding H.hom.toPrefunctor.mapTotal :=
  ⟨isEmbedding_mapTotal_subgroupoid H, H.range_mapTotal_hom ▸ hH⟩

/-- An open subgroupoid of a locally compact groupoid has locally compact arrow space. -/
theorem IsOpenSubgroupoid.locallyCompactSpace_total [LocallyCompactSpace (Quiver.Total G)]
    {H : CategoryTheory.Subgroupoid G} (hH : IsOpenSubgroupoid H) :
    LocallyCompactSpace (Quiver.Total H.objs) := hH.isOpenEmbedding_mapTotal.locallyCompactSpace

/-- A closed subgroupoid of a locally compact groupoid has locally compact arrow space. -/
theorem locallyCompactSpace_total_subgroupoid_of_isClosed [LocallyCompactSpace (Quiver.Total G)]
    {H : CategoryTheory.Subgroupoid G} (hH : IsClosed H.arrowSet) :
    LocallyCompactSpace (Quiver.Total H.objs) :=
  (isClosedEmbedding_mapTotal_subgroupoid hH).locallyCompactSpace

/-- A closed subgroupoid of a $\sigma$-compact groupoid has $\sigma$-compact arrow space. -/
theorem sigmaCompactSpace_total_subgroupoid_of_isClosed [SigmaCompactSpace (Quiver.Total G)]
    {H : CategoryTheory.Subgroupoid G} (hH : IsClosed H.arrowSet) :
    SigmaCompactSpace (Quiver.Total H.objs) :=
  (isClosedEmbedding_mapTotal_subgroupoid hH).sigmaCompactSpace

variable [TopologicalSpace G] [TauCeti.IsTopologicalGroupoid G]

/-- Any subgroupoid of a topological groupoid is a topological groupoid on `H.objs`. -/
scoped instance instIsTopologicalGroupoidSubgroupoid (H : CategoryTheory.Subgroupoid G) :
    TauCeti.IsTopologicalGroupoid H.objs where
  continuous_source := IsEmbedding.subtypeVal.continuous_iff.mpr
    (continuous_source.comp (isEmbedding_mapTotal_subgroupoid H).continuous)
  continuous_target := IsEmbedding.subtypeVal.continuous_iff.mpr
    (continuous_target.comp (isEmbedding_mapTotal_subgroupoid H).continuous)
  continuous_unit := (isEmbedding_mapTotal_subgroupoid H).continuous_iff.mpr
    (continuous_gunit.comp continuous_subtypeVal)
  continuous_inverse := by
    refine (isEmbedding_mapTotal_subgroupoid H).continuous_iff.mpr ?_
    convert continuous_ginv.comp (isEmbedding_mapTotal_subgroupoid H).continuous using 1
    funext γ
    exact Quiver.Total.ext rfl rfl (heq_of_eq (CategoryTheory.Subgroupoid.coe_inv_coe' H γ.hom))
  continuous_comp := by
    refine (isEmbedding_mapTotal_subgroupoid H).continuous_iff.mpr ?_
    let lift : {p : Quiver.Total H.objs × Quiver.Total H.objs // p.1.right = p.2.left} →
        {p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left} :=
      fun p ↦ ⟨(H.hom.toPrefunctor.mapTotal p.val.1, H.hom.toPrefunctor.mapTotal p.val.2),
        congrArg Subtype.val p.property⟩
    have hι : Continuous H.hom.toPrefunctor.mapTotal :=
      (isEmbedding_mapTotal_subgroupoid H).continuous
    have hlift : Continuous lift := ((hι.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (hι.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
    have hcomm : H.hom.toPrefunctor.mapTotal ∘
        (fun p : {p : Quiver.Total H.objs × Quiver.Total H.objs // p.1.right = p.2.left} ↦
          p.val.1.comp p.val.2 p.property) =
        (fun p : {p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left} ↦
          p.val.1.comp p.val.2 p.property) ∘ lift := by
      funext ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩
      dsimp only at h; subst h
      have h1 : (⟨x, y, f⟩ : Quiver.Total H.objs).comp ⟨y, z, g⟩ rfl = ⟨x, z, f ≫ g⟩ := by
        simp [Quiver.Total.comp_def]
      have h2 : (⟨x.val, y.val, f.val⟩ : Quiver.Total G).comp ⟨y.val, z.val, g.val⟩ rfl =
          ⟨x.val, z.val, f.val ≫ g.val⟩ := by
        simp [Quiver.Total.comp_def]
      exact (congrArg H.hom.toPrefunctor.mapTotal h1).trans h2.symm
    rw [hcomm]
    exact TauCeti.IsTopologicalGroupoid.continuous_comp.comp hlift

/-- If `H` is an open subgroupoid, then `H.objs` is open in `G`. -/
theorem IsOpenSubgroupoid.isOpen_objs {H : CategoryTheory.Subgroupoid G}
    (hH : IsOpenSubgroupoid H) : IsOpen H.objs :=
  (Set.ext fun _ ↦ H.gunit_mem_arrowSet_iff.symm : H.objs = gunit ⁻¹' H.arrowSet) ▸
    hH.isOpen_arrowSet.preimage continuous_gunit

/-- If `H.arrowSet` is closed in `Quiver.Total G`, then `H.objs` is closed in `G`. -/
theorem isClosed_objs_of_isClosed_arrowSet {H : CategoryTheory.Subgroupoid G}
    (hH : IsClosed H.arrowSet) : IsClosed H.objs :=
  (Set.ext fun _ ↦ H.gunit_mem_arrowSet_iff.symm : H.objs = gunit ⁻¹' H.arrowSet) ▸
    hH.preimage continuous_gunit

/-- If `H` is a clopen subgroupoid, then `H.objs` is clopen in `G`. -/
theorem IsClopenSubgroupoid.isClopen_objs {H : CategoryTheory.Subgroupoid G}
    (hH : IsClopenSubgroupoid H) : IsClopen H.objs :=
  ⟨isClosed_objs_of_isClosed_arrowSet hH.isClosed_arrowSet, hH.isOpenSubgroupoid.isOpen_objs⟩

end Topology

section EtaleSubgroupoid

variable [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]

/-- An open subgroupoid of an étale groupoid is itself an étale groupoid. -/
theorem IsOpenSubgroupoid.isEtaleGroupoid {H : CategoryTheory.Subgroupoid G}
    (hH : IsOpenSubgroupoid H) : IsEtaleGroupoid H.objs where
  isLocalHomeomorph_source := by
    have hcomp : (Subtype.val ∘ Quiver.Total.left : Quiver.Total H.objs → G) =
        Quiver.Total.left ∘ H.hom.toPrefunctor.mapTotal := rfl
    have hloc : IsLocalHomeomorph (Subtype.val ∘ Quiver.Total.left :
        Quiver.Total H.objs → G) := by
      rw [hcomp]
      exact IsEtaleGroupoid.isLocalHomeomorph_source.comp
        hH.isOpenEmbedding_mapTotal.isLocalHomeomorph
    exact hloc.of_comp hH.isOpen_objs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      continuous_source

/-- In a Hausdorff étale groupoid, the discrete subgroupoid of identity arrows is clopen. -/
theorem isClopenSubgroupoid_discrete [T2Space (Quiver.Total G)] :
    IsClopenSubgroupoid (CategoryTheory.Subgroupoid.discrete : CategoryTheory.Subgroupoid G) := by
  rw [isClopenSubgroupoid_iff, CategoryTheory.Subgroupoid.arrowSet_discrete]
  exact isClopen_unitSpace

end EtaleSubgroupoid

end Subgroupoids

section Invariant

variable (G : Type*) [Category G]

/-- An object subset `U : Set G` is **invariant** if every arrow whose target lies in `U`
also has its source in `U`. -/
def IsInvariant (U : Set G) : Prop := ∀ γ : Quiver.Total G, γ.right ∈ U → γ.left ∈ U

/-- Definitional formula for `IsInvariant`. -/
theorem isInvariant_def (U : Set G) :
    IsInvariant G U ↔ ∀ γ : Quiver.Total G, γ.right ∈ U → γ.left ∈ U := Iff.rfl

variable {G}

/-- An arrow with target in an invariant set `U` has source in `U`. -/
theorem IsInvariant.mem_left_of_mem_right {U : Set G} (hU : IsInvariant G U)
    {γ : Quiver.Total G} (hγ : γ.right ∈ U) : γ.left ∈ U := hU γ hγ

section GroupoidInvariant

variable [IsGroupoid G]

/-- In a groupoid, `U` is invariant iff source and target membership coincide on every arrow. -/
theorem isInvariant_iff (U : Set G) :
    IsInvariant G U ↔ ∀ γ : Quiver.Total G, γ.left ∈ U ↔ γ.right ∈ U :=
  ⟨fun hU γ ↦ ⟨fun hl ↦ hU (ginv γ) hl, fun hr ↦ hU γ hr⟩, fun h γ hr ↦ (h γ).mpr hr⟩

/-- In a groupoid, an arrow starting in an invariant set also ends in it. -/
theorem IsInvariant.mem_right_of_mem_left {U : Set G} (hU : IsInvariant G U)
    {γ : Quiver.Total G} (hγ : γ.left ∈ U) : γ.right ∈ U := hU (ginv γ) hγ

/-- In a groupoid, source and target of an arrow lie in an invariant set `U` simultaneously. -/
theorem IsInvariant.mem_left_iff_mem_right {U : Set G} (hU : IsInvariant G U)
    (γ : Quiver.Total G) : γ.left ∈ U ↔ γ.right ∈ U :=
  ⟨hU.mem_right_of_mem_left, hU.mem_left_of_mem_right⟩

/-- The complement of an invariant subset of a groupoid is invariant. -/
theorem IsInvariant.compl {U : Set G} (hU : IsInvariant G U) : IsInvariant G Uᶜ :=
  fun _ hr hl ↦ hr (hU.mem_right_of_mem_left hl)

/-- An invariant subset of a groupoid is closed under isomorphisms as an `ObjectProperty`. -/
theorem IsInvariant.isClosedUnderIsomorphisms {U : Set G} (hU : IsInvariant G U) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun x : G ↦ x ∈ U) :=
  ⟨fun {X Y} e hX ↦ hU.mem_right_of_mem_left (γ := ⟨X, Y, e.hom⟩) hX⟩

end GroupoidInvariant

section InvariantSubgroupoid

variable {G : Type*} [Groupoid G]

/-- The subgroupoid `G_U` obtained by restricting a groupoid `G` to an invariant subset
`U : Set G`, with arrows `{f : c ⟶ d | c ∈ U}`. -/
def invariantSubgroupoid (U : Set G) (hU : IsInvariant G U) : CategoryTheory.Subgroupoid G where
  arrows c _ := {_f | c ∈ U}
  inv {_ d p} hc := hU ⟨d, _, CategoryTheory.Groupoid.inv p⟩ hc
  mul {_ _ _ _} hc _ _ := hc

/-- Membership in the hom-sets of `invariantSubgroupoid`. -/
@[simp, grind =] theorem mem_invariantSubgroupoid_arrows_iff {U : Set G} (hU : IsInvariant G U)
    {c d : G} {f : c ⟶ d} : f ∈ (invariantSubgroupoid U hU).arrows c d ↔ c ∈ U := Iff.rfl

/-- Membership in `(invariantSubgroupoid U hU).arrowSet`. -/
@[grind =] theorem mem_arrowSet_invariantSubgroupoid_iff {U : Set G} (hU : IsInvariant G U)
    {γ : Quiver.Total G} : γ ∈ (invariantSubgroupoid U hU).arrowSet ↔ γ.left ∈ U := Iff.rfl

/-- The total arrow set of `invariantSubgroupoid U hU` is `Quiver.Total.left ⁻¹' U`. -/
theorem arrowSet_invariantSubgroupoid_eq {U : Set G} (hU : IsInvariant G U) :
    (invariantSubgroupoid U hU).arrowSet = Quiver.Total.left ⁻¹' U := rfl

/-- The total arrow set of `invariantSubgroupoid U hU` also equals `Quiver.Total.right ⁻¹' U`. -/
theorem arrowSet_invariantSubgroupoid_eq_right {U : Set G} (hU : IsInvariant G U) :
    (invariantSubgroupoid U hU).arrowSet = Quiver.Total.right ⁻¹' U :=
  Set.ext fun γ ↦ hU.mem_left_iff_mem_right γ

/-- The object set of `invariantSubgroupoid U hU` is `U`. -/
@[simp] theorem objs_invariantSubgroupoid {U : Set G} (hU : IsInvariant G U) :
    (invariantSubgroupoid U hU).objs = U :=
  Set.ext fun x ↦ ⟨fun ⟨_, hf⟩ ↦ hf, fun hx ↦ ⟨𝟙 x, hx⟩⟩

section TopologicalInvariant

variable [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]

/-- If `U` is open invariant, `(invariantSubgroupoid U hU).arrowSet` is open. -/
theorem isOpen_arrowSet_invariantSubgroupoid [TauCeti.IsTopologicalGroupoid G]
    {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    IsOpen (invariantSubgroupoid U hU).arrowSet := hUo.preimage continuous_source

/-- If `U` is open invariant, `invariantSubgroupoid U hU` is an open subgroupoid. -/
theorem isOpenSubgroupoid_invariantSubgroupoid [TauCeti.IsTopologicalGroupoid G]
    {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    IsOpenSubgroupoid (invariantSubgroupoid U hU) := isOpen_arrowSet_invariantSubgroupoid hU hUo

/-- If `U` is closed invariant, `(invariantSubgroupoid U hU).arrowSet` is closed. -/
theorem isClosed_arrowSet_invariantSubgroupoid [TauCeti.IsTopologicalGroupoid G]
    {U : Set G} (hU : IsInvariant G U) (hUc : IsClosed U) :
    IsClosed (invariantSubgroupoid U hU).arrowSet := hUc.preimage continuous_source

/-- If `U` is clopen invariant, `invariantSubgroupoid U hU` is a clopen subgroupoid. -/
theorem isClopenSubgroupoid_invariantSubgroupoid [TauCeti.IsTopologicalGroupoid G]
    {U : Set G} (hU : IsInvariant G U) (hUcl : IsClopen U) :
    IsClopenSubgroupoid (invariantSubgroupoid U hU) :=
  ⟨isClosed_arrowSet_invariantSubgroupoid hU hUcl.isClosed,
    isOpen_arrowSet_invariantSubgroupoid hU hUcl.isOpen⟩

/-- For any invariant subset `U` of an étale groupoid (even closed), `invariantSubgroupoid U hU`
is itself an étale groupoid. -/
theorem isEtaleGroupoid_invariantSubgroupoid [IsEtaleGroupoid G]
    (U : Set G) (hU : IsInvariant G U) : IsEtaleGroupoid (invariantSubgroupoid U hU).objs where
  isLocalHomeomorph_source := by
    let H := invariantSubgroupoid U hU
    refine IsEtaleGroupoid.isLocalHomeomorph_source.of_isEmbedding_of_range_eq
      (isEmbedding_mapTotal_subgroupoid H) IsEmbedding.subtypeVal rfl ?_
    rw [H.range_mapTotal_hom, arrowSet_invariantSubgroupoid_eq,
      Subtype.range_coe_subtype, objs_invariantSubgroupoid]
    rfl

end TopologicalInvariant

end InvariantSubgroupoid

end Invariant

section NonVacuity

/-- Trivial action of `Multiplicative ℤ` on `Bool` for invariant subgroupoid checks. -/
@[instance_reducible] def intTrivAction : MulAction (Multiplicative ℤ) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Under `intFlipAction`, the singleton `{true}` is not invariant. -/
theorem actionCategory_int_bool_nonInvariant :
    let _ := intFlipAction
    ¬ IsInvariant (ActionCategory (Multiplicative ℤ) Bool)
      {ActionCategory.objEquiv (Multiplicative ℤ) Bool true} := by
  intro _ hinv
  let _ := intFlipAction
  let γ : Quiver.Total (ActionCategory (Multiplicative ℤ) Bool) :=
    ⟨_, _, ActionCategory.homOfPair true (Multiplicative.ofAdd (1 : ℤ))⟩
  have hr : γ.right ∈ ({ActionCategory.objEquiv (Multiplicative ℤ) Bool true} : Set _) := rfl
  have hl : γ.left = ActionCategory.objEquiv (Multiplicative ℤ) Bool false := by
    refine (ActionCategory.objEquiv (Multiplicative ℤ) Bool).symm.injective ?_
    have hev : ¬ Even (-1 : ℤ) := by decide
    change (Multiplicative.ofAdd (1 : ℤ))⁻¹ • true = false
    simp [intFlipAction_smul, toAdd_inv, toAdd_ofAdd, hev]
  have h1 := congrArg ActionCategory.back (hinv γ hr)
  rw [hl] at h1
  change false = true at h1
  contradiction

/-- The trivial action of `Multiplicative ℤ` on `Bool` yields complementary nontrivial clopen
invariant subgroupoids. -/
theorem actionCategory_int_bool_invariantSubgroupoid :
    let _ := intTrivAction
    ∃ hU : IsInvariant (ActionCategory (Multiplicative ℤ) Bool)
        {ActionCategory.objEquiv (Multiplicative ℤ) Bool true},
      IsClopenSubgroupoid (invariantSubgroupoid _ hU) ∧
        IsClopenSubgroupoid (invariantSubgroupoid _ hU.compl) ∧
        (invariantSubgroupoid _ hU).objs =
          {ActionCategory.objEquiv (Multiplicative ℤ) Bool true} := by
  let _ := intTrivAction
  have hsmul : ContinuousSMul (Multiplicative ℤ) Bool := ⟨continuous_of_discreteTopology⟩
  have hU : IsInvariant (ActionCategory (Multiplicative ℤ) Bool)
      {ActionCategory.objEquiv (Multiplicative ℤ) Bool true} := by
    intro γ hγ
    have hmap : γ.hom.hom • γ.left.back = γ.right.back := γ.hom.map_val
    have htriv : γ.hom.hom • γ.left.back = γ.left.back := rfl
    exact (ActionCategory.objEquiv (Multiplicative ℤ) Bool).symm.injective
      ((htriv.symm.trans hmap).trans (congrArg ActionCategory.back hγ))
  have hcl : IsClopen {ActionCategory.objEquiv (Multiplicative ℤ) Bool true} := by
    have hdisc : DiscreteTopology (ActionCategory (Multiplicative ℤ) Bool) :=
      (TauCeti.ActionGroupoid.objectHomeomorph (Multiplicative ℤ) Bool).discreteTopology_iff.mpr
        inferInstance
    exact ⟨isClosed_discrete _, isOpen_discrete _⟩
  exact ⟨hU, isClopenSubgroupoid_invariantSubgroupoid hU hcl,
    isClopenSubgroupoid_invariantSubgroupoid hU.compl hcl.compl, objs_invariantSubgroupoid hU⟩

end NonVacuity

end CStarAlgebra.EtaleGroupoid
