module

public import PaperLib.Dynamics.Minimal.GottschalkHedlund
public import PaperLib.Dynamics.SymbolicDynamics.Chacon
public import PaperLib.Dynamics.Topological.SubsystemSpace
public import PaperLib.SetTheory.Descriptive.CantorEngelking

import PaperLib.Dynamics.SymbolicDynamics.ChaconMixing
import PaperLib.Dynamics.Topological.ExpansiveZeroDim
import PaperLib.Dynamics.Topological.SubsystemErgodic
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Cantor-Set Realization of the Chacón Homeomorphism

This module bridges the binary Chacón subshift `Dynamics.chaconSubshift` (`Chacon.lean`,
`ChaconMixing.lean`) to a minimal, topologically weakly mixing homeomorphism of the classical
ternary Cantor set `cantorSet : Set ℝ` (`Mathlib.Topology.Instances.CantorSet`):

1. **General perfect-space lemma for minimal compact homeomorphisms**:
   `Dynamics.perfectSpace_of_isMinimalSubset_infinite` proves that any homeomorphism `f : X ≃ₜ X`
   on an infinite compact space `X` with `IsMinimalSubset (⇑f) Set.univ` satisfies
   `PerfectSpace X`.
2. **Topological Cantor properties and conjugacy of `chaconSubshift` to `cantorSet`**:
   `Dynamics.chaconShiftHomeomorph : chaconSubshift ≃ₜ chaconSubshift` packages the unit two-sided
   shift on `chaconSubshift`. Together with `Dynamics.instTotallyDisconnectedSpaceChaconSubshift`
   and `Dynamics.instPerfectSpaceChaconSubshift`, this yields
   `Dynamics.isCantorSet_chaconSubshift`,
   a homeomorphism `Dynamics.chaconToCantorSet : chaconSubshift ≃ₜ cantorSet`, and the conjugated
   self-homeomorphism `Dynamics.chaconCantorHomeomorph : cantorSet ≃ₜ cantorSet`.
3. **Minimality, topological weak mixing, and transitive product orbits on `cantorSet`**:
   `Dynamics.chaconCantorHomeomorph` is globally minimal in both forward and backward directions
   (`Dynamics.isMinimalSubset_chaconCantorHomeomorph`,
   `Dynamics.isMinimalSubset_symm_chaconCantorHomeomorph`,
   `Dynamics.isMinimalHomeo_chaconCantorHomeomorph`,
   `Dynamics.forall_dense_forwardOrbit_chaconCantorHomeomorph`,
   `Dynamics.forall_dense_forwardOrbit_symm_chaconCantorHomeomorph`), topologically weakly mixing
   (`Dynamics.isTopologicallyWeaklyMixing_chaconCantorHomeomorph`, proved via
   `Dynamics.isTopologicallyWeaklyMixing_chaconShiftHomeomorph` and
   `Dynamics.isTopologicallyWeaklyMixing_of_mem_minimal_inter_weaklyMixingMeasure`), and admits a
   point in `cantorSet × cantorSet` with dense forward `ℕ`-orbit and dense `ℤ`-orbit under
   `Prod.map f f` (`Dynamics.exists_dense_forwardOrbit_prod_chaconCantorHomeomorph`,
   `Dynamics.exists_dense_orbit_prod_chaconCantorHomeomorph`). These are packaged in
   `Dynamics.exists_cantorSet_minimal_weaklyMixing_homeomorph`, alongside negative separation
   witnesses for `id` on `cantorSet`.

## Main declarations

- `Dynamics.perfectSpace_of_isMinimalSubset_infinite`
- `Dynamics.chaconShiftHomeomorph`, `Dynamics.coe_chaconShiftHomeomorph`,
  `Dynamics.chaconShiftHomeomorph_apply`, `Dynamics.chaconShiftHomeomorph_symm_apply`
- `Dynamics.instTotallyDisconnectedSpaceChaconSubshift`,
  `Dynamics.instPerfectSpaceChaconSubshift`, `Dynamics.isCantorSet_chaconSubshift`
- `Dynamics.nonempty_chaconSubshift_homeomorph_cantorSet`, `Dynamics.chaconToCantorSet`,
  `Dynamics.chaconCantorHomeomorph`, `Dynamics.chaconCantorHomeomorph_def`,
  `Dynamics.chaconCantorHomeomorph_apply`, `Dynamics.chaconCantorHomeomorph_symm_apply`,
  `Dynamics.semiconj_chaconToCantorSet`, `Dynamics.semiconj_chaconToCantorSet_symm`
- `Dynamics.isMinimalSubset_chaconCantorHomeomorph`,
  `Dynamics.isMinimalSubset_symm_chaconCantorHomeomorph`,
  `Dynamics.isMinimalHomeo_chaconCantorHomeomorph`,
  `Dynamics.forall_dense_forwardOrbit_chaconCantorHomeomorph`,
  `Dynamics.forall_dense_forwardOrbit_symm_chaconCantorHomeomorph`
- `Dynamics.isTopologicallyWeaklyMixing_chaconShiftHomeomorph`,
  `Dynamics.isTopologicallyWeaklyMixing_chaconCantorHomeomorph`,
  `Dynamics.exists_dense_forwardOrbit_prod_chaconCantorHomeomorph`,
  `Dynamics.exists_dense_orbit_prod_chaconCantorHomeomorph`,
  `Dynamics.exists_cantorSet_minimal_weaklyMixing_homeomorph`
- `Dynamics.not_isMinimalSubset_id_cantorSet`,
  `Dynamics.not_isTopologicallyWeaklyMixing_id_cantorSet`

## References

* Alejandro Illanes, Verónica Martínez-de-la-Vega, Jorge M. Martínez-Montejano, Daria Michalik,
  *Diagonals separating the square of a continuum*, arXiv:2212.09893 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Topology
open scoped Topology

/-! ### 1. General Perfect-Space Lemma for Minimal Compact Homeomorphisms -/

section PerfectSpaceLemma

/-- Every infinite compact space admitting a globally minimal homeomorphism `f : X ≃ₜ X` is a
perfect space (has no isolated points). -/
theorem perfectSpace_of_isMinimalSubset_infinite {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Infinite X] {f : X ≃ₜ X} (hmin : IsMinimalSubset (⇑f) Set.univ) :
    PerfectSpace X := by
  refine perfectSpace_iff_forall_not_isolated.mpr fun x ↦ neBot_iff.mpr fun hbot ↦ ?_
  have hx_open : IsOpen ({x} : Set X) := (isOpen_singleton_iff_punctured_nhds x).mpr hbot
  have horb := ((isMinimalSubset_univ_iff f.continuous).mp hmin).2
  have hcov : (Set.univ : Set X) ⊆ ⋃ n : ℕ, (⇑f)^[n] ⁻¹' {x} := fun y _ ↦ by
    obtain ⟨_, ⟨hx, n, rfl⟩⟩ := (horb y).inter_open_nonempty {x} hx_open ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨n, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ ↦ (⇑f)^[n] ⁻¹' {x})
    (fun n ↦ hx_open.preimage (f.continuous.iterate n)) hcov
  have hfin_univ : (Set.univ : Set X).Finite :=
    (t.finite_toSet.biUnion fun n _ ↦ Set.Subsingleton.finite fun a ha b hb ↦
      (f.injective.iterate n) ((ha : (⇑f)^[n] a = x).trans (hb : (⇑f)^[n] b = x).symm)).subset
      ht
  exact Set.infinite_univ hfin_univ

end PerfectSpaceLemma

/-! ### 2. Topological Cantor Properties and Conjugacy of `chaconSubshift` to `cantorSet` -/

section CantorConjugacy

/-- The unit two-sided shift on `chaconSubshift`, bundled as a self-homeomorphism
`chaconSubshift ≃ₜ chaconSubshift`. -/
def chaconShiftHomeomorph : chaconSubshift ≃ₜ chaconSubshift where
  toFun := chaconSubshift.restrictShift 1
  invFun := chaconSubshift.restrictShift (-1)
  left_inv x := by
    rw [← Subshift.restrictShift_add, add_neg_cancel, Subshift.restrictShift_zero]
  right_inv x := by
    rw [← Subshift.restrictShift_add, neg_add_cancel, Subshift.restrictShift_zero]
  continuous_toFun := chaconSubshift.continuous_restrictShift 1
  continuous_invFun := chaconSubshift.continuous_restrictShift (-1)

/-- Function coercion of `Dynamics.chaconShiftHomeomorph`. -/
lemma coe_chaconShiftHomeomorph :
    (chaconShiftHomeomorph : chaconSubshift → chaconSubshift) = chaconSubshift.restrictShift 1 :=
  rfl

/-- Evaluation of `Dynamics.chaconShiftHomeomorph`. -/
@[simp, grind =]
lemma chaconShiftHomeomorph_apply (x : chaconSubshift) :
    chaconShiftHomeomorph x = chaconSubshift.restrictShift 1 x :=
  rfl

/-- Evaluation of `Dynamics.chaconShiftHomeomorph.symm`. -/
@[simp, grind =]
lemma chaconShiftHomeomorph_symm_apply (x : chaconSubshift) :
    chaconShiftHomeomorph.symm x = chaconSubshift.restrictShift (-1) x :=
  rfl

/-- Total disconnectedness of `chaconSubshift`, inherited from its subtype embedding into
`ℤ → Bool`. -/
instance instTotallyDisconnectedSpaceChaconSubshift : TotallyDisconnectedSpace chaconSubshift :=
  totallyDisconnectedSpace_subtype_iff.mpr
    (isTotallyDisconnected_of_totallyDisconnectedSpace (chaconSubshift : Set (ℤ → Bool)))

/-- Perfection of `chaconSubshift` (`PerfectSpace chaconSubshift`), deduced from minimality,
compactness, and infiniteness under `chaconShiftHomeomorph`. -/
instance instPerfectSpaceChaconSubshift : PerfectSpace chaconSubshift :=
  perfectSpace_of_isMinimalSubset_infinite (f := chaconShiftHomeomorph)
    (by simpa only [coe_chaconShiftHomeomorph] using isMinimalSubset_chaconSubshift)

/-- The Chacón subshift `(chaconSubshift : Set (ℤ → Bool))` is a Cantor set in `ℤ → Bool`. -/
theorem isCantorSet_chaconSubshift : Descriptive.IsCantorSet (chaconSubshift : Set (ℤ → Bool)) := by
  refine (Descriptive.isCantorSet_iff).mpr
    ⟨chaconSubshift_carrier_nonempty, chaconSubshift.isClosed.isCompact,
      ⟨chaconSubshift.isClosed, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩,
      isTotallyDisconnected_of_totallyDisconnectedSpace (chaconSubshift : Set (ℤ → Bool))⟩
  obtain ⟨y, ⟨hyU, -⟩, hyne⟩ := preperfect_iff_nhds.mp
    (PerfectSpace.univ_preperfect (α := chaconSubshift)) ⟨x, hx⟩ trivial
    (Subtype.val ⁻¹' U) (continuous_subtypeVal.continuousAt.preimage_mem_nhds hU)
  exact ⟨y.val, ⟨hyU, y.property⟩, fun h ↦ hyne (Subtype.ext h)⟩

/-- Existence of a homeomorphism between `chaconSubshift` and the ternary Cantor set
`cantorSet`. -/
theorem nonempty_chaconSubshift_homeomorph_cantorSet :
    Nonempty (chaconSubshift ≃ₜ cantorSet) :=
  let ⟨e⟩ := isCantorSet_chaconSubshift.nonempty_homeomorph_cantorSpace
  ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩

/-- Chosen homeomorphism between `chaconSubshift` and the ternary Cantor set `cantorSet`. -/
noncomputable def chaconToCantorSet : chaconSubshift ≃ₜ cantorSet :=
  Classical.choice nonempty_chaconSubshift_homeomorph_cantorSet

/-- Self-homeomorphism of the ternary Cantor set `cantorSet` obtained by conjugating the binary
Chacón shift `chaconShiftHomeomorph` along `chaconToCantorSet`. -/
noncomputable def chaconCantorHomeomorph : cantorSet ≃ₜ cantorSet :=
  (chaconToCantorSet.symm.trans chaconShiftHomeomorph).trans chaconToCantorSet

/-- Definitional unfolding of `Dynamics.chaconCantorHomeomorph`. -/
lemma chaconCantorHomeomorph_def :
    chaconCantorHomeomorph =
      (chaconToCantorSet.symm.trans chaconShiftHomeomorph).trans chaconToCantorSet :=
  rfl

/-- Evaluation of `Dynamics.chaconCantorHomeomorph`. -/
@[simp, grind =]
lemma chaconCantorHomeomorph_apply (p : cantorSet) :
    chaconCantorHomeomorph p =
      chaconToCantorSet (chaconSubshift.restrictShift 1 (chaconToCantorSet.symm p)) :=
  rfl

/-- Evaluation of `Dynamics.chaconCantorHomeomorph.symm`. -/
@[simp, grind =]
lemma chaconCantorHomeomorph_symm_apply (p : cantorSet) :
    chaconCantorHomeomorph.symm p =
      chaconToCantorSet (chaconSubshift.restrictShift (-1) (chaconToCantorSet.symm p)) :=
  rfl

/-- `Dynamics.chaconToCantorSet` semiconjugates `chaconShiftHomeomorph` to
`chaconCantorHomeomorph`. -/
theorem semiconj_chaconToCantorSet :
    Function.Semiconj chaconToCantorSet chaconShiftHomeomorph chaconCantorHomeomorph :=
  fun _ ↦ by simp

/-- `Dynamics.chaconToCantorSet.symm` semiconjugates `chaconCantorHomeomorph` to
`chaconShiftHomeomorph`. -/
theorem semiconj_chaconToCantorSet_symm :
    Function.Semiconj chaconToCantorSet.symm chaconCantorHomeomorph chaconShiftHomeomorph :=
  fun _ ↦ by simp

end CantorConjugacy

/-! ### 3. Minimality, Topological Weak Mixing, and Product Transitivity on `cantorSet` -/

section DynamicalProperties

private lemma isMinimalSubset_univ_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → X} {S : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h T S)
    (hmin : IsMinimalSubset T Set.univ) :
    IsMinimalSubset S Set.univ := by
  rw [isMinimalSubset_iff]
  refine ⟨(hmin.nonempty.image h).mono (subset_univ _), isClosed_univ, mapsTo_univ S Set.univ,
    fun K _ hKne hKcl hKinv ↦ ?_⟩
  have hpre_eq : h ⁻¹' K = Set.univ :=
    hmin.eq_of_subset (subset_univ _) (hKne.preimage h.surjective) (hKcl.preimage h.continuous)
      fun x hx ↦ by change h (T x) ∈ K; rw [hconj x]; exact hKinv hx
  simpa [h.surjective.image_preimage] using congrArg (h '' ·) hpre_eq

private lemma isTopologicallyTransitive_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → X} {S : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h T S)
    (htr : IsTopologicallyTransitive T) :
    IsTopologicallyTransitive S := by
  rw [isTopologicallyTransitive_iff] at htr ⊢
  intro U V hU hUne hV hVne
  obtain ⟨n, y, ⟨x, hx, hTx⟩, hy⟩ := htr (h ⁻¹' U) (h ⁻¹' V) (hU.preimage h.continuous)
    (hUne.preimage h.surjective) (hV.preimage h.continuous) (hVne.preimage h.surjective)
  refine ⟨n, h y, ⟨h x, hx, ?_⟩, hy⟩
  exact (hconj.iterate_right n x).symm.trans (congrArg h hTx)

private lemma isTopologicallyWeaklyMixing_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → X} {S : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h T S)
    (hwm : IsTopologicallyWeaklyMixing T) :
    IsTopologicallyWeaklyMixing S := by
  rw [isTopologicallyWeaklyMixing_iff] at hwm ⊢
  exact isTopologicallyTransitive_of_semiconj (h.prodCongr h) (T := Prod.map T T)
    (S := Prod.map S S) (fun p ↦ Prod.ext (hconj p.1) (hconj p.2)) hwm

/-- Global minimality of `chaconCantorHomeomorph` on `cantorSet`. -/
theorem isMinimalSubset_chaconCantorHomeomorph :
    IsMinimalSubset (⇑chaconCantorHomeomorph) Set.univ :=
  isMinimalSubset_univ_of_semiconj chaconToCantorSet semiconj_chaconToCantorSet
    (by simpa only [coe_chaconShiftHomeomorph] using isMinimalSubset_chaconSubshift)

/-- Global minimality of `chaconCantorHomeomorph.symm` on `cantorSet`. -/
theorem isMinimalSubset_symm_chaconCantorHomeomorph :
    IsMinimalSubset (⇑chaconCantorHomeomorph.symm) Set.univ := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact (isMinimalSubset_univ_symm_iff chaconCantorHomeomorph).mpr
    isMinimalSubset_chaconCantorHomeomorph

/-- `chaconCantorHomeomorph` is a minimal homeomorphism (`Homeomorph.IsMinimalHomeo`), i.e., every
two-sided `ℤ`-orbit is dense in `cantorSet`. -/
theorem isMinimalHomeo_chaconCantorHomeomorph :
    Homeomorph.IsMinimalHomeo chaconCantorHomeomorph := by
  rw [Homeomorph.isMinimalHomeo_iff]
  intro p
  have hfwd := ((isMinimalSubset_univ_iff chaconCantorHomeomorph.continuous).mp
    isMinimalSubset_chaconCantorHomeomorph).2 p
  refine hfwd.mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨(n : ℤ), homeomorph_zpow_natCast_eq_iterate chaconCantorHomeomorph n p⟩

/-- Every point of `cantorSet` has dense forward `ℕ`-orbit under `chaconCantorHomeomorph`. -/
theorem forall_dense_forwardOrbit_chaconCantorHomeomorph (p : cantorSet) :
    Dense (Set.range fun n : ℕ ↦ chaconCantorHomeomorph^[n] p) :=
  ((isMinimalSubset_univ_iff chaconCantorHomeomorph.continuous).mp
    isMinimalSubset_chaconCantorHomeomorph).2 p

/-- Every point of `cantorSet` has dense backward `ℕ`-orbit (forward orbit under
`chaconCantorHomeomorph.symm`). -/
theorem forall_dense_forwardOrbit_symm_chaconCantorHomeomorph (p : cantorSet) :
    Dense (Set.range fun n : ℕ ↦ chaconCantorHomeomorph.symm^[n] p) :=
  ((isMinimalSubset_univ_iff chaconCantorHomeomorph.symm.continuous).mp
    isMinimalSubset_symm_chaconCantorHomeomorph).2 p

/-- `chaconShiftHomeomorph` is topologically weakly mixing on `chaconSubshift`, proved via
`SubsystemSpace.top`, unique ergodicity, and measure-theoretic weak mixing of `chaconSubshift`. -/
theorem isTopologicallyWeaklyMixing_chaconShiftHomeomorph :
    IsTopologicallyWeaklyMixing (⇑chaconShiftHomeomorph) := by
  let _ : MetricSpace chaconSubshift := TopologicalSpace.metrizableSpaceMetric chaconSubshift
  let Ytop : SubsystemSpace chaconShiftHomeomorph := SubsystemSpace.top
  have hY_min : Ytop ∈ minimalSubsystems chaconShiftHomeomorph := by
    rw [mem_minimalSubsystems_iff, SubsystemSpace.coe_top]
    simpa only [coe_chaconShiftHomeomorph] using isMinimalSubset_chaconSubshift
  let e : chaconSubshift ≃ₜ Ytop :=
    { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      invFun := fun y ↦ y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtypeVal }
  have hsemi : Function.Semiconj e chaconShiftHomeomorph Ytop.restrictHomeomorph :=
    fun _ ↦ rfl
  have hUE_shift : MeasureTheory.IsUniquelyErgodic (⇑chaconShiftHomeomorph) := by
    simpa only [coe_chaconShiftHomeomorph] using isUniquelyErgodic_chaconSubshift
  have hUE_Ytop : MeasureTheory.IsUniquelyErgodic (⇑Ytop.restrictHomeomorph) :=
    (e.isUniquelyErgodic_iff_of_semiconj hsemi).mp hUE_shift
  have hmp_e :
      MeasurePreserving e hUE_shift.uniqueErgodicMeasure (hUE_shift.uniqueErgodicMeasure.map e) :=
    ⟨e.continuous.measurable, rfl⟩
  have hwm_shift :
      MeasureTheory.IsWeaklyMixing (⇑chaconShiftHomeomorph) hUE_shift.uniqueErgodicMeasure := by
    simpa only [coe_chaconShiftHomeomorph] using isWeaklyMixing_chaconSubshift
  have hwm_map :
      MeasureTheory.IsWeaklyMixing (⇑Ytop.restrictHomeomorph)
        (hUE_shift.uniqueErgodicMeasure.map e) :=
    hmp_e.isWeaklyMixing_of_semiconj hwm_shift Ytop.restrictHomeomorph.continuous.measurable hsemi
  have hmap_eq :
      hUE_shift.uniqueErgodicMeasure.map e = hUE_Ytop.uniqueErgodicMeasure :=
    e.map_uniqueErgodicMeasure_of_semiconj hsemi hUE_shift
  have hY_wm : Ytop ∈ weaklyMixingMeasureSubsystems chaconShiftHomeomorph := by
    rw [mem_weaklyMixingMeasureSubsystems_iff]
    exact ⟨hUE_Ytop, hmap_eq ▸ hwm_map⟩
  have hwm_top : IsTopologicallyWeaklyMixing (⇑Ytop.restrictHomeomorph) :=
    isTopologicallyWeaklyMixing_of_mem_minimal_inter_weaklyMixingMeasure hY_min hY_wm
  exact isTopologicallyWeaklyMixing_of_semiconj e.symm (fun _ ↦ rfl) hwm_top

/-- `chaconCantorHomeomorph` is topologically weakly mixing on `cantorSet`. -/
theorem isTopologicallyWeaklyMixing_chaconCantorHomeomorph :
    IsTopologicallyWeaklyMixing (⇑chaconCantorHomeomorph) :=
  isTopologicallyWeaklyMixing_of_semiconj chaconToCantorSet semiconj_chaconToCantorSet
    isTopologicallyWeaklyMixing_chaconShiftHomeomorph

/-- There exists a point `p₀ : cantorSet × cantorSet` whose forward `ℕ`-orbit under
`Prod.map chaconCantorHomeomorph chaconCantorHomeomorph` is dense in `cantorSet × cantorSet`. -/
theorem exists_dense_forwardOrbit_prod_chaconCantorHomeomorph :
    ∃ p₀ : cantorSet × cantorSet,
      Dense (Set.range fun n : ℕ ↦
        (Prod.map chaconCantorHomeomorph chaconCantorHomeomorph)^[n] p₀) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : Nonempty (cantorSet × cantorSet) :=
    ⟨⟨⟨0, zero_mem_cantorSet⟩, ⟨0, zero_mem_cantorSet⟩⟩⟩
  have : BaireSpace (cantorSet × cantorSet) := BaireSpace.of_t2Space_locallyCompactSpace
  let f : (cantorSet × cantorSet) ≃ₜ (cantorSet × cantorSet) :=
    chaconCantorHomeomorph.prodCongr chaconCantorHomeomorph
  have htr : IsTopologicallyTransitive (⇑f) :=
    (isTopologicallyWeaklyMixing_iff.mp isTopologicallyWeaklyMixing_chaconCantorHomeomorph)
  obtain ⟨p₀, hp₀⟩ := (isTopologicallyTransitive_iff_isPointTransitive (f := f)).mp htr
  exact ⟨p₀, isTransitivePoint_iff.mp hp₀⟩

/-- There exists a point `p₀ : cantorSet × cantorSet` whose two-sided `ℤ`-orbit under
`chaconCantorHomeomorph.prodCongr chaconCantorHomeomorph` is dense in `cantorSet × cantorSet`. -/
theorem exists_dense_orbit_prod_chaconCantorHomeomorph :
    ∃ p₀ : cantorSet × cantorSet,
      Dense (Set.range fun n : ℤ ↦
        ((chaconCantorHomeomorph.prodCongr chaconCantorHomeomorph) ^ n) p₀) := by
  obtain ⟨p₀, hp₀⟩ := exists_dense_forwardOrbit_prod_chaconCantorHomeomorph
  refine ⟨p₀, hp₀.mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨(n : ℤ), homeomorph_zpow_natCast_eq_iterate
    (chaconCantorHomeomorph.prodCongr chaconCantorHomeomorph) n p₀⟩

/-- **Existence of a minimal, topologically weakly mixing Cantor homeomorphism**: the ternary
Cantor set `cantorSet : Set ℝ` admits a self-homeomorphism `f : cantorSet ≃ₜ cantorSet` that is
minimal in both forward and backward directions (`Homeomorph.IsMinimalHomeo f`, with every forward
`ℕ`-orbit of `f` and `f.symm` dense), topologically weakly mixing, and point-transitive on
`cantorSet × cantorSet`. -/
theorem exists_cantorSet_minimal_weaklyMixing_homeomorph :
    ∃ f : cantorSet ≃ₜ cantorSet,
      (∀ p : cantorSet, Dense (Set.range fun n : ℕ ↦ f^[n] p)) ∧
      (∀ p : cantorSet, Dense (Set.range fun n : ℕ ↦ f.symm^[n] p)) ∧
      Homeomorph.IsMinimalHomeo f ∧
      IsTopologicallyWeaklyMixing (⇑f) ∧
      ∃ p₀ : cantorSet × cantorSet, Dense (Set.range fun n : ℕ ↦ (Prod.map f f)^[n] p₀) :=
  ⟨chaconCantorHomeomorph,
    forall_dense_forwardOrbit_chaconCantorHomeomorph,
    forall_dense_forwardOrbit_symm_chaconCantorHomeomorph,
    isMinimalHomeo_chaconCantorHomeomorph,
    isTopologicallyWeaklyMixing_chaconCantorHomeomorph,
    exists_dense_forwardOrbit_prod_chaconCantorHomeomorph⟩

end DynamicalProperties

/-! ### 4. Separation Witnesses on `cantorSet` -/

section SeparationWitnesses

/-- The identity map on the nontrivial space `cantorSet` (witnessed by `0 ≠ 1 / 4`) is not globally
minimal. -/
theorem not_isMinimalSubset_id_cantorSet :
    ¬ IsMinimalSubset (id : cantorSet → cantorSet) Set.univ := by
  intro hmin
  let p₀ : cantorSet := ⟨0, zero_mem_cantorSet⟩
  let p₁ : cantorSet := ⟨1 / 4, quarter_mem_cantorSet⟩
  have hsingle : ({p₀} : Set cantorSet) = Set.univ :=
    hmin.eq_of_subset (Set.subset_univ _) ⟨p₀, rfl⟩ isClosed_singleton (Set.mapsTo_id _)
  have hp₁ : p₁ ∈ ({p₀} : Set cantorSet) := hsingle.symm ▸ Set.mem_univ p₁
  have hval : (1 / 4 : ℝ) = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp hp₁)
  norm_num at hval

/-- The identity map on the nontrivial space `cantorSet` (witnessed by `0 ≠ 1 / 4`) is not
topologically weakly mixing. -/
theorem not_isTopologicallyWeaklyMixing_id_cantorSet :
    ¬ IsTopologicallyWeaklyMixing (id : cantorSet → cantorSet) := by
  intro hwm
  have htr := hwm.isTopologicallyTransitive
  let U : Set cantorSet := Subtype.val ⁻¹' Set.Iio (1 / 8 : ℝ)
  let V : Set cantorSet := Subtype.val ⁻¹' Set.Ioi (1 / 8 : ℝ)
  have hUo : IsOpen U := isOpen_Iio.preimage continuous_subtypeVal
  have hVo : IsOpen V := isOpen_Ioi.preimage continuous_subtypeVal
  have hUne : U.Nonempty := ⟨⟨0, zero_mem_cantorSet⟩, by dsimp [U]; norm_num⟩
  have hVne : V.Nonempty := ⟨⟨1 / 4, quarter_mem_cantorSet⟩, by dsimp [V]; norm_num⟩
  obtain ⟨n, y, ⟨x, hxU, hxy⟩, hyV⟩ := htr U V hUo hUne hVo hVne
  rw [Function.iterate_id] at hxy
  subst hxy
  exact absurd (hxU.trans hyV) (lt_irrefl _)

end SeparationWitnesses

end Dynamics
