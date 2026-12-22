module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.ZMod

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.Compact
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized Compact Haar Probability, Multi-Translate Overlap, and Probabilistic Nilpotent Laws

This module develops normalized Haar probability measure on compact topological groups (both over an
ambient `BorelSpace` and directly over `borel G` without second-countability), continuity in measure
of group translations, simultaneous multi-translate intersection positivity for left and right
translates, and the group-theoretic foundation for probabilistic nilpotent laws on compact Hausdorff
groups, including the unconditional base cases $k = 0$ and $k = 1$ (the Hofmann–Russo commuting-pair
theorem) of the Martino–Tointon–Valiunas–Ventura nilpotent law question.

On any compact topological group `G`, normalizing Weil's regular left Haar measure at the positive
compact set `⊤ : PositiveCompacts G` defines a canonical regular Borel probability measure
`MeasureTheory.Measure.haarProbMeasure G` (and its measurability-free counterpart
`TopologicalGroup.haarProbMeasure G : @Measure G (borel G)`), which is automatically inner regular,
bi-invariant, inversion-invariant, unique among left-invariant Borel probability measures, and
preserved under topological group isomorphisms `G ≃ₜ* H` without requiring metrizability or
second-countability.

On any locally compact Borel group `G` carrying a left-invariant measure `μ` that is finite on
compact sets and inner regular with respect to compact sets on finite-measure Borel sets, every
`μ`-null-measurable set `E ⊆ G` of finite measure satisfies `μ (E \ g • E) → 0` and
`μ (g • E \ E) → 0` as `g → 1`. When `0 < μ E` and `μ E ≠ ∞`, choosing an open symmetric identity
neighborhood `U = U⁻¹` on which `μ (E \ u • E) < μ E / (k + 1)` yields the simultaneous
multi-translate overlap theorem of Soleimani Malekan–Abdollahi–Ebrahimi:
`0 < μ (E ∩ ⋂ i : Fin k, u i • E)` for all `u : Fin k → G` in `U`. On compact Borel groups,
automatic inversion-invariance transports this immediately to simultaneous right-translate
intersections `A ∩ ⋂ i : Fin k, A * {u i}`.

Applying `3`-fold right-translate intersection positivity on `G × G` together with a four-translate
cancellation identity for `[a, b] = a⁻¹ * b⁻¹ * a * b` (`Group.invComm`) proves the Hofmann–Russo
theorem: if the commuting-pair locus `{p : G × G | Group.invComm p.1 p.2 = 1}` has positive Haar
measure in a compact Hausdorff group `G`, then `G` admits an open abelian (`1`-step nilpotent)
subgroup, resolving `TopologicalGroup.NilpotentLawQuestion` unconditionally for `k = 1` alongside
`k = 0`. Concrete overlap, sharpness, and non-abelian witnesses on `ℝ`, `ℚ ⊆ ℝ`,
`AddCircle (1 : ℝ)`, and `Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ`
complete the module.

## Main declarations

- `MeasureTheory.Measure.haarProbMeasure`, `MeasureTheory.Measure.addHaarProbMeasure`: normalized
  Haar probability measure on a compact Borel group `G`, with regularity, bi-invariance,
  inversion-invariance, uniqueness (`eq_haarProbMeasure_of_isMulLeftInvariant`), Haar positivity
  equivalence (`haar_pos_iff_haarProbMeasure_pos`), and isomorphism pushforward invariance
  (`map_haarProbMeasure_continuousMulEquiv`).
- `TopologicalGroup.haarProbMeasure`, `TopologicalAddGroup.addHaarProbMeasure`: canonical
  normalized Haar probability measure on `(G, borel G)` for any compact topological group `G`
  (applicable directly to finite products and powers `Fin n → G` without second-countability), with
  complete evaluation, monotonicity, open-positivity, translation/inversion-invariance, and
  `ContinuousMulEquiv` transport APIs.
- `TopologicalGroup.exists_isOpen_symm_nhds_one_subset`,
  `MeasureTheory.eventually_nhds_one_measure_sdiff_smul_lt`,
  `MeasureTheory.eventually_nhds_one_measure_smul_sdiff_lt_of_nullMeasurableSet`,
  `MeasureTheory.tendsto_measure_sdiff_smul_nhds_one`,
  `MeasureTheory.tendsto_measure_smul_sdiff_nhds_one`,
  `MeasureTheory.exists_isOpen_symm_measure_inter_iInter_smul_pos`,
  `MeasureTheory.exists_isOpen_symm_haar_inter_iInter_smul_pos`,
  `MeasureTheory.exists_isOpen_symm_haar_inter_iInter_mul_singleton_pos`,
  `TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos`,
  `TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos_of_isClosed`:
  symmetric open identity neighborhoods, continuity in measure of finite-mass translates, and
  simultaneous left- and right-translate intersection positivity (`@[to_additive]`).
- `Group.invComm`, `Group.leftIteratedInvComm`,
  `Group.invComm_mul_right`, `Group.invComm_mul_left`,
  `Group.isNilpotent_and_nilpotencyClass_le_iff_forall_leftIteratedInvComm_eq_one`,
  `TopologicalGroup.nilpotentLawLocus`, `TopologicalGroup.NilpotentLawQuestionFor`,
  `TopologicalGroup.NilpotentLawQuestion`: group-theoretic commutator `[a, b] = a⁻¹ * b⁻¹ * a * b`,
  left-normed `(k + 1)`-fold commutator, characterization of `k`-step nilpotency, closedness of the
  nilpotent law locus, and the canonical Martino–Tointon–Valiunas–Ventura question.
- `Group.invComm_eq_one_of_four_translates`,
  `TopologicalGroup.exists_isOpen_isMulCommutative_subgroup_of_commutingPairs_haarProbMeasure_pos`,
  `TopologicalGroup.exists_isOpen_isMulCommutative_subgroup_of_commutingPairs_haar_pos`,
  `TopologicalGroup.nilpotentLawQuestionFor_zero`, `TopologicalGroup.nilpotentLawQuestion_zero`,
  `TopologicalGroup.nilpotentLawQuestionFor_one`, `TopologicalGroup.nilpotentLawQuestion_one`:
  four-translate commutator cancellation and unconditional proofs for `k = 0` and `k = 1`
  (Hofmann–Russo).
- `MeasureTheory.Icc_quarter_subset_Icc_zero_one_inter_iInter_vadd`,
  `MeasureTheory.volume_Icc_zero_one_inter_iInter_vadd_pos`,
  `MeasureTheory.exists_mem_nhds_zero_range_ratCast_inter_vadd_eq_empty`,
  `MeasureTheory.Measure.addHaarProbMeasure_addCircle_one_eq_volume`,
  `TopologicalAddGroup.addHaarProbMeasure_addCircle_one_eq_volume`,
  `TopologicalAddGroup.addHaarProbMeasure_closedBall_quarter_addCircle_one`,
  `TopologicalGroup.exists_compact_t2_not_isNilpotent_nilpotentLawLocus_one_pos`:
  concrete overlap, positivity-sharpness, and non-abelian compact Hausdorff witnesses.

## References

* Alireza Abdollahi, Meisam Soleimani Malekan, *Compact groups with a set of positive Haar
  measure satisfying a nilpotent law*, arXiv:2101.11507 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Normalized Haar probability measure on compact Borel groups -/

namespace MeasureTheory.Measure

section CompactBorelHaarProb

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The canonical normalized Haar probability measure on a compact topological group `G` equipped
with its Borel `σ`-algebra, defined by normalizing Weil's regular Haar measure at
`⊤ : PositiveCompacts G`. -/
@[to_additive
  /-- The canonical normalized additive Haar probability measure on a compact additive topological
  group `G` equipped with its Borel `σ`-algebra, defined by normalizing Weil's regular additive
  Haar measure at `⊤ : PositiveAddCompacts G`. -/]
noncomputable def haarProbMeasure : Measure G :=
  haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

/-- Definitional characterization of `MeasureTheory.Measure.haarProbMeasure`. -/
@[to_additive]
theorem haarProbMeasure_def :
    haarProbMeasure G = haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G) :=
  rfl

/-- `MeasureTheory.Measure.haarProbMeasure G` is a left Haar measure on `G`. -/
@[to_additive]
instance isHaarMeasure_haarProbMeasure : (haarProbMeasure G).IsHaarMeasure := by
  rw [haarProbMeasure_def]
  infer_instance

/-- `MeasureTheory.Measure.haarProbMeasure G` is regular. -/
@[to_additive]
instance regular_haarProbMeasure : (haarProbMeasure G).Regular := by
  rw [haarProbMeasure_def]
  infer_instance

/-- `MeasureTheory.Measure.haarProbMeasure G` is inner regular with respect to compact sets. -/
@[to_additive]
instance innerRegular_haarProbMeasure : (haarProbMeasure G).InnerRegular :=
  inferInstance

/-- `MeasureTheory.Measure.haarProbMeasure G` is a probability measure. -/
@[to_additive]
instance isProbabilityMeasure_haarProbMeasure : IsProbabilityMeasure (haarProbMeasure G) where
  measure_univ := by
    rw [haarProbMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top (α := G)]
    exact haarMeasure_self

/-- `MeasureTheory.Measure.haarProbMeasure G` is invariant under left multiplication. -/
@[to_additive]
instance isMulLeftInvariant_haarProbMeasure : (haarProbMeasure G).IsMulLeftInvariant :=
  inferInstance

/-- `MeasureTheory.Measure.haarProbMeasure G` is invariant under right multiplication. -/
@[to_additive]
instance isMulRightInvariant_haarProbMeasure : (haarProbMeasure G).IsMulRightInvariant := by
  have : LocallyCompactSpace G :=
    (⊤ : TopologicalSpace.PositiveCompacts G).locallyCompactSpace_of_group
  exact isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarProbMeasure G)

/-- `MeasureTheory.Measure.haarProbMeasure G` is invariant under group inversion. -/
@[to_additive]
instance isInvInvariant_haarProbMeasure : (haarProbMeasure G).IsInvInvariant := by
  have : LocallyCompactSpace G :=
    (⊤ : TopologicalSpace.PositiveCompacts G).locallyCompactSpace_of_group
  exact isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarProbMeasure G)

/-- `MeasureTheory.Measure.haarProbMeasure G` assigns positive measure to nonempty open sets. -/
@[to_additive]
instance isOpenPosMeasure_haarProbMeasure : (haarProbMeasure G).IsOpenPosMeasure :=
  inferInstance

variable {G}

/-- **Uniqueness of normalized compact Haar probability measure**: every left-invariant Borel
probability measure on a compact topological group `G` (without assuming regularity or
second-countability) equals `haarProbMeasure G`. -/
@[to_additive]
theorem eq_haarProbMeasure_of_isMulLeftInvariant (ν : Measure G) [ν.IsMulLeftInvariant]
    [IsProbabilityMeasure ν] : ν = haarProbMeasure G := by
  have : LocallyCompactSpace G :=
    (⊤ : TopologicalSpace.PositiveCompacts G).locallyCompactSpace_of_group
  exact isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProbMeasure G) (by simp)

/-- On a compact Borel group `G`, any left Haar measure `μ` assigns strictly positive (outer)
measure to a subset `s ⊆ G` if and only if `haarProbMeasure G` does. -/
@[to_additive]
theorem haar_pos_iff_haarProbMeasure_pos (μ : Measure G) [μ.IsHaarMeasure] (s : Set G) :
    0 < μ s ↔ 0 < haarProbMeasure G s := by
  rw [isMulInvariant_eq_smul_of_compactSpace μ (haarProbMeasure G), smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  have hpos : 0 < haarScalarFactor μ (haarProbMeasure G) :=
    haarScalarFactor_pos_of_isHaarMeasure μ (haarProbMeasure G)
  have h0 : (haarScalarFactor μ (haarProbMeasure G) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hpos.ne'
  simp [pos_iff_ne_zero, h0]

/-- Pushing forward `haarProbMeasure G` along any topological group isomorphism `e : G ≃ₜ* H`
between compact Borel groups yields `haarProbMeasure H`. -/
@[to_additive (attr := simp)]
theorem map_haarProbMeasure_continuousMulEquiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (e : G ≃ₜ* H) :
    (haarProbMeasure G).map e = haarProbMeasure H := by
  have he : Continuous (e : G → H) := ContinuousMapClass.map_continuous e
  let ν : Measure H := (haarProbMeasure G).map e
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply he.measurable .univ, preimage_univ, measure_univ]⟩
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun h ↦ ?_⟩
    change Measure.map (h * ·) (Measure.map e (haarProbMeasure G)) =
      Measure.map e (haarProbMeasure G)
    rw [Measure.map_map (continuous_const_mul h).measurable he.measurable]
    have hcomp : (h * ·) ∘ (e : G → H) = (e : G → H) ∘ (e.symm h * ·) := by
      ext x
      change h * e x = e (e.symm h * x)
      rw [map_mul, e.apply_symm_apply]
    rw [hcomp, ← Measure.map_map he.measurable (continuous_const_mul _).measurable,
      map_mul_left_eq_self (haarProbMeasure G) (e.symm h)]
  exact eq_haarProbMeasure_of_isMulLeftInvariant ν

/-- Preimages under a topological group isomorphism `e : G ≃ₜ* H` preserve `haarProbMeasure` on all
subsets `s ⊆ H`. -/
@[to_additive (attr := simp)]
theorem haarProbMeasure_preimage_continuousMulEquiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (e : G ≃ₜ* H)
    (s : Set H) : haarProbMeasure G (e ⁻¹' s) = haarProbMeasure H s := by
  rw [← map_haarProbMeasure_continuousMulEquiv e]
  exact (e.toHomeomorph.measurableEmbedding.map_apply (haarProbMeasure G) s).symm

/-- Images under a topological group isomorphism `e : G ≃ₜ* H` preserve `haarProbMeasure` on all
subsets `s ⊆ G`. -/
@[to_additive (attr := simp)]
theorem haarProbMeasure_image_continuousMulEquiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (e : G ≃ₜ* H)
    (s : Set G) : haarProbMeasure H (e '' s) = haarProbMeasure G s := by
  rw [← haarProbMeasure_preimage_continuousMulEquiv e, e.injective.preimage_image]

end CompactBorelHaarProb

end MeasureTheory.Measure

/-! ### 2. Measurability-free compact Haar probability API on `(G, borel G)` -/

namespace TopologicalGroup

section CompactHaarProb

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The canonical normalized Haar probability measure on `(G, borel G)` for any compact topological
group `G`, requiring no ambient `[MeasurableSpace G]` or `[SecondCountableTopology G]`. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure
  /-- The canonical normalized additive Haar probability measure on `(G, borel G)` for any compact
  additive topological group `G`, requiring no ambient `[MeasurableSpace G]` or
  `[SecondCountableTopology G]`. -/]
noncomputable def haarProbMeasure : @Measure G (borel G) :=
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  Measure.haarProbMeasure G

/-- Definitional equation for `TopologicalGroup.haarProbMeasure`. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure_def]
theorem haarProbMeasure_def :
    haarProbMeasure G =
      (let _ : MeasurableSpace G := borel G
      have : BorelSpace G := ⟨rfl⟩
      Measure.haarProbMeasure G) :=
  rfl

/-- Whenever `G` carries a `[MeasurableSpace G]` satisfying `[BorelSpace G]`,
`TopologicalGroup.haarProbMeasure G` agrees on every subset `s ⊆ G` with
`MeasureTheory.Measure.haarProbMeasure G`. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure_eq_of_borelSpace]
theorem haarProbMeasure_eq_of_borelSpace [mG : MeasurableSpace G] [hB : BorelSpace G] (s : Set G) :
    haarProbMeasure G s = Measure.haarProbMeasure G s := by
  rcases hB with ⟨rfl⟩
  rfl

/-- `TopologicalGroup.haarProbMeasure G` assigns total mass `1` to `Set.univ`. -/
@[to_additive (attr := simp) _root_.TopologicalAddGroup.addHaarProbMeasure_univ]
theorem haarProbMeasure_univ : haarProbMeasure G Set.univ = 1 := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact @measure_univ G (borel G) (Measure.haarProbMeasure G) inferInstance

/-- `TopologicalGroup.haarProbMeasure G` assigns mass `0` to `∅`. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure_empty]
theorem haarProbMeasure_empty : haarProbMeasure G ∅ = 0 := by
  let mG : MeasurableSpace G := borel G
  exact measure_empty

variable {G}

/-- Monotonicity of `TopologicalGroup.haarProbMeasure G` with respect to set inclusion. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure_mono]
theorem haarProbMeasure_mono {s t : Set G} (hst : s ⊆ t) :
    haarProbMeasure G s ≤ haarProbMeasure G t := by
  let mG : MeasurableSpace G := borel G
  exact measure_mono hst

/-- Every nonempty open subset of a compact topological group `G` has strictly positive measure
under `TopologicalGroup.haarProbMeasure G`. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure_pos_of_isOpen]
theorem haarProbMeasure_pos_of_isOpen {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < haarProbMeasure G U := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact hU.measure_pos (Measure.haarProbMeasure G) hne

/-- Group inversion preserves `TopologicalGroup.haarProbMeasure G` on every subset `s ⊆ G`. -/
@[to_additive (attr := simp) _root_.TopologicalAddGroup.addHaarProbMeasure_neg]
theorem haarProbMeasure_inv (s : Set G) :
    haarProbMeasure G s⁻¹ = haarProbMeasure G s := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact Measure.measure_inv (Measure.haarProbMeasure G) s

/-- Left translation `g • s` preserves `TopologicalGroup.haarProbMeasure G` on every subset
`s ⊆ G`. -/
@[to_additive (attr := simp) _root_.TopologicalAddGroup.addHaarProbMeasure_vadd]
theorem haarProbMeasure_smul (g : G) (s : Set G) :
    haarProbMeasure G (g • s) = haarProbMeasure G s := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact measure_smul (Measure.haarProbMeasure G) g s

@[to_additive]
private lemma inv_mul_singleton_aux {H : Type*} [Group H] (s : Set H) (g : H) :
    (s * {g})⁻¹ = g⁻¹ • s⁻¹ := by
  ext x
  simp only [Set.mem_inv, Set.mul_singleton, Set.mem_image, mem_smul_set_iff_inv_smul_mem,
    smul_eq_mul, inv_inv]
  constructor
  · rintro ⟨a, ha, hag⟩
    have hx : (g * x)⁻¹ = a := by
      calc
        (g * x)⁻¹ = x⁻¹ * g⁻¹ := by group
        _ = a * g * g⁻¹ := by rw [← hag]
        _ = a := by group
    rwa [hx]
  · intro hx
    refine ⟨(g * x)⁻¹, hx, ?_⟩
    group

/-- Right translation `s * {g}` preserves `TopologicalGroup.haarProbMeasure G` on every subset
`s ⊆ G`. -/
@[to_additive _root_.TopologicalAddGroup.addHaarProbMeasure_add_singleton]
theorem haarProbMeasure_mul_singleton (s : Set G) (g : G) :
    haarProbMeasure G (s * {g}) = haarProbMeasure G s := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  change Measure.haarProbMeasure G (s * {g}) = Measure.haarProbMeasure G s
  rw [← Measure.measure_inv (Measure.haarProbMeasure G) (s * {g}), inv_mul_singleton_aux,
    measure_smul, Measure.measure_inv]

/-- Right-multiplication preimages `(fun x ↦ x * g) ⁻¹' s` preserve
`TopologicalGroup.haarProbMeasure G` on every subset `s ⊆ G`. -/
@[to_additive (attr := simp) _root_.TopologicalAddGroup.addHaarProbMeasure_preimage_add_right]
theorem haarProbMeasure_preimage_mul_right (s : Set G) (g : G) :
    haarProbMeasure G ((fun x ↦ x * g) ⁻¹' s) = haarProbMeasure G s := by
  have hpre : (fun x ↦ x * g) ⁻¹' s = s * {g⁻¹} := by
    ext x
    simp only [Set.mem_preimage, Set.mul_singleton, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x * g, hx, by group⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
  rw [hpre, haarProbMeasure_mul_singleton]

/-- Preimages under a topological group isomorphism `e : G ≃ₜ* H` preserve
`TopologicalGroup.haarProbMeasure` on all subsets `s ⊆ H`. -/
@[to_additive (attr := simp)
  _root_.TopologicalAddGroup.addHaarProbMeasure_preimage_continuousAddEquiv]
theorem haarProbMeasure_preimage_continuousMulEquiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (e : G ≃ₜ* H) (s : Set H) :
    haarProbMeasure G (e ⁻¹' s) = haarProbMeasure H s := by
  let mG : MeasurableSpace G := borel G
  have hBG : BorelSpace G := ⟨rfl⟩
  let mH : MeasurableSpace H := borel H
  have hBH : BorelSpace H := ⟨rfl⟩
  exact Measure.haarProbMeasure_preimage_continuousMulEquiv e s

/-- Images under a topological group isomorphism `e : G ≃ₜ* H` preserve
`TopologicalGroup.haarProbMeasure` on all subsets `s ⊆ G`. -/
@[to_additive (attr := simp)
  _root_.TopologicalAddGroup.addHaarProbMeasure_image_continuousAddEquiv]
theorem haarProbMeasure_image_continuousMulEquiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (e : G ≃ₜ* H) (s : Set G) :
    haarProbMeasure H (e '' s) = haarProbMeasure G s := by
  let mG : MeasurableSpace G := borel G
  have hBG : BorelSpace G := ⟨rfl⟩
  let mH : MeasurableSpace H := borel H
  have hBH : BorelSpace H := ⟨rfl⟩
  exact Measure.haarProbMeasure_image_continuousMulEquiv e s

/-- Positivity of any Borel Haar measure `μ` on a compact Borel group `G` is equivalent to
positivity of `TopologicalGroup.haarProbMeasure G`. -/
@[to_additive _root_.TopologicalAddGroup.addHaar_pos_iff_addHaarProbMeasure_pos]
theorem haar_pos_iff_haarProbMeasure_pos [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (s : Set G) : 0 < μ s ↔ 0 < haarProbMeasure G s := by
  rw [haarProbMeasure_eq_of_borelSpace, Measure.haar_pos_iff_haarProbMeasure_pos]

end CompactHaarProb

/-! ### 3. Symmetric identity neighborhoods and multi-translate intersection positivity -/

/-- Every identity neighborhood `V ∈ 𝓝 (1 : G)` in a topological group contains an open symmetric
neighborhood `U` of `1` (`1 ∈ U`, `IsOpen U`, `U⁻¹ = U`, `U ⊆ V`). -/
@[to_additive _root_.TopologicalAddGroup.exists_isOpen_symm_nhds_zero_subset]
theorem exists_isOpen_symm_nhds_one_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧ U ⊆ V := by
  rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWo, h1W⟩
  refine ⟨W ∩ W⁻¹, ⟨h1W, by simpa using h1W⟩, hWo.inter hWo.inv, ?_,
    inter_subset_left.trans hWV⟩
  rw [Set.inter_inv, inv_inv, inter_comm]

end TopologicalGroup

namespace MeasureTheory

section MultiTranslateLocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Quantitative continuity in measure of left translates (`E \ g • E`)**: in a locally compact
Borel group `G` with a left-invariant measure `μ` that is finite on compact sets and inner regular
with respect to compact sets on finite-measure Borel sets, for every `μ`-null-measurable subset
`E ⊆ G` with `μ E ≠ ∞` and every `ε ≠ 0`, `μ (E \ g • E) < ε` holds eventually as `g → 1`. -/
@[to_additive]
theorem eventually_nhds_one_measure_sdiff_smul_lt (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant] {E : Set G} (hE : NullMeasurableSet E μ)
    (hEfin : μ E ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ g in 𝓝 (1 : G), μ (E \ g • E) < ε := by
  by_cases hεtop : ε = ∞
  · subst hεtop
    exact Eventually.of_forall fun g ↦ (measure_mono sdiff_subset).trans_lt hEfin.lt_top
  obtain ⟨E₀, hE₀sub, hE₀m, hE₀ae⟩ := hE.exists_measurable_subset_ae_eq
  have hμE₀ : μ E₀ = μ E := measure_congr hE₀ae
  have hE₀fin : μ E₀ ≠ ∞ := hμE₀.trans_ne hEfin
  have hdiff_null : μ (E \ E₀) = 0 := ae_subset.mp hE₀ae.symm.subset
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hε2_ne : ε / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε, h2top⟩
  by_cases hsmall : μ E₀ ≤ ε / 2
  · refine Eventually.of_forall fun g ↦ ?_
    calc
      μ (E \ g • E) ≤ μ E := measure_mono sdiff_subset
      _ = μ E₀ := hμE₀.symm
      _ ≤ ε / 2 := hsmall
      _ < ε := ENNReal.half_lt_self hε hεtop
  push Not at hsmall
  have hsub_lt : μ E₀ - ε / 2 < μ E₀ :=
    ENNReal.sub_lt_self hE₀fin (zero_le.trans_lt hsmall).ne' hε2_ne
  obtain ⟨K₀, hK₀E₀, hK₀c, hK₀lt⟩ := hE₀m.exists_lt_isCompact_of_ne_top hE₀fin hsub_lt
  set K : Set G := closure K₀
  have hKE₀ : K ⊆ E₀ := hK₀c.closure_subset_measurableSet hE₀m hK₀E₀
  have hKc : IsCompact K := hK₀c.closure
  have hKcl : IsClosed K := isClosed_closure
  have hE₀K : μ (E₀ \ K) < ε / 2 := by
    rw [measure_sdiff hKE₀ hKcl.nullMeasurableSet hKc.measure_lt_top.ne]
    refine ENNReal.sub_lt_of_lt_add (measure_mono hKE₀) ?_
    calc
      μ E₀ = μ E₀ - ε / 2 + ε / 2 := (tsub_add_cancel_of_le hsmall.le).symm
      _ < μ K₀ + ε / 2 := ENNReal.add_lt_add_right (ENNReal.div_ne_top hεtop two_ne_zero) hK₀lt
      _ ≤ μ K + ε / 2 := add_le_add_left (measure_mono subset_closure) _
      _ = ε / 2 + μ K := add_comm _ _
  have hev_inv : ∀ᶠ g in 𝓝 (1 : G), μ (g⁻¹ • K \ K) < ε / 2 := by
    have hcont : ContinuousAt (Inv.inv : G → G) 1 := continuous_inv.continuousAt
    rw [ContinuousAt, inv_one] at hcont
    exact hcont.eventually (eventually_nhds_one_measure_smul_sdiff_lt hKc hKcl hε2_ne (μ := μ))
  filter_upwards [hev_inv] with g hg
  have hKdiff : μ (K \ g • K) < ε / 2 := by
    rwa [← measure_inv_smul_sdiff μ g K K]
  have hinc : E \ g • E ⊆ (E \ E₀) ∪ (E₀ \ K) ∪ (K \ g • K) := by
    intro x hx
    by_cases hxE₀ : x ∈ E₀
    · by_cases hxK : x ∈ K
      · right
        exact ⟨hxK, fun hxgK ↦ hx.2 (smul_set_mono (hKE₀.trans hE₀sub) hxgK)⟩
      · exact Or.inl (Or.inr ⟨hxE₀, hxK⟩)
    · exact Or.inl (Or.inl ⟨hx.1, hxE₀⟩)
  calc
    μ (E \ g • E) ≤ μ ((E \ E₀) ∪ (E₀ \ K) ∪ (K \ g • K)) := measure_mono hinc
    _ ≤ μ (E \ E₀) + μ (E₀ \ K) + μ (K \ g • K) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = μ (E₀ \ K) + μ (K \ g • K) := by simp [hdiff_null]
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hE₀K hKdiff
    _ = ε := ENNReal.add_halves ε

/-- **Quantitative continuity in measure of left translates (`g • E \ E`)**: under the hypotheses
of `eventually_nhds_one_measure_sdiff_smul_lt`, `μ (g • E \ E) < ε` holds eventually as `g → 1`. -/
@[to_additive]
theorem eventually_nhds_one_measure_smul_sdiff_lt_of_nullMeasurableSet (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEfin : μ E ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ g in 𝓝 (1 : G), μ (g • E \ E) < ε := by
  have hcont : ContinuousAt (Inv.inv : G → G) 1 := continuous_inv.continuousAt
  rw [ContinuousAt, inv_one] at hcont
  filter_upwards [hcont.eventually (eventually_nhds_one_measure_sdiff_smul_lt μ hE hEfin hε)] with
    g hg
  rw [← inv_inv g, measure_inv_smul_sdiff μ g⁻¹ E E]
  exact hg

/-- Continuity in measure at `1` of `g ↦ μ (E \ g • E)` for any finite-measure `μ`-null-measurable
set `E`. -/
@[to_additive]
theorem tendsto_measure_sdiff_smul_nhds_one (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant] {E : Set G} (hE : NullMeasurableSet E μ)
    (hEfin : μ E ≠ ∞) :
    Tendsto (fun g : G ↦ μ (E \ g • E)) (𝓝 1) (𝓝 0) :=
  ENNReal.nhds_zero_basis.tendsto_right_iff.mpr fun _ hε ↦
    eventually_nhds_one_measure_sdiff_smul_lt μ hE hEfin hε.ne'

/-- Continuity in measure at `1` of `g ↦ μ (g • E \ E)` for any finite-measure `μ`-null-measurable
set `E`. -/
@[to_additive]
theorem tendsto_measure_smul_sdiff_nhds_one (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant] {E : Set G} (hE : NullMeasurableSet E μ)
    (hEfin : μ E ≠ ∞) :
    Tendsto (fun g : G ↦ μ (g • E \ E)) (𝓝 1) (𝓝 0) :=
  ENNReal.nhds_zero_basis.tendsto_right_iff.mpr fun _ hε ↦
    eventually_nhds_one_measure_smul_sdiff_lt_of_nullMeasurableSet μ hE hEfin hε.ne'

/-- **Simultaneous left-translate intersection positivity
(Soleimani Malekan–Abdollahi–Ebrahimi)**: in a locally compact Borel group `G` with a
left-invariant measure `μ` that is finite on compact sets and inner regular on finite-measure Borel
sets, for every `μ`-null-measurable subset `E ⊆ G` with `0 < μ E` and `μ E ≠ ∞` and every `k : ℕ`,
there exists an open symmetric identity neighborhood `U = U⁻¹` such that
`0 < μ (E ∩ ⋂ i : Fin k, u i • E)` for all `u : Fin k → G` in `U`. -/
@[to_additive]
theorem exists_isOpen_symm_measure_inter_iInter_smul_pos (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) (hEfin : μ E ≠ ∞) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) → 0 < μ (E ∩ ⋂ i : Fin k, u i • E) := by
  set c : ℝ≥0∞ := (k : ℝ≥0∞) + 1
  have hc0 : c ≠ 0 := by positivity
  have hctop : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
  set δ : ℝ≥0∞ := μ E / c
  have hδ0 : δ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hEpos.ne', hctop⟩
  have hδtop : δ ≠ ∞ := ENNReal.div_ne_top hEfin hc0
  have hev : {g : G | μ (E \ g • E) < δ} ∈ 𝓝 (1 : G) :=
    eventually_nhds_one_measure_sdiff_smul_lt μ hE hEfin hδ0
  obtain ⟨U, h1U, hUo, hUsymm, hUsub⟩ :=
    TopologicalGroup.exists_isOpen_symm_nhds_one_subset hev
  refine ⟨U, h1U, hUo, hUsymm, fun u hu ↦ ?_⟩
  have hcov : E ⊆ (E ∩ ⋂ i : Fin k, u i • E) ∪ ⋃ i : Fin k, (E \ u i • E) := by
    intro x hxE
    by_cases hall : ∀ i : Fin k, x ∈ u i • E
    · exact Or.inl ⟨hxE, mem_iInter.mpr hall⟩
    · push Not at hall
      rcases hall with ⟨i, hxi⟩
      exact Or.inr (mem_iUnion.mpr ⟨i, hxE, hxi⟩)
  have hsum_le : ∑ i : Fin k, μ (E \ u i • E) ≤ (k : ℝ≥0∞) * δ := by
    calc
      ∑ i : Fin k, μ (E \ u i • E) ≤ ∑ _i : Fin k, δ :=
        Finset.sum_le_sum fun i _ ↦ (hUsub (hu i)).le
      _ = (k : ℝ≥0∞) * δ := by simp
  have hk_lt : (k : ℝ≥0∞) * δ < μ E := by
    calc
      (k : ℝ≥0∞) * δ = δ * (k : ℝ≥0∞) := mul_comm _ _
      _ < δ * c := ENNReal.mul_lt_mul_right hδ0 hδtop
          (ENNReal.lt_add_right (ENNReal.natCast_ne_top k) one_ne_zero)
      _ = c * δ := mul_comm _ _
      _ = μ E := ENNReal.mul_div_cancel hc0 hctop
  have hle : μ E ≤ μ (E ∩ ⋂ i : Fin k, u i • E) + ∑ i : Fin k, μ (E \ u i • E) := by
    calc
      μ E ≤ μ ((E ∩ ⋂ i : Fin k, u i • E) ∪ ⋃ i : Fin k, (E \ u i • E)) := measure_mono hcov
      _ ≤ μ (E ∩ ⋂ i : Fin k, u i • E) + μ (⋃ i : Fin k, (E \ u i • E)) := measure_union_le _ _
      _ ≤ μ (E ∩ ⋂ i : Fin k, u i • E) + ∑ i : Fin k, μ (E \ u i • E) :=
        add_le_add_right (measure_iUnion_fintype_le μ _) _
  by_contra hnotpos
  have hzero : μ (E ∩ ⋂ i : Fin k, u i • E) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnotpos)
  rw [hzero, zero_add] at hle
  exact ((hle.trans hsum_le).trans_lt hk_lt).false

/-- **Simultaneous left-translate intersection positivity for Haar measures**: in a locally compact
Borel group `G` with a left Haar measure `μ` inner regular on finite-measure Borel sets, for every
`μ`-null-measurable subset `E ⊆ G` with `0 < μ E` and `μ E ≠ ∞` and every `k : ℕ`, there exists an
open symmetric identity neighborhood `U = U⁻¹` such that `0 < μ (E ∩ ⋂ i : Fin k, u i • E)` for all
`u : Fin k → G` in `U`. -/
@[to_additive]
theorem exists_isOpen_symm_haar_inter_iInter_smul_pos (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {E : Set G} (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E)
    (hEfin : μ E ≠ ∞) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) → 0 < μ (E ∩ ⋂ i : Fin k, u i • E) :=
  exists_isOpen_symm_measure_inter_iInter_smul_pos μ hE hEpos hEfin k

end MultiTranslateLocallyCompact

section MultiTranslateCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

@[to_additive]
private lemma inv_inter_iInter_mul_singleton_aux {H : Type*} [Group H] (A : Set H) {k : ℕ}
    (u : Fin k → H) :
    (A ∩ ⋂ i : Fin k, A * {u i})⁻¹ = A⁻¹ ∩ ⋂ i : Fin k, (u i)⁻¹ • A⁻¹ := by
  ext x
  simp only [Set.mem_inv, mem_inter_iff, mem_iInter]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  rw [← Set.mem_inv, TopologicalGroup.inv_mul_singleton_aux]

/-- **Simultaneous right-translate intersection positivity on compact Borel groups**: for any left
Haar measure `μ` on a compact Borel group `G`, any `μ`-null-measurable subset `A ⊆ G` with
`0 < μ A`, and any `k : ℕ`, there exists an open symmetric identity neighborhood `U = U⁻¹` such
that `0 < μ (A ∩ ⋂ i : Fin k, A * {u i})` for all `u : Fin k → G` in `U`. -/
@[to_additive]
theorem exists_isOpen_symm_haar_inter_iInter_mul_singleton_pos (μ : Measure G) [μ.IsHaarMeasure]
    {A : Set G} (hA : NullMeasurableSet A μ) (hApos : 0 < μ A) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) → 0 < μ (A ∩ ⋂ i : Fin k, A * {u i}) := by
  have hLC : LocallyCompactSpace G :=
    (⊤ : TopologicalSpace.PositiveCompacts G).locallyCompactSpace_of_group
  have hInv : μ.IsInvInvariant := Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  have hAinv : NullMeasurableSet A⁻¹ μ :=
    hA.preimage (Measure.measurePreserving_inv μ).quasiMeasurePreserving
  have hAinv_pos : 0 < μ A⁻¹ := by rwa [Measure.measure_inv]
  have hAinv_fin : μ A⁻¹ ≠ ∞ := measure_ne_top μ A⁻¹
  obtain ⟨U, h1U, hUo, hUsymm, hUpos⟩ :=
    exists_isOpen_symm_haar_inter_iInter_smul_pos μ hAinv hAinv_pos hAinv_fin k
  refine ⟨U, h1U, hUo, hUsymm, fun u hu ↦ ?_⟩
  have hu_inv : ∀ i : Fin k, (u i)⁻¹ ∈ U := fun i ↦ by
    rw [← hUsymm]
    exact Set.inv_mem_inv.mpr (hu i)
  rw [← Measure.measure_inv μ (A ∩ ⋂ i : Fin k, A * {u i}), inv_inter_iInter_mul_singleton_aux]
  exact hUpos (fun i ↦ (u i)⁻¹) hu_inv

end MultiTranslateCompact

end MeasureTheory

section CompactMultiTranslateBorel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Simultaneous left-translate intersection positivity for `TopologicalGroup.haarProbMeasure G` on
any Borel subset `E` (`@MeasurableSet G (borel G) E`) of positive measure. -/
@[to_additive
  TopologicalAddGroup.exists_isOpen_symm_addHaarProbMeasure_inter_iInter_vadd_pos
  /-- Simultaneous left-translate intersection positivity for
  `TopologicalAddGroup.addHaarProbMeasure G` on any Borel subset `E`
  (`@MeasurableSet G (borel G) E`) of positive measure. -/]
theorem TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_smul_pos {E : Set G}
    (hE : @MeasurableSet G (borel G) E) (hEpos : 0 < TopologicalGroup.haarProbMeasure G E)
    (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) →
        0 < TopologicalGroup.haarProbMeasure G (E ∩ ⋂ i : Fin k, u i • E) := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  have hLC : LocallyCompactSpace G :=
    (⊤ : TopologicalSpace.PositiveCompacts G).locallyCompactSpace_of_group
  exact MeasureTheory.exists_isOpen_symm_haar_inter_iInter_smul_pos (Measure.haarProbMeasure G)
    hE.nullMeasurableSet hEpos (measure_ne_top _ _) k

/-- Simultaneous left-translate intersection positivity for `TopologicalGroup.haarProbMeasure G` on
any closed subset `E ⊆ G` of positive measure (requiring zero measurability boilerplate). -/
@[to_additive
  TopologicalAddGroup.exists_isOpen_symm_addHaarProbMeasure_inter_iInter_vadd_pos_of_isClosed
  /-- Simultaneous left-translate intersection positivity for
  `TopologicalAddGroup.addHaarProbMeasure G` on any closed subset `E ⊆ G` of positive measure
  (requiring zero measurability boilerplate). -/]
theorem TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_smul_pos_of_isClosed
    {E : Set G} (hE : IsClosed E) (hEpos : 0 < TopologicalGroup.haarProbMeasure G E) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) →
        0 < TopologicalGroup.haarProbMeasure G (E ∩ ⋂ i : Fin k, u i • E) := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_smul_pos
    hE.measurableSet hEpos k

/-- Simultaneous right-translate intersection positivity for `TopologicalGroup.haarProbMeasure G` on
any Borel subset `A` (`@MeasurableSet G (borel G) A`) of positive measure. -/
@[to_additive
  TopologicalAddGroup.exists_isOpen_symm_addHaarProbMeasure_inter_iInter_add_singleton_pos
  /-- Simultaneous right-translate intersection positivity for
  `TopologicalAddGroup.addHaarProbMeasure G` on any Borel subset `A`
  (`@MeasurableSet G (borel G) A`) of positive measure. -/]
theorem TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos
    {A : Set G} (hA : @MeasurableSet G (borel G) A)
    (hApos : 0 < TopologicalGroup.haarProbMeasure G A) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) →
        0 < TopologicalGroup.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i}) := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact MeasureTheory.exists_isOpen_symm_haar_inter_iInter_mul_singleton_pos
    (Measure.haarProbMeasure G) hA.nullMeasurableSet hApos k

/-- Simultaneous right-translate intersection positivity for `TopologicalGroup.haarProbMeasure G` on
any closed subset `A ⊆ G` of positive measure (requiring zero measurability boilerplate on finite
products `G × G` or `Fin n → G`). -/
@[to_additive
TopologicalAddGroup.exists_isOpen_symm_addHaarProbMeasure_inter_iInter_add_singleton_pos_of_isClosed
  /-- Simultaneous right-translate intersection positivity for
  `TopologicalAddGroup.addHaarProbMeasure G` on any closed subset `A ⊆ G` of positive measure
  (requiring zero measurability boilerplate on finite products `G × G` or `Fin n → G`). -/]
theorem
    TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos_of_isClosed
    {A : Set G} (hA : IsClosed A) (hApos : 0 < TopologicalGroup.haarProbMeasure G A) (k : ℕ) :
    ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ U⁻¹ = U ∧
      ∀ u : Fin k → G, (∀ i, u i ∈ U) →
        0 < TopologicalGroup.haarProbMeasure G (A ∩ ⋂ i : Fin k, A * {u i}) := by
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  exact TopologicalGroup.exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos
    hA.measurableSet hApos k

end CompactMultiTranslateBorel

/-! ### 4. Group-theoretic iterated commutators and four-translate cancellation -/

namespace Group

section Commutators

variable {G : Type*} [Group G]

/-- The group-theoretic commutator `[a, b] := a⁻¹ * b⁻¹ * a * b` of two elements `a, b : G`. -/
def invComm (a b : G) : G :=
  a⁻¹ * b⁻¹ * a * b

/-- Definitional equation for `Group.invComm`. -/
theorem invComm_def (a b : G) : invComm a b = a⁻¹ * b⁻¹ * a * b :=
  rfl

/-- Commutator with `1` on the left equals `1`. -/
@[simp]
theorem invComm_one_left (b : G) : invComm (1 : G) b = 1 := by
  simp [invComm]

/-- Commutator with `1` on the right equals `1`. -/
@[simp]
theorem invComm_one_right (a : G) : invComm a (1 : G) = 1 := by
  simp [invComm]

/-- Every element has trivial `Group.invComm` commutator with itself. -/
@[simp]
theorem invComm_self (a : G) : invComm a a = 1 := by
  rw [invComm_def]
  group

/-- Inverting `Group.invComm a b` swaps its arguments (`[a, b]⁻¹ = [b, a]`). -/
@[simp]
theorem invComm_inv (a b : G) : (invComm a b)⁻¹ = invComm b a := by
  rw [invComm_def, invComm_def]
  group

/-- `Group.invComm a b = 1` holds if and only if `a` and `b` commute (`Commute a b`). -/
@[simp, grind =]
theorem invComm_eq_one_iff {a b : G} : invComm a b = 1 ↔ Commute a b := by
  rw [invComm_def, Commute, SemiconjBy]
  constructor <;> intro h
  · calc
      a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
      _ = b * a := by rw [h, mul_one]
  · calc
      a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (a * b) := by group
      _ = a⁻¹ * b⁻¹ * (b * a) := by rw [h]
      _ = 1 := by group

/-- Hall's right-product commutator expansion `[a, b * c] = [a, c] * (c⁻¹ * [a, b] * c)` for
`Group.invComm`. -/
theorem invComm_mul_right (a b c : G) :
    invComm a (b * c) = invComm a c * (c⁻¹ * invComm a b * c) := by
  simp only [invComm_def]
  group

/-- Hall's left-product commutator expansion `[a * b, c] = b⁻¹ * [a, c] * b * [b, c]` for
`Group.invComm`. -/
theorem invComm_mul_left (a b c : G) :
    invComm (a * b) c = b⁻¹ * invComm a c * b * invComm b c := by
  simp only [invComm_def]
  group

/-- **Four-translate commutator cancellation**: if `[x₁, x₂] = 1`, `[x₁ * g₁, x₂] = 1`,
`[x₁, x₂ * g₂] = 1`, and `[x₁ * g₁, x₂ * g₂] = 1` in any group `G`, then `[g₁, g₂] = 1`. -/
theorem invComm_eq_one_of_four_translates {x₁ x₂ g₁ g₂ : G}
    (h00 : invComm x₁ x₂ = 1) (h10 : invComm (x₁ * g₁) x₂ = 1)
    (h01 : invComm x₁ (x₂ * g₂) = 1) (h11 : invComm (x₁ * g₁) (x₂ * g₂) = 1) :
    invComm g₁ g₂ = 1 := by
  have hg₁x₂ : invComm g₁ x₂ = 1 := by
    rw [invComm_mul_left, h00, mul_one, inv_mul_cancel, one_mul] at h10
    exact h10
  have hg₁prod : invComm g₁ (x₂ * g₂) = 1 := by
    rw [invComm_mul_left, h01, mul_one, inv_mul_cancel, one_mul] at h11
    exact h11
  rw [invComm_mul_right, hg₁x₂, mul_one, inv_mul_cancel, mul_one] at hg₁prod
  exact hg₁prod

/-- The left-normed `(k + 1)`-fold iterated commutator `[x₀, x₁, ..., xₖ]` of
`x : Fin (k + 1) → G`, defined recursively by `leftIteratedInvComm 0 x = x 0` and
`leftIteratedInvComm (k + 1) x = invComm (leftIteratedInvComm k (x ∘ Fin.castSucc))
(x (Fin.last (k + 1)))`. -/
def leftIteratedInvComm : (k : ℕ) → (Fin (k + 1) → G) → G
  | 0, x => x 0
  | k + 1, x => invComm (leftIteratedInvComm k (x ∘ Fin.castSucc)) (x (Fin.last (k + 1)))

/-- Base equation `leftIteratedInvComm 0 x = x 0` for `Group.leftIteratedInvComm`. -/
@[simp]
theorem leftIteratedInvComm_zero (x : Fin 1 → G) :
    leftIteratedInvComm 0 x = x 0 :=
  rfl

/-- Recursive step equation for `Group.leftIteratedInvComm (k + 1)`. -/
@[simp]
theorem leftIteratedInvComm_succ (k : ℕ) (x : Fin (k + 2) → G) :
    leftIteratedInvComm (k + 1) x =
      invComm (leftIteratedInvComm k (x ∘ Fin.castSucc)) (x (Fin.last (k + 1))) :=
  rfl

/-- Explicit `2`-variable formula for `Group.leftIteratedInvComm 1`. -/
theorem leftIteratedInvComm_one (x : Fin 2 → G) :
    leftIteratedInvComm 1 x = invComm (x 0) (x 1) :=
  rfl

/-- Explicit `3`-variable formula for `Group.leftIteratedInvComm 2`. -/
theorem leftIteratedInvComm_two (x : Fin 3 → G) :
    leftIteratedInvComm 2 x = invComm (invComm (x 0) (x 1)) (x 2) :=
  rfl

end Commutators

end Group

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H]

/-- Every group homomorphism `f : G →* H` preserves `Group.invComm`. -/
@[simp]
theorem map_invComm (f : G →* H) (a b : G) :
    f (Group.invComm a b) = Group.invComm (f a) (f b) := by
  simp [Group.invComm_def]

/-- Every group homomorphism `f : G →* H` commutes with `Group.leftIteratedInvComm k`. -/
@[simp]
theorem map_leftIteratedInvComm (f : G →* H) :
    ∀ (k : ℕ) (x : Fin (k + 1) → G),
      f (Group.leftIteratedInvComm k x) = Group.leftIteratedInvComm k (f ∘ x)
  | 0, _ => rfl
  | k + 1, x => by
    simp only [Group.leftIteratedInvComm_succ, map_invComm, Function.comp_apply,
      map_leftIteratedInvComm f k (x ∘ Fin.castSucc)]
    rfl

end MonoidHom

namespace Group

/-- **Characterization of `k`-step nilpotency via `leftIteratedInvComm`**: a group `G` is nilpotent
of nilpotency class at most `k` (`Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ k`) if and only
if every `(k + 1)`-fold left-normed commutator `Group.leftIteratedInvComm k x` equals `1`. -/
theorem isNilpotent_and_nilpotencyClass_le_iff_forall_leftIteratedInvComm_eq_one
    (G : Type*) [Group G] :
    ∀ k : ℕ,
      (Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ k) ↔
        ∀ x : Fin (k + 1) → G, leftIteratedInvComm k x = 1
  | 0 => by
    constructor
    · rintro ⟨hNil, hle⟩ x
      have h0 : Group.nilpotencyClass G = 0 := Nat.eq_zero_of_le_zero hle
      have hSub : Subsingleton G := (Group.nilpotencyClass_zero_iff_subsingleton (G := G)).mp h0
      exact Subsingleton.elim (x 0) 1
    · intro hall
      have hSub : Subsingleton G :=
        ⟨fun a b ↦ (hall fun _ ↦ a).trans (hall fun _ ↦ b).symm⟩
      exact ⟨inferInstance,
        ((Group.nilpotencyClass_zero_iff_subsingleton (G := G)).mpr hSub).le⟩
  | k + 1 => by
    let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
    have hsurj : Function.Surjective π := QuotientGroup.mk_surjective
    have hker : ∀ w : G, π w = 1 ↔ w ∈ Subgroup.center G := fun w ↦ by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have hstep :
        (∀ x : Fin (k + 2) → G, leftIteratedInvComm (k + 1) x = 1) ↔
          ∀ y : Fin (k + 1) → G ⧸ Subgroup.center G, leftIteratedInvComm k y = 1 := by
      constructor
      · intro hall y
        choose x' hx' using fun i ↦ hsurj (y i)
        have hxy : π ∘ x' = y := funext hx'
        rw [← hxy, ← π.map_leftIteratedInvComm k x', hker, Subgroup.mem_center_iff]
        intro g
        have hsnoc := hall (Fin.snoc x' g)
        rw [leftIteratedInvComm_succ, Fin.snoc_comp_castSucc, Fin.snoc_last,
          invComm_eq_one_iff] at hsnoc
        exact hsnoc.symm
      · intro hall x
        rw [leftIteratedInvComm_succ, invComm_eq_one_iff]
        have hmem : leftIteratedInvComm k (x ∘ Fin.castSucc) ∈ Subgroup.center G := by
          rw [← hker, π.map_leftIteratedInvComm]
          exact hall (π ∘ (x ∘ Fin.castSucc))
        exact (Subgroup.mem_center_iff.mp hmem (x (Fin.last (k + 1)))).symm
    rw [hstep, ← isNilpotent_and_nilpotencyClass_le_iff_forall_leftIteratedInvComm_eq_one
      (G ⧸ Subgroup.center G) k]
    constructor
    · rintro ⟨hNil, hle⟩
      have hQ : Group.IsNilpotent (G ⧸ Subgroup.center G) := inferInstance
      refine ⟨hQ, ?_⟩
      rw [Group.nilpotencyClass_quotient_center]
      omega
    · rintro ⟨hQ, hle⟩
      have hNil : Group.IsNilpotent G := Group.of_quotient_center_nilpotent hQ
      refine ⟨hNil, ?_⟩
      calc
        Group.nilpotencyClass G ≤ Group.nilpotencyClass (G ⧸ Subgroup.center G) + 1 :=
          Group.nilpotencyClass_le_of_ker_le_center π (le_of_eq (QuotientGroup.ker_mk' _))
        _ ≤ k + 1 := Nat.add_le_add_right hle 1

end Group

/-! ### 5. The compact nilpotent law question and unconditional $k = 0, 1$ theorems -/

namespace TopologicalGroup

section NilpotentLaw

universe u

/-- Continuity of `(f x, g x) ↦ Group.invComm (f x) (g x)` into a topological group. -/
@[fun_prop]
theorem continuous_invComm {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {f g : X → G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Group.invComm (f x) (g x)) := by
  simp only [Group.invComm_def]
  exact ((hf.inv.mul hg.inv).mul hf).mul hg

/-- Continuity of `Group.leftIteratedInvComm k : (Fin (k + 1) → G) → G` on a topological group. -/
@[fun_prop]
theorem continuous_leftIteratedInvComm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∀ k : ℕ, Continuous (Group.leftIteratedInvComm k : (Fin (k + 1) → G) → G)
  | 0 => continuous_apply 0
  | k + 1 => by
    have hpre : Continuous (fun x : Fin (k + 2) → G ↦ x ∘ Fin.castSucc) :=
      continuous_pi fun i ↦ continuous_apply (Fin.castSucc i)
    exact continuous_invComm ((continuous_leftIteratedInvComm k).comp hpre)
      (continuous_apply (Fin.last (k + 1)))

/-- The `k`-step nilpotent law locus `{x : Fin (k + 1) → G | Group.leftIteratedInvComm k x = 1}`
inside `Fin (k + 1) → G`. -/
def nilpotentLawLocus (G : Type*) [Group G] (k : ℕ) : Set (Fin (k + 1) → G) :=
  {x : Fin (k + 1) → G | Group.leftIteratedInvComm k x = 1}

/-- Definitional equation for `TopologicalGroup.nilpotentLawLocus`. -/
theorem nilpotentLawLocus_def (G : Type*) [Group G] (k : ℕ) :
    nilpotentLawLocus G k = {x : Fin (k + 1) → G | Group.leftIteratedInvComm k x = 1} :=
  rfl

/-- Membership in `TopologicalGroup.nilpotentLawLocus G k` holds iff
`Group.leftIteratedInvComm k x = 1`. -/
@[simp, grind =]
theorem mem_nilpotentLawLocus_iff {G : Type*} [Group G] {k : ℕ} {x : Fin (k + 1) → G} :
    x ∈ nilpotentLawLocus G k ↔ Group.leftIteratedInvComm k x = 1 :=
  Iff.rfl

/-- In a Hausdorff topological group `G`, the `k`-step nilpotent law locus `nilpotentLawLocus G k`
is closed in `Fin (k + 1) → G`. -/
theorem isClosed_nilpotentLawLocus (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (k : ℕ) :
    IsClosed (nilpotentLawLocus G k) :=
  isClosed_singleton.preimage (continuous_leftIteratedInvComm k)

/-- In a Hausdorff topological group `G`, `nilpotentLawLocus G k` is Borel measurable in
`(Fin (k + 1) → G, borel (Fin (k + 1) → G))`. -/
theorem measurableSet_nilpotentLawLocus (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (k : ℕ) :
    @MeasurableSet (Fin (k + 1) → G) (borel (Fin (k + 1) → G)) (nilpotentLawLocus G k) := by
  let mP : MeasurableSpace (Fin (k + 1) → G) := borel (Fin (k + 1) → G)
  have hB : BorelSpace (Fin (k + 1) → G) := ⟨rfl⟩
  exact (isClosed_nilpotentLawLocus G k).measurableSet

/-- The **Martino–Tointon–Valiunas–Ventura nilpotent law question** for a compact Hausdorff
topological group `G` at step `k : ℕ`: if the `k`-step nilpotent law locus `nilpotentLawLocus G k`
has strictly positive normalized Haar measure in `Fin (k + 1) → G`, then `G` contains an open
nilpotent subgroup `H` of nilpotency class at most `k`. -/
@[nolint unusedArguments]
def NilpotentLawQuestionFor (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (k : ℕ) : Prop :=
  0 < haarProbMeasure (Fin (k + 1) → G) (nilpotentLawLocus G k) →
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ k

/-- Definitional equation for `TopologicalGroup.NilpotentLawQuestionFor`. -/
theorem nilpotentLawQuestionFor_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (k : ℕ) :
    NilpotentLawQuestionFor G k =
      (0 < haarProbMeasure (Fin (k + 1) → G) (nilpotentLawLocus G k) →
        ∃ H : Subgroup G, IsOpen (H : Set G) ∧ Group.IsNilpotent H ∧
          Group.nilpotencyClass H ≤ k) :=
  rfl

/-- Unfolding equivalence for `TopologicalGroup.NilpotentLawQuestionFor`. -/
@[simp, grind =]
theorem nilpotentLawQuestionFor_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (k : ℕ) :
    NilpotentLawQuestionFor G k ↔
      (0 < haarProbMeasure (Fin (k + 1) → G) (nilpotentLawLocus G k) →
        ∃ H : Subgroup G, IsOpen (H : Set G) ∧ Group.IsNilpotent H ∧
          Group.nilpotencyClass H ≤ k) :=
  Iff.rfl

/-- The global **Martino–Tointon–Valiunas–Ventura nilpotent law question** at step `k : ℕ` across
all compact Hausdorff topological groups `G : Type u`. -/
def NilpotentLawQuestion (k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], NilpotentLawQuestionFor G k

/-- Definitional equation for `TopologicalGroup.NilpotentLawQuestion`. -/
theorem nilpotentLawQuestion_def (k : ℕ) :
    NilpotentLawQuestion.{u} k =
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [T2Space G], NilpotentLawQuestionFor G k :=
  rfl

/-- Unfolding equivalence for `TopologicalGroup.NilpotentLawQuestion`. -/
@[simp, grind =]
theorem nilpotentLawQuestion_iff (k : ℕ) :
    NilpotentLawQuestion.{u} k ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [T2Space G], NilpotentLawQuestionFor G k :=
  Iff.rfl

/-- **Hofmann–Russo commuting-pair theorem (`haarProbMeasure` form)**: if the commuting-pair locus
`{p : G × G | Group.invComm p.1 p.2 = 1}` in a compact Hausdorff topological group `G` has strictly
positive normalized Haar measure on `G × G`, then `G` contains an open commutative subgroup
`H ≤ G`. -/
theorem exists_isOpen_isMulCommutative_subgroup_of_commutingPairs_haarProbMeasure_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hpos : 0 < haarProbMeasure (G × G) {p : G × G | Group.invComm p.1 p.2 = 1}) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsMulCommutative H := by
  set C : Set (G × G) := {p : G × G | Group.invComm p.1 p.2 = 1}
  have hCcl : IsClosed C :=
    isClosed_singleton.preimage (continuous_invComm continuous_fst continuous_snd)
  obtain ⟨W, h1W, hWo, _, hWpos⟩ :=
    exists_isOpen_symm_haarProbMeasure_inter_iInter_mul_singleton_pos_of_isClosed hCcl hpos 3
  have hWnhds : W ∈ 𝓝 ((1 : G), (1 : G)) := hWo.mem_nhds h1W
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
  rcases hWnhds with ⟨V₁, hV₁, V₂, hV₂, hV₁V₂⟩
  obtain ⟨U, h1U, hUo, hUsymm, hUV⟩ :=
    exists_isOpen_symm_nhds_one_subset (Filter.inter_mem hV₁ hV₂)
  have hUUW : U ×ˢ U ⊆ W :=
    (prod_mono (hUV.trans inter_subset_left) (hUV.trans inter_subset_right)).trans hV₁V₂
  have hUcomm : ∀ g₁ ∈ U, ∀ g₂ ∈ U, Commute g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂
    have hg₁inv : g₁⁻¹ ∈ U := by rw [← hUsymm]; exact Set.inv_mem_inv.mpr hg₁
    have hg₂inv : g₂⁻¹ ∈ U := by rw [← hUsymm]; exact Set.inv_mem_inv.mpr hg₂
    let u : Fin 3 → G × G
      | 0 => (g₁⁻¹, 1)
      | 1 => (1, g₂⁻¹)
      | 2 => (g₁⁻¹, g₂⁻¹)
    have huW : ∀ i : Fin 3, u i ∈ W := fun i ↦ by
      fin_cases i
      · exact hUUW ⟨hg₁inv, h1U⟩
      · exact hUUW ⟨h1U, hg₂inv⟩
      · exact hUUW ⟨hg₁inv, hg₂inv⟩
    have hinter_pos := hWpos u huW
    have hne : (C ∩ ⋂ i : Fin 3, C * {u i}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, haarProbMeasure_empty] at hinter_pos
      exact lt_irrefl 0 hinter_pos
    rcases hne with ⟨⟨x₁, x₂⟩, hxC, hxInter⟩
    rw [mem_iInter] at hxInter
    have h10 : Group.invComm (x₁ * g₁) x₂ = 1 := by
      rcases hxInter 0 with ⟨⟨a₁, a₂⟩, haC, _, rfl, heq⟩
      dsimp [u] at heq
      injection heq with ha₁ ha₂
      have hx₁ : a₁ = x₁ * g₁ := eq_mul_of_mul_inv_eq ha₁
      have hx₂ : a₂ = x₂ := by simpa using ha₂
      subst hx₁ hx₂
      exact haC
    have h01 : Group.invComm x₁ (x₂ * g₂) = 1 := by
      rcases hxInter 1 with ⟨⟨a₁, a₂⟩, haC, _, rfl, heq⟩
      dsimp [u] at heq
      injection heq with ha₁ ha₂
      have hx₁ : a₁ = x₁ := by simpa using ha₁
      have hx₂ : a₂ = x₂ * g₂ := eq_mul_of_mul_inv_eq ha₂
      subst hx₁ hx₂
      exact haC
    have h11 : Group.invComm (x₁ * g₁) (x₂ * g₂) = 1 := by
      rcases hxInter 2 with ⟨⟨a₁, a₂⟩, haC, _, rfl, heq⟩
      dsimp [u] at heq
      injection heq with ha₁ ha₂
      have hx₁ : a₁ = x₁ * g₁ := eq_mul_of_mul_inv_eq ha₁
      have hx₂ : a₂ = x₂ * g₂ := eq_mul_of_mul_inv_eq ha₂
      subst hx₁ hx₂
      exact haC
    exact Group.invComm_eq_one_iff.mp (Group.invComm_eq_one_of_four_translates hxC h10 h01 h11)
  refine ⟨Subgroup.closure U, ?_,
    Subgroup.isMulCommutative_closure fun x hx y hy _ ↦ hUcomm x hx y hy⟩
  exact (Subgroup.closure U).isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (hUo.mem_nhds h1U) Subgroup.subset_closure)

/-- **Hofmann–Russo commuting-pair theorem (general Haar measure form)**: for any Borel Haar
measure `μ` on `G × G` over a compact Hausdorff topological group `G`, if
`0 < μ {p : G × G | Group.invComm p.1 p.2 = 1}`, then `G` contains an open commutative subgroup
`H ≤ G`. -/
theorem exists_isOpen_isMulCommutative_subgroup_of_commutingPairs_haar_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace (G × G)] [BorelSpace (G × G)] (μ : Measure (G × G))
    [μ.IsHaarMeasure] (hpos : 0 < μ {p : G × G | Group.invComm p.1 p.2 = 1}) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsMulCommutative H :=
  exists_isOpen_isMulCommutative_subgroup_of_commutingPairs_haarProbMeasure_pos
    ((haar_pos_iff_haarProbMeasure_pos μ _).mp hpos)

private def finOneContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (Fin 1 → G) ≃ₜ* G where
  toFun f := f 0
  invFun g _ := g
  left_inv f := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

private def finTwoContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (Fin 2 → G) ≃ₜ* G × G where
  toFun f := (f 0, f 1)
  invFun p := Fin.cases p.1 (fun _ ↦ p.2)
  left_inv f := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · rw [Subsingleton.elim j 0]; rfl
  right_inv p := by ext <;> rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ Fin.cases continuous_fst (fun _ ↦ continuous_snd) i

/-- **Unconditional base case `k = 0` (`NilpotentLawQuestionFor G 0`)**: in any compact Hausdorff
topological group `G`, if `nilpotentLawLocus G 0` has positive Haar measure in `Fin 1 → G`, then
the trivial subgroup `⊥ ≤ G` is open and nilpotent of nilpotency class `0`. -/
theorem nilpotentLawQuestionFor_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    NilpotentLawQuestionFor G 0 := by
  intro hpos
  have hpre : finOneContinuousMulEquiv G ⁻¹' {(1 : G)} = nilpotentLawLocus G 0 := by
    ext x
    simp [finOneContinuousMulEquiv, nilpotentLawLocus]
  rw [← hpre, haarProbMeasure_preimage_continuousMulEquiv] at hpos
  let mG : MeasurableSpace G := borel G
  have hB : BorelSpace G := ⟨rfl⟩
  have hLC : LocallyCompactSpace G :=
    (⊤ : TopologicalSpace.PositiveCompacts G).locallyCompactSpace_of_group
  have h1m : MeasurableSet ({(1 : G)} : Set G) := isClosed_singleton.measurableSet
  have hnhds : ({(1 : G)} : Set G) / {(1 : G)} ∈ 𝓝 (1 : G) :=
    Measure.div_mem_nhds_one_of_haar_pos_ne_top (Measure.haarProbMeasure G) {(1 : G)} h1m hpos
      (measure_ne_top _ _)
  simp only [div_singleton, div_one, image_id'] at hnhds
  refine ⟨⊥, (⊥ : Subgroup G).isOpen_of_mem_nhds (g := 1) (by simpa using hnhds),
    inferInstance, ?_⟩
  rw [Group.nilpotencyClass_zero_iff_subsingleton.mpr inferInstance]

/-- **Unconditional global base case `k = 0` (`NilpotentLawQuestion 0`)**. -/
theorem nilpotentLawQuestion_zero : NilpotentLawQuestion.{u} 0 :=
  fun G _ _ _ _ _ ↦ nilpotentLawQuestionFor_zero G

/-- **Hofmann–Russo theorem as `NilpotentLawQuestionFor G 1`**: in any compact Hausdorff
topological group `G`, positive normalized Haar measure of `nilpotentLawLocus G 1` in `Fin 2 → G`
forces `G` to contain an open subgroup that is nilpotent of nilpotency class at most `1`. -/
theorem nilpotentLawQuestionFor_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    NilpotentLawQuestionFor G 1 := by
  intro hpos
  have hpre :
      finTwoContinuousMulEquiv G ⁻¹' {p : G × G | Group.invComm p.1 p.2 = 1} =
        nilpotentLawLocus G 1 := by
    ext x
    rfl
  rw [← hpre, haarProbMeasure_preimage_continuousMulEquiv] at hpos
  obtain ⟨H, hHo, hHcomm⟩ :=
    exists_isOpen_isMulCommutative_subgroup_of_commutingPairs_haarProbMeasure_pos hpos
  refine ⟨H, hHo, inferInstance, ?_⟩
  exact Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr hHcomm

/-- **Unconditional global `k = 1` theorem (`NilpotentLawQuestion 1`, Hofmann–Russo)**. -/
theorem nilpotentLawQuestion_one : NilpotentLawQuestion.{u} 1 :=
  fun G _ _ _ _ _ ↦ nilpotentLawQuestionFor_one G

end NilpotentLaw

end TopologicalGroup

/-! ### 6. Concrete overlap, positivity-sharpness, and non-abelian compact witnesses -/

section Witnesses

namespace MeasureTheory

/-- Explicit uniform multi-translate inclusion for `[0, 1] ⊆ ℝ`: for every `k : ℕ` and all shifts
`u : Fin k → ℝ` in the open symmetric interval `Ioo (-1 / 4) (1 / 4)`, the core interval
`[1 / 4, 3 / 4]` lies inside `[0, 1] ∩ ⋂ i : Fin k, (u i +ᵥ [0, 1])`. -/
theorem Icc_quarter_subset_Icc_zero_one_inter_iInter_vadd (k : ℕ) (u : Fin k → ℝ)
    (hu : ∀ i, u i ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 ∩ ⋂ i : Fin k, u i +ᵥ Icc (0 : ℝ) 1 := by
  intro x hx
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, mem_iInter.mpr fun i ↦ ?_⟩
  have hui := hu i
  refine ⟨x - u i, ⟨by linarith [hx.1, hui.2], by linarith [hx.2, hui.1]⟩, ?_⟩
  simp

/-- Concrete multi-translate overlap witness on `(ℝ, +)` with Lebesgue measure `volume`:
`Ioo (-1 / 4) (1 / 4)` is an open symmetric neighborhood of `0` on which every `k`-fold shifted
intersection of `[0, 1]` has Lebesgue measure at least `1 / 2 > 0`. -/
theorem volume_Icc_zero_one_inter_iInter_vadd_pos (k : ℕ) :
    (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧
      IsOpen (Ioo (-1 / 4 : ℝ) (1 / 4)) ∧
      -Ioo (-1 / 4 : ℝ) (1 / 4) = Ioo (-1 / 4 : ℝ) (1 / 4) ∧
      ∀ u : Fin k → ℝ, (∀ i, u i ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) →
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          (volume : Measure ℝ) (Icc (0 : ℝ) 1 ∩ ⋂ i : Fin k, u i +ᵥ Icc (0 : ℝ) 1) ∧
        0 < (volume : Measure ℝ) (Icc (0 : ℝ) 1 ∩ ⋂ i : Fin k, u i +ᵥ Icc (0 : ℝ) 1) := by
  refine ⟨by norm_num, isOpen_Ioo, ?_, fun u hu ↦ ?_⟩
  · ext x
    simp only [Set.mem_neg, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  · have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤
        (volume : Measure ℝ) (Icc (0 : ℝ) 1 ∩ ⋂ i : Fin k, u i +ᵥ Icc (0 : ℝ) 1) := by
      calc
        ENNReal.ofReal (1 / 2 : ℝ) = (volume : Measure ℝ) (Icc (1 / 4 : ℝ) (3 / 4)) := by
          rw [Real.volume_Icc]
          norm_num
        _ ≤ (volume : Measure ℝ) (Icc (0 : ℝ) 1 ∩ ⋂ i : Fin k, u i +ᵥ Icc (0 : ℝ) 1) :=
          measure_mono (Icc_quarter_subset_Icc_zero_one_inter_iInter_vadd k u hu)
    exact ⟨hle, lt_of_lt_of_le (by positivity) hle⟩

/-- **Sharpness of the positivity hypothesis `0 < μ E` on `(ℝ, +)`**: the rational subset
`Set.range (Rat.cast : ℚ → ℝ) ⊆ ℝ` is Borel measurable of finite Lebesgue measure `0 < ∞` (failing
only `0 < volume E`), yet every neighborhood `V ∈ 𝓝 (0 : ℝ)` contains a shift `u ∈ V` for which
`ℚ ∩ (u +ᵥ ℚ) = ∅`. -/
theorem exists_mem_nhds_zero_range_ratCast_inter_vadd_eq_empty :
    MeasurableSet (Set.range (Rat.cast : ℚ → ℝ)) ∧
      (volume : Measure ℝ) (Set.range (Rat.cast : ℚ → ℝ)) = 0 ∧
      ∀ V ∈ 𝓝 (0 : ℝ), ∃ u ∈ V,
        Set.range (Rat.cast : ℚ → ℝ) ∩ (u +ᵥ Set.range (Rat.cast : ℚ → ℝ)) = ∅ := by
  have hcnt : (Set.range (Rat.cast : ℚ → ℝ)).Countable := countable_range _
  refine ⟨hcnt.measurableSet, hcnt.measure_zero volume, fun V hV ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / ε)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := Real.sqrt 2 / ((n : ℝ) + 1)
  have hu_pos : 0 < u := div_pos (Real.sqrt_pos.mpr zero_lt_two) hn1
  have hu_lt : u < ε := by
    rw [div_lt_iff₀ hn1]
    have h1 : Real.sqrt 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    linarith
  have huV : u ∈ V := hball (by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt)
  have hirr : Irrational u := by
    have hq : ((n + 1 : ℚ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [show u = Real.sqrt 2 / ((n + 1 : ℚ) : ℝ) by rw [hq]]
    exact irrational_sqrt_two.div_ratCast (by positivity)
  refine ⟨u, huV, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨q₁, rfl⟩, ⟨y, ⟨q₂, rfl⟩, hy⟩⟩
  change u + (q₂ : ℝ) = (q₁ : ℝ) at hy
  apply hirr
  refine ⟨q₁ - q₂, ?_⟩
  push_cast
  linarith

/-- On the compact unit additive circle `AddCircle (1 : ℝ)`, the normalized additive Haar
probability measure `Measure.addHaarProbMeasure (AddCircle (1 : ℝ))` coincides with `volume`. -/
theorem Measure.addHaarProbMeasure_addCircle_one_eq_volume :
    Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) = (volume : Measure (AddCircle (1 : ℝ))) := by
  have hprob : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  exact (Measure.eq_addHaarProbMeasure_of_isAddLeftInvariant
    (volume : Measure (AddCircle (1 : ℝ)))).symm

end MeasureTheory

namespace TopologicalAddGroup

/-- On `AddCircle (1 : ℝ)`, `TopologicalAddGroup.addHaarProbMeasure` agrees identically with
`volume`. -/
theorem addHaarProbMeasure_addCircle_one_eq_volume (s : Set (AddCircle (1 : ℝ))) :
    addHaarProbMeasure (AddCircle (1 : ℝ)) s = (volume : Measure (AddCircle (1 : ℝ))) s := by
  rw [addHaarProbMeasure_eq_of_borelSpace, Measure.addHaarProbMeasure_addCircle_one_eq_volume]

/-- Concrete evaluation on `AddCircle (1 : ℝ)`: the closed metric ball of radius `1 / 4` around `0`
has normalized additive Haar probability mass `1 / 2` (confirming nontriviality `0 < 1 / 2 < 1` and
positive multi-translate overlap for all `k : ℕ`). -/
theorem addHaarProbMeasure_closedBall_quarter_addCircle_one :
    addHaarProbMeasure (AddCircle (1 : ℝ)) (Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4)) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [addHaarProbMeasure_addCircle_one_eq_volume, AddCircle.volume_closedBall]
  norm_num

end TopologicalAddGroup

namespace TopologicalGroup

private def gl2F2TransvectionUpper : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private def gl2F2TransvectionLower : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

private lemma not_isNilpotent_gl2_zmod2 :
    ¬ Group.IsNilpotent ((Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) := by
  intro hNil
  let A := gl2F2TransvectionUpper
  let C := gl2F2TransvectionUpper * gl2F2TransvectionLower
  have hA2 : A ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hC3 : C ^ 3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hcop : (orderOf A).Coprime (orderOf C) :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hA2) <|
      Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hC3) (by decide)
  have hcomm : A * C = C * A := Group.IsNilpotent.commute_of_orderOf_coprime hcop
  have hval : ((A * C : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val) 0 0 =
      ((C * A : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).val) 0 0 :=
    congrArg (fun u : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ ↦ u.val 0 0) hcomm
  revert hval
  decide

/-- **Intended-domain non-vacuity witness for Hofmann–Russo (`k = 1`)**: the product
`Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ` is an infinite,
non-nilpotent compact Hausdorff topological group whose commuting-pair locus `nilpotentLawLocus _ 1`
has strictly positive normalized Haar measure, and on which `nilpotentLawQuestionFor_one` produces a
proper open abelian subgroup `H < ⊤`. -/
theorem exists_compact_t2_not_isNilpotent_nilpotentLawLocus_one_pos :
    Infinite (Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) ∧
      ¬ Group.IsNilpotent
          (Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) ∧
      0 < haarProbMeasure
          (Fin 2 → Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)
          (nilpotentLawLocus
            (Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) 1) ∧
      ∃ H : Subgroup (Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ),
        H < ⊤ ∧ IsOpen (H : Set (Multiplicative (AddCircle (1 : ℝ)) ×
          (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)) ∧ IsMulCommutative H := by
  let G := Multiplicative (AddCircle (1 : ℝ)) × (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ
  have hDiscUnits : DiscreteTopology ((Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ) :=
    Units.isEmbedding_embedProduct.discreteTopology
  have hInfCircle : Infinite (Multiplicative (AddCircle (1 : ℝ))) := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ Multiplicative.ofAdd (((1 / ((n : ℝ) + 2) : ℝ) : AddCircle (1 : ℝ))))
      fun m n hmn ↦ ?_
    have hcoe : (((1 / ((m : ℝ) + 2) : ℝ) : AddCircle (1 : ℝ))) =
        (((1 / ((n : ℝ) + 2) : ℝ) : AddCircle (1 : ℝ))) := Multiplicative.toAdd.injective hmn
    have hmI : (1 / ((m : ℝ) + 2) : ℝ) ∈ Ioc (0 : ℝ) (0 + 1) :=
      ⟨by positivity, by rw [zero_add]; exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hnI : (1 / ((n : ℝ) + 2) : ℝ) ∈ Ioc (0 : ℝ) (0 + 1) :=
      ⟨by positivity, by rw [zero_add]; exact div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have heq_real : (1 / ((m : ℝ) + 2) : ℝ) = (1 / ((n : ℝ) + 2) : ℝ) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc hmI hnI).mp hcoe
    have hmn_real : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
      exact inv_injective (by simpa [one_div] using heq_real)
    exact Nat.cast_injective (add_right_cancel hmn_real)
  have hNotNilG : ¬ Group.IsNilpotent G := fun hNil ↦
    not_isNilpotent_gl2_zmod2 <|
      Group.nilpotent_of_surjective (MonoidHom.snd (Multiplicative (AddCircle (1 : ℝ)))
        ((Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)) Prod.snd_surjective
  set S : Set G := Set.univ ×ˢ {(1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ)}
  have hSo : IsOpen S := isOpen_univ.prod (isOpen_discrete _)
  have hUo : IsOpen (Set.pi Set.univ fun _ : Fin 2 ↦ S) :=
    isOpen_set_pi finite_univ fun _ _ ↦ hSo
  have hUne : (Set.pi Set.univ fun _ : Fin 2 ↦ S).Nonempty :=
    ⟨1, fun _ _ ↦ ⟨trivial, rfl⟩⟩
  have hUsub : (Set.pi Set.univ fun _ : Fin 2 ↦ S) ⊆ nilpotentLawLocus G 1 := by
    intro x hx
    rcases hx 0 trivial with ⟨_, hx0⟩
    rcases hx 1 trivial with ⟨_, hx1⟩
    rw [mem_nilpotentLawLocus_iff, Group.leftIteratedInvComm_one, Group.invComm_eq_one_iff]
    refine Prod.ext ?_ ?_
    · exact mul_comm _ _
    · change (x 0).2 * (x 1).2 = (x 1).2 * (x 0).2
      rw [hx0, hx1]
  have hpos : 0 < haarProbMeasure (Fin 2 → G) (nilpotentLawLocus G 1) :=
    (haarProbMeasure_pos_of_isOpen hUo hUne).trans_le (haarProbMeasure_mono hUsub)
  obtain ⟨H, hHo, hHnil, hHcl⟩ := nilpotentLawQuestionFor_one G hpos
  have hHcomm : IsMulCommutative H := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hHcl
  have hHne : H ≠ ⊤ := fun htop ↦ by
    subst htop
    exact hNotNilG (Group.isNilpotent_top.mp hHnil)
  exact ⟨inferInstance, hNotNilG, hpos, H, hHne.lt_top, hHo, hHcomm⟩

end TopologicalGroup

end Witnesses
