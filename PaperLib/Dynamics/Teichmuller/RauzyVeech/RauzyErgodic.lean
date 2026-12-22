/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RauzyClass

import Mathlib.Analysis.PSeries
import PaperLib.Dynamics.Ergodic.ConservativeRecurrence

/-!
# Masur–Veech Ergodicity and Conservativity of Normalized Rauzy–Veech Induction

This module constructs the Kakutani skyscraper measure `PaperLib.Dynamics.rvTowerMeasure` and the
canonical infinite invariant measure `PaperLib.Dynamics.rvMasurVeechMeasure` on
`rauzyClass π₀ ×ˢ rvSimplex 𝒜` from the ergodic induced first-return system
`(rvSimplexCyl π₀ γ₀, rvInducedMap π₀ γ₀, rvInvMeasure π₀ γ₀)`, proves the Masur–Veech theorem
establishing invariance, conservativity, ergodicity, infinitude, and mutual absolute continuity
with counting measure times simplex Lebesgue measure, and derives almost-everywhere infinite
visitation and simultaneous open-target orbit density along Rauzy classes. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.rvClassSimplexMeasure`, `PaperLib.Dynamics.rvClassLebesgueMeasure`: product
  of counting measure on `rauzyClass π₀` with `rvSimplexMeasure 𝒜` and `rvSimplexLebesgue 𝒜`.
* `PaperLib.Dynamics.rvTowerMeasure`: Kakutani skyscraper suspension measure over any neat
  positive first-return loop `γ₀` at `π₀`.
* `PaperLib.Dynamics.rvMasurVeechMeasure`: canonical infinite invariant ergodic conservative
  measure for `rvNormStep` on `rauzyClass π₀ ×ˢ rvSimplex 𝒜`.

## Main results

* `PaperLib.Dynamics.rvClassSimplexMeasure_ac_rvClassLebesgueMeasure`,
  `PaperLib.Dynamics.rvClassLebesgueMeasure_ac_rvClassSimplexMeasure`: mutual absolute continuity
  of `rvClassSimplexMeasure π₀` and `rvClassLebesgueMeasure π₀`.
* `PaperLib.Dynamics.rvTowerMeasure_apply`, `PaperLib.Dynamics.rvTowerMeasure_compl_eq_zero`,
  `PaperLib.Dynamics.measurePreserving_rvNormStep_rvTowerMeasure`,
  `PaperLib.Dynamics.ergodic_rvNormStep_rvTowerMeasure`,
  `PaperLib.Dynamics.conservative_rvNormStep_rvTowerMeasure`,
  `PaperLib.Dynamics.rvTowerMeasure_ac_rvClassSimplexMeasure`,
  `PaperLib.Dynamics.rvClassSimplexMeasure_ac_rvTowerMeasure`,
  `PaperLib.Dynamics.rvTowerMeasure_univ_eq_top`: support, `rvNormStep`-invariance, ergodicity,
  conservativity, mutual absolute continuity with `rvClassSimplexMeasure π₀`, and infinite total
  mass of the Kakutani skyscraper measure `rvTowerMeasure π₀ γ₀`.
* `PaperLib.Dynamics.rvMasurVeechMeasure_compl_eq_zero`,
  `PaperLib.Dynamics.measurePreserving_rvNormStep_rvMasurVeechMeasure`,
  `PaperLib.Dynamics.ergodic_rvNormStep_rvMasurVeechMeasure`,
  `PaperLib.Dynamics.conservative_rvNormStep_rvMasurVeechMeasure`,
  `PaperLib.Dynamics.rvMasurVeechMeasure_univ_eq_top`,
  `PaperLib.Dynamics.rvMasurVeechMeasure_ac_rvClassSimplexMeasure`,
  `PaperLib.Dynamics.rvClassSimplexMeasure_ac_rvMasurVeechMeasure`,
  `PaperLib.Dynamics.exists_ergodic_invariant_measure_rvNormStep`: Masur–Veech theorem for
  normalized Rauzy–Veech induction.
* `PaperLib.Dynamics.ae_frequently_mem_rvNormStep_of_rvSimplexMeasure`,
  `PaperLib.Dynamics.ae_frequently_mem_rvNormStep_of_rvSimplexLebesgue`,
  `PaperLib.Dynamics.ae_forall_open_frequently_mem_rvNormStep`: almost-everywhere infinite
  visitation and simultaneous open-target orbit density along Rauzy classes.

## References

* H. Masur, *Interval exchange transformations and measured foliations*, Annals of Mathematics
  **115** (1982), no. 1, 169–200, `doi:10.2307/1971341`.
* W. A. Veech, *Gauss measures for transformations on the space of interval exchange maps*,
  Annals of Mathematics **115** (1982), no. 1, 201–242, `doi:10.2307/1971391`.
* A. Zorich, *Finite Gauss measure on the space of interval exchange transformations. Lyapunov
  exponents*, Annales de l'Institut Fourier **46** (1996), no. 2, 325–370,
  `doi:10.5802/aif.1517`.
* M. Viana, *Ergodic Theory of Interval Exchange Maps*, Revista Matemática Complutense **19**
  (2006), no. 1, 7–100, `doi:10.5209/rev_rema.2006.v19.n1.16621`.
* M. Einsiedler and T. Ward, *Ergodic Theory: with a view towards Number Theory*, Graduate Texts
  in Mathematics **259**, Springer, 2011, `doi:10.1007/978-0-85729-021-2`.
* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).

## Tags

Rauzy–Veech induction, Masur–Veech measure, Kakutani skyscraper, ergodicity, conservativity,
interval exchange transformation
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology
open _root_.Dynamics

namespace PaperLib.Dynamics

/-! ### 1. Masur–Veech Tower Measure and Ergodicity (Masur 1982, Veech 1982) -/

section TowerAndErgodicity

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Product of counting measure on `rauzyClass π₀` and `rvSimplexMeasure 𝒜` on
`PermPair 𝒜 × (𝒜 → ℝ)`. -/
@[expose] noncomputable def rvClassSimplexMeasure (π₀ : PermPair 𝒜) :
    Measure (PermPair 𝒜 × (𝒜 → ℝ)) :=
  (Measure.count.restrict (rauzyClass π₀)).prod (rvSimplexMeasure 𝒜)

/-- Definitional formula for `PaperLib.Dynamics.rvClassSimplexMeasure`. -/
lemma rvClassSimplexMeasure_def (π₀ : PermPair 𝒜) :
    rvClassSimplexMeasure π₀ =
      (Measure.count.restrict (rauzyClass π₀)).prod (rvSimplexMeasure 𝒜) := rfl

/-- Evaluation of `rvClassSimplexMeasure π₀` on a product rectangle `S ×ˢ T`. -/
@[simp, grind =] lemma rvClassSimplexMeasure_prod (π₀ : PermPair 𝒜)
    (S : Set (PermPair 𝒜)) (T : Set (𝒜 → ℝ)) :
    rvClassSimplexMeasure π₀ (S ×ˢ T) =
      Measure.count (S ∩ rauzyClass π₀) * rvSimplexMeasure 𝒜 T := by
  rw [rvClassSimplexMeasure_def, Measure.prod_prod,
    Measure.restrict_apply (MeasurableSet.of_discrete)]

/-- Product of counting measure on `rauzyClass π₀` and `rvSimplexLebesgue 𝒜` on
`PermPair 𝒜 × (𝒜 → ℝ)`. -/
@[expose] noncomputable def rvClassLebesgueMeasure (π₀ : PermPair 𝒜) :
    Measure (PermPair 𝒜 × (𝒜 → ℝ)) :=
  (Measure.count.restrict (rauzyClass π₀)).prod (rvSimplexLebesgue 𝒜)

/-- Definitional formula for `PaperLib.Dynamics.rvClassLebesgueMeasure`. -/
lemma rvClassLebesgueMeasure_def (π₀ : PermPair 𝒜) :
    rvClassLebesgueMeasure π₀ =
      (Measure.count.restrict (rauzyClass π₀)).prod (rvSimplexLebesgue 𝒜) := rfl

/-- Evaluation of `rvClassLebesgueMeasure π₀` on a product rectangle `S ×ˢ T`. -/
@[simp, grind =] lemma rvClassLebesgueMeasure_prod (π₀ : PermPair 𝒜)
    (S : Set (PermPair 𝒜)) (T : Set (𝒜 → ℝ)) :
    rvClassLebesgueMeasure π₀ (S ×ˢ T) =
      Measure.count (S ∩ rauzyClass π₀) * rvSimplexLebesgue 𝒜 T := by
  rw [rvClassLebesgueMeasure_def, Measure.prod_prod,
    Measure.restrict_apply (MeasurableSet.of_discrete)]

/-- Product measures `rvClassSimplexMeasure π₀` and `rvClassLebesgueMeasure π₀` are mutually
absolutely continuous. -/
theorem rvClassSimplexMeasure_ac_rvClassLebesgueMeasure (π₀ : PermPair 𝒜) :
    rvClassSimplexMeasure π₀ ≪ rvClassLebesgueMeasure π₀ :=
  Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
    rvSimplexMeasure_ac_rvSimplexLebesgue

/-- Converse absolute continuity between `rvClassLebesgueMeasure π₀` and
`rvClassSimplexMeasure π₀`. -/
theorem rvClassLebesgueMeasure_ac_rvClassSimplexMeasure (π₀ : PermPair 𝒜) :
    rvClassLebesgueMeasure π₀ ≪ rvClassSimplexMeasure π₀ :=
  Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
    rvSimplexLebesgue_ac_rvSimplexMeasure

/-- Kakutani skyscraper suspension measure on `PermPair 𝒜 × (𝒜 → ℝ)` built over the induced
first-return system `(rvSimplexCyl π₀ γ₀, rvInducedMap π₀ γ₀, rvInvMeasure π₀ γ₀)`. -/
@[expose] noncomputable def rvTowerMeasure (π₀ : PermPair 𝒜) (γ₀ : List Bool) :
    Measure (PermPair 𝒜 × (𝒜 → ℝ)) :=
  Measure.sum fun k : ℕ ↦
    ((rvInvMeasure π₀ γ₀).restrict
        {x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length}).map
      fun x ↦ rvNormStep^[k] (π₀, x)

/-- Definitional formula for `PaperLib.Dynamics.rvTowerMeasure`. -/
lemma rvTowerMeasure_def (π₀ : PermPair 𝒜) (γ₀ : List Bool) :
    rvTowerMeasure π₀ γ₀ = Measure.sum fun k : ℕ ↦
      ((rvInvMeasure π₀ γ₀).restrict
          {x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length}).map
        fun x ↦ rvNormStep^[k] (π₀, x) := rfl

private lemma measurableSet_length_gt_rvInducedWord {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) (k : ℕ) :
    MeasurableSet {x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length} :=
  measurableSet_preimage_rvInducedWord hπ₀ hm hγ₀_ne {η : List Bool | k < η.length}

private lemma measurable_rvNormStep_iterate_pair (π₀ : PermPair 𝒜) (k : ℕ) :
    Measurable fun x : 𝒜 → ℝ ↦ rvNormStep^[k] (π₀, x) :=
  (measurable_rvNormStep.iterate k).comp (measurable_const.prodMk measurable_id)

/-- Evaluation formula for `rvTowerMeasure π₀ γ₀` on any measurable set. -/
lemma rvTowerMeasure_apply (π₀ : PermPair 𝒜) (γ₀ : List Bool)
    {S : Set (PermPair 𝒜 × (𝒜 → ℝ))} (hS : MeasurableSet S) :
    rvTowerMeasure π₀ γ₀ S =
      ∑' k : ℕ, rvInvMeasure π₀ γ₀
        ({x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length} ∩
          (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S) := by
  rw [rvTowerMeasure_def, Measure.sum_apply _ hS]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.map_apply (measurable_rvNormStep_iterate_pair π₀ k) hS,
    Measure.restrict_apply ((measurable_rvNormStep_iterate_pair π₀ k) hS), Set.inter_comm]

private noncomputable def rvGoodReturnSet (π₀ : PermPair 𝒜) (γ₀ : List Bool) : Set (𝒜 → ℝ) :=
  ⋃ η ∈ {η : List Bool | IsFirstReturnWord π₀ γ₀ η}, rvSimplexCyl π₀ (η ++ γ₀)

private lemma measurableSet_rvGoodReturnSet {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    MeasurableSet (rvGoodReturnSet π₀ γ₀) :=
  MeasurableSet.biUnion (Set.to_countable _) fun η _ ↦ measurableSet_rvSimplexCyl hπ₀ hm (η ++ γ₀)

private lemma rvGoodReturnSet_subset {π₀ : PermPair 𝒜} (hπ₀ : IsIrreduciblePermPair π₀)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    rvGoodReturnSet π₀ γ₀ ⊆ rvSimplexCyl π₀ γ₀ := by
  intro x hx; obtain ⟨η, hη, hxη⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨σ, hσ⟩ := hη.1
  refine ⟨hxη.1, ?_⟩; rw [← hσ, List.append_assoc] at hxη
  exact rvCylinder_append_subset hπ₀ hm γ₀ _ hxη.2

private lemma rvInvMeasure_compl_rvGoodReturnSet {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    rvInvMeasure π₀ γ₀ (rvGoodReturnSet π₀ γ₀)ᶜ = 0 := by
  have href0 : rvRefMeasure π₀ γ₀ (rvGoodReturnSet π₀ γ₀)ᶜ = 0 := by
    rw [rvRefMeasure_def, smul_apply,
      Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ₀ hm γ₀)]
    have hset : (rvGoodReturnSet π₀ γ₀)ᶜ ∩ rvSimplexCyl π₀ γ₀ =
        rvSimplexCyl π₀ γ₀ \
          ⋃ η ∈ {η : List Bool | IsFirstReturnWord π₀ γ₀ η}, rvSimplexCyl π₀ (η ++ γ₀) := by
      ext x; simp [rvGoodReturnSet, and_comm]
    rw [hset, ae_exists_firstReturnWord_rvSimplexCyl hπ₀ hm hunb, smul_zero]
  have hle := rvInvMeasure_le_smul_rvRefMeasure hπ₀ hm hγ₀_pos hunb (rvGoodReturnSet π₀ γ₀)ᶜ
  rw [smul_apply, href0, smul_zero] at hle; exact nonpos_iff_eq_zero.mp hle

private lemma rvInvMeasure_ae_isInfinitelyRauzyInducible {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ x ∂(rvInvMeasure π₀ γ₀), IsInfinitelyRauzyInducible π₀ x := by
  obtain ⟨H, _, hH_null, hH_sub⟩ :=
    exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
  have hH_meas : MeasurableSet (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) :=
    MeasurableSet.iUnion fun i ↦ (H i).isClosed_of_finiteDimensional.measurableSet
  have hcone_sub : rvConeOver (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) ⊆
      ⋃ i : ℕ, (H i : Set (𝒜 → ℝ)) := by
    rintro x ⟨hxU, hxpos⟩; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
    have hsmul : x = ietTotalLength x • rvProj x := by
      rw [rvProj_def, smul_smul, mul_inv_cancel₀ (ietTotalLength_pos_of_pos hxpos).ne', one_smul]
    exact Set.mem_iUnion.mpr ⟨i, hsmul ▸ (H i).smul_mem _ hi⟩
  have hS_simp : rvSimplexMeasure 𝒜 (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) = 0 := by
    rw [rvSimplexMeasure_eq_zero_iff_volume_cone hH_meas]; exact measure_mono_null hcone_sub hH_null
  have hH_inv : rvInvMeasure π₀ γ₀ (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) = 0 := by
    have href : rvRefMeasure π₀ γ₀ (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) = 0 := by
      rw [rvRefMeasure_def, smul_apply, Measure.restrict_apply hH_meas,
        measure_mono_null Set.inter_subset_left hS_simp, smul_zero]
    have hle := rvInvMeasure_le_smul_rvRefMeasure hπ₀ hm hγ₀_pos hunb (⋃ i : ℕ, (H i : Set (𝒜 → ℝ)))
    rw [smul_apply, href, smul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ by
    by_cases hxG : x ∈ rvGoodReturnSet π₀ γ₀
    · exact Or.inr (hH_sub ⟨(rvGoodReturnSet_subset hπ₀ hm γ₀ hxG).1.1, hx⟩)
    · exact Or.inl hxG)
    (measure_union_null (rvInvMeasure_compl_rvGoodReturnSet hπ₀ hm hγ₀_pos hunb) hH_inv)

private lemma rvNormStep_iterate_rvInducedWord {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) {x : 𝒜 → ℝ} (hx : x ∈ rvGoodReturnSet π₀ γ₀) :
    let η := rvInducedWord π₀ γ₀ x
    IsFirstReturnWord π₀ γ₀ η ∧ x ∈ rvSimplexCyl π₀ (η ++ γ₀) ∧ 1 ≤ η.length ∧
    rvInducedMap π₀ γ₀ x ∈ rvSimplexCyl π₀ γ₀ ∧
    rvNormStep^[η.length] (π₀, x) = (π₀, rvInducedMap π₀ γ₀ x) := by
  obtain ⟨η', hη', hxη'⟩ := Set.mem_iUnion₂.mp hx
  have hW : rvInducedWord π₀ γ₀ x = η' := rvInducedWord_of_mem hπ₀ hm hγ₀_ne hη' hxη'
  have hlen : 1 ≤ η'.length := by
    have := hη'.1.length_le; have := List.length_pos_of_ne_nil hγ₀_ne; omega
  have hx_img : x ∈ rvProjAction (rvPathMatReal η' π₀) '' rvSimplexCyl π₀ γ₀ := by
    rwa [← rvSimplexCyl_append_eq_projAction hπ₀ hm hη'.2.1]
  obtain ⟨y, hy, rfl⟩ := hx_img
  have hF := (rvInducedMap_projAction hπ₀ hm hγ₀_ne hη' hy).1
  have hstep := rvNormStep_projAction hπ₀ hm η' hy.1.1
  rw [hη'.2.1, rvProj_eq_self hy.1] at hstep
  refine ⟨by rwa [hW], by rwa [hW], by rwa [hW], by rwa [hF], ?_⟩
  rw [hW, hstep, hF]

private lemma rvNormStep_iterate_lt_mem_class_simplex {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) {x : 𝒜 → ℝ} (hx : x ∈ rvGoodReturnSet π₀ γ₀) {k : ℕ}
    (hk : k < (rvInducedWord π₀ γ₀ x).length) :
    rvNormStep^[k] (π₀, x) ∈ rauzyClass π₀ ×ˢ rvSimplex 𝒜 := by
  obtain ⟨-, hxη, -, -, -⟩ := rvNormStep_iterate_rvInducedWord hπ₀ hm hγ₀_ne hx
  set η := rvInducedWord π₀ γ₀ x; obtain ⟨hxΔ, z, hzpos, hxz⟩ := hxη
  let η₁ := η.take k; let η₂ := η.drop k ++ γ₀
  let z₁ : 𝒜 → ℝ := rvPathMatReal η₂ (fvPathPerm η₁ π₀) *ᵥ z
  have hz₁ : IsPosLengthVec z₁ :=
    (rvIter_of_mulVec_rvPathMat (isIrred_fvPathPerm hπ₀ hm η₁) hm η₂ hzpos).1
  have hmat : rvPathMatReal (η ++ γ₀) π₀ =
      rvPathMatReal η₁ π₀ * rvPathMatReal η₂ (fvPathPerm η₁ π₀) := by
    rw [show η ++ γ₀ = η₁ ++ η₂ by simp only [η₁, η₂, ← List.append_assoc, List.take_append_drop],
      rvPathMatReal_append]
  have hx_eq : x = rvProjAction (rvPathMatReal η₁ π₀) z₁ := by
    have hxz' : rvPathMatReal (η ++ γ₀) π₀ *ᵥ z = x := hxz
    rw [hmat, ← Matrix.mulVec_mulVec] at hxz'
    rw [rvProjAction_def, show rvPathMatReal η₁ π₀ *ᵥ z₁ = x from hxz', rvProj_eq_self hxΔ]
  rw [hx_eq, ← List.length_take_of_le hk.le, rvNormStep_projAction hπ₀ hm η₁ hz₁]
  exact ⟨⟨η₁, rfl⟩, rvProj_mem_rvSimplex hz₁⟩

/-- The tower measure `rvTowerMeasure π₀ γ₀` is concentrated on `rauzyClass π₀ ×ˢ rvSimplex 𝒜`. -/
theorem rvTowerMeasure_compl_eq_zero {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    rvTowerMeasure π₀ γ₀ (rauzyClass π₀ ×ˢ rvSimplex 𝒜)ᶜ = 0 := by
  rw [rvTowerMeasure_apply π₀ γ₀ ((measurableSet_rauzyClass π₀).prod measurableSet_rvSimplex).compl]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  have hsub : {x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length} ∩
      (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' (rauzyClass π₀ ×ˢ rvSimplex 𝒜)ᶜ ⊆
      (rvGoodReturnSet π₀ γ₀)ᶜ := fun x ⟨hk, hxnot⟩ hxG ↦
    hxnot (rvNormStep_iterate_lt_mem_class_simplex hπ₀ hm hunb.1 hxG hk)
  exact measure_mono_null hsub (rvInvMeasure_compl_rvGoodReturnSet hπ₀ hm hγ₀_pos hunb)

/-- `rvNormStep` preserves the Kakutani skyscraper measure `rvTowerMeasure π₀ γ₀`. -/
theorem measurePreserving_rvNormStep_rvTowerMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    MeasurePreserving rvNormStep (rvTowerMeasure π₀ γ₀) (rvTowerMeasure π₀ γ₀) := by
  refine ⟨measurable_rvNormStep, Measure.ext fun S hS ↦ ?_⟩
  set ν₀ := rvInvMeasure π₀ γ₀; set F := rvInducedMap π₀ γ₀
  set N : (𝒜 → ℝ) → ℕ := fun x ↦ (rvInducedWord π₀ γ₀ x).length
  set G := rvGoodReturnSet π₀ γ₀
  have hG_null : ν₀ Gᶜ = 0 := rvInvMeasure_compl_rvGoodReturnSet hπ₀ hm hγ₀_pos hunb
  have hF_mp := measurePreserving_rvInducedMap_rvInvMeasure hπ₀ hm hγ₀_pos hunb
  rw [Measure.map_apply measurable_rvNormStep hS,
    rvTowerMeasure_apply π₀ γ₀ (measurable_rvNormStep hS), rvTowerMeasure_apply π₀ γ₀ hS]
  -- Step 1: Split each level `k` into interior (`k + 1 < N x`) and returning (`N x = k + 1`) parts.
  have hsplit : ∀ k : ℕ,
      ν₀ ({x : 𝒜 → ℝ | k < N x} ∩ (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' (rvNormStep ⁻¹' S)) =
        ν₀ ({x : 𝒜 → ℝ | k + 1 < N x} ∩ (fun x ↦ rvNormStep^[k + 1] (π₀, x)) ⁻¹' S) +
        ν₀ ({x ∈ G | N x = k + 1} ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S)) := by
    intro k
    rw [show (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' (rvNormStep ⁻¹' S) =
      (fun x ↦ rvNormStep^[k + 1] (π₀, x)) ⁻¹' S from by ext x; simp [Function.iterate_succ_apply']]
    let A := {x : 𝒜 → ℝ | k + 1 < N x} ∩ (fun x ↦ rvNormStep^[k + 1] (π₀, x)) ⁻¹' S
    let B := {x : 𝒜 → ℝ | N x = k + 1} ∩ (fun x ↦ rvNormStep^[k + 1] (π₀, x)) ⁻¹' S
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦
      absurd h2 (ne_of_gt h1)
    have hAB_union : {x : 𝒜 → ℝ | k < N x} ∩ (fun x ↦ rvNormStep^[k + 1] (π₀, x)) ⁻¹' S =
        A ∪ B := by
      ext x; simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
      exact ⟨fun ⟨hk, hxS⟩ ↦ (eq_or_lt_of_le hk).elim (fun h ↦ Or.inr ⟨h.symm, hxS⟩)
          (fun h ↦ Or.inl ⟨h, hxS⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨lt_trans (Nat.lt_succ_self k) h1, h2⟩)
          fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ Nat.lt_succ_self k, h2⟩⟩
    rw [hAB_union, measure_union hAB_disj ((measurableSet_preimage_rvInducedWord hπ₀ hm hunb.1
      {η | η.length = k + 1}).inter ((measurable_rvNormStep_iterate_pair π₀ (k + 1)) hS))]
    congr 1; refine measure_congr ?_
    filter_upwards [ae_iff.mpr hG_null] with x hxG
    have hstep := (rvNormStep_iterate_rvInducedWord hπ₀ hm hunb.1 hxG).2.2.2.2
    simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, show x ∈ G from hxG,
      true_and]
    exact and_congr_right fun hN ↦ by
      have : rvNormStep^[k + 1] (π₀, x) = (π₀, F x) := by rw [← hN]; exact hstep
      change rvNormStep^[k + 1] (π₀, x) ∈ S ↔ (π₀, F x) ∈ S; rw [this]
  have hsum1 : ∑' k : ℕ, ν₀ ({x : 𝒜 → ℝ | k < N x} ∩
        (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' (rvNormStep ⁻¹' S)) =
      (∑' k : ℕ, ν₀ ({x : 𝒜 → ℝ | k + 1 < N x} ∩ (fun x ↦ rvNormStep^[k + 1] (π₀, x)) ⁻¹' S)) +
      (∑' k : ℕ, ν₀ ({x ∈ G | N x = k + 1} ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S))) :=
    (tsum_congr hsplit).trans (Summable.tsum_add CompleteLattice.summable CompleteLattice.summable)
  -- Step 2: Reassemble the returning boundary terms over `k ≥ 0` using `F`-invariance of `ν₀`.
  have hret_sum :
      (∑' k : ℕ, ν₀ ({x ∈ G | N x = k + 1} ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S))) =
        ν₀ ({x : 𝒜 → ℝ | 0 < N x} ∩ (fun x ↦ rvNormStep^[0] (π₀, x)) ⁻¹' S) := by
    have hdisj : Pairwise fun k₁ k₂ : ℕ ↦
        Disjoint ({x ∈ G | N x = k₁ + 1} ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S))
          ({x ∈ G | N x = k₂ + 1} ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S)) := fun k₁ k₂ hne ↦
      Set.disjoint_left.mpr fun _ ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩ ↦ hne (by omega)
    rw [← measure_iUnion hdisj fun k ↦ ((measurableSet_rvGoodReturnSet hπ₀ hm γ₀).inter
      (measurableSet_preimage_rvInducedWord hπ₀ hm hunb.1 {η | η.length = k + 1})).inter
      ((measurable_rvInducedMap hπ₀ hm hunb.1) ((measurable_const.prodMk measurable_id) hS))]
    have hunion : (⋃ k : ℕ, {x ∈ G | N x = k + 1} ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S)) =
        G ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun ⟨_, ⟨hxG, _⟩, hxF⟩ ↦ ⟨hxG, hxF⟩, fun ⟨hxG, hxF⟩ ↦ ?_⟩
      have h1 : 1 ≤ N x := (rvNormStep_iterate_rvInducedWord hπ₀ hm hunb.1 hxG).2.2.1
      exact ⟨N x - 1, ⟨hxG, by omega⟩, hxF⟩
    rw [hunion]
    have hae1 : (G ∩ F ⁻¹' (Prod.mk π₀ ⁻¹' S) : Set (𝒜 → ℝ)) =ᵐ[ν₀] F ⁻¹' (Prod.mk π₀ ⁻¹' S) := by
      filter_upwards [ae_iff.mpr hG_null] with x hxG; simp [show x ∈ G from hxG]
    have hae2 : ({x : 𝒜 → ℝ | 0 < N x} ∩ (fun x ↦ rvNormStep^[0] (π₀, x)) ⁻¹' S) =ᵐ[ν₀]
        Prod.mk π₀ ⁻¹' S := by
      filter_upwards [ae_iff.mpr hG_null] with x hxG
      have h1 : 1 ≤ N x := (rvNormStep_iterate_rvInducedWord hπ₀ hm hunb.1 hxG).2.2.1
      simp [show 0 < N x by omega]
    have hpre_F : ν₀ (F ⁻¹' (Prod.mk π₀ ⁻¹' S)) = ν₀ (Prod.mk π₀ ⁻¹' S) :=
      hF_mp.measure_preimage (measurable_const.prodMk measurable_id hS).nullMeasurableSet
    rw [measure_congr hae1, hpre_F, measure_congr hae2]
  -- Step 3: Shift the tail sum index by 1 to recover the original skyscraper sum.
  rw [hsum1, hret_sum, add_comm]
  exact (tsum_eq_zero_add' (f := fun k : ℕ ↦
    ν₀ ({x : 𝒜 → ℝ | k < N x} ∩ (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S))
    CompleteLattice.summable).symm

/-- **Ergodicity of the Masur–Veech tower measure** `(rvNormStep, rvTowerMeasure π₀ γ₀)`. -/
theorem ergodic_rvNormStep_rvTowerMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π₀ = π₀)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    Ergodic rvNormStep (rvTowerMeasure π₀ γ₀) := by
  have hmp := measurePreserving_rvNormStep_rvTowerMeasure hπ₀ hm hγ₀_pos hunb
  refine Ergodic.of_preimage_eq hmp fun S hS hinv ↦ ?_
  set ν₀ := rvInvMeasure π₀ γ₀
  have hG_null : ν₀ (rvGoodReturnSet π₀ γ₀)ᶜ = 0 :=
    rvInvMeasure_compl_rvGoodReturnSet hπ₀ hm hγ₀_pos hunb
  have hiter_eq : ∀ {T : Set (PermPair 𝒜 × (𝒜 → ℝ))}, rvNormStep ⁻¹' T = T →
      ∀ n : ℕ, rvNormStep^[n] ⁻¹' T = T := fun hT n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hT]
  let A₀ : Set (𝒜 → ℝ) := Prod.mk π₀ ⁻¹' S
  have hFA₀ : rvInducedMap π₀ γ₀ ⁻¹' A₀ =ᵐ[ν₀] A₀ := by
    filter_upwards [ae_iff.mpr hG_null] with x hxG
    have hstep := (rvNormStep_iterate_rvInducedWord hπ₀ hm hunb.1 hxG).2.2.2.2
    simp only [A₀, Set.mem_preimage]
    change (π₀, rvInducedMap π₀ γ₀ x) ∈ S ↔ (π₀, x) ∈ S
    rw [← hstep]
    change (π₀, x) ∈ rvNormStep^[(rvInducedWord π₀ γ₀ x).length] ⁻¹' S ↔ (π₀, x) ∈ S
    rw [hiter_eq hinv]
  have hzero_of_inv : ∀ T : Set (PermPair 𝒜 × (𝒜 → ℝ)), MeasurableSet T →
      rvNormStep ⁻¹' T = T → ν₀ (Prod.mk π₀ ⁻¹' T) = 0 → rvTowerMeasure π₀ γ₀ T = 0 := by
    intro T hT hT_inv hT0; rw [rvTowerMeasure_apply π₀ γ₀ hT]
    refine tsum_eq_zero_iff.mpr fun k ↦ measure_mono_null (fun x ⟨_, hxT⟩ ↦ ?_) hT0
    have hxT' : (π₀, x) ∈ rvNormStep^[k] ⁻¹' T := hxT
    rwa [hiter_eq hT_inv k] at hxT'
  rw [eventuallyEmptyOrUniv_iff']
  have hF_erg := ergodic_rvInducedMap_rvInvMeasure hπ₀ hm hγ₀_loop hγ₀_pos hunb
  rcases hF_erg.measure_self_or_compl_eq_zero
      ((measurable_const.prodMk measurable_id) hS).nullMeasurableSet hFA₀ with h0 | h0
  · exact Or.inl (ae_eq_empty.mpr (hzero_of_inv S hS hinv h0))
  · exact Or.inr (ae_eq_univ.mpr (hzero_of_inv Sᶜ hS.compl (by rw [Set.preimage_compl, hinv]) h0))

private noncomputable def rvGoodInfSet (π₀ : PermPair 𝒜) (γ₀ : List Bool) : Set (𝒜 → ℝ) :=
  ⋂ m : ℕ, (rvInducedMap π₀ γ₀)^[m] ⁻¹' rvGoodReturnSet π₀ γ₀

private noncomputable def rvReturnTimeSum (π₀ : PermPair 𝒜) (γ₀ : List Bool)
    (x : 𝒜 → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      rvReturnTimeSum π₀ γ₀ x m + (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[m] x)).length

private lemma rvInvMeasure_compl_rvGoodInfSet {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    rvInvMeasure π₀ γ₀ (rvGoodInfSet π₀ γ₀)ᶜ = 0 := by
  have hF_mp := measurePreserving_rvInducedMap_rvInvMeasure hπ₀ hm hγ₀_pos hunb
  rw [rvGoodInfSet, Set.compl_iInter]
  refine measure_iUnion_null fun m ↦ ?_
  rw [← Set.preimage_compl, (hF_mp.iterate m).measure_preimage
    (measurableSet_rvGoodReturnSet hπ₀ hm γ₀).compl.nullMeasurableSet]
  exact rvInvMeasure_compl_rvGoodReturnSet hπ₀ hm hγ₀_pos hunb

private lemma rvReturnTimeSum_props {π₀ : PermPair 𝒜} (hπ₀ : IsIrreduciblePermPair π₀)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ [])
    {x : 𝒜 → ℝ} (hx : x ∈ rvGoodInfSet π₀ γ₀) (m : ℕ) :
    m ≤ rvReturnTimeSum π₀ γ₀ x m ∧
    rvReturnTimeSum π₀ γ₀ x m < rvReturnTimeSum π₀ γ₀ x (m + 1) ∧
    (rvInducedMap π₀ γ₀)^[m] x ∈ rvGoodReturnSet π₀ γ₀ ∧
    rvNormStep^[rvReturnTimeSum π₀ γ₀ x m] (π₀, x) = (π₀, (rvInducedMap π₀ γ₀)^[m] x) := by
  have hxG : ∀ j : ℕ, (rvInducedMap π₀ γ₀)^[j] x ∈ rvGoodReturnSet π₀ γ₀ := fun j ↦
    Set.mem_iInter.mp hx j
  have hstep : ∀ j : ℕ, 1 ≤ (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[j] x)).length ∧
      rvNormStep^[(rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[j] x)).length]
        (π₀, (rvInducedMap π₀ γ₀)^[j] x) = (π₀, (rvInducedMap π₀ γ₀)^[j + 1] x) := fun j ↦ by
    have hprop := rvNormStep_iterate_rvInducedWord hπ₀ hm hγ₀_ne (hxG j)
    refine ⟨hprop.2.2.1, ?_⟩; rw [Function.iterate_succ_apply']; exact hprop.2.2.2.2
  have hmain : ∀ j : ℕ, j ≤ rvReturnTimeSum π₀ γ₀ x j ∧
      rvNormStep^[rvReturnTimeSum π₀ γ₀ x j] (π₀, x) = (π₀, (rvInducedMap π₀ γ₀)^[j] x) := by
    intro j; induction j with
    | zero => exact ⟨le_rfl, rfl⟩
    | succ j ih =>
      refine ⟨by dsimp only [rvReturnTimeSum]; have := (hstep j).1; omega, ?_⟩
      dsimp only [rvReturnTimeSum]
      rw [add_comm (rvReturnTimeSum π₀ γ₀ x j), Function.iterate_add_apply, ih.2]; exact (hstep j).2
  exact ⟨(hmain m).1, by dsimp only [rvReturnTimeSum]; have := (hstep m).1; omega,
    hxG m, (hmain m).2⟩

/-- **Conservativity of the Masur–Veech tower measure** `(rvNormStep, rvTowerMeasure π₀ γ₀)`. -/
theorem conservative_rvNormStep_rvTowerMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    Conservative rvNormStep (rvTowerMeasure π₀ γ₀) := by
  have hmp := measurePreserving_rvNormStep_rvTowerMeasure hπ₀ hm hγ₀_pos hunb
  refine ⟨hmp.quasiMeasurePreserving, fun S hS hS_ne ↦ ?_⟩
  rw [rvTowerMeasure_apply π₀ γ₀ hS] at hS_ne
  obtain ⟨k, hk_ne⟩ : ∃ k : ℕ, rvInvMeasure π₀ γ₀
      ({x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length} ∩
        (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S) ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hS_ne (tsum_eq_zero_iff.mpr hnone)
  let E : Set (𝒜 → ℝ) := rvGoodInfSet π₀ γ₀ ∩
    ({x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length} ∩
      (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S)
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.iInter fun m ↦ (measurable_rvInducedMap hπ₀ hm hunb.1).iterate m
      (measurableSet_rvGoodReturnSet hπ₀ hm γ₀)).inter
      ((measurableSet_length_gt_rvInducedWord hπ₀ hm hunb.1 k).inter
        ((measurable_rvNormStep_iterate_pair π₀ k) hS))
  have hE_ne : rvInvMeasure π₀ γ₀ E ≠ 0 := fun h0 ↦ hk_ne <| measure_mono_null
    (fun x hx ↦ by
      by_cases hxG : x ∈ rvGoodInfSet π₀ γ₀ <;> [exact Or.inl ⟨hxG, hx⟩; exact Or.inr hxG])
    (measure_union_null h0 (rvInvMeasure_compl_rvGoodInfSet hπ₀ hm hγ₀_pos hunb))
  have hprob := isProbabilityMeasure_rvInvMeasure hπ₀ hm hγ₀_pos hunb
  have hcons :=
    (measurePreserving_rvInducedMap_rvInvMeasure hπ₀ hm hγ₀_pos hunb).conservative
  obtain ⟨x, ⟨hxG, _, hpxS⟩, r, hr0, ⟨_, _, hFrS⟩⟩ :=
    hcons.exists_mem_iterate_mem' hE_meas hE_ne
  have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  have hrt := rvReturnTimeSum_props hπ₀ hm hunb.1 hxG r
  refine ⟨rvNormStep^[k] (π₀, x), hpxS, rvReturnTimeSum π₀ γ₀ x r, by omega, ?_⟩
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hrt.2.2.2]
  exact hFrS

/-- The Kakutani skyscraper measure `rvTowerMeasure π₀ γ₀` is absolutely continuous with
respect to `rvClassSimplexMeasure π₀`. -/
theorem rvTowerMeasure_ac_rvClassSimplexMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    rvTowerMeasure π₀ γ₀ ≪ rvClassSimplexMeasure π₀ := by
  intro S hS0
  let S' := toMeasurable (rvClassSimplexMeasure π₀) S
  have hS'_meas : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hS'_zero : rvClassSimplexMeasure π₀ S' = 0 := by rw [measure_toMeasurable]; exact hS0
  have hslice_zero : ∀ π ∈ rauzyClass π₀, rvSimplexMeasure 𝒜 (Prod.mk π ⁻¹' S') = 0 := by
    intro π hπ
    have hrect : ({π} : Set (PermPair 𝒜)) ×ˢ (Prod.mk π ⁻¹' S') ⊆ S' := by
      rintro ⟨π', x⟩ ⟨h1, h2⟩; cases Set.mem_singleton_iff.mp h1; exact h2
    have hle : (Measure.count.restrict (rauzyClass π₀) {π}) *
        rvSimplexMeasure 𝒜 (Prod.mk π ⁻¹' S') ≤ rvClassSimplexMeasure π₀ S' := by
      rw [rvClassSimplexMeasure_def, ← Measure.prod_prod]; exact measure_mono hrect
    rw [hS'_zero, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (by
      rw [Measure.restrict_apply (MeasurableSet.singleton π), Set.singleton_inter_of_mem hπ]; simp)
  have htower_S' : rvTowerMeasure π₀ γ₀ S' = 0 := by
    rw [rvTowerMeasure_apply π₀ γ₀ hS'_meas]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    have hsub_G : {x : 𝒜 → ℝ | k < (rvInducedWord π₀ γ₀ x).length} ∩
        (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S' ⊆
        (rvGoodReturnSet π₀ γ₀)ᶜ ∪ ⋃ η : {η : List Bool // IsFirstReturnWord π₀ γ₀ η ∧
          k < η.length}, (rvSimplexCyl π₀ (η.val ++ γ₀) ∩
            (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S') := by
      rintro x ⟨hk, hxS'⟩; by_cases hxG : x ∈ rvGoodReturnSet π₀ γ₀
      · obtain ⟨hfr, hxη, -, -, -⟩ := rvNormStep_iterate_rvInducedWord hπ₀ hm hunb.1 hxG
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨rvInducedWord π₀ γ₀ x, hfr, hk⟩, hxη, hxS'⟩)
      · exact Or.inl hxG
    refine measure_mono_null hsub_G (measure_union_null
      (rvInvMeasure_compl_rvGoodReturnSet hπ₀ hm hγ₀_pos hunb) (measure_iUnion_null fun η ↦ ?_))
    have hle_ref := rvInvMeasure_le_smul_rvRefMeasure hπ₀ hm hγ₀_pos hunb
      (rvSimplexCyl π₀ (η.val ++ γ₀) ∩ (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S')
    refine nonpos_iff_eq_zero.mp (hle_ref.trans ?_)
    rw [smul_apply, smul_eq_mul, rvRefMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply ((measurableSet_rvSimplexCyl hπ₀ hm (η.val ++ γ₀)).inter
        ((measurable_rvNormStep_iterate_pair π₀ k) hS'_meas))]
    let η₁ := η.val.take k; let π := fvPathPerm η₁ π₀
    have hsub_img : rvSimplexCyl π₀ (η.val ++ γ₀) ∩ (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S' ⊆
        rvProjAction (rvPathMatReal η₁ π₀) '' (Prod.mk π ⁻¹' S' ∩ rvSimplex 𝒜) := by
      rintro x ⟨hxη, hxS'⟩
      have hxη₁ : x ∈ rvSimplexCyl π₀ η₁ := by
        refine ⟨hxη.1, ?_⟩
        rw [show η.val ++ γ₀ = η₁ ++ (η.val.drop k ++ γ₀) by
          simp only [η₁, ← List.append_assoc, List.take_append_drop]] at hxη
        exact rvCylinder_append_subset hπ₀ hm η₁ _ hxη.2
      obtain ⟨hxΔ, ⟨z, hzpos, hxz⟩⟩ := hxη₁
      have hx_eq : x = rvProjAction (rvPathMatReal η₁ π₀) z := by
        have hxz' : rvPathMatReal η₁ π₀ *ᵥ z = x := hxz
        rw [rvProjAction_def, hxz', rvProj_eq_self hxΔ]
      have hstep := rvNormStep_projAction hπ₀ hm η₁ hzpos
      rw [List.length_take_of_le η.property.2.le, ← hx_eq] at hstep
      have hx_eq' : x = rvProjAction (rvPathMatReal η₁ π₀) (rvProj z) := by
        rw [rvProjAction_def, rvProj_def z, Matrix.mulVec_smul,
          rvProj_smul (inv_pos.mpr (ietTotalLength_pos_of_pos hzpos)), ← rvProjAction_def, ← hx_eq]
      exact ⟨rvProj z, ⟨by change (π, rvProj z) ∈ S'; rwa [← hstep], rvProj_mem_rvSimplex hzpos⟩,
        hx_eq'.symm⟩
    have hmeas_dom : MeasurableSet (Prod.mk π ⁻¹' S' ∩ rvSimplex 𝒜) :=
      ((measurable_const.prodMk measurable_id) hS'_meas).inter measurableSet_rvSimplex
    have himg_zero : rvSimplexMeasure 𝒜
        (rvProjAction (rvPathMatReal η₁ π₀) '' (Prod.mk π ⁻¹' S' ∩ rvSimplex 𝒜)) = 0 := by
      classical
      rw [(rvSimplexMeasure_projAction_image (rvPathMatReal_entry_nonneg η₁ π₀)
        (by rw [det_rvPathMatReal hπ₀ hm η₁, abs_one]) hmeas_dom Set.inter_subset_right).2,
        Measure.restrict_eq_zero.mpr (measure_mono_null Set.inter_subset_left
          (hslice_zero π ⟨η₁, rfl⟩)), lintegral_zero_measure]
    have hmono : rvSimplexMeasure 𝒜 ((rvSimplexCyl π₀ (η.val ++ γ₀) ∩
        (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S') ∩ rvSimplexCyl π₀ γ₀) = 0 :=
      measure_mono_null (Set.inter_subset_left.trans hsub_img) himg_zero
    rw [hmono, mul_zero, mul_zero]
  exact measure_mono_null (subset_toMeasurable _ _) htower_S'

/-- `rvClassSimplexMeasure π₀` is absolutely continuous with respect to the Kakutani skyscraper
measure `rvTowerMeasure π₀ γ₀`. -/
theorem rvClassSimplexMeasure_ac_rvTowerMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π₀ = π₀)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    rvClassSimplexMeasure π₀ ≪ rvTowerMeasure π₀ γ₀ := by
  intro S hS0
  let S' := toMeasurable (rvTowerMeasure π₀ γ₀) S
  have hS'_meas : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hS'_zero : rvTowerMeasure π₀ γ₀ S' = 0 := by rw [measure_toMeasurable]; exact hS0
  set ν₀ := rvInvMeasure π₀ γ₀; set F := rvInducedMap π₀ γ₀
  set N : (𝒜 → ℝ) → ℕ := fun x ↦ (rvInducedWord π₀ γ₀ x).length
  have hF_mp := measurePreserving_rvInducedMap_rvInvMeasure hπ₀ hm hγ₀_pos hunb
  have hterm0 : ∀ k : ℕ, ν₀ ({x : 𝒜 → ℝ | k < N x} ∩
      (fun x ↦ rvNormStep^[k] (π₀, x)) ⁻¹' S') = 0 := fun k ↦ by
    rw [rvTowerMeasure_apply π₀ γ₀ hS'_meas] at hS'_zero
    exact tsum_eq_zero_iff.mp hS'_zero k
  have hslice_zero : ∀ π ∈ rauzyClass π₀, rvSimplexMeasure 𝒜 (Prod.mk π ⁻¹' S') = 0 := by
    classical
    intro π ⟨τ, hτ⟩; let ω := γ₀ ++ τ
    have hω_perm : fvPathPerm ω π₀ = π := by rw [fvPathPerm_append, hγ₀_loop, hτ]
    let A := Prod.mk π ⁻¹' S' ∩ rvSimplex 𝒜
    have hA_meas : MeasurableSet A :=
      ((measurable_const.prodMk measurable_id) hS'_meas).inter measurableSet_rvSimplex
    let B := rvProjAction (rvPathMatReal ω π₀) '' A
    have hB_sub : B ⊆ rvSimplexCyl π₀ γ₀ := by
      rintro z ⟨y, hy, rfl⟩
      have hdet : (rvPathMatReal ω π₀).det = 1 := det_rvPathMatReal hπ₀ hm ω
      have hBy : IsPosLengthVec (rvPathMatReal ω π₀ *ᵥ y) :=
        isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π₀)
          (by rw [hdet]; exact one_ne_zero) hy.2.1
      refine ⟨rvProj_mem_rvSimplex hBy, rvCylinder_append_subset hπ₀ hm γ₀ τ
        ⟨(ietTotalLength (rvPathMatReal ω π₀ *ᵥ y))⁻¹ • y,
          fun α ↦ mul_pos (inv_pos.mpr (ietTotalLength_pos_of_pos hBy)) (hy.2.1 α), ?_⟩⟩
      change (rvPathMatReal ω π₀) *ᵥ ((ietTotalLength (rvPathMatReal ω π₀ *ᵥ y))⁻¹ • y) =
        rvProjAction (rvPathMatReal ω π₀) y
      rw [Matrix.mulVec_smul, rvProjAction_def, rvProj_def]
    have hB_cov : B ∩ rvGoodInfSet π₀ γ₀ ⊆
        ⋃ m ∈ Finset.range (ω.length + 1), ⋃ k ∈ Finset.range (ω.length + 1),
          (F^[m]) ⁻¹' ({z : 𝒜 → ℝ | k < N z} ∩ (fun z ↦ rvNormStep^[k] (π₀, z)) ⁻¹' S') := by
      rintro x ⟨⟨y, hyA, hxy⟩, hxG⟩
      have hstep_ω := rvNormStep_projAction hπ₀ hm ω hyA.2.1
      rw [hxy, hω_perm, rvProj_eq_self hyA.2] at hstep_ω
      have hex : ∃ m : ℕ, ω.length < rvReturnTimeSum π₀ γ₀ x (m + 1) := by
        refine ⟨ω.length, ?_⟩
        have h1 := (rvReturnTimeSum_props hπ₀ hm hunb.1 hxG ω.length).1
        have h2 := (rvReturnTimeSum_props hπ₀ hm hunb.1 hxG ω.length).2.1; omega
      let m := Nat.find hex
      have hm_spec : ω.length < rvReturnTimeSum π₀ γ₀ x (m + 1) := Nat.find_spec hex
      have hm_le : rvReturnTimeSum π₀ γ₀ x m ≤ ω.length := by
        by_cases hm0 : m = 0
        · simp [hm0, rvReturnTimeSum]
        · have hlt_m : m - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos
          have hmin := not_lt.mp (Nat.find_min hex hlt_m)
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] at hmin
      have hm_le_ω : m ≤ ω.length := (rvReturnTimeSum_props hπ₀ hm hunb.1 hxG m).1.trans hm_le
      let k := ω.length - rvReturnTimeSum π₀ γ₀ x m
      refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_ω),
        Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), ?_, ?_⟩⟩
      · change k < (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[m] x)).length
        have heq : rvReturnTimeSum π₀ γ₀ x (m + 1) =
            rvReturnTimeSum π₀ γ₀ x m +
              (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[m] x)).length := rfl
        rw [heq] at hm_spec; omega
      · change rvNormStep^[k] (π₀, F^[m] x) ∈ S'
        rw [← (rvReturnTimeSum_props hπ₀ hm hunb.1 hxG m).2.2.2,
          ← Function.iterate_add_apply, add_comm k, Nat.add_sub_cancel' hm_le, hstep_ω]
        exact hyA.1
    have hνB0 : ν₀ B = 0 := by
      have hU0 : ν₀ (B ∩ rvGoodInfSet π₀ γ₀) = 0 := by
        refine measure_mono_null hB_cov ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
          fun m _ ↦ (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k _ ↦ ?_)
        rw [(hF_mp.iterate m).measure_preimage ((measurableSet_length_gt_rvInducedWord hπ₀ hm
          hunb.1 k).inter ((measurable_rvNormStep_iterate_pair π₀ k) hS'_meas)).nullMeasurableSet]
        exact hterm0 k
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null hU0 (rvInvMeasure_compl_rvGoodInfSet hπ₀ hm hγ₀_pos hunb))
      by_cases h : x ∈ rvGoodInfSet π₀ γ₀
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have hμ_le := smul_rvRefMeasure_le_rvInvMeasure hπ₀ hm hγ₀_pos hunb B
    rw [hνB0, smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at hμ_le
    have hrefB0 := hμ_le.resolve_left
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (rvDistConst_pos hπ₀ hm γ₀))).ne'
    have hsimpB0 : rvSimplexMeasure 𝒜 B = 0 := by
      have hB_meas := (rvSimplexMeasure_projAction_image (rvPathMatReal_entry_nonneg ω π₀)
        (by rw [det_rvPathMatReal hπ₀ hm ω, abs_one]) hA_meas Set.inter_subset_right).1
      rw [rvRefMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB_meas,
        Set.inter_eq_self_of_subset_left hB_sub, rvSimplexMeasure_rvSimplexCyl hπ₀ hm γ₀,
        mul_eq_zero] at hrefB0
      exact hrefB0.resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    have himg := (rvSimplexMeasure_projAction_image (rvPathMatReal_entry_nonneg ω π₀)
      (by rw [det_rvPathMatReal hπ₀ hm ω, abs_one]) hA_meas Set.inter_subset_right).2
    rw [hsimpB0] at himg
    have hmeas_fn : AEMeasurable (fun x : 𝒜 → ℝ ↦
        ENNReal.ofReal (ietTotalLength (rvPathMatReal ω π₀ *ᵥ x) ^ Fintype.card 𝒜)⁻¹)
        ((rvSimplexMeasure 𝒜).restrict A) :=
      (ENNReal.measurable_ofReal.comp ((continuous_ietTotalLength_vol.comp
        ((Matrix.toLin' (rvPathMatReal ω π₀)).continuous_of_finiteDimensional)).measurable.pow_const
        _).inv).aemeasurable
    have hae_zero := (setLIntegral_eq_zero_iff' hA_meas hmeas_fn).mp himg.symm
    have hA_zero : rvSimplexMeasure 𝒜 A = 0 := by
      rw [ae_iff] at hae_zero
      have hsub : A ⊆ {a | ¬ (a ∈ A → ENNReal.ofReal
          (ietTotalLength (rvPathMatReal ω π₀ *ᵥ a) ^ Fintype.card 𝒜)⁻¹ = 0)} := fun y hy ↦ by
        have htot := ietTotalLength_pos_of_pos (isPosLengthVec_mulVec_of_nonneg_det_ne_zero
          (rvPathMatReal_entry_nonneg ω π₀) (by rw [det_rvPathMatReal hπ₀ hm ω]; exact one_ne_zero)
          hy.2.1)
        push Not
        exact ⟨hy, (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos htot _))).ne'⟩
      exact measure_mono_null hsub hae_zero
    refine measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null hA_zero rvSimplexMeasure_compl_rvSimplex)
    by_cases hyΔ : y ∈ rvSimplex 𝒜
    · exact Or.inl ⟨hy, hyΔ⟩
    · exact Or.inr hyΔ
  have hS'_class : rvClassSimplexMeasure π₀ S' = 0 := by
    rw [rvClassSimplexMeasure_def, Measure.prod_apply hS'_meas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS'_meas).aemeasurable).mpr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_rauzyClass π₀)]
    exact Eventually.of_forall hslice_zero
  exact measure_mono_null (subset_toMeasurable _ _) hS'_class

private lemma true_mem_of_pos_fvPathMat {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) : true ∈ γ₀ := by
  by_contra hnot
  have hrep : γ₀ = List.replicate γ₀.length false := List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.getElem_replicate]; cases h : γ₀[i]
    · rfl
    · exact absurd (h ▸ List.getElem_mem hi) hnot
  have hcol : ∀ k : ℕ, topRightLabel (fvPathPerm (List.replicate k false) π₀) = topRightLabel π₀ ∧
      fvPathMat (List.replicate k false) π₀ (botRightLabel π₀) (topRightLabel π₀) = 0 := by
    intro k; induction k with
    | zero =>
      have hne := (hπ₀.topRightLabel_ne_botRightLabel hm).symm
      refine ⟨rfl, ?_⟩; classical
      change (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ))
        (botRightLabel π₀) (topRightLabel π₀) = 0
      simp [hne]
    | succ k ih =>
      rw [show List.replicate (k + 1) false = List.replicate k false ++ [false] by
        simp [List.replicate_succ'], fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil,
        fvStepPerm_false, fvPathMat_append, fvPathMat_cons, fvPathMat_nil]
      refine ⟨by rw [topRightLabel_def, rvZeroPerm_top, ← topRightLabel_def, ih.1], ?_⟩
      classical
      have h1 : (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [h1, Matrix.mul_one, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [fvStepMat_def, fvStepWinner_false, fvStepLoser_false, ih.1, elemAddMat_apply]
      by_cases hγ : γ = topRightLabel π₀
      · subst hγ; rw [ih.2, zero_mul]
      · simp [hγ]
  have h0 := (hcol γ₀.length).2; rw [← hrep] at h0
  linarith [hγ₀_pos (botRightLabel π₀) (topRightLabel π₀)]

private lemma rvCylWeight_append_replicate_false_ge {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ σ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π₀ = π₀)
    (hσ₀ : ((fvPathPerm σ₀ π₀).bot (topRightLabel (fvPathPerm σ₀ π₀)) : ℕ) =
      Fintype.card 𝒜 - 2) :
    ∃ C_wt : ℝ, 0 < C_wt ∧ ∀ m : ℕ,
      C_wt / ((m + 1 : ℕ) : ℝ) ≤ rvCylWeight π₀ ((γ₀ ++ σ₀) ++ List.replicate m false) := by
  classical
  let πs := fvPathPerm σ₀ π₀
  have hσ₀' : (πs.bot (topRightLabel πs) : ℕ) = Fintype.card 𝒜 - 2 := hσ₀
  have hπs : IsIrreduciblePermPair πs := isIrred_fvPathPerm hπ₀ hm σ₀
  have hπs_false : fvStepPerm false πs = πs := by
    have h1 := rvPathPerm_replicate_false πs
    have hlen : Fintype.card 𝒜 - 1 - (πs.bot (topRightLabel πs) : ℕ) = 1 := by omega
    rwa [hlen, List.replicate_one, fvPathPerm_cons, fvPathPerm_nil] at h1
  let p₀ := γ₀ ++ σ₀
  let w : ℕ → List Bool := fun m ↦ p₀ ++ List.replicate m false
  let a := topRightLabel πs
  let b := botRightLabel πs
  have hab : a ≠ b := hπs.topRightLabel_ne_botRightLabel hm
  have hw_col : ∀ m : ℕ, fvPathPerm (w m) π₀ = πs ∧
      fvColSum π₀ (w m) b = fvColSum π₀ p₀ b + m * fvColSum π₀ p₀ a ∧
      ∀ β : 𝒜, β ≠ b → fvColSum π₀ (w m) β = fvColSum π₀ p₀ β := fun m ↦ by
    induction m with
    | zero =>
      exact ⟨by dsimp only [w]; rw [List.replicate_zero, List.append_nil, fvPathPerm_append,
        hγ₀_loop], by simp [w], fun β _ ↦ by simp [w]⟩
    | succ m ih =>
      rw [show w (m + 1) = w m ++ [false] by simp [w, List.replicate_succ', List.append_assoc],
        fvPathPerm_append, ih.1, fvPathPerm_cons, fvPathPerm_nil, hπs_false]
      refine ⟨rfl, ?_, fun β hβ ↦ ?_⟩
      · rw [rvColSum_append_step hπ₀ hm (w m) false b, ih.1, fvStepLoser_false,
          fvStepWinner_false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ih.2.1, ih.2.2 a hab]
        ring
      · rw [rvColSum_append_step hπ₀ hm (w m) false β, ih.1, fvStepLoser_false,
          ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
        exact ih.2.2 β hβ
  let Q₀ : ℕ := fvColSum π₀ p₀ b + fvColSum π₀ p₀ a
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by
    have := rvColSum_pos hπ₀ hm p₀ b; exact_mod_cast (by omega : 0 < Q₀)
  let C_wt : ℝ := (∏ β ∈ Finset.univ.erase b, (fvColSum π₀ p₀ β : ℝ)⁻¹) * (Q₀ : ℝ)⁻¹
  refine ⟨C_wt, mul_pos
    (Finset.prod_pos fun β _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (rvColSum_pos hπ₀ hm p₀ β)))
    (inv_pos.mpr hQ₀_pos), fun m ↦ ?_⟩
  rw [rvCylWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    Finset.prod_congr rfl fun β hβ ↦ by rw [(hw_col m).2.2 β (Finset.ne_of_mem_erase hβ)],
    mul_comm]
  dsimp only [C_wt]; rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun β _ ↦ by positivity)
  have hleR : (fvColSum π₀ (w m) b : ℝ) ≤ (Q₀ : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by rw [(hw_col m).2.1]; dsimp only [Q₀]; nlinarith :
      fvColSum π₀ (w m) b ≤ Q₀ * (m + 1))
  have hinv := (inv_le_inv₀ (by positivity : (0 : ℝ) < (Q₀ : ℝ) * ((m + 1 : ℕ) : ℝ))
    (Nat.cast_pos.mpr (rvColSum_pos hπ₀ hm (w m) b))).mpr hleR
  rw [mul_inv, mul_comm ((Q₀ : ℝ)⁻¹), ← div_eq_inv_mul] at hinv
  exact hinv

private lemma rvSimplexCyl_replicate_false_subset_iUnion {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) (htrue : true ∈ γ₀) (σ₀ : List Bool) (m : ℕ) :
    let p₀ := γ₀ ++ σ₀
    let w := p₀ ++ List.replicate m false
    rvSimplexCyl π₀ w ∩ (rvGoodInfSet π₀ γ₀ ∩ {x : 𝒜 → ℝ | IsInfinitelyRauzyInducible π₀ x}) ⊆
      ⋃ j ∈ Finset.range p₀.length,
        ((rvInducedMap π₀ γ₀)^[j]) ⁻¹'
          {z : 𝒜 → ℝ | m - γ₀.length < (rvInducedWord π₀ γ₀ z).length} := by
  classical
  dsimp only
  set p₀ := γ₀ ++ σ₀
  set w := p₀ ++ List.replicate m false
  have hno_ret : ∀ x ∈ rvSimplexCyl π₀ w ∩
      (rvGoodInfSet π₀ γ₀ ∩ {x : 𝒜 → ℝ | IsInfinitelyRauzyInducible π₀ x}),
      ∀ j : ℕ, ¬ (p₀.length ≤ rvReturnTimeSum π₀ γ₀ x j ∧
        rvReturnTimeSum π₀ γ₀ x j + γ₀.length ≤ w.length) := by
    intro x ⟨hxw, hxG, hxinf⟩ j ⟨hj1, hj2⟩
    set t := rvReturnTimeSum π₀ γ₀ x j
    have hrt := rvReturnTimeSum_props hπ₀ hm hunb.1 hxG j
    have hnorm2 := rvNormStep_iterate_eq_of_mem_rvSimplex hπ₀ hm hxw.1 hxinf t
    rw [hrt.2.2.2] at hnorm2
    have hperm_t : rauzyVeechPermIter t π₀ x = π₀ := (Prod.mk.inj hnorm2).1.symm
    have hproj_t : rvProj (rauzyVeechLenIter t π₀ x) = (rvInducedMap π₀ γ₀)^[j] x :=
      (Prod.mk.inj hnorm2).2.symm
    have hlen_t_cyl : rauzyVeechLenIter t π₀ x ∈ rvCylinder π₀ γ₀ := by
      have htot_t := (hxinf.isPosLengthVec hπ₀ hm t).ietTotalLength_pos
      obtain ⟨z, hzpos, hz⟩ := (rvGoodReturnSet_subset hπ₀ hm γ₀ hrt.2.2.1).2
      rw [← hproj_t, rvProj_def] at hz
      refine ⟨ietTotalLength (rauzyVeechLenIter t π₀ x) • z,
        fun α ↦ mul_pos htot_t (hzpos α), ?_⟩
      dsimp only at hz ⊢
      rw [Matrix.mulVec_smul, hz, smul_smul, mul_inv_cancel₀ htot_t.ne', one_smul]
    have hword_t := (mem_rvCylinder_lenIter_iff_orbitWord hπ₀ hm hxinf hperm_t γ₀).mp hlen_t_cyl
    obtain ⟨z, hzpos, hxz⟩ := hxw.2
    have hword_w : rvOrbitWord π₀ x w.length = w := by
      have h := (rvIter_of_mulVec_rvPathMat hπ₀ hm w hzpos).2.2.2.2
      rwa [show ((fvPathMat w π₀).map (Int.cast : ℤ → ℝ) *ᵥ z) = x from hxz] at h
    have htake1 : w.take (t + γ₀.length) = w.take t ++ γ₀ := by
      rw [← hword_w, rvOrbitWord_take π₀ x hj2, hword_t,
        rvOrbitWord_take π₀ x (le_trans (Nat.le_add_right _ _) hj2)]
    have hdrop : (w.drop t).take γ₀.length = γ₀ := by
      have h1 := congrArg (List.drop t) htake1
      rwa [List.drop_take, List.drop_left' (List.length_take_of_le (le_trans (Nat.le_add_right _ _)
        hj2)), Nat.add_sub_cancel_left] at h1
    have hmem_drop : true ∈ w.drop t :=
      List.take_subset γ₀.length (w.drop t) (by rw [hdrop]; exact htrue)
    rw [show w.drop t = (List.replicate m false).drop (t - p₀.length) from by
      dsimp only [w]
      rw [List.drop_append, List.drop_eq_nil_of_le hj1, List.nil_append]] at hmem_drop
    exact Bool.noConfusion (List.eq_of_mem_replicate
      (List.drop_subset (t - p₀.length) (List.replicate m false) hmem_drop))
  intro x hx
  have hex : ∃ j : ℕ, p₀.length ≤ rvReturnTimeSum π₀ γ₀ x j :=
    ⟨p₀.length, (rvReturnTimeSum_props hπ₀ hm hunb.1 hx.2.1 p₀.length).1⟩
  let j₁ := Nat.find hex
  have hj₁_ge : p₀.length ≤ rvReturnTimeSum π₀ γ₀ x j₁ := Nat.find_spec hex
  have hj₁_pos : 1 ≤ j₁ := by
    by_contra h0
    have hj0 : j₁ = 0 := Nat.eq_zero_of_not_pos h0
    have h0_le : p₀.length ≤ rvReturnTimeSum π₀ γ₀ x 0 := hj0 ▸ hj₁_ge
    rw [rvReturnTimeSum] at h0_le
    have hlen_pos : 0 < p₀.length := by
      have := List.length_pos_of_ne_nil hunb.1; simp only [p₀, List.length_append]; omega
    omega
  let j := j₁ - 1
  have hlt_j : rvReturnTimeSum π₀ γ₀ x j < p₀.length :=
    not_le.mp (Nat.find_min hex (Nat.sub_lt hj₁_pos one_pos))
  have hj_lt_M : j < p₀.length :=
    lt_of_le_of_lt (rvReturnTimeSum_props hπ₀ hm hunb.1 hx.2.1 j).1 hlt_j
  have hge_w : w.length < rvReturnTimeSum π₀ γ₀ x (j + 1) + γ₀.length := by
    by_contra hle; push Not at hle
    exact hno_ret x hx (j + 1) ⟨by rwa [Nat.sub_add_cancel hj₁_pos], hle⟩
  have hw_len : w.length = p₀.length + m := by
    dsimp only [w]; rw [List.length_append, List.length_replicate]
  have hsum_j1 : rvReturnTimeSum π₀ γ₀ x (j + 1) =
      rvReturnTimeSum π₀ γ₀ x j +
        (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[j] x)).length := rfl
  rw [hsum_j1, hw_len, add_assoc] at hge_w
  have hm_lt : m < (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[j] x)).length + γ₀.length :=
    Nat.lt_of_add_lt_add_left (hge_w.trans_le (Nat.add_le_add_right hlt_j.le _))
  have hpos_len : 1 ≤ (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[j] x)).length :=
    (rvNormStep_iterate_rvInducedWord hπ₀ hm hunb.1
      (rvReturnTimeSum_props hπ₀ hm hunb.1 hx.2.1 j).2.2.1).2.2.1
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_M, by
    change m - γ₀.length < (rvInducedWord π₀ γ₀ ((rvInducedMap π₀ γ₀)^[j] x)).length
    have := hpos_len; have := hm_lt; omega⟩

/-- The Masur–Veech tower measure assigns infinite total measure (`⊤`) to the whole space. -/
theorem rvTowerMeasure_univ_eq_top {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π₀ = π₀)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π₀ α β) (hunb : IsUnbordered γ₀) :
    rvTowerMeasure π₀ γ₀ Set.univ = ⊤ := by
  classical
  -- Step 1: Choose a unit-period Type-0 vertex and bound the cylinder weight of `p₀ ++ false^m`.
  have htrue : true ∈ γ₀ := true_mem_of_pos_fvPathMat hπ₀ hm hγ₀_pos
  obtain ⟨σ₀, hσ₀⟩ := exists_fvPathPerm_bot_topRight_eq hπ₀ hm
  let p₀ := γ₀ ++ σ₀
  let w : ℕ → List Bool := fun m ↦ p₀ ++ List.replicate m false
  obtain ⟨C_wt, hC_wt_pos, hwt_lb⟩ :=
    rvCylWeight_append_replicate_false_ge hπ₀ hm hγ₀_loop hσ₀
  set ν₀ := rvInvMeasure π₀ γ₀
  set F := rvInducedMap π₀ γ₀
  set N : (𝒜 → ℝ) → ℕ := fun x ↦ (rvInducedWord π₀ γ₀ x).length
  have hF_mp := measurePreserving_rvInducedMap_rvInvMeasure hπ₀ hm hγ₀_pos hunb
  have hGood_ae :
      ν₀ (rvGoodInfSet π₀ γ₀ ∩ {x : 𝒜 → ℝ | IsInfinitelyRauzyInducible π₀ x})ᶜ = 0 := by
    rw [Set.compl_inter]
    exact measure_union_null (rvInvMeasure_compl_rvGoodInfSet hπ₀ hm hγ₀_pos hunb)
      (ae_iff.mp (rvInvMeasure_ae_isInfinitelyRauzyInducible hπ₀ hm hγ₀_pos hunb))
  -- Step 2: Convert the cylinder weight lower bound into a `1 / (k + |γ₀| + 1)` tail bound.
  have hlb_tail : ∀ k : ℕ,
      ENNReal.ofReal (C_wt / ((γ₀.length + k + 1 : ℕ) : ℝ)) *
        ENNReal.ofReal (rvDistConst π₀ γ₀)⁻¹ ≤
      (p₀.length : ℝ≥0∞) * ν₀ {z : 𝒜 → ℝ | k < N z} := by
    intro k; let m := γ₀.length + k
    have hμ_le := smul_rvRefMeasure_le_rvInvMeasure hπ₀ hm hγ₀_pos hunb (rvSimplexCyl π₀ (w m))
    have hsub_γ₀ : rvSimplexCyl π₀ (w m) ⊆ rvSimplexCyl π₀ γ₀ := fun z hz ↦ ⟨hz.1, by
      rw [show w m = γ₀ ++ (σ₀ ++ List.replicate m false) by simp [w, p₀, List.append_assoc]] at hz
      exact rvCylinder_append_subset hπ₀ hm γ₀ _ hz.2⟩
    rw [smul_apply, smul_eq_mul, rvRefMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_rvSimplexCyl hπ₀ hm (w m)),
      Set.inter_eq_self_of_subset_left hsub_γ₀,
      rvSimplexMeasure_rvSimplexCyl hπ₀ hm (w m), rvSimplexMeasure_rvSimplexCyl hπ₀ hm γ₀] at hμ_le
    have hwt_le1 : ENNReal.ofReal (rvCylWeight π₀ γ₀) ≤ 1 := by
      rw [← rvSimplexMeasure_rvSimplexCyl hπ₀ hm γ₀]; exact prob_le_one
    have hν_wm : ENNReal.ofReal (C_wt / ((m + 1 : ℕ) : ℝ)) *
        ENNReal.ofReal (rvDistConst π₀ γ₀)⁻¹ ≤ ν₀ (rvSimplexCyl π₀ (w m)) := calc
      ENNReal.ofReal (C_wt / ((m + 1 : ℕ) : ℝ)) * ENNReal.ofReal (rvDistConst π₀ γ₀)⁻¹
        = ENNReal.ofReal (rvDistConst π₀ γ₀)⁻¹ *
            (1 * ENNReal.ofReal (C_wt / ((m + 1 : ℕ) : ℝ))) := by ring
      _ ≤ ENNReal.ofReal (rvDistConst π₀ γ₀)⁻¹ * ((ENNReal.ofReal (rvCylWeight π₀ γ₀))⁻¹ *
            ENNReal.ofReal (rvCylWeight π₀ (w m))) := by
          gcongr
          · exact ENNReal.one_le_inv.mpr hwt_le1
          · exact hwt_lb m
      _ ≤ ν₀ (rvSimplexCyl π₀ (w m)) := hμ_le
    have hν_le_union : ν₀ (rvSimplexCyl π₀ (w m)) ≤ (p₀.length : ℝ≥0∞) * ν₀ {z | k < N z} := by
      calc ν₀ (rvSimplexCyl π₀ (w m))
          ≤ ν₀ ((rvSimplexCyl π₀ (w m) ∩ (rvGoodInfSet π₀ γ₀ ∩
              {x | IsInfinitelyRauzyInducible π₀ x})) ∪
              (rvGoodInfSet π₀ γ₀ ∩ {x | IsInfinitelyRauzyInducible π₀ x})ᶜ) :=
            measure_mono fun x hx ↦ by by_cases h : x ∈ rvGoodInfSet π₀ γ₀ ∩
              {x | IsInfinitelyRauzyInducible π₀ x} <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr h]
        _ ≤ ν₀ (rvSimplexCyl π₀ (w m) ∩ (rvGoodInfSet π₀ γ₀ ∩
              {x | IsInfinitelyRauzyInducible π₀ x})) +
              ν₀ (rvGoodInfSet π₀ γ₀ ∩ {x | IsInfinitelyRauzyInducible π₀ x})ᶜ :=
            measure_union_le _ _
        _ = ν₀ (rvSimplexCyl π₀ (w m) ∩ (rvGoodInfSet π₀ γ₀ ∩
              {x | IsInfinitelyRauzyInducible π₀ x})) := by rw [hGood_ae, add_zero]
        _ ≤ ν₀ (⋃ j ∈ Finset.range p₀.length, (F^[j]) ⁻¹' {z | k < N z}) := by
            rw [← Nat.add_sub_cancel_left γ₀.length k]
            exact measure_mono (rvSimplexCyl_replicate_false_subset_iUnion hπ₀ hm hunb htrue σ₀ m)
        _ ≤ ∑ j ∈ Finset.range p₀.length, ν₀ ((F^[j]) ⁻¹' {z | k < N z}) :=
            measure_biUnion_finset_le _ _
        _ = (p₀.length : ℝ≥0∞) * ν₀ {z | k < N z} := by
            have hcongr : ∀ j ∈ Finset.range p₀.length,
                ν₀ ((F^[j]) ⁻¹' {z | k < N z}) = ν₀ {z | k < N z} := fun j _ ↦
              (hF_mp.iterate j).measure_preimage
                (measurableSet_length_gt_rvInducedWord hπ₀ hm hunb.1 k).nullMeasurableSet
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hν_wm.trans hν_le_union
  -- Step 3: Compare against the divergent harmonic series to deduce `rvTowerMeasure Set.univ = ⊤`.
  rw [rvTowerMeasure_apply π₀ γ₀ MeasurableSet.univ]; simp only [Set.preimage_univ, Set.inter_univ]
  have hsum_top : (∑' k : ℕ, (p₀.length : ℝ≥0∞) * ν₀ {z : 𝒜 → ℝ | k < N z}) = ⊤ := by
    by_contra hne_top
    have hlt_top := lt_top_iff_ne_top.mpr hne_top
    let c := C_wt * (rvDistConst π₀ γ₀)⁻¹
    have hc_pos : 0 < c := mul_pos hC_wt_pos (inv_pos.mpr (rvDistConst_pos hπ₀ hm γ₀))
    have htsum_le : (∑' k : ℕ, ENNReal.ofReal (c / ((γ₀.length + k + 1 : ℕ) : ℝ))) < ⊤ :=
      lt_of_le_of_lt (tsum_le_tsum fun k ↦ by
        rw [show c / ((γ₀.length + k + 1 : ℕ) : ℝ) =
            (C_wt / ((γ₀.length + k + 1 : ℕ) : ℝ)) * (rvDistConst π₀ γ₀)⁻¹ by ring,
          ENNReal.ofReal_mul (by positivity)]
        exact hlb_tail k) hlt_top
    have hsumm : Summable fun k : ℕ ↦ c / ((γ₀.length + k + 1 : ℕ) : ℝ) := by
      refine summable_of_sum_le (fun k ↦ by positivity) (c :=
        (∑' k : ℕ, ENNReal.ofReal (c / ((γ₀.length + k + 1 : ℕ) : ℝ))).toReal) fun s ↦ ?_
      rw [← ENNReal.ofReal_le_iff_le_toReal htsum_le.ne,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
      exact sum_le_tsum s
    have hsumm_inv : Summable fun k : ℕ ↦ ((k + (γ₀.length + 1) : ℕ) : ℝ)⁻¹ :=
      (hsumm.mul_left c⁻¹).congr fun k ↦ by
        rw [show (γ₀.length + k + 1 : ℕ) = k + (γ₀.length + 1) by omega,
          div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    have hnot : ¬ Summable fun k : ℕ ↦ (((k + (γ₀.length + 1) : ℕ) : ℝ)⁻¹) := by
      simpa only [Nat.cast_add] using
        mt (summable_nat_add_iff (γ₀.length + 1)).mp Real.not_summable_natCast_inv
    exact hnot hsumm_inv
  rw [ENNReal.tsum_mul_left] at hsum_top
  by_contra hfin
  have hprod_lt :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top p₀.length) (lt_top_iff_ne_top.mpr hfin)
  rw [hsum_top] at hprod_lt; exact lt_irrefl _ hprod_lt

/-- Canonical infinite Masur–Veech invariant ergodic measure on `rauzyClass π₀ ×ˢ rvSimplex 𝒜`
constructed from a neat positive loop `γ₀` at `π₀`. -/
@[expose] noncomputable def rvMasurVeechMeasure (π₀ : PermPair 𝒜) :
    Measure (PermPair 𝒜 × (𝒜 → ℝ)) :=
  let := Classical.propDecidable
  if h : IsIrreduciblePermPair π₀ ∧ 2 ≤ Fintype.card 𝒜 then
    rvTowerMeasure π₀ (Classical.choose (exists_neat_pos_rvLoop h.1 h.2))
  else 0

private lemma rvMasurVeechMeasure_eq {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    rvMasurVeechMeasure π₀ =
      rvTowerMeasure π₀ (Classical.choose (exists_neat_pos_rvLoop hπ₀ hm)) := by
  classical
  have h : IsIrreduciblePermPair π₀ ∧ 2 ≤ Fintype.card 𝒜 := ⟨hπ₀, hm⟩
  simp [rvMasurVeechMeasure, h]

/-- `rvMasurVeechMeasure π₀` vanishes outside `rauzyClass π₀ ×ˢ rvSimplex 𝒜` when
`π₀` is reducible or `Fintype.card 𝒜 < 2`. -/
@[simp] lemma rvMasurVeechMeasure_of_not {π₀ : PermPair 𝒜}
    (h : ¬ (IsIrreduciblePermPair π₀ ∧ 2 ≤ Fintype.card 𝒜)) :
    rvMasurVeechMeasure π₀ = 0 := by
  classical
  simp [rvMasurVeechMeasure, h]

/-- `rvMasurVeechMeasure π₀` is supported on `rauzyClass π₀ ×ˢ rvSimplex 𝒜`. -/
theorem rvMasurVeechMeasure_compl_eq_zero {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    rvMasurVeechMeasure π₀ (rauzyClass π₀ ×ˢ rvSimplex 𝒜)ᶜ = 0 := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact rvTowerMeasure_compl_eq_zero hπ₀ hm
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- `rvNormStep` preserves `rvMasurVeechMeasure π₀`. -/
theorem measurePreserving_rvNormStep_rvMasurVeechMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    MeasurePreserving rvNormStep (rvMasurVeechMeasure π₀) (rvMasurVeechMeasure π₀) := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact measurePreserving_rvNormStep_rvTowerMeasure hπ₀ hm
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- `rvNormStep` is ergodic with respect to `rvMasurVeechMeasure π₀`. -/
theorem ergodic_rvNormStep_rvMasurVeechMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    Ergodic rvNormStep (rvMasurVeechMeasure π₀) := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact ergodic_rvNormStep_rvTowerMeasure hπ₀ hm hs.2.1
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- `rvNormStep` is conservative with respect to `rvMasurVeechMeasure π₀`. -/
theorem conservative_rvNormStep_rvMasurVeechMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    Conservative rvNormStep (rvMasurVeechMeasure π₀) := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact conservative_rvNormStep_rvTowerMeasure hπ₀ hm
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- `rvMasurVeechMeasure π₀` is an infinite measure (`rvMasurVeechMeasure π₀ Set.univ = ⊤`). -/
theorem rvMasurVeechMeasure_univ_eq_top {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    rvMasurVeechMeasure π₀ Set.univ = ⊤ := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact rvTowerMeasure_univ_eq_top hπ₀ hm hs.2.1
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- Mutual absolute continuity `rvMasurVeechMeasure π₀ ≪ rvClassSimplexMeasure π₀`. -/
theorem rvMasurVeechMeasure_ac_rvClassSimplexMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    rvMasurVeechMeasure π₀ ≪ rvClassSimplexMeasure π₀ := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact rvTowerMeasure_ac_rvClassSimplexMeasure hπ₀ hm
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- Mutual absolute continuity `rvClassSimplexMeasure π₀ ≪ rvMasurVeechMeasure π₀`. -/
theorem rvClassSimplexMeasure_ac_rvMasurVeechMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    rvClassSimplexMeasure π₀ ≪ rvMasurVeechMeasure π₀ := by
  have hs := Classical.choose_spec (exists_neat_pos_rvLoop hπ₀ hm)
  rw [rvMasurVeechMeasure_eq hπ₀ hm]
  exact rvClassSimplexMeasure_ac_rvTowerMeasure hπ₀ hm hs.2.1
    (fun α β ↦ Int.zero_lt_one.trans_le (hs.2.2 α β)) hs.1

/-- **Masur–Veech Ergodicity Theorem for Normalized Rauzy–Veech Induction**: for every
irreducible permutation pair `π₀` on a finite alphabet `𝒜` with `2 ≤ |𝒜|`, there exists an
infinite measure `μ` supported on `rauzyClass π₀ ×ˢ rvSimplex 𝒜` that is invariant, conservative,
and ergodic for `rvNormStep`, and mutually absolutely continuous with both
`(Measure.count.restrict (rauzyClass π₀)).prod (rvSimplexMeasure 𝒜)` and
`(Measure.count.restrict (rauzyClass π₀)).prod (rvSimplexLebesgue 𝒜)`. -/
theorem exists_ergodic_invariant_measure_rvNormStep {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ μ : Measure (PermPair 𝒜 × (𝒜 → ℝ)),
      μ (rauzyClass π₀ ×ˢ rvSimplex 𝒜)ᶜ = 0 ∧
      μ Set.univ = ⊤ ∧
      MeasurePreserving rvNormStep μ μ ∧
      Ergodic rvNormStep μ ∧
      Conservative rvNormStep μ ∧
      μ ≪ rvClassSimplexMeasure π₀ ∧
      rvClassSimplexMeasure π₀ ≪ μ ∧
      μ ≪ rvClassLebesgueMeasure π₀ ∧
      rvClassLebesgueMeasure π₀ ≪ μ :=
  ⟨rvMasurVeechMeasure π₀, rvMasurVeechMeasure_compl_eq_zero hπ₀ hm,
    rvMasurVeechMeasure_univ_eq_top hπ₀ hm,
    measurePreserving_rvNormStep_rvMasurVeechMeasure hπ₀ hm,
    ergodic_rvNormStep_rvMasurVeechMeasure hπ₀ hm,
    conservative_rvNormStep_rvMasurVeechMeasure hπ₀ hm,
    rvMasurVeechMeasure_ac_rvClassSimplexMeasure hπ₀ hm,
    rvClassSimplexMeasure_ac_rvMasurVeechMeasure hπ₀ hm,
    (rvMasurVeechMeasure_ac_rvClassSimplexMeasure hπ₀ hm).trans
      (rvClassSimplexMeasure_ac_rvClassLebesgueMeasure π₀),
    (rvClassLebesgueMeasure_ac_rvClassSimplexMeasure π₀).trans
      (rvClassSimplexMeasure_ac_rvMasurVeechMeasure hπ₀ hm)⟩

end TowerAndErgodicity

/-! ### 2. Frequent-Visit and Orbit-Density Corollaries -/

section FrequentVisitCorollaries

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- For an irreducible `π₀` (`2 ≤ |𝒜|`), any `π ∈ rauzyClass π₀`, and any measurable target
`A ⊆ 𝒜 → ℝ` of positive `rvSimplexMeasure`, for `volume.restrict {x | IsPosLengthVec x}`-almost
every `ℓ`, the normalized Rauzy–Veech orbit visits `{π} ×ˢ A` infinitely often. -/
theorem ae_frequently_mem_rvNormStep_of_rvSimplexMeasure {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {π : PermPair 𝒜}
    (hπ : π ∈ rauzyClass π₀) {A : Set (𝒜 → ℝ)} (hA : MeasurableSet A)
    (hA_pos : 0 < rvSimplexMeasure 𝒜 A) :
    ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
      {n : ℕ | rauzyVeechPermIter n π₀ ℓ = π ∧
        rvProj (rauzyVeechLenIter n π₀ ℓ) ∈ A}.Infinite := by
  let μ := rvMasurVeechMeasure π₀
  have hmp := measurePreserving_rvNormStep_rvMasurVeechMeasure hπ₀ hm
  have hfreq := (hmp.conservative_and_ergodic_iff_ae_frequently_mem).mp
    ⟨conservative_rvNormStep_rvMasurVeechMeasure hπ₀ hm,
      ergodic_rvNormStep_rvMasurVeechMeasure hπ₀ hm⟩
  let S : Set (PermPair 𝒜 × (𝒜 → ℝ)) := ({π} : Set (PermPair 𝒜)) ×ˢ A
  have hS_meas : MeasurableSet S := (MeasurableSet.singleton π).prod hA
  have hS_pos : 0 < μ S := by
    by_contra hle; have h0 : μ S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have href0 := rvClassSimplexMeasure_ac_rvMasurVeechMeasure hπ₀ hm h0
    rw [rvClassSimplexMeasure_prod, Set.singleton_inter_of_mem hπ] at href0
    simp only [Measure.count_singleton, one_mul] at href0; exact hA_pos.ne' href0
  have hae_μ := hfreq S hS_meas hS_pos
  have hBad_meas : MeasurableSet {x : 𝒜 → ℝ | ¬ ∃ᶠ n in atTop, rvNormStep^[n] (π₀, x) ∈ S} := by
    have heq : {x : 𝒜 → ℝ | ∃ᶠ n in atTop, rvNormStep^[n] (π₀, x) ∈ S} =
        ⋂ N : ℕ, ⋃ n ≥ N, (fun x ↦ rvNormStep^[n] (π₀, x)) ⁻¹' S := by
      ext x; simp [frequently_atTop]
    rw [← Set.compl_ofPred]
    change MeasurableSet {x : 𝒜 → ℝ | ∃ᶠ n in atTop, rvNormStep^[n] (π₀, x) ∈ S}ᶜ
    rw [heq]
    exact (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (measurable_rvNormStep_iterate_pair π₀ n) hS_meas).compl
  have hBad_zero : rvSimplexMeasure 𝒜
      {x : 𝒜 → ℝ | ¬ ∃ᶠ n in atTop, rvNormStep^[n] (π₀, x) ∈ S} = 0 := by
    let B := ({π₀} : Set (PermPair 𝒜)) ×ˢ
      {x : 𝒜 → ℝ | ¬ ∃ᶠ n in atTop, rvNormStep^[n] (π₀, x) ∈ S}
    have hB_sub : B ⊆ {p : PermPair 𝒜 × (𝒜 → ℝ) | ¬ ∃ᶠ n in atTop, rvNormStep^[n] p ∈ S} := by
      rintro ⟨π', x⟩ ⟨h1, h2⟩; cases Set.mem_singleton_iff.mp h1; exact h2
    have hrefB := rvClassSimplexMeasure_ac_rvMasurVeechMeasure hπ₀ hm
      (measure_mono_null hB_sub (ae_iff.mp hae_μ))
    rw [rvClassSimplexMeasure_prod, Set.singleton_inter_of_mem (mem_rauzyClass_self π₀)] at hrefB
    simpa using hrefB
  have hcone_bad : rvConeMeasure 𝒜
      (rvProj ⁻¹' {x : 𝒜 → ℝ | ¬ ∃ᶠ n in atTop, rvNormStep^[n] (π₀, x) ∈ S}) = 0 := by
    rwa [← Measure.map_apply measurable_rvProj hBad_meas, ← rvSimplexMeasure_def]
  have hae_vol_freq := volume_restrict_posLengthSet_ac_rvConeMeasure.ae_le
    (show ∀ᵐ ℓ ∂(rvConeMeasure 𝒜), ∃ᶠ n in atTop, rvNormStep^[n] (π₀, rvProj ℓ) ∈ S from
      ae_iff.mpr hcone_bad)
  filter_upwards [hae_vol_freq, ae_isInfinitelyRauzyInducible hπ₀ hm] with ℓ hℓ_freq hℓ_ind
  rw [← Nat.frequently_atTop_iff_infinite]
  refine hℓ_freq.mono fun n hn ↦ ?_
  rwa [rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ₀ hm hℓ_ind n] at hn

/-- Lebesgue-measure version of `ae_frequently_mem_rvNormStep_of_rvSimplexMeasure`:
under `0 < rvSimplexLebesgue 𝒜 A`, almost every positive length vector visits `{π} ×ˢ A`
infinitely often. -/
theorem ae_frequently_mem_rvNormStep_of_rvSimplexLebesgue {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) {π : PermPair 𝒜}
    (hπ : π ∈ rauzyClass π₀) {A : Set (𝒜 → ℝ)} (hA : MeasurableSet A)
    (hA_pos : 0 < rvSimplexLebesgue 𝒜 A) :
    ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
      {n : ℕ | rauzyVeechPermIter n π₀ ℓ = π ∧
        rvProj (rauzyVeechLenIter n π₀ ℓ) ∈ A}.Infinite :=
  ae_frequently_mem_rvNormStep_of_rvSimplexMeasure hπ₀ hm hπ hA <|
    pos_iff_ne_zero.mpr fun h0 ↦ hA_pos.ne' (rvSimplexLebesgue_ac_rvSimplexMeasure h0)

/-- **Simultaneous Open-Target Frequent Visitation (Orbit Density)**: for every irreducible
`π₀` (`2 ≤ |𝒜|`) and `volume.restrict {x | IsPosLengthVec x}`-almost every `ℓ`, for EVERY
`π ∈ rauzyClass π₀` and EVERY open set `U ⊆ 𝒜 → ℝ` meeting `rvSimplex 𝒜`, the normalized
Rauzy–Veech orbit of `(π₀, ℓ)` visits `{π} ×ˢ U` infinitely often. -/
theorem ae_forall_open_frequently_mem_rvNormStep {π₀ : PermPair 𝒜}
    (hπ₀ : IsIrreduciblePermPair π₀) (hm : 2 ≤ Fintype.card 𝒜) :
    ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
      ∀ π ∈ rauzyClass π₀, ∀ U : Set (𝒜 → ℝ), IsOpen U → (U ∩ rvSimplex 𝒜).Nonempty →
        {n : ℕ | rauzyVeechPermIter n π₀ ℓ = π ∧
          rvProj (rauzyVeechLenIter n π₀ ℓ) ∈ U}.Infinite := by
  let μ := volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}
  let ℬ := TopologicalSpace.countableBasis (𝒜 → ℝ)
  have hbasis : ∀ π ∈ rauzyClass π₀, ∀ U ∈ ℬ, ∀ᵐ ℓ ∂μ,
      (U ∩ rvSimplex 𝒜).Nonempty →
        {n : ℕ | rauzyVeechPermIter n π₀ ℓ = π ∧
          rvProj (rauzyVeechLenIter n π₀ ℓ) ∈ U}.Infinite := by
    intro π hπ U hU; by_cases hne : (U ∩ rvSimplex 𝒜).Nonempty
    · have hUo : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hU
      exact (ae_frequently_mem_rvNormStep_of_rvSimplexMeasure hπ₀ hm hπ hUo.measurableSet
        (rvSimplexMeasure_pos_of_open_inter hUo hne)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ hne' ↦ absurd hne' hne
  have hae_all : ∀ᵐ ℓ ∂μ, ∀ π ∈ rauzyClass π₀, ∀ U ∈ ℬ, (U ∩ rvSimplex 𝒜).Nonempty →
      {n : ℕ | rauzyVeechPermIter n π₀ ℓ = π ∧
        rvProj (rauzyVeechLenIter n π₀ ℓ) ∈ U}.Infinite := by
    rw [ae_ball_iff (finite_rauzyClass π₀).countable]; intro π hπ
    exact (ae_ball_iff (TopologicalSpace.countable_countableBasis (𝒜 → ℝ))).mpr (hbasis π hπ)
  filter_upwards [hae_all] with ℓ hℓ π hπ V hVo ⟨y, hyV, hyΔ⟩
  obtain ⟨U, hU_mem, hyU, hUV⟩ :=
    (TopologicalSpace.isBasis_countableBasis (𝒜 → ℝ)).mem_nhds_iff.mp (hVo.mem_nhds hyV)
  exact (hℓ π hπ U hU_mem ⟨y, hyU, hyΔ⟩).mono fun n hn ↦ by
    dsimp only [Set.mem_ofPred_eq] at hn ⊢; exact ⟨hn.1, hUV hn.2⟩

end FrequentVisitCorollaries

end PaperLib.Dynamics
