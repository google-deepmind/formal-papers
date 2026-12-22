/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.EssentialValues

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Partial Rigidity Sequences and the Conze–Frączek Criterion

This module develops partial rigidity sequences on pseudo-metric measure spaces, asymptotic
decorrelation along partial rigidity sequences over ergodic probability-preserving transformations,
and the Conze–Frączek partial rigidity criterion for positive-time and two-sided essential values
of cocycles:

1. **Partial rigidity sequences (`MeasureTheory.IsPartialRigiditySeq`)**:
   - Formulated on general pseudo-metric measure spaces without assuming compactness of `X`: a
     strictly increasing time sequence `h : ℕ → ℕ` and measurable sets `Ξ : ℕ → Set X` with
     `μ.real (Ξ n) → δ > 0`, `μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n)) → 0`, and uniform return
     `dist x (T^[h n] x) → 0` on `Ξ n`.
   - Equivalence with the forward-image symmetric-difference formulation
     `μ.real (symmDiff (Ξ n) (e '' Ξ n)) → 0` for invertible measure-preserving automorphisms
     (`isPartialRigiditySeq_iff_image`).
2. **Asymptotic mixing with arbitrary measurable sets
   (`MeasureTheory.tendsto_measure_inter_of_isPartialRigiditySeq`)**:
   - Over an ergodic probability-preserving transformation `T`, every measurable event `M`
     satisfies `μ.real (M ∩ Ξ n) → δ * μ.real M` as `n → ∞`, proved by combining near-invariance
     of `Ξ n` under bounded iterates with $L^1$ ergodic convergence of Birkhoff averages.
3. **Conze–Frączek partial rigidity criterion
   (`MeasureTheory.mem_posEssentialValues_of_isPartialRigiditySeq`)**:
   - On a Borel probability space `(X, μ)` satisfying `[Measure.InnerRegularCompactLTTop μ]`
     (without requiring `CompactSpace X`), if `birkhoffSum T φ (h n)` concentrates in every
     neighborhood of `a : G` uniformly on `Ξ n`, then `a ∈ posEssentialValues T φ μ`.
   - Specializations to exact discrete/pointwise stabilization, two-sided `essentialValues` over
     invertible maps, and `ℤ`-valued cocycles attaining `±1` (`essentialValues = Set.univ`, and
     `posEssentialValues = Set.univ` on atomless countably separated spaces).
4. **Examples and necessity of positive density**:
   - Irrational rotations on `(UnitAddCircle, volume)` admit partial rigidity sequences with
     `δ = 1` on an atomless ergodic probability space.
   - A reflection probability measure on the non-compact line `ℝ` (`¬ CompactSpace ℝ`) admits a
     partial rigidity sequence satisfying `[Measure.InnerRegularCompactLTTop μ]`.
   - Dropping `0 < δ` (`Ξ n = ∅`, `δ = 0`) fails for the constant cocycle `1 : ℤ` over an
     irrational circle rotation (`posEssentialValues = ∅`).

## Main definitions

- `MeasureTheory.IsPartialRigiditySeq`: partial rigidity sequence predicate `(δ, h, Ξ)` for `T`
  on `(X, μ)`.

## Main results

- `MeasureTheory.isPartialRigiditySeq_def`, `MeasureTheory.isPartialRigiditySeq_iff`,
  `MeasureTheory.MeasurePreserving.measure_symmDiff_preimage_eq_image`,
  `MeasureTheory.MeasurePreserving.measureReal_symmDiff_preimage_eq_image`,
  `MeasureTheory.isPartialRigiditySeq_iff_image`: characterizations and forward-image equivalence.
- `MeasureTheory.tendsto_measure_inter_of_isPartialRigiditySeq`: asymptotic mixing with arbitrary
  measurable sets over an ergodic probability-preserving map.
- `MeasureTheory.mem_posEssentialValues_of_isPartialRigiditySeq`,
  `MeasureTheory.mem_posEssentialValues_of_isPartialRigiditySeq_eq`,
  `MeasureTheory.mem_essentialValues_of_isPartialRigiditySeq`,
  `MeasureTheory.mem_essentialValues_int_of_isPartialRigiditySeq`,
  `MeasureTheory.essentialValues_int_eq_univ_of_isPartialRigiditySeq`,
  `MeasureTheory.posEssentialValues_int_eq_univ_of_isPartialRigiditySeq`: the Conze–Frączek
  partial rigidity criterion and integer-cocycle consequences.
- `MeasureTheory.exists_isPartialRigiditySeq_unitAddCircle`,
  `MeasureTheory.exists_isPartialRigiditySeq_noncompact_real`,
  `MeasureTheory.exists_zero_delta_not_mem_posEssentialValues`: compact and non-compact examples,
  and necessity of `0 < δ`.

## References

- J.-P. Conze and K. Frączek, partial rigidity criterion for essential values of cocycles over
  ergodic measure-preserving transformations.
- K. Schmidt, theory of essential values of cocycles on ergodic transformation groups.
* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).

## Tags

ergodic theory, partial rigidity, essential values, Conze-Frączek criterion, Birkhoff cocycles
-/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

/-! ### 1. Partial Rigidity Sequences and Forward-Image Equivalence -/

section Definition

/-- A triple `(δ, h, Ξ)` is a *partial rigidity sequence* for `T : X → X` on `(X, μ)` if `0 < δ`,
`h : ℕ → ℕ` is strictly increasing, each `Ξ n` is measurable with `μ.real (Ξ n) → δ`, the
symmetric differences `Ξ n ∆ (T ⁻¹' Ξ n)` satisfy `μ.real (Ξ n ∆ (T ⁻¹' Ξ n)) → 0`, and
`dist x (T^[h n] x) → 0` uniformly on `Ξ n` as `n → ∞`. This predicate is intended for finite
(in particular probability) measures, since `μ.real` vanishes on sets of infinite measure. -/
def IsPartialRigiditySeq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (δ : ℝ) (h : ℕ → ℕ) (Ξ : ℕ → Set X) : Prop :=
  0 < δ ∧ StrictMono h ∧ (∀ n : ℕ, MeasurableSet (Ξ n)) ∧
    Tendsto (fun n : ℕ ↦ μ.real (Ξ n)) atTop (𝓝 δ) ∧
    Tendsto (fun n : ℕ ↦ μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n))) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Ξ n, dist x (T^[h n] x) < ε

/-- Definitional expansion of `MeasureTheory.IsPartialRigiditySeq`. -/
lemma isPartialRigiditySeq_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (δ : ℝ) (h : ℕ → ℕ) (Ξ : ℕ → Set X) :
    IsPartialRigiditySeq T μ δ h Ξ =
      (0 < δ ∧ StrictMono h ∧ (∀ n : ℕ, MeasurableSet (Ξ n)) ∧
        Tendsto (fun n : ℕ ↦ μ.real (Ξ n)) atTop (𝓝 δ) ∧
        Tendsto (fun n : ℕ ↦ μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n))) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Ξ n, dist x (T^[h n] x) < ε) := by
  rfl

/-- Characterization of `MeasureTheory.IsPartialRigiditySeq`. -/
lemma isPartialRigiditySeq_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {T : X → X} {μ : Measure X} {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} :
    IsPartialRigiditySeq T μ δ h Ξ ↔
      0 < δ ∧ StrictMono h ∧ (∀ n : ℕ, MeasurableSet (Ξ n)) ∧
        Tendsto (fun n : ℕ ↦ μ.real (Ξ n)) atTop (𝓝 δ) ∧
        Tendsto (fun n : ℕ ↦ μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n))) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Ξ n, dist x (T^[h n] x) < ε := by
  rfl

/-- Under a measure-preserving measurable equivalence `e : X ≃ᵐ X`, the symmetric difference with
the preimage `e ⁻¹' S` has the same measure as the symmetric difference with the forward image
`e '' S`. -/
theorem MeasurePreserving.measure_symmDiff_preimage_eq_image {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) {S : Set X}
    (hSm : MeasurableSet S) :
    μ (symmDiff S ((e : X → X) ⁻¹' S)) = μ (symmDiff S ((e : X → X) '' S)) := by
  have himg : (e : X → X) '' S = (e.symm : X → X) ⁻¹' S := e.toEquiv.image_eq_preimage_symm S
  have hpre : (e : X → X) ⁻¹' symmDiff S ((e : X → X) '' S) =
      symmDiff S ((e : X → X) ⁻¹' S) := by
    ext x
    simp only [himg, Set.mem_preimage, Set.mem_symmDiff, MeasurableEquiv.symm_apply_apply]
    tauto
  have hmeas : MeasurableSet (symmDiff S ((e : X → X) '' S)) := by
    rw [himg]
    exact hSm.symmDiff (e.symm.measurable hSm)
  rw [← hpre, he.measure_preimage hmeas.nullMeasurableSet]

/-- Real-valued measure equality between `symmDiff S (e ⁻¹' S)` and `symmDiff S (e '' S)` for a
measure-preserving measurable equivalence `e : X ≃ᵐ X`. -/
theorem MeasurePreserving.measureReal_symmDiff_preimage_eq_image {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) {S : Set X}
    (hSm : MeasurableSet S) :
    μ.real (symmDiff S ((e : X → X) ⁻¹' S)) = μ.real (symmDiff S ((e : X → X) '' S)) := by
  simp only [Measure.real, he.measure_symmDiff_preimage_eq_image hSm]

/-- For a measure-preserving measurable automorphism `e : X ≃ᵐ X`, `IsPartialRigiditySeq` is
equivalent to the forward-image condition `μ.real (symmDiff (Ξ n) (e '' Ξ n)) → 0`. -/
theorem isPartialRigiditySeq_iff_image {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ)
    {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} :
    IsPartialRigiditySeq (e : X → X) μ δ h Ξ ↔
      0 < δ ∧ StrictMono h ∧ (∀ n : ℕ, MeasurableSet (Ξ n)) ∧
        Tendsto (fun n : ℕ ↦ μ.real (Ξ n)) atTop (𝓝 δ) ∧
        Tendsto (fun n : ℕ ↦ μ.real (symmDiff (Ξ n) ((e : X → X) '' Ξ n))) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Ξ n, dist x ((e : X → X)^[h n] x) < ε := by
  rw [isPartialRigiditySeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hΞm ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have heq : (fun n : ℕ ↦ μ.real (symmDiff (Ξ n) ((e : X → X) ⁻¹' Ξ n))) =
      fun n : ℕ ↦ μ.real (symmDiff (Ξ n) ((e : X → X) '' Ξ n)) :=
    funext fun n ↦ he.measureReal_symmDiff_preimage_eq_image (hΞm n)
  rw [heq]

end Definition

/-! ### 2. Asymptotic Mixing Along Partial Rigidity Sequences -/

section Mixing

private lemma abs_measureReal_inter_sub_le_symmDiff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B C₁ C₂ : Set X) :
    |μ.real (B ∩ C₁) - μ.real (B ∩ C₂)| ≤ μ.real (symmDiff C₁ C₂) := by
  rw [abs_sub_le_iff]
  constructor
  · have hsub : B ∩ C₁ ⊆ (B ∩ C₂) ∪ symmDiff C₁ C₂ := fun x ⟨hxB, hx1⟩ ↦ by
      by_cases hx2 : x ∈ C₂
      · exact Or.inl ⟨hxB, hx2⟩
      · exact Or.inr (Or.inl ⟨hx1, hx2⟩)
    have hle := (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
      (measureReal_union_le (μ := μ) (B ∩ C₂) (symmDiff C₁ C₂))
    linarith
  · have hsub : B ∩ C₂ ⊆ (B ∩ C₁) ∪ symmDiff C₁ C₂ := fun x ⟨hxB, hx2⟩ ↦ by
      by_cases hx1 : x ∈ C₁
      · exact Or.inl ⟨hxB, hx1⟩
      · exact Or.inr (Or.inr ⟨hx2, hx1⟩)
    have hle := (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
      (measureReal_union_le (μ := μ) (B ∩ C₁) (symmDiff C₁ C₂))
    linarith

private lemma measureReal_symmDiff_iterate_preimage_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {S : Set X} (hSm : MeasurableSet S) (k : ℕ) :
    μ.real (symmDiff S (T^[k] ⁻¹' S)) ≤ (k : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htri : symmDiff S (T^[k + 1] ⁻¹' S) ⊆
        symmDiff S (T ⁻¹' S) ∪ symmDiff (T ⁻¹' S) (T^[k + 1] ⁻¹' S) :=
      symmDiff_triangle S (T ⁻¹' S) (T^[k + 1] ⁻¹' S)
    have hpre_eq : symmDiff (T ⁻¹' S) (T^[k + 1] ⁻¹' S) = T ⁻¹' symmDiff S (T^[k] ⁻¹' S) := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_preimage, iterate_succ_apply]
    have hmeas : MeasurableSet (symmDiff S (T^[k] ⁻¹' S)) :=
      hSm.symmDiff ((hT.measurable.iterate k) hSm)
    have hmp_real : μ.real (T ⁻¹' symmDiff S (T^[k] ⁻¹' S)) =
        μ.real (symmDiff S (T^[k] ⁻¹' S)) := by
      simp only [Measure.real, hT.measure_preimage hmeas.nullMeasurableSet]
    calc μ.real (symmDiff S (T^[k + 1] ⁻¹' S))
        ≤ μ.real (symmDiff S (T ⁻¹' S) ∪ symmDiff (T ⁻¹' S) (T^[k + 1] ⁻¹' S)) :=
          measureReal_mono htri
      _ ≤ μ.real (symmDiff S (T ⁻¹' S)) + μ.real (symmDiff (T ⁻¹' S) (T^[k + 1] ⁻¹' S)) :=
          measureReal_union_le _ _
      _ = μ.real (symmDiff S (T ⁻¹' S)) + μ.real (symmDiff S (T^[k] ⁻¹' S)) := by
          rw [hpre_eq, hmp_real]
      _ ≤ μ.real (symmDiff S (T ⁻¹' S)) + (k : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) := by push_cast; ring

private lemma setIntegral_birkhoffAverage_indicator_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hTm : Measurable T) {M : Set X}
    (hMm : MeasurableSet M) (S : Set X) (K : ℕ) :
    ∫ x in S, birkhoffAverage ℝ T (M.indicator (1 : X → ℝ)) K x ∂μ =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, μ.real ((T^[k] ⁻¹' M) ∩ S) := by
  have hfun : ∀ x : X, birkhoffAverage ℝ T (M.indicator (1 : X → ℝ)) K x =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (T^[k] ⁻¹' M).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
  simp_rw [hfun]
  rw [integral_const_mul,
    integral_finsetSum (Finset.range K) fun k _ ↦ (integrable_const (1 : ℝ)).indicator
      ((hTm.iterate k) hMm) |>.integrableOn]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpre_m : MeasurableSet (T^[k] ⁻¹' M) := (hTm.iterate k) hMm
  change ∫ x in S, (T^[k] ⁻¹' M).indicator (1 : X → ℝ) x ∂μ = μ.real ((T^[k] ⁻¹' M) ∩ S)
  rw [integral_indicator hpre_m, Measure.restrict_restrict hpre_m]
  change ∫ _ in (T^[k] ⁻¹' M) ∩ S, (1 : ℝ) ∂μ = μ.real ((T^[k] ⁻¹' M) ∩ S)
  rw [setIntegral_const, smul_eq_mul, mul_one]

private lemma abs_measureReal_inter_sub_setIntegral_birkhoffAverage_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hmp : MeasurePreserving T μ μ) {M S : Set X}
    (hMm : MeasurableSet M) (hSm : MeasurableSet S) {K : ℕ} (hK : 1 ≤ K) :
    |μ.real (M ∩ S) - ∫ x in S, birkhoffAverage ℝ T (M.indicator (1 : X → ℝ)) K x ∂μ| ≤
      (K : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [setIntegral_birkhoffAverage_indicator_eq hmp.measurable hMm S K]
  have hconst_avg : μ.real (M ∩ S) = (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, μ.real (M ∩ S) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hKpos.ne', one_mul]
  conv_lhs => rw [hconst_avg]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hKpos.le)).trans
    ?_
  have hterm : ∀ k ∈ Finset.range K,
      |μ.real (M ∩ S) - μ.real ((T^[k] ⁻¹' M) ∩ S)| ≤
        (K : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hpre_inter : μ.real (M ∩ S) = μ.real ((T^[k] ⁻¹' M) ∩ (T^[k] ⁻¹' S)) := by
      have hset : (T^[k] ⁻¹' M) ∩ (T^[k] ⁻¹' S) = T^[k] ⁻¹' (M ∩ S) := rfl
      rw [hset]
      simp only [Measure.real, (hmp.iterate k).measure_preimage (hMm.inter hSm).nullMeasurableSet]
    rw [hpre_inter]
    calc |μ.real ((T^[k] ⁻¹' M) ∩ (T^[k] ⁻¹' S)) - μ.real ((T^[k] ⁻¹' M) ∩ S)|
        ≤ μ.real (symmDiff (T^[k] ⁻¹' S) S) := abs_measureReal_inter_sub_le_symmDiff _ _ _
      _ = μ.real (symmDiff S (T^[k] ⁻¹' S)) := by rw [symmDiff_comm]
      _ ≤ (k : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) :=
          measureReal_symmDiff_iterate_preimage_le hmp hSm k
      _ ≤ (K : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt.le) measureReal_nonneg
  calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, |μ.real (M ∩ S) - μ.real ((T^[k] ⁻¹' M) ∩ S)|
      ≤ (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, (K : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hKpos.le)
    _ = (K : ℝ) * μ.real (symmDiff S (T ⁻¹' S)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hKpos.ne', one_mul]

/-- **Asymptotic Mixing Along a Partial Rigidity Sequence.** Over an ergodic probability-preserving
map `T : X → X`, every partial rigidity sequence `(δ, h, Ξ)` asymptotically mixes with every
measurable set `M ⊆ X`: `μ.real (M ∩ Ξ n) → δ * μ.real M` as `n → ∞`. -/
theorem tendsto_measure_inter_of_isPartialRigiditySeq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X}
    (hrig : IsPartialRigiditySeq T μ δ h Ξ) {M : Set X} (hMm : MeasurableSet M) :
    Tendsto (fun n : ℕ ↦ μ.real (M ∩ Ξ n)) atTop (𝓝 (δ * μ.real M)) := by
  rcases isPartialRigiditySeq_iff.mp hrig with ⟨_, _, hΞm, hΞ_lim, hΞ_symm, _⟩
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  let g : X → ℝ := M.indicator (1 : X → ℝ)
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hMm
  have hg_avg : ⨍ y, g y ∂μ = μ.real M := by
    rw [average_eq_integral, integral_indicator hMm]
    change ∫ _ in M, (1 : ℝ) ∂μ = μ.real M
    rw [setIntegral_const, smul_eq_mul, mul_one]
  -- Step 1: Apply L^1 mean ergodic theorem and choose K ≥ 1 and threshold N.
  have hL1 : Tendsto (fun K : ℕ ↦ ∫ x, |birkhoffAverage ℝ T g K x - μ.real M| ∂μ) atTop (𝓝 0) := by
    simpa only [hg_avg] using hT.tendsto_integral_abs_birkhoffAverage_sub_average hg_int
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hL1) (ε / 3) hε3
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK_err : ∫ x, |birkhoffAverage ℝ T g K x - μ.real M| ∂μ < ε / 3 := by
    have hdist := hK₀ K (le_max_left K₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
    exact hdist
  have hsymm_ev : ∀ᶠ n : ℕ in atTop,
      (K : ℝ) * μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n)) < ε / 3 := by
    have hmul : Tendsto (fun n : ℕ ↦ (K : ℝ) * μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n)))
        atTop (𝓝 ((K : ℝ) * 0)) := hΞ_symm.const_mul (K : ℝ)
    rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds hε3)
  have hlim_ev : ∀ᶠ n : ℕ in atTop, |μ.real M * μ.real (Ξ n) - δ * μ.real M| < ε / 3 := by
    have hmul : Tendsto (fun n : ℕ ↦ μ.real M * μ.real (Ξ n)) atTop (𝓝 (μ.real M * δ)) :=
      hΞ_lim.const_mul (μ.real M)
    rw [mul_comm (μ.real M) δ] at hmul
    exact (Metric.tendsto_nhds.mp hmul) (ε / 3) hε3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsymm_ev.and hlim_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1n, h2n⟩ := hN n hn
  -- Step 2: Bound the near-invariance error and the L^1 Birkhoff approximation error on Ξ n.
  have hbirk_int : Integrable (birkhoffAverage ℝ T g K) μ := by
    have hsum : birkhoffAverage ℝ T g K =
        fun x ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, g (T^[k] x) := by
      ext x
      simp [birkhoffAverage, birkhoffSum]
    rw [hsum]
    exact (integrable_finsetSum _ fun k _ ↦
      (hmp.iterate k).integrable_comp_of_integrable hg_int).const_mul _
  have hdiff1 : |μ.real (M ∩ Ξ n) - ∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ| ≤
      (K : ℝ) * μ.real (symmDiff (Ξ n) (T ⁻¹' Ξ n)) :=
    abs_measureReal_inter_sub_setIntegral_birkhoffAverage_le hmp hMm (hΞm n) hK1
  have hdiff2 : |∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ - μ.real M * μ.real (Ξ n)| < ε / 3 := by
    have hconst_int : μ.real M * μ.real (Ξ n) = ∫ _ in Ξ n, μ.real M ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst_int, ← integral_sub hbirk_int.integrableOn (integrable_const _).integrableOn]
    calc |∫ x in Ξ n, (birkhoffAverage ℝ T g K x - μ.real M) ∂μ|
        ≤ ∫ x in Ξ n, |birkhoffAverage ℝ T g K x - μ.real M| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |birkhoffAverage ℝ T g K x - μ.real M| ∂μ :=
          setIntegral_le_integral (hbirk_int.sub (integrable_const _)).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ < ε / 3 := hK_err
  -- Step 3: Combine the three ε/3 bounds via the triangle inequality.
  rw [Real.dist_eq]
  have htri1 := abs_add_le
    ((μ.real (M ∩ Ξ n) - ∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ) +
      (∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ - μ.real M * μ.real (Ξ n)))
    (μ.real M * μ.real (Ξ n) - δ * μ.real M)
  have htri2 := abs_add_le
    (μ.real (M ∩ Ξ n) - ∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ)
    (∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ - μ.real M * μ.real (Ξ n))
  have hsplit : μ.real (M ∩ Ξ n) - δ * μ.real M =
      (μ.real (M ∩ Ξ n) - ∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ) +
        (∫ x in Ξ n, birkhoffAverage ℝ T g K x ∂μ - μ.real M * μ.real (Ξ n)) +
        (μ.real M * μ.real (Ξ n) - δ * μ.real M) := by ring
  rw [hsplit]
  linarith

end Mixing

/-! ### 3. Conze–Frączek Partial Rigidity Criterion for Essential Values -/

section ConzeFraczek

/-- **Conze–Frączek Partial Rigidity Criterion.** Let `T` be an ergodic probability-preserving
transformation on a Borel pseudo-metric space `(X, μ)` with `[Measure.InnerRegularCompactLTTop μ]`,
and let `(δ, h, Ξ)` be a partial rigidity sequence for `T`. If `φ : X → G` into a topological
additive commutative monoid `G` satisfies that for every neighborhood `U ∈ 𝓝 a`, eventually for
all `x ∈ Ξ n`, `birkhoffSum T φ (h n) x ∈ U`, then `a ∈ posEssentialValues T φ μ`. -/
theorem mem_posEssentialValues_of_isPartialRigiditySeq {X G : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {T : X → X} (hT : Ergodic T μ)
    [AddCommMonoid G] [TopologicalSpace G] {φ : X → G}
    {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} (hrig : IsPartialRigiditySeq T μ δ h Ξ) {a : G}
    (hbirk : ∀ U ∈ 𝓝 a, ∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum T φ (h n) x ∈ U) :
    a ∈ posEssentialValues T φ μ := by
  rcases isPartialRigiditySeq_iff.mp hrig with ⟨hδ, hh_mono, _, _, _, hdist⟩
  intro A hAm hApos U hU
  -- Step 1: Choose inner compact K ⊆ A and outer open W ⊇ A within η.
  have hAreal_pos : 0 < μ.real A :=
    ENNReal.toReal_pos hApos.ne' (measure_ne_top μ A)
  let η : ℝ := min (μ.real A / 2) (δ * μ.real A / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_enn : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨K, hKA, hKco, hKcl, hK_lt⟩ :=
    hAm.exists_isCompact_isClosed_lt_add (measure_ne_top μ A) hη_enn
  have hKm : MeasurableSet K := hKcl.measurableSet
  have hAK_real : μ.real A < μ.real K + η := by
    have hlt' : μ A < ENNReal.ofReal (μ.real K + η) := by
      rwa [ENNReal.ofReal_add measureReal_nonneg hη_pos.le, ofReal_measureReal]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ A)).mp hlt'
  have h2η_lt : 2 * η < δ * μ.real K := by
    have hK_gt : μ.real A / 2 < μ.real K := by
      have hle : η ≤ μ.real A / 2 := min_le_left _ _
      linarith
    have hle2 : η ≤ δ * μ.real A / 4 := min_le_right _ _
    have hmul : δ * (μ.real A / 2) < δ * μ.real K := mul_lt_mul_of_pos_left hK_gt hδ
    linarith
  obtain ⟨W, hAW, hWo, hW_lt⟩ :
      ∃ W : Set X, A ⊆ W ∧ IsOpen W ∧ μ W < μ A + ENNReal.ofReal η :=
    exists_isOpen_lt_of_lt A (μ A + ENNReal.ofReal η)
      (ENNReal.lt_add_right (measure_ne_top μ A) hη_enn)
  have hWA_lt : μ.real (W \ A) < η := by
    have hdiff_lt : ENNReal.ofReal (μ.real (W \ A)) < ENNReal.ofReal η := by
      rw [ofReal_measureReal]
      exact measure_sdiff_lt_of_lt_add hAm.nullMeasurableSet hAW (measure_ne_top μ A) hW_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hη_pos).mp hdiff_lt
  -- Step 2: Use asymptotic mixing on K ∩ Ξ n and uniform return inside an r-thickening of K.
  have hW_nhds : W ∈ 𝓝ˢ K := hWo.mem_nhdsSet.mpr (hKA.trans hAW)
  obtain ⟨r, hr_pos, hthick⟩ := (Metric.mem_nhdsSet_iff hKco).mp hW_nhds
  have hmix := tendsto_measure_inter_of_isPartialRigiditySeq hT hrig hKm
  have hmix_ev : ∀ᶠ n : ℕ in atTop, 2 * η < μ.real (K ∩ Ξ n) :=
    hmix.eventually (lt_mem_nhds h2η_lt)
  have hall := (eventually_ge_atTop (1 : ℕ)).and
    ((hdist r hr_pos).and ((hbirk U hU).and hmix_ev))
  obtain ⟨n, hn1, hdist_n, hbirk_n, hmix_n⟩ := hall.exists
  have hhn1 : 1 ≤ h n := hn1.trans (hh_mono.id_le n)
  -- Step 3: Show the good return set G_set ⊆ A ∩ T^[h n] ⁻¹' A has positive measure.
  let G_set : Set X := (K ∩ Ξ n) ∩ (T^[h n] ⁻¹' A)
  have hWA_m : MeasurableSet (W \ A) := hWo.measurableSet.diff hAm
  have hbad_sub : (K ∩ Ξ n) \ G_set ⊆ T^[h n] ⁻¹' (W \ A) := by
    rintro x ⟨⟨hxK, hxΞ⟩, hxnot⟩
    have hxnotA : T^[h n] x ∉ A := fun hmem ↦ hxnot ⟨⟨hxK, hxΞ⟩, hmem⟩
    have hdist_x : dist (T^[h n] x) x < r := by
      rw [dist_comm]
      exact hdist_n x hxΞ
    have hxW : T^[h n] x ∈ W := hthick (Metric.mem_thickening_iff.mpr ⟨x, hxK, hdist_x⟩)
    exact ⟨hxW, hxnotA⟩
  have hbad_le : μ.real ((K ∩ Ξ n) \ G_set) < η := by
    have hpre_eq : μ.real (T^[h n] ⁻¹' (W \ A)) = μ.real (W \ A) := by
      simp only [Measure.real,
        (hT.toMeasurePreserving.iterate (h n)).measure_preimage hWA_m.nullMeasurableSet]
    exact (measureReal_mono (μ := μ) hbad_sub (measure_ne_top μ _)).trans_lt
      (hpre_eq.trans_lt hWA_lt)
  have hcov : K ∩ Ξ n ⊆ G_set ∪ ((K ∩ Ξ n) \ G_set) := fun x hx ↦ by
    by_cases hxG : x ∈ G_set
    · exact Or.inl hxG
    · exact Or.inr ⟨hx, hxG⟩
  have hG_real_pos : 0 < μ.real G_set := by
    have hle := (measureReal_mono (μ := μ) hcov (measure_ne_top μ _)).trans
      (measureReal_union_le (μ := μ) G_set ((K ∩ Ξ n) \ G_set))
    linarith
  have hG_pos : 0 < μ G_set := pos_iff_ne_zero.mpr ((measureReal_ne_zero_iff).mp hG_real_pos.ne')
  have hG_sub : G_set ⊆ {x ∈ A | T^[h n] x ∈ A ∧ birkhoffSum T φ (h n) x ∈ U} := by
    rintro x ⟨⟨hxK, hxΞ⟩, hnxA⟩
    exact ⟨hKA hxK, hnxA, hbirk_n x hxΞ⟩
  exact ⟨h n, hhn1, hG_pos.trans_le (measure_mono hG_sub)⟩

/-- Exact-value specialization of `mem_posEssentialValues_of_isPartialRigiditySeq`: if
`birkhoffSum T φ (h n)` eventually equals `a` on `Ξ n`, then `a ∈ posEssentialValues T φ μ`. -/
theorem mem_posEssentialValues_of_isPartialRigiditySeq_eq {X G : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {T : X → X} (hT : Ergodic T μ)
    [AddCommMonoid G] [TopologicalSpace G] {φ : X → G}
    {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} (hrig : IsPartialRigiditySeq T μ δ h Ξ) {a : G}
    (hbirk : ∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum T φ (h n) x = a) :
    a ∈ posEssentialValues T φ μ :=
  mem_posEssentialValues_of_isPartialRigiditySeq hT hrig fun _ hU ↦
    hbirk.mono fun _ hn x hx ↦ hn x hx ▸ mem_of_mem_nhds hU

/-- Two-sided `essentialValues` version of the Conze–Frączek partial rigidity criterion over an
ergodic automorphism `e : Equiv.Perm X`. -/
theorem mem_essentialValues_of_isPartialRigiditySeq {X G : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {e : Equiv.Perm X} (he : Ergodic (e : X → X) μ)
    [AddCommGroup G] [TopologicalSpace G] {φ : X → G}
    {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} (hrig : IsPartialRigiditySeq (e : X → X) μ δ h Ξ)
    {a : G} (hbirk : ∀ U ∈ 𝓝 a, ∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum (e : X → X) φ (h n) x ∈ U) :
    a ∈ essentialValues e φ μ :=
  posEssentialValues_subset_essentialValues e φ μ
    (mem_posEssentialValues_of_isPartialRigiditySeq he hrig hbirk)

/-- Integer-valued specialization of the Conze–Frączek partial rigidity criterion: if
`birkhoffSum e φ (h n) = a` eventually on `Ξ n`, then `a` belongs to both `posEssentialValues` and
`essentialValues`. -/
theorem mem_essentialValues_int_of_isPartialRigiditySeq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {e : X ≃ᵐ X} (he : Ergodic e μ) {φ : X → ℤ}
    {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} (hrig : IsPartialRigiditySeq (e : X → X) μ δ h Ξ)
    {a : ℤ} (hbirk : ∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum (e : X → X) φ (h n) x = a) :
    a ∈ posEssentialValues (e : X → X) φ μ ∧ a ∈ essentialValues e.toEquiv φ μ := by
  have hpos : a ∈ posEssentialValues (e : X → X) φ μ :=
    mem_posEssentialValues_of_isPartialRigiditySeq_eq he hrig hbirk
  exact ⟨hpos, posEssentialValues_subset_essentialValues e.toEquiv φ μ hpos⟩

/-- If a measurable `ℤ`-valued cocycle `φ` over an ergodic automorphism `e : X ≃ᵐ X` eventually
attains `a = 1` or `a = -1` along a partial rigidity sequence, then
`essentialValues e.toEquiv φ μ = Set.univ`. -/
theorem essentialValues_int_eq_univ_of_isPartialRigiditySeq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {e : X ≃ᵐ X} (he : Ergodic e μ) {φ : X → ℤ}
    (hφ : Measurable φ) {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X}
    (hrig : IsPartialRigiditySeq (e : X → X) μ δ h Ξ) {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hbirk : ∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum (e : X → X) φ (h n) x = a) :
    essentialValues e.toEquiv φ μ = Set.univ := by
  have hmem : a ∈ essentialValues e.toEquiv φ μ :=
    (mem_essentialValues_int_of_isPartialRigiditySeq he hrig hbirk).2
  let H : AddSubgroup ℤ := essentialValuesSubgroup he.toMeasurePreserving hφ
  have h1 : (1 : ℤ) ∈ H := by
    rcases ha with rfl | rfl
    · exact hmem
    · simpa using H.neg_mem hmem
  ext k
  simp only [Set.mem_univ, iff_true]
  change k ∈ H
  have hk : k • (1 : ℤ) ∈ H := H.zsmul_mem h1 k
  rwa [smul_eq_mul, mul_one] at hk

/-- Under `[MeasurableSpace.CountablySeparated X]` and `[IsAtomless μ]`, attaining `1` or `-1`
along a partial rigidity sequence implies `posEssentialValues (e : X → X) φ μ = Set.univ`. -/
theorem posEssentialValues_int_eq_univ_of_isPartialRigiditySeq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.InnerRegularCompactLTTop μ] [IsAtomless μ]
    {e : X ≃ᵐ X} (he : Ergodic e μ) {φ : X → ℤ} (hφ : Measurable φ)
    {δ : ℝ} {h : ℕ → ℕ} {Ξ : ℕ → Set X} (hrig : IsPartialRigiditySeq (e : X → X) μ δ h Ξ)
    {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hbirk : ∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum (e : X → X) φ (h n) x = a) :
    posEssentialValues (e : X → X) φ μ = Set.univ := by
  have hpos : a ∈ posEssentialValues (e : X → X) φ μ :=
    mem_posEssentialValues_of_isPartialRigiditySeq_eq he hrig hbirk
  rw [posEssentialValues_eq_essentialValues_of_nonempty he hφ ⟨a, hpos⟩]
  exact essentialValues_int_eq_univ_of_isPartialRigiditySeq he hφ hrig ha hbirk

end ConzeFraczek

/-! ### 4. Examples and Necessity of Positive Density -/

section Examples

private lemma exists_gt_norm_nsmul_lt_unitAddCircle (α : UnitAddCircle) (N : ℕ) {r : ℝ}
    (hr : 0 < r) : ∃ m : ℕ, N < m ∧ ‖m • α‖ < r := by
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k : ℕ ↦ k • α) fun _ ↦ mem_univ _
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hφ_lim) (r / 2) (half_pos hr)
  let k₁ : ℕ := k₀
  let k₂ : ℕ := max k₀ (φ k₁ + N + 1)
  have hk₁ : k₀ ≤ k₁ := le_rfl
  have hk₂ : k₀ ≤ k₂ := le_max_left _ _
  have hlt : φ k₁ + N < φ k₂ := by
    have hle : φ k₁ + N + 1 ≤ k₂ := le_max_right _ _
    exact Nat.lt_of_succ_le (hle.trans (hφ_mono.id_le k₂))
  refine ⟨φ k₂ - φ k₁, by omega, ?_⟩
  have hsub : (φ k₂ - φ k₁) • α = φ k₂ • α - φ k₁ • α := by
    have hadd : ((φ k₂ - φ k₁) + φ k₁) • α = φ k₂ • α := by
      rw [Nat.sub_add_cancel (by omega)]
    rw [add_nsmul] at hadd
    exact eq_sub_of_add_eq hadd
  rw [hsub, ← dist_eq_norm]
  calc dist (φ k₂ • α) (φ k₁ • α)
      ≤ dist (φ k₂ • α) z + dist z (φ k₁ • α) := dist_triangle _ _ _
    _ = dist (φ k₂ • α) z + dist (φ k₁ • α) z := by rw [dist_comm z]
    _ < r / 2 + r / 2 := add_lt_add (hk₀ k₂ hk₂) (hk₀ k₁ hk₁)
    _ = r := add_halves r

/-- Every rotation `x ↦ x + α` on `(UnitAddCircle, volume)` admits a rigidity sequence
`(1, h, fun _ ↦ Set.univ)`; in particular, irrational rotations satisfy all hypotheses of the
Conze–Frączek partial rigidity criterion on an atomless ergodic probability space. -/
theorem exists_isPartialRigiditySeq_unitAddCircle :
    ∃ α : UnitAddCircle, addOrderOf α = 0 ∧
      Ergodic (fun x : UnitAddCircle ↦ x + α) volume ∧
      IsAtomless (volume : Measure UnitAddCircle) ∧
      ∃ h : ℕ → ℕ, IsPartialRigiditySeq (fun x : UnitAddCircle ↦ x + α) volume 1 h
        (fun _ ↦ Set.univ) := by
  obtain ⟨_, _, α, hord, _⟩ := exists_nontrivial_essentialValues_witnesses
  have herg : Ergodic (fun x : UnitAddCircle ↦ x + α) volume :=
    AddCircle.ergodic_add_right.mpr hord
  have hatom : IsAtomless (volume : Measure UnitAddCircle) := by
    rw [isAtomless_iff_nullSingletonClass]
    refine ⟨fun x ↦ ?_⟩
    simp [(Measure.IsAddHaarMeasure.nullSingletonClass
      (G := UnitAddCircle) (μ := volume)).measure_singleton x]
  let step : ℕ → ℕ → ℕ := fun n prev ↦
    (exists_gt_norm_nsmul_lt_unitAddCircle α prev
      (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).choose
  let h : ℕ → ℕ := fun n ↦ Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) prev) n
  have hh_step : ∀ n : ℕ, h n < h (n + 1) ∧ ‖h (n + 1) • α‖ < 1 / (n + 2 : ℝ) := by
    intro n
    have hspec := (exists_gt_norm_nsmul_lt_unitAddCircle α (h n)
      (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) + 1 : ℝ))).choose_spec
    refine ⟨hspec.1, hspec.2.trans_eq ?_⟩
    congr 1
    push_cast
    ring
  have hh_mono : StrictMono h := strictMono_nat_of_lt_succ fun n ↦ (hh_step n).1
  refine ⟨α, hord, herg, hatom, h, one_pos, hh_mono, fun _ ↦ .univ, ?_, ?_, ?_⟩
  · simp [Measure.real]
  · simp
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N + 1, fun n hn x _ ↦ ?_⟩
    have hiter : ∀ k : ℕ, (fun y : UnitAddCircle ↦ y + α)^[k] x = x + k • α := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih, add_assoc, ← succ_nsmul]
    rw [hiter (h n), dist_self_add_right]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hle : 1 / (m + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ m + 2))
    exact (hh_step m).2.trans_le (hle.trans hN.le)

/-- On the non-compact metric space `ℝ` (`¬ CompactSpace ℝ`), the two-point probability measure
`(2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)` satisfies
`[Measure.InnerRegularCompactLTTop μ]` and the ergodic reflection `x ↦ 1 - x` admits a partial
rigidity sequence `(1, fun n ↦ 2 * n + 2, fun _ ↦ Set.univ)`. -/
theorem exists_isPartialRigiditySeq_noncompact_real :
    ¬ CompactSpace ℝ ∧
      ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : Measure.InnerRegularCompactLTTop μ),
        Ergodic (fun x : ℝ ↦ 1 - x) μ ∧
        IsPartialRigiditySeq (fun x : ℝ ↦ 1 - x) μ 1 (fun n ↦ 2 * n + 2) (fun _ ↦ Set.univ) := by
  refine ⟨not_compactSpace_iff.mpr inferInstance, ?_⟩
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have htwo : ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) univ =
        (2 : ℝ≥0∞)⁻¹ * (1 + 1) := by
      simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [htwo, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  have hreg : Measure.InnerRegularCompactLTTop μ := inferInstance
  let T : ℝ → ℝ := fun x ↦ 1 - x
  have hTm : Measurable T := measurable_const.sub measurable_id
  have hmp : MeasurePreserving T μ μ := by
    refine ⟨hTm, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hTm hs]
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hTm hs)]
    have h01 : (T ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) 0 = s.indicator 1 1 := by
      by_cases h1 : (1 : ℝ) ∈ s <;> simp [T, h1]
    have h10 : (T ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) 1 = s.indicator 1 0 := by
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [T, h0]
    rw [h01, h10, add_comm]
  have herg : Ergodic T μ := by
    refine Ergodic.of_preimage_eq hmp fun s hs hsinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases h0 : (0 : ℝ) ∈ s
    · have h1 : (1 : ℝ) ∈ s := by
        have hmem : (0 : ℝ) ∈ T ⁻¹' s := by rwa [hsinv]
        simpa [T] using hmem
      refine Or.inr (ae_eq_univ.mpr ?_)
      simp [μ, hs.compl, h0, h1]
    · have h1 : (1 : ℝ) ∉ s := by
        intro h1s
        have hmem : (1 : ℝ) ∈ T ⁻¹' s := by rwa [hsinv]
        exact h0 (by simpa [T] using hmem)
      refine Or.inl (ae_eq_empty.mpr ?_)
      simp [μ, hs, h0, h1]
  refine ⟨μ, hprob, hreg, herg, one_pos, fun a b hab ↦ by dsimp only; omega,
    fun _ ↦ .univ, ?_, ?_, ?_⟩
  · simp [Measure.real]
  · simp
  · intro ε hε
    refine Eventually.of_forall fun n x _ ↦ ?_
    have hiter2 : ∀ k : ℕ, T^[2 * k] x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih]
        change 1 - (1 - x) = x
        ring
    dsimp only
    have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
    change dist x (T^[2 * n + 2] x) < ε
    rw [h2, hiter2 (n + 1), dist_self]
    exact hε

/-- Necessity of `0 < δ`: on `(UnitAddCircle, volume)` under an irrational rotation, taking
`Ξ n = ∅` (`δ = 0`) satisfies all conditions of `IsPartialRigiditySeq` except `0 < δ` and satisfies
`∀ x ∈ Ξ n, birkhoffSum T (fun _ ↦ (1 : ℤ)) (n + 1) x = 0`, yet `(0 : ℤ)` is not a positive-time
essential value. -/
theorem exists_zero_delta_not_mem_posEssentialValues :
    ∃ α : UnitAddCircle,
      let T : UnitAddCircle → UnitAddCircle := fun x ↦ x + α
      let Ξ : ℕ → Set UnitAddCircle := fun _ ↦ ∅
      let h : ℕ → ℕ := fun n ↦ n + 1
      Ergodic T volume ∧ StrictMono h ∧ (∀ n, MeasurableSet (Ξ n)) ∧
        Tendsto (fun n ↦ volume.real (Ξ n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ volume.real (symmDiff (Ξ n) (T ⁻¹' Ξ n))) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Ξ n, dist x (T^[h n] x) < ε) ∧
        (∀ᶠ n in atTop, ∀ x ∈ Ξ n, birkhoffSum T (fun _ ↦ (1 : ℤ)) (h n) x = 0) ∧
        (0 : ℤ) ∉ posEssentialValues T (fun _ ↦ (1 : ℤ)) volume := by
  obtain ⟨α, hord, herg, _, _⟩ := exists_isPartialRigiditySeq_unitAddCircle
  refine ⟨α, herg, fun a b hab ↦ by dsimp only; omega, fun _ ↦ .empty, by simp, by simp,
    fun _ _ ↦ Eventually.of_forall fun _ _ hx ↦ False.elim hx,
    Eventually.of_forall fun _ _ hx ↦ False.elim hx, ?_⟩
  rw [posEssentialValues_addCircle_irrational_const_one_eq_empty hord]
  exact notMem_empty 0

end Examples

end MeasureTheory
