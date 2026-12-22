/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.CompactConvergence
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integrally Positive-Definite Functions on Locally Compact Groups

This module develops integrally positive-definite functions on locally compact groups in both
additive (locally compact abelian) and multiplicative (possibly non-abelian) forms:

1. **Additive definition and basic algebraic/measure properties
   (`PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`)**: definition via double integration
   against compactly supported continuous test functions, `ComplexOrder` characterization,
   almost-everywhere congruence (`IsIntegrallyPositiveDefinite.congr_ae`), closure under nonnegative
   real scaling (`IsIntegrallyPositiveDefinite.smul_of_nonneg`), and closure under addition for
   essentially bounded measurable functions (`IsIntegrallyPositiveDefinite.add`).
2. **Weak-$L^2$ sequential limit closure
   (`PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite.of_tendsto_weak_L2`)**: a
   weak-$L^2(G, \mu)$ limit of integrally positive-definite functions is integrally positive
   definite.
3. **Bridge from continuous positive-definite functions
   (`PaperLib.IsPositiveDefiniteSub.isIntegrallyPositiveDefinite`)**: every continuous
   positive-definite function on an LCA group is integrally positive definite with respect to any
   regular Haar measure.
4. **General multiplicative `L∞` formulation and bridge
   (`PaperLib.MeasureTheory.IsIntegrallyPositiveType`)**: bounded `AEStronglyMeasurable` functions
   on a locally compact group satisfying `0 ≤ ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ`
   for all `φ ∈ C_c(G, ℂ)`, equivalence with the `L¹`-involution convolution form
   (`isIntegrallyPositiveType_iff_involution_conv`), and equivalence with
   `IsIntegrallyPositiveDefinite` on `Multiplicative G`
   (`isIntegrallyPositiveType_multiplicative_iff`).

## Main declarations

* `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`,
  `PaperLib.MeasureTheory.isIntegrallyPositiveDefinite_def`,
  `PaperLib.MeasureTheory.isIntegrallyPositiveDefinite_iff`,
  `PaperLib.MeasureTheory.isIntegrallyPositiveDefinite_zero`.
* `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite.congr_ae`,
  `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite.smul_of_nonneg`,
  `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite.add`,
  `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite.of_tendsto_weak_L2`.
* `PaperLib.IsPositiveDefiniteSub.isIntegrallyPositiveDefinite`.
* `PaperLib.MeasureTheory.IsIntegrallyPositiveType`,
  `PaperLib.MeasureTheory.isIntegrallyPositiveType_iff`,
  `PaperLib.MeasureTheory.isIntegrallyPositiveType_iff_involution_conv`,
  `PaperLib.MeasureTheory.isIntegrallyPositiveType_multiplicative_iff`.

## References

* Mita Dimpho Ramabulana, *On the Existence of an Extremal Function for the Delsarte Extremal
  Problem*, arXiv:2407.04410 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ComplexOrder ENNReal InnerProductSpace Pointwise
  Topology

/-! ### 1. Definition and basic properties -/

namespace PaperLib.MeasureTheory

section Definition

variable {G : Type*} [TopologicalSpace G] [Sub G] [MeasurableSpace G]

/-- A function `f : G → ℂ` on a measurable space equipped with subtraction is
**integrally positive definite** with respect to a measure `μ` if
`0 ≤ ∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ` for every compactly supported
continuous function `h : CompactlySupportedContinuousMap G ℂ`. -/
def IsIntegrallyPositiveDefinite (μ : Measure G) (f : G → ℂ) : Prop :=
  ∀ h : CompactlySupportedContinuousMap G ℂ,
    0 ≤ ∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`. -/
theorem isIntegrallyPositiveDefinite_def (μ : Measure G) (f : G → ℂ) :
    IsIntegrallyPositiveDefinite μ f ↔
      ∀ h : CompactlySupportedContinuousMap G ℂ,
        0 ≤ ∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite` in terms of real and
imaginary parts of the double integral. -/
theorem isIntegrallyPositiveDefinite_iff (μ : Measure G) (f : G → ℂ) :
    IsIntegrallyPositiveDefinite μ f ↔
      ∀ h : CompactlySupportedContinuousMap G ℂ,
        0 ≤ (∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ).re ∧
          (∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ).im = 0 := by
  simp only [isIntegrallyPositiveDefinite_def, Complex.nonneg_iff, eq_comm (a := (0 : ℝ))]

/-- The zero function is integrally positive definite with respect to any measure. -/
theorem isIntegrallyPositiveDefinite_zero (μ : Measure G) :
    IsIntegrallyPositiveDefinite μ 0 := fun h ↦ by simp

end Definition

section Helpers

private lemma isCompact_sub {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {A B : Set G} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (A - B) := by rw [sub_eq_add_neg]; exact hA.add hB.neg

private lemma cc_norm_le_bound {G : Type*} [TopologicalSpace G] [Zero G]
    (h : CompactlySupportedContinuousMap G ℂ) : ∃ M : ℝ, 0 < M ∧ ∀ x : G, ‖h x‖ ≤ M := by
  obtain ⟨B, hB⟩ := h.toBoundedContinuousFunction.map_bounded'
  refine ⟨max (‖h 0‖ + B) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
  have hd : ‖h x - h 0‖ ≤ B := by simpa [dist_eq_norm] using hB x 0
  linarith [norm_le_insert' (h x) (h 0), le_max_left (‖h 0‖ + B) 1]

private lemma integrable_indicator_const_of_isCompact {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) (c : ℝ) : Integrable (K.indicator fun _ ↦ c) μ :=
  (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.isClosed.measurableSet

private lemma integral_indicator_const_of_isCompact {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {K : Set G} (hK : IsCompact K) (c : ℝ) :
    (∫ x, K.indicator (fun _ ↦ c) x ∂μ) = c * μ.real K := by
  rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

private lemma memLp_cc {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (h : CompactlySupportedContinuousMap G ℂ) :
    MemLp h 2 μ :=
  (map_continuous h).memLp_of_hasCompactSupport h.hasCompactSupport

private lemma memLp_indicator_of_isCompact {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    {K : Set G} (hK : IsCompact K) : MemLp (K.indicator f) 2 μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine (memLp_indicator_const (2 : ℝ≥0∞) hKm.nullMeasurableSet (max C 0)
    (Or.inr hK.measure_lt_top.ne)).mono' (hf_meas.indicator hKm) ?_
  filter_upwards [hf_bdd] with g hg
  by_cases hgK : g ∈ K
  · simp only [Set.indicator_of_mem hgK]; exact hg.trans (le_max_left C 0)
  · simp [Set.indicator_of_notMem hgK]

private lemma integrable_fin_sum {G : Type*} [MeasurableSpace G] {μ : Measure G} {N : ℕ}
    (s : Finset (Fin N)) (g : Fin N → G → ℂ) (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun v ↦ ∑ i ∈ s, g i v) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hg a).add ih

private lemma integral_fin_sum {G : Type*} [MeasurableSpace G] {μ : Measure G} {N : ℕ}
    (g : Fin N → G → ℂ) (hg : ∀ i, Integrable (g i) μ) :
    (∫ v, ∑ i : Fin N, g i v ∂μ) = ∑ i : Fin N, ∫ v, g i v ∂μ := by
  classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [integral_add (hg a) (integrable_fin_sum s g hg), ih]

private lemma exists_nhds_zero_norm_sub_lt_on_compact {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {K : Set G} (hK : IsCompact K)
    {f : G → ℂ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧ ∀ x ∈ K, ∀ y : G, y - x ∈ W → ‖f y - f x‖ < δ := by
  have hloc (x : G) : ∃ U W : Set G, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ (0 : G) ∈ W ∧
      ∀ u ∈ U, ∀ w ∈ W, ‖f (u + w) - f u‖ < δ := by
    have hopen : IsOpen {p : G × G | ‖f (p.1 + p.2) - f p.1‖ < δ} :=
      isOpen_lt (((hf.comp (continuous_fst.add continuous_snd)).sub
        (hf.comp continuous_fst)).norm) continuous_const
    obtain ⟨U, V, hU, hV, hxU, h0V, hsub⟩ := isOpen_prod_iff.mp hopen x 0 (by simpa using hδ)
    exact ⟨U, V, hU, hxU, hV, h0V, fun u hu w hw ↦ hsub (Set.mk_mem_prod hu hw)⟩
  choose U W hU_open hxU hW_open h0W hUW using hloc
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover U hU_open fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  refine ⟨⋂ x ∈ t, W x, isOpen_biInter_finset fun x _ ↦ hW_open x,
    Set.mem_iInter₂.mpr fun x _ ↦ h0W x, fun x hxK _ hxy ↦ ?_⟩
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov hxK)
  simpa [add_sub_cancel] using hUW z x hxz _ (Set.mem_iInter₂.mp hxy z hzt)

private lemma exists_nhds_zero_norm_sub_lt {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (h : CompactlySupportedContinuousMap G ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧ ∀ x y : G, y - x ∈ W → ‖h y - h x‖ < δ := by
  obtain ⟨W₀, hW₀_open, h0W₀, hW₀⟩ :=
    exists_nhds_zero_norm_sub_lt_on_compact h.hasCompactSupport.isCompact (map_continuous h) hδ
  refine ⟨W₀ ∩ (-W₀), hW₀_open.inter hW₀_open.neg, ⟨h0W₀, by simpa using h0W₀⟩, fun x y hxy ↦ ?_⟩
  by_cases hxK : x ∈ tsupport h
  · exact hW₀ x hxK y hxy.1
  · by_cases hyK : y ∈ tsupport h
    · rw [norm_sub_rev]; exact hW₀ y hyK x (by simpa [neg_sub] using hxy.2)
    · simp [image_eq_zero_of_notMem_tsupport hxK, image_eq_zero_of_notMem_tsupport hyK, hδ]

private lemma exists_disjoint_cover_of_isCompact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    {K : Set G} (hK : IsCompact K) (hKm : MeasurableSet K)
    {W : Set G} (hW_open : IsOpen W) (h0W : (0 : G) ∈ W) :
    ∃ (N : ℕ) (x : Fin N → G) (E : Fin N → Set G),
      (∀ i, x i ∈ K) ∧ (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ K) ∧
      (Pairwise fun i j ↦ Disjoint (E i) (E j)) ∧ (⋃ i, E i) = K ∧
      (∀ i, ∀ y ∈ E i, y - x i ∈ W) := by
  classical
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ hW_open.preimage (continuous_id.sub continuous_const))
    (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, show y - y ∈ W by simpa using h0W⟩)
  let _ : Fintype t := ht_fin.fintype; let N : ℕ := Fintype.card t
  let e : Fin N ≃ t := (Fintype.equivFin t).symm; let x : Fin N → G := fun i ↦ (e i).val
  let Bset : Fin N → Set G := fun i ↦ {y | y - x i ∈ W}
  have hB_meas : ∀ i, MeasurableSet (Bset i) := fun i ↦
    (hW_open.preimage (continuous_id.sub continuous_const)).measurableSet
  let E : Fin N → Set G := fun i ↦ (K ∩ Bset i) \ ⋃ j < i, Bset j
  refine ⟨N, x, E, fun i ↦ ht_sub (e i).property, fun i ↦ (hKm.inter (hB_meas i)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB_meas j),
    fun _ ↦ Set.sdiff_subset.trans inter_subset_left, ?_, ?_, fun _ _ hy ↦ hy.1.2⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hyi hyj ↦ hyj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hyi.1.2⟩)
    · exact Set.disjoint_left.mpr fun _ hyi hyj ↦ hyi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hyj.1.2⟩)
  · apply Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.sdiff_subset.trans inter_subset_left)
    intro y hyK
    let s : Finset (Fin N) := Finset.univ.filter fun i ↦ y ∈ Bset i
    have hs : s.Nonempty := by
      obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov hyK)
      exact ⟨e.symm ⟨z, hzt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Bset, x] using hyz⟩⟩
    let i₀ : Fin N := s.min' hs
    refine Set.mem_iUnion.mpr ⟨i₀, ⟨hyK, (Finset.mem_filter.mp (s.min'_mem hs)).2⟩, ?_⟩
    rw [Set.mem_iUnion₂]; push Not
    exact fun j hj hyj ↦
      not_lt_of_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩)) hj

private lemma sum_disjoint_cover {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {N : ℕ} {K : Set G} {E : Fin N → Set G} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_sub : ∀ i, E i ⊆ K) (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (hE_union : (⋃ i, E i) = K) {φ : G → ℂ} (hφ_zero : ∀ v ∉ K, φ v = 0)
    (hφ_int : Integrable φ μ) : (∫ v, φ v ∂μ) = ∑ i : Fin N, ∫ v in E i, φ v ∂μ := by
  have hsum : (fun v ↦ ∑ i : Fin N, (E i).indicator φ v) = φ := by
    ext v; by_cases hv : v ∈ K
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hE_union.symm ▸ hv)
      rw [Finset.sum_eq_single i₀]
      · exact Set.indicator_of_mem hi₀ _
      · intro i _ hi
        exact Set.indicator_of_notMem (fun hvi ↦ Set.disjoint_left.mp (hE_disj hi) hvi hi₀) φ
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    · rw [hφ_zero v hv]
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hvi ↦ hv (hE_sub i hvi)) φ
  calc (∫ v, φ v ∂μ) = ∫ v, ∑ i : Fin N, (E i).indicator φ v ∂μ := by rw [hsum]
    _ = ∑ i : Fin N, ∫ v, (E i).indicator φ v ∂μ :=
        integral_fin_sum _ fun i ↦ hφ_int.indicator (hE_meas i)
    _ = ∑ i : Fin N, ∫ v in E i, φ v ∂μ := by simp_rw [integral_indicator (hE_meas _)]

end Helpers

section LCAHelpers

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

omit [T2Space G] in
private lemma inner_kernel_eq_mul_addGroupConv
    {f : G → ℂ} (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) (y : G) :
    (∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ) =
      starRingEnd ℂ (h₁ y) * addGroupConv μ ((tsupport h₁ - tsupport h₂).indicator f) h₂ y := by
  let L : Set G := tsupport h₁ - tsupport h₂
  rw [addGroupConv_apply, ← integral_const_mul,
    ← integral_sub_left_eq_self (fun a ↦ starRingEnd ℂ (h₁ y) * (L.indicator f a * h₂ (y - a))) μ y]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  by_cases hy : y ∈ tsupport h₁
  · by_cases hx : x ∈ tsupport h₂
    · simp only [L, Set.indicator_of_mem (Set.sub_mem_sub hy hx), sub_sub_cancel]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma integrable_inner_kernel
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) (y : G) :
    Integrable (fun x ↦ f (y - x) * h₂ x * starRingEnd ℂ (h₁ y)) μ := by
  let L : Set G := tsupport h₁ - tsupport h₂
  have hfL := memLp_indicator_of_isCompact hf_meas hf_bdd
    (isCompact_sub h₁.hasCompactSupport.isCompact h₂.hasCompactSupport.isCompact)
  have hint : Integrable (fun x ↦ starRingEnd ℂ (h₁ y) * (L.indicator f (y - x) * h₂ x)) μ :=
    ((hfL.comp_measurePreserving (Measure.measurePreserving_sub_left μ y)).integrable_mul
      (memLp_cc μ h₂)).const_mul _
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hy : y ∈ tsupport h₁
  · by_cases hx : x ∈ tsupport h₂
    · simp only [L, Set.indicator_of_mem (Set.sub_mem_sub hy hx)]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma integrable_outer_kernel
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    Integrable (fun y ↦ ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ) μ := by
  rw [funext (inner_kernel_eq_mul_addGroupConv (μ := μ) h₁ h₂)]
  have hconv := continuous_addGroupConv_of_memLp_two
    (memLp_indicator_of_isCompact hf_meas hf_bdd
      (isCompact_sub h₁.hasCompactSupport.isCompact h₂.hasCompactSupport.isCompact)) (memLp_cc μ h₂)
  exact ((map_continuous h₁).star.mul hconv).integrable_of_hasCompactSupport
    ((h₁.hasCompactSupport.comp_left (star_zero (R := ℂ))).mul_right)

private lemma integral_integral_sub_mul_cc
    {ψ : G → ℂ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    (∫ y, ∫ x, ψ (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ ∂μ) =
      ∫ z, ψ z * (∫ x, starRingEnd ℂ (h₁ (x + z)) * h₂ x ∂μ) ∂μ := by
  let ψ_c : CompactlySupportedContinuousMap G ℂ := ⟨⟨ψ, hψ_cont⟩, hψ_supp⟩
  let K₁ : Set G := tsupport h₁; let K₂ : Set G := tsupport h₂; let Kψ : Set G := tsupport ψ_c
  have hK₁ := h₁.hasCompactSupport.isCompact; have hK₂ := h₂.hasCompactSupport.isCompact
  have hKψ := ψ_c.hasCompactSupport.isCompact
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := cc_norm_le_bound h₁
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := cc_norm_le_bound h₂
  obtain ⟨Mψ, hMψ_pos, hMψ⟩ := cc_norm_le_bound ψ_c
  refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_; rw [dist_eq_norm]
  let A : ℝ := (M₁ + 1) * (M₂ + 1) * (μ.real K₁ + 1) * (μ.real K₂ + 1) +
    (Mψ + 1) * (M₂ + 1) * (μ.real Kψ + 1) * (μ.real K₂ + 1)
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := ε / (2 * A); have hδ_pos : 0 < δ := by positivity
  obtain ⟨Wψ, hWψ_open, h0Wψ, hWψ⟩ := exists_nhds_zero_norm_sub_lt ψ_c hδ_pos
  obtain ⟨W₁, hW₁_open, h0W₁, hW₁⟩ := exists_nhds_zero_norm_sub_lt h₁ hδ_pos
  obtain ⟨N, x, E, _, hE_meas, hE_sub, hE_disj, hE_union, hE_mem⟩ :=
    exists_disjoint_cover_of_isCompact hK₂ hK₂.isClosed.measurableSet
      (hWψ_open.inter hW₁_open) ⟨h0Wψ, h0W₁⟩
  have hE_fin : ∀ j, μ (E j) ≠ ⊤ := fun j ↦
    ((measure_mono (hE_sub j)).trans_lt hK₂.measure_lt_top).ne
  have hsum_meas : (∑ j : Fin N, μ.real (E j)) = μ.real K₂ := by
    dsimp [K₂]; rw [← hE_union, measureReal_iUnion_fintype (μ := μ) hE_disj hE_meas hE_fin]
  let S : ℂ := ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * (∫ u, ψ (u - x j) * starRingEnd ℂ (h₁ u) ∂μ)
  have hS_alt : S = ∑ j : Fin N,
      (∫ v in E j, h₂ v ∂μ) * (∫ z, ψ z * starRingEnd ℂ (h₁ (x j + z)) ∂μ) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg _ (by
      simpa only [add_sub_cancel_left] using (integral_add_left_eq_self (μ := μ)
        (fun u ↦ ψ (u - x j) * starRingEnd ℂ (h₁ u)) (x j)).symm)
  have hLHS_int : ∀ u : G, Integrable (fun v ↦ ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u)) μ :=
    fun u ↦ integrable_inner_kernel hψ_cont.aestronglyMeasurable (ae_of_all _ hMψ) h₁ h₂ u
  have hLHS_outer : Integrable (fun u ↦ ∫ v, ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ) μ :=
    integrable_outer_kernel hψ_cont.aestronglyMeasurable (ae_of_all _ hMψ) h₁ h₂
  have hS_u_int : ∀ j : Fin N, Integrable (fun u ↦ ψ (u - x j) * starRingEnd ℂ (h₁ u)) μ := fun j ↦
    ((hψ_cont.comp (continuous_id.sub continuous_const)).mul
      (map_continuous h₁).star).integrable_of_hasCompactSupport
      ((h₁.hasCompactSupport.comp_left (star_zero (R := ℂ))).mul_left)
  have hS_outer : Integrable (fun u ↦ ∑ j : Fin N,
      (∫ v in E j, h₂ v ∂μ) * (ψ (u - x j) * starRingEnd ℂ (h₁ u))) μ :=
    integrable_fin_sum _ _ fun j ↦ (hS_u_int j).const_mul _
  have hS_eq_u : S = ∫ u, ∑ j : Fin N,
      (∫ v in E j, h₂ v ∂μ) * (ψ (u - x j) * starRingEnd ℂ (h₁ u)) ∂μ := by
    rw [integral_fin_sum _ fun j ↦ (hS_u_int j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  have hLHS_bound : ‖(∫ u, ∫ v, ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ ∂μ) - S‖ ≤
      δ * M₁ * M₂ * μ.real K₁ * μ.real K₂ := by
    rw [hS_eq_u, ← integral_sub hLHS_outer hS_outer]
    have hpt1 (u : G) : ‖(∫ v, ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ) -
        ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * (ψ (u - x j) * starRingEnd ℂ (h₁ u))‖ ≤
        K₁.indicator (fun _ ↦ δ * M₁ * M₂ * μ.real K₂) u := by
      by_cases hu : u ∈ K₁
      · rw [Set.indicator_of_mem hu, sum_disjoint_cover hE_meas hE_sub hE_disj hE_union
            (fun v hv ↦ by simp [image_eq_zero_of_notMem_tsupport hv]) (hLHS_int u),
          ← Finset.sum_sub_distrib]
        calc ‖∑ j : Fin N, ((∫ v in E j, ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ) -
                (∫ v in E j, h₂ v ∂μ) * (ψ (u - x j) * starRingEnd ℂ (h₁ u)))‖
            ≤ ∑ j : Fin N, ‖(∫ v in E j, ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ) -
                (∫ v in E j, h₂ v ∂μ) * (ψ (u - x j) * starRingEnd ℂ (h₁ u))‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin N, δ * M₁ * M₂ * μ.real (E j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hconst : (∫ v in E j, h₂ v ∂μ) * (ψ (u - x j) * starRingEnd ℂ (h₁ u)) =
                  ∫ v in E j, ψ (u - x j) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ := by
                rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
              have hconst_int : IntegrableOn
                  (fun v ↦ ψ (u - x j) * h₂ v * starRingEnd ℂ (h₁ u)) (E j) μ :=
                (((map_continuous h₂).integrable_of_hasCompactSupport
                  h₂.hasCompactSupport).integrableOn.const_mul
                  (ψ (u - x j) * starRingEnd ℂ (h₁ u))).congr (ae_of_all _ fun v ↦ by ring)
              rw [hconst, ← integral_sub ((hLHS_int u).integrableOn) hconst_int]
              have : IsFiniteMeasure (μ.restrict (E j)) := ⟨by simpa using (hE_fin j).lt_top⟩
              refine (norm_integral_le_of_norm_le_const (C := δ * M₁ * M₂)
                ((ae_restrict_iff' (hE_meas j)).mpr (ae_of_all _ fun v hv ↦ ?_))).trans ?_
              · have hvx : (u - x j) - (u - v) ∈ Wψ := by
                  convert (hE_mem j v hv).1 using 1; abel
                have hdiff : ‖ψ (u - v) - ψ (u - x j)‖ ≤ δ := by
                  rw [norm_sub_rev]; exact (hWψ (u - v) (u - x j) hvx).le
                rw [show ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) -
                    ψ (u - x j) * h₂ v * starRingEnd ℂ (h₁ u) =
                    (ψ (u - v) - ψ (u - x j)) * h₂ v * starRingEnd ℂ (h₁ u) by ring,
                  norm_mul, norm_mul, RCLike.norm_conj]
                calc ‖ψ (u - v) - ψ (u - x j)‖ * ‖h₂ v‖ * ‖h₁ u‖
                    ≤ δ * M₂ * M₁ := mul_le_mul (mul_le_mul hdiff (hM₂ v) (norm_nonneg _)
                      hδ_pos.le) (hM₁ u) (norm_nonneg _) (by positivity)
                  _ = δ * M₁ * M₂ := by ring
              · simp [Measure.real]
          _ = δ * M₁ * M₂ * μ.real K₂ := by rw [← Finset.mul_sum, hsum_meas]
      · simp [Set.indicator_of_notMem hu, image_eq_zero_of_notMem_tsupport hu]
    refine (norm_integral_le_of_norm_le
      (integrable_indicator_const_of_isCompact μ hK₁ (δ * M₁ * M₂ * μ.real K₂))
      (ae_of_all _ hpt1)).trans ?_
    rw [integral_indicator_const_of_isCompact hK₁]; ring_nf; exact le_rfl
  have hRHS_int : ∀ z : G, Integrable (fun v ↦ starRingEnd ℂ (h₁ (v + z)) * h₂ v) μ := fun z ↦
    (((map_continuous h₁).comp (continuous_id.add continuous_const)).star.mul
      (map_continuous h₂)).integrable_of_hasCompactSupport h₂.hasCompactSupport.mul_left
  have hRHS_outer : Integrable (fun z ↦ ψ z * (∫ v, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ)) μ := by
    have hcont : Continuous (fun z ↦ ∫ v, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) := by
      have heq : (fun z ↦ ∫ v, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) =
          fun z ↦ addGroupConv μ (fun v ↦ starRingEnd ℂ (h₁ (-v))) h₂ (-z) := by
        ext z; rw [addGroupConv_apply]
        rw [← (Measure.measurePreserving_sub_left μ (-z)).integral_comp
          (Homeomorph.subLeft (-z)).measurableEmbedding
          (fun v ↦ starRingEnd ℂ (h₁ (-v)) * h₂ (-z - v))]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [show -(-z - u) = u + z by abel, show -z - (-z - u) = u by abel]
      rw [heq]; exact (continuous_addGroupConv_of_memLp_two
        ((memLp_cc μ h₁).star.comp_measurePreserving (Measure.measurePreserving_neg μ))
        (memLp_cc μ h₂)).comp continuous_neg
    exact (hψ_cont.mul hcont).integrable_of_hasCompactSupport hψ_supp.mul_right
  have hS_z_int : ∀ j : Fin N, Integrable (fun z ↦ ψ z * starRingEnd ℂ (h₁ (x j + z))) μ := fun j ↦
    (hψ_cont.mul ((map_continuous h₁).comp
      (continuous_const.add continuous_id)).star).integrable_of_hasCompactSupport
      hψ_supp.mul_right
  have hS_outer_z : Integrable (fun z ↦ ψ z * ∑ j : Fin N,
      (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z))) μ := by
    have heq : (fun z ↦ ψ z * ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z))) =
        fun z ↦ ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * (ψ z * starRingEnd ℂ (h₁ (x j + z))) := by
      ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact integrable_fin_sum _ _ fun j ↦ (hS_z_int j).const_mul _
  have hS_eq_z : S = ∫ z, ψ z * ∑ j : Fin N,
      (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z)) ∂μ := by
    rw [hS_alt]
    have heq : (fun z ↦ ψ z * ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z))) =
        fun z ↦ ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * (ψ z * starRingEnd ℂ (h₁ (x j + z))) := by
      ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, integral_fin_sum _ fun j ↦ (hS_z_int j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  have hRHS_bound : ‖(∫ z, ψ z * (∫ v, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) ∂μ) - S‖ ≤
      δ * Mψ * M₂ * μ.real Kψ * μ.real K₂ := by
    rw [hS_eq_z, ← integral_sub hRHS_outer hS_outer_z]
    have hpt2 (z : G) : ‖ψ z * (∫ v, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) -
        ψ z * ∑ j : Fin N, (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z))‖ ≤
        Kψ.indicator (fun _ ↦ δ * Mψ * M₂ * μ.real K₂) z := by
      by_cases hz : z ∈ Kψ
      · rw [Set.indicator_of_mem hz, ← mul_sub, norm_mul,
          sum_disjoint_cover hE_meas hE_sub hE_disj hE_union
            (fun v hv ↦ by simp [image_eq_zero_of_notMem_tsupport hv]) (hRHS_int z),
          ← Finset.sum_sub_distrib]
        have hinner_le : ‖∑ j : Fin N, ((∫ v in E j, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) -
            (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z)))‖ ≤ δ * M₂ * μ.real K₂ := by
          calc ‖∑ j : Fin N, ((∫ v in E j, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) -
                  (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z)))‖
              ≤ ∑ j : Fin N, ‖(∫ v in E j, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) -
                  (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z))‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin N, δ * M₂ * μ.real (E j) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hconst : (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z)) =
                    ∫ v in E j, starRingEnd ℂ (h₁ (x j + z)) * h₂ v ∂μ := by
                  rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
                rw [hconst, ← integral_sub (hRHS_int z).integrableOn
                  (((map_continuous h₂).integrable_of_hasCompactSupport
                    h₂.hasCompactSupport).integrableOn.const_mul _)]
                have : IsFiniteMeasure (μ.restrict (E j)) := ⟨by simpa using (hE_fin j).lt_top⟩
                refine (norm_integral_le_of_norm_le_const (C := δ * M₂)
                  ((ae_restrict_iff' (hE_meas j)).mpr (ae_of_all _ fun v hv ↦ ?_))).trans ?_
                · have hvx : (v + z) - (x j + z) ∈ W₁ := by
                    convert (hE_mem j v hv).2 using 1; abel
                  have hdiff : ‖starRingEnd ℂ (h₁ (v + z)) - starRingEnd ℂ (h₁ (x j + z))‖ ≤ δ := by
                    rw [← map_sub, RCLike.norm_conj]
                    exact (hW₁ (x j + z) (v + z) hvx).le
                  rw [← sub_mul, norm_mul]; exact mul_le_mul hdiff (hM₂ v) (norm_nonneg _) hδ_pos.le
                · simp [Measure.real]
            _ = δ * M₂ * μ.real K₂ := by rw [← Finset.mul_sum, hsum_meas]
        calc ‖ψ z‖ * ‖∑ j : Fin N, ((∫ v in E j, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) -
                (∫ v in E j, h₂ v ∂μ) * starRingEnd ℂ (h₁ (x j + z)))‖
            ≤ Mψ * (δ * M₂ * μ.real K₂) := mul_le_mul (hMψ z) hinner_le (norm_nonneg _) hMψ_pos.le
          _ = δ * Mψ * M₂ * μ.real K₂ := by ring
      · have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport (f := ψ) hz
        simp [Set.indicator_of_notMem hz, hψz]
    refine (norm_integral_le_of_norm_le
      (integrable_indicator_const_of_isCompact μ hKψ (δ * Mψ * M₂ * μ.real K₂))
      (ae_of_all _ hpt2)).trans ?_
    rw [integral_indicator_const_of_isCompact hKψ]; ring_nf; exact le_rfl
  have h1_lt : δ * M₁ * M₂ * μ.real K₁ * μ.real K₂ < ε / 2 := by
    have hle : M₁ * M₂ * μ.real K₁ * μ.real K₂ < A := by
      have h1 : M₁ * M₂ * μ.real K₁ * μ.real K₂ ≤
          (M₁ + 1) * (M₂ + 1) * (μ.real K₁ + 1) * (μ.real K₂ + 1) := by gcongr <;> linarith
      linarith [show (0 : ℝ) < (Mψ + 1) * (M₂ + 1) * (μ.real Kψ + 1) * (μ.real K₂ + 1) by
        positivity]
    calc δ * M₁ * M₂ * μ.real K₁ * μ.real K₂ = δ * (M₁ * M₂ * μ.real K₁ * μ.real K₂) := by ring
      _ < δ * A := mul_lt_mul_of_pos_left hle hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp [hA_pos.ne']
  have h2_lt : δ * Mψ * M₂ * μ.real Kψ * μ.real K₂ < ε / 2 := by
    have hle : Mψ * M₂ * μ.real Kψ * μ.real K₂ < A := by
      have h1 : Mψ * M₂ * μ.real Kψ * μ.real K₂ ≤
          (Mψ + 1) * (M₂ + 1) * (μ.real Kψ + 1) * (μ.real K₂ + 1) := by gcongr <;> linarith
      linarith [show (0 : ℝ) < (M₁ + 1) * (M₂ + 1) * (μ.real K₁ + 1) * (μ.real K₂ + 1) by
        positivity]
    calc δ * Mψ * M₂ * μ.real Kψ * μ.real K₂ = δ * (Mψ * M₂ * μ.real Kψ * μ.real K₂) := by ring
      _ < δ * A := mul_lt_mul_of_pos_left hle hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp [hA_pos.ne']
  have htri := dist_triangle (∫ u, ∫ v, ψ (u - v) * h₂ v * starRingEnd ℂ (h₁ u) ∂μ ∂μ) S
    (∫ z, ψ z * (∫ v, starRingEnd ℂ (h₁ (v + z)) * h₂ v ∂μ) ∂μ)
  simp only [dist_eq_norm] at htri; rw [norm_sub_rev S] at htri; linarith

omit [T2Space G] in
/-- Almost-everywhere congruence of `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite` with
respect to a Haar measure on an abelian topological group. -/
theorem IsIntegrallyPositiveDefinite.congr_ae {f₁ f₂ : G → ℂ}
    (hfg : f₁ =ᵐ[μ] f₂) (hf₁ : IsIntegrallyPositiveDefinite μ f₁) :
    IsIntegrallyPositiveDefinite μ f₂ := by
  intro h
  have heq : (∫ y, ∫ x, f₁ (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) =
      ∫ y, ∫ x, f₂ (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae ?_)
    filter_upwards [(Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving.ae hfg] with
      x hx
    exact congrArg (fun z ↦ z * h x * starRingEnd ℂ (h y)) hx
  rw [← heq]; exact hf₁ h

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [μ.Regular] in
/-- Closure of `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite` under nonnegative real
scaling. -/
theorem IsIntegrallyPositiveDefinite.smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {f : G → ℂ}
    (hf : IsIntegrallyPositiveDefinite μ f) : IsIntegrallyPositiveDefinite μ (c • f) := by
  intro h
  have heq : (∫ y, ∫ x, (c • f) (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) =
      (c : ℂ) * ∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ := by
    have hinner : (fun y ↦ ∫ x, (c • f) (y - x) * h x * starRingEnd ℂ (h y) ∂μ) =
        fun y ↦ (c : ℂ) * ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ := funext fun y ↦ by
      simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, integral_const_mul]
    rw [hinner, integral_const_mul]
  rw [heq]; exact mul_nonneg (Complex.zero_le_real.mpr hc) (hf h)

/-- Closure of `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite` under addition for essentially
bounded measurable functions. -/
theorem IsIntegrallyPositiveDefinite.add {f₁ f₂ : G → ℂ}
    (hf₁_meas : AEStronglyMeasurable f₁ μ) {C₁ : ℝ} (hf₁_bdd : ∀ᵐ g ∂μ, ‖f₁ g‖ ≤ C₁)
    (hf₂_meas : AEStronglyMeasurable f₂ μ) {C₂ : ℝ} (hf₂_bdd : ∀ᵐ g ∂μ, ‖f₂ g‖ ≤ C₂)
    (hf₁ : IsIntegrallyPositiveDefinite μ f₁) (hf₂ : IsIntegrallyPositiveDefinite μ f₂) :
    IsIntegrallyPositiveDefinite μ (f₁ + f₂) := by
  intro h
  have hinner : ∀ y : G, (∫ x, (f₁ + f₂) (y - x) * h x * starRingEnd ℂ (h y) ∂μ) =
      (∫ x, f₁ (y - x) * h x * starRingEnd ℂ (h y) ∂μ) +
        ∫ x, f₂ (y - x) * h x * starRingEnd ℂ (h y) ∂μ := fun y ↦ by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (integrable_inner_kernel hf₁_meas hf₁_bdd h h y)
      (integrable_inner_kernel hf₂_meas hf₂_bdd h h y)
  simp_rw [hinner]
  rw [integral_add (integrable_outer_kernel hf₁_meas hf₁_bdd h h)
    (integrable_outer_kernel hf₂_meas hf₂_bdd h h)]
  exact add_nonneg (hf₁ h) (hf₂ h)

private noncomputable def conjAutocorr (h : CompactlySupportedContinuousMap G ℂ) :
    CompactlySupportedContinuousMap G ℂ where
  toFun z := ∫ x, starRingEnd ℂ (h x) * h (x + z) ∂μ
  continuous_toFun := by
    have heq : (fun z ↦ ∫ x, starRingEnd ℂ (h x) * h (x + z) ∂μ) =
        fun z ↦ addGroupConv μ (fun x ↦ starRingEnd ℂ (h (-x))) h z := by
      ext z; rw [addGroupConv_apply, ← integral_neg_eq_self _ μ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sub_eq_add_neg, add_comm])
    rw [heq]; exact continuous_addGroupConv_of_memLp_two
      ((memLp_cc μ h).star.comp_measurePreserving (Measure.measurePreserving_neg μ)) (memLp_cc μ h)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_sub h.hasCompactSupport.isCompact h.hasCompactSupport.isCompact) fun z hz ↦ ?_
    by_contra hz_not
    refine Function.mem_support.mp hz (integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ tsupport h
    · have hxz : x + z ∉ tsupport h := fun hxz ↦ hz_not ⟨x + z, hxz, x, hx, add_sub_cancel_left x z⟩
      simp [image_eq_zero_of_notMem_tsupport hxz]
    · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma integral_integral_sub_eq_inner_Lp
    {g : G → ℂ} (hg : MemLp g 2 μ) (h : CompactlySupportedContinuousMap G ℂ) :
    (∫ y, ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) =
      ⟪(memLp_cc μ (conjAutocorr (μ := μ) h)).toLp (conjAutocorr (μ := μ) h), hg.toLp g⟫_ℂ := by
  let u : CompactlySupportedContinuousMap G ℂ := conjAutocorr (μ := μ) h
  have hu : MemLp u 2 μ := memLp_cc μ u
  obtain ⟨M, hM_pos, hM⟩ := cc_norm_le_bound h
  let K : Set G := tsupport h; have hK : IsCompact K := h.hasCompactSupport.isCompact
  refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_; rw [dist_eq_norm]
  let nrmH : ℝ := ‖(memLp_cc μ h).toLp h‖
  let B : ℝ := ‖hu.toLp u‖ + M * μ.real K * nrmH + 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := ε / (2 * B); have hδ_pos : 0 < δ := by positivity
  obtain ⟨ψ, hψ_supp, hψ_eLp, hψ_cont, hψ_mem⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hδ_L2 : ‖hg.toLp g - hψ_mem.toLp ψ‖ ≤ δ := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le hψ_eLp
  have hψ_inner : (∫ y, ∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) =
      ⟪hu.toLp u, hψ_mem.toLp ψ⟫_ℂ := by
    rw [integral_integral_sub_mul_cc hψ_cont hψ_supp h h, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hψ_mem.coeFn_toLp] with z huz hψz
    rw [huz, hψz, RCLike.inner_apply]
    have hconj : starRingEnd ℂ (u z) = ∫ x, starRingEnd ℂ (h (x + z)) * h x ∂μ := by
      dsimp [u, conjAutocorr]; rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
    rw [hconj]
  have hinner_diff : ‖⟪hu.toLp u, hg.toLp g⟫_ℂ - ⟪hu.toLp u, hψ_mem.toLp ψ⟫_ℂ‖ < ε / 2 := by
    rw [← inner_sub_right]
    have hnonneg : 0 ≤ M * μ.real K * nrmH := by positivity
    calc ‖⟪hu.toLp u, hg.toLp g - hψ_mem.toLp ψ⟫_ℂ‖
        ≤ ‖hu.toLp u‖ * ‖hg.toLp g - hψ_mem.toLp ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖hu.toLp u‖ * δ := mul_le_mul_of_nonneg_left hδ_L2 (norm_nonneg _)
      _ < B * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp [hB_pos.ne']
  have hint_g : Integrable (fun y ↦ ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ) μ := by
    have heq : (fun y ↦ ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ) =
        fun y ↦ starRingEnd ℂ (h y) * addGroupConv μ g h y := by
      ext y; rw [addGroupConv_apply, ← integral_const_mul,
        ← integral_sub_left_eq_self (fun x ↦ starRingEnd ℂ (h y) * (g x * h (y - x))) μ y]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [sub_sub_cancel]; ring)
    rw [heq]; exact ((map_continuous h).star.mul
      (continuous_addGroupConv_of_memLp_two hg (memLp_cc μ h))).integrable_of_hasCompactSupport
      ((h.hasCompactSupport.comp_left (star_zero (R := ℂ))).mul_right)
  have hint_ψ : Integrable (fun y ↦ ∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ) μ :=
    integrable_outer_kernel hψ_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (cc_norm_le_bound ⟨⟨ψ, hψ_cont⟩, hψ_supp⟩).choose_spec.2 z) h h
  have hint_diff :
      ‖(∫ y, ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) -
          (∫ y, ∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ)‖ < ε / 2 := by
    rw [← integral_sub hint_g hint_ψ]
    have hpt : ∀ y : G, ‖(∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ) -
        (∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ)‖ ≤
          K.indicator (fun _ ↦ M * nrmH * δ) y := by
      intro y; by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        have h1 := integrable_mul_sub_of_memLp_two (memLp_cc μ h) hg y
        have h2 := integrable_mul_sub_of_memLp_two (memLp_cc μ h) hψ_mem y
        have hsub_eq : (∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ) -
            (∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ) =
            starRingEnd ℂ (h y) * ∫ x, h x * (g (y - x) - ψ (y - x)) ∂μ := by
          have ha : (∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ) =
              starRingEnd ℂ (h y) * ∫ x, h x * g (y - x) ∂μ := by
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          have hb : (∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ) =
              starRingEnd ℂ (h y) * ∫ x, h x * ψ (y - x) ∂μ := by
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          rw [ha, hb, ← mul_sub, ← integral_sub h1 h2]
          exact congrArg (starRingEnd ℂ (h y) * ·) (integral_congr_ae (ae_of_all _ fun x ↦ by ring))
        rw [hsub_eq, norm_mul, RCLike.norm_conj]
        let d : G → ℂ := fun x ↦ g (y - x) - ψ (y - x)
        have hd_mem : MemLp d 2 μ :=
          (hg.sub hψ_mem).comp_measurePreserving (Measure.measurePreserving_sub_left μ y)
        have hd_norm : ‖hd_mem.toLp d‖ ≤ δ := by
          rw [Lp.norm_toLp]; change (eLpNorm ((g - ψ) ∘ fun t ↦ y - t) 2 μ).toReal ≤ δ
          rw [eLpNorm_comp_measurePreserving (hg.sub hψ_mem).aestronglyMeasurable
            (Measure.measurePreserving_sub_left μ y)]
          exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le hψ_eLp
        have hcs : ‖∫ x, h x * d x ∂μ‖ ≤ nrmH * ‖hd_mem.toLp d‖ := by
          have hinner_eq : (∫ x, h x * d x ∂μ) =
              ⟪((memLp_cc μ h).star).toLp (star (h : G → ℂ)), hd_mem.toLp d⟫_ℂ := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [((memLp_cc μ h).star).coeFn_toLp, hd_mem.coeFn_toLp] with x hxs hxd
            rw [hxs, hxd, RCLike.inner_apply, mul_comm]
            congr 1; exact (starRingEnd_self_apply (h x)).symm
          rw [hinner_eq]
          have hnorm_star : ‖((memLp_cc μ h).star).toLp (star (h : G → ℂ))‖ = nrmH := by
            dsimp only [nrmH]
            rw [Lp.norm_toLp (f := star (h : G → ℂ)), Lp.norm_toLp (f := (h : G → ℂ))]
            exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
              (memLp_cc μ h).star.aestronglyMeasurable (memLp_cc μ h).aestronglyMeasurable
              (ae_of_all _ fun _ ↦ norm_star _))
          rw [← hnorm_star]; exact norm_inner_le_norm _ _
        calc ‖h y‖ * ‖∫ x, h x * d x ∂μ‖
            ≤ M * (nrmH * δ) := mul_le_mul (hM y)
              (hcs.trans (mul_le_mul_of_nonneg_left hd_norm (norm_nonneg _)))
              (norm_nonneg _) hM_pos.le
          _ = M * nrmH * δ := by ring
      · simp [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
    calc ‖∫ y, (∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ) -
            (∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ) ∂μ‖
        ≤ ∫ y, K.indicator (fun _ ↦ M * nrmH * δ) y ∂μ := norm_integral_le_of_norm_le
          (integrable_indicator_const_of_isCompact μ hK _) (ae_of_all _ hpt)
      _ = M * μ.real K * nrmH * δ := by rw [integral_indicator_const_of_isCompact hK]; ring
      _ < B * δ := mul_lt_mul_of_pos_right (by linarith [norm_nonneg (hu.toLp u)]) hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp [hB_pos.ne']
  have htri : ‖(∫ y, ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) - ⟪hu.toLp u, hg.toLp g⟫_ℂ‖ ≤
      ‖(∫ y, ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) -
        (∫ y, ∫ x, ψ (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ)‖ +
      ‖⟪hu.toLp u, hψ_mem.toLp ψ⟫_ℂ - ⟪hu.toLp u, hg.toLp g⟫_ℂ‖ := by
    rw [hψ_inner]
    simpa only [dist_eq_norm] using dist_triangle
      (∫ y, ∫ x, g (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ)
      ⟪hu.toLp u, hψ_mem.toLp ψ⟫_ℂ
      ⟪hu.toLp u, hg.toLp g⟫_ℂ
  rw [norm_sub_rev ⟪hu.toLp u, hg.toLp g⟫_ℂ] at hinner_diff
  exact (htri.trans_lt (add_lt_add hint_diff hinner_diff)).trans_eq (add_halves ε)

/-- Weak-$L^2$ sequential limit closure of `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`:
if `f n → f₀` weakly in `L²(G, μ)` and each `f n` is integrally positive definite, then so is
`f₀`. -/
theorem IsIntegrallyPositiveDefinite.of_tendsto_weak_L2
    {f : ℕ → G → ℂ} {f₀ : G → ℂ} (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hpos : ∀ n, IsIntegrallyPositiveDefinite μ (f n))
    (htendsto : Tendsto (fun n ↦ toWeakSpace ℂ (Lp ℂ 2 μ) ((hf n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ 2 μ) (hf₀.toLp f₀)))) :
    IsIntegrallyPositiveDefinite μ f₀ := by
  intro h
  let u : CompactlySupportedContinuousMap G ℂ := conjAutocorr (μ := μ) h
  have hu : MemLp u 2 μ := memLp_cc μ u
  have hlim : Tendsto (fun n ↦ ⟪hu.toLp u, (hf n).toLp (f n)⟫_ℂ) atTop
      (𝓝 ⟪hu.toLp u, hf₀.toLp f₀⟫_ℂ) :=
    (PaperLib.InnerProductSpace.tendsto_toWeakSpace_iff_inner (𝕜 := ℂ).mp htendsto) (hu.toLp u)
  rw [integral_integral_sub_eq_inner_Lp hf₀ h]
  refine isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  rw [Set.mem_Ici, ← integral_integral_sub_eq_inner_Lp (hf n) h]
  exact hpos n h

end LCAHelpers

end PaperLib.MeasureTheory

/-! ### 2. Continuous positive-definite functions are integrally positive definite -/

namespace PaperLib.IsPositiveDefiniteSub

section ContinuousBridge

/-- Every continuous positive-definite function `f : G → ℂ` on a locally compact abelian group is
integrally positive definite with respect to any regular Haar measure `μ`. -/
theorem isIntegrallyPositiveDefinite
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf_cont : Continuous f) (hf_pd : TauCeti.IsPositiveDefiniteSub f) :
    PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite μ f := by
  intro h
  let K : Set G := tsupport h; have hK : IsCompact K := h.hasCompactSupport.isCompact
  obtain ⟨M, hM_pos, hM⟩ := PaperLib.MeasureTheory.cc_norm_le_bound h
  have hf_bdd : ∀ z : G, ‖f z‖ ≤ (f 0).re := hf_pd.norm_apply_le_map_zero_re
  let I : ℂ := ∫ y, ∫ v, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ ∂μ
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ S : ℂ, 0 ≤ S ∧ ‖I - S‖ < ε := by
    intro ε hε
    let A : ℝ := (M ^ 2 + 1) * (μ.real K + 1) ^ 2; have hA_pos : 0 < A := by positivity
    let δ : ℝ := ε / A; have hδ_pos : 0 < δ := by positivity
    obtain ⟨Wf, hWf_open, h0Wf, hWf⟩ :=
      PaperLib.MeasureTheory.exists_nhds_zero_norm_sub_lt_on_compact
        (PaperLib.MeasureTheory.isCompact_sub hK hK) hf_cont hδ_pos
    obtain ⟨U₁, U₂, hU₁, hU₂, h0U₁, h0U₂, hU_sub⟩ :=
      isOpen_prod_iff.mp (hWf_open.preimage (continuous_fst.sub continuous_snd))
        0 0 (by simpa using h0Wf)
    obtain ⟨N, x, E, hxK, hE_meas, hE_sub, hE_disj, hE_union, hE_mem⟩ :=
      PaperLib.MeasureTheory.exists_disjoint_cover_of_isCompact hK hK.isClosed.measurableSet
        (hU₁.inter hU₂) ⟨h0U₁, h0U₂⟩
    have hE_fin : ∀ i, μ (E i) ≠ ⊤ := fun i ↦
      ((measure_mono (hE_sub i)).trans_lt hK.measure_lt_top).ne
    have hsum_meas : (∑ i : Fin N, μ.real (E i)) = μ.real K := by
      rw [← hE_union, measureReal_iUnion_fintype (μ := μ) hE_disj hE_meas hE_fin]
    let c : Fin N → ℂ := fun i ↦ ∫ v in E i, h v ∂μ
    let S : ℂ := ∑ j : Fin N, ∑ i : Fin N, c i * starRingEnd ℂ (c j) * f (x j - x i)
    have hS_nonneg : 0 ≤ S := by
      have hpd := hf_pd.sum_nonneg (fun i ↦ starRingEnd ℂ (c i)) x
      have heq : (∑ j : Fin N, ∑ i : Fin N,
          starRingEnd ℂ (c j) * starRingEnd ℂ (starRingEnd ℂ (c i)) * f (x j - x i)) = S :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [starRingEnd_self_apply]; ring
      rwa [heq] at hpd
    refine ⟨S, hS_nonneg, ?_⟩
    have hout_int : Integrable (fun y ↦ ∫ v, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ) μ :=
      PaperLib.MeasureTheory.integrable_outer_kernel hf_cont.aestronglyMeasurable
        (ae_of_all _ hf_bdd) h h
    have hin_int : ∀ y : G, Integrable (fun v ↦ f (y - v) * h v * starRingEnd ℂ (h y)) μ :=
      fun y ↦ PaperLib.MeasureTheory.integrable_inner_kernel
        hf_cont.aestronglyMeasurable (ae_of_all _ hf_bdd) h h y
    have hint_a : ∀ j i : Fin N,
        IntegrableOn (fun y ↦ ∫ v in E i, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ) (E j) μ := by
      intro j i
      have heq_conv : (fun y ↦ ∫ v in E i, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ) =
          fun y ↦ starRingEnd ℂ (h y) *
            PaperLib.MeasureTheory.addGroupConv μ ((E i).indicator h) ((K - K).indicator f) y := by
        ext y; rw [PaperLib.MeasureTheory.addGroupConv_apply, ← integral_const_mul,
          ← integral_indicator (hE_meas i)]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        by_cases hy : y ∈ K
        · by_cases hv : v ∈ E i
          · simp only [Set.indicator_of_mem hv,
              Set.indicator_of_mem (Set.sub_mem_sub hy (hE_sub i hv))]; ring
          · simp [Set.indicator_of_notMem hv]
        · simp [image_eq_zero_of_notMem_tsupport hy]
      rw [heq_conv]
      have hconv := PaperLib.MeasureTheory.continuous_addGroupConv_of_memLp_two
        ((PaperLib.MeasureTheory.memLp_cc μ h).indicator (hE_meas i).nullMeasurableSet)
        (PaperLib.MeasureTheory.memLp_indicator_of_isCompact hf_cont.aestronglyMeasurable
          (ae_of_all _ hf_bdd) (PaperLib.MeasureTheory.isCompact_sub hK hK))
      exact (((map_continuous h).star.mul hconv).integrable_of_hasCompactSupport
        ((h.hasCompactSupport.comp_left (star_zero (R := ℂ))).mul_right)).integrableOn
    have hI_eq : I = ∑ j : Fin N, ∑ i : Fin N,
        ∫ y in E j, ∫ v in E i, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ ∂μ := by
      dsimp [I]; rw [PaperLib.MeasureTheory.sum_disjoint_cover hE_meas hE_sub hE_disj hE_union
        (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]) hout_int]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq_in : (fun y ↦ ∫ v, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ) =
          fun y ↦ ∑ i : Fin N, ∫ v in E i, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ :=
        funext fun y ↦ PaperLib.MeasureTheory.sum_disjoint_cover hE_meas hE_sub hE_disj hE_union
          (fun v hv ↦ by simp [image_eq_zero_of_notMem_tsupport hv]) (hin_int y)
      rw [heq_in]; exact PaperLib.MeasureTheory.integral_fin_sum _ fun i ↦ hint_a j i
    have hS_eq : S = ∑ j : Fin N, ∑ i : Fin N,
        ∫ y in E j, ∫ v in E i, f (x j - x i) * h v * starRingEnd ℂ (h y) ∂μ ∂μ := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∀ y : G, (∫ v in E i, f (x j - x i) * h v * starRingEnd ℂ (h y) ∂μ) =
          (f (x j - x i) * c i) * starRingEnd ℂ (h y) := fun y ↦ by
        rw [show (fun v ↦ f (x j - x i) * h v * starRingEnd ℂ (h y)) =
            fun v ↦ (f (x j - x i) * starRingEnd ℂ (h y)) * h v by ext v; ring,
          integral_const_mul]
        dsimp [c]; ring
      simp_rw [h1, integral_const_mul]; dsimp [c]; rw [integral_conj]; ring
    rw [hI_eq, hS_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin N, ((∑ i : Fin N,
            ∫ y in E j, ∫ v in E i, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ ∂μ) -
          ∑ i : Fin N, ∫ y in E j, ∫ v in E i, f (x j - x i) * h v * starRingEnd ℂ (h y) ∂μ ∂μ)‖
        ≤ ∑ j : Fin N, ‖(∑ i : Fin N,
            ∫ y in E j, ∫ v in E i, f (y - v) * h v * starRingEnd ℂ (h y) ∂μ ∂μ) -
          ∑ i : Fin N, ∫ y in E j, ∫ v in E i, f (x j - x i) * h v * starRingEnd ℂ (h y) ∂μ ∂μ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ∑ i : Fin N, δ * M ^ 2 * μ.real (E i) * μ.real (E j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          have : IsFiniteMeasure (μ.restrict (E j)) := ⟨by simpa using (hE_fin j).lt_top⟩
          have : IsFiniteMeasure (μ.restrict (E i)) := ⟨by simpa using (hE_fin i).lt_top⟩
          have hint_b : IntegrableOn
              (fun y ↦ ∫ v in E i, f (x j - x i) * h v * starRingEnd ℂ (h y) ∂μ) (E j) μ := by
            have heq_b : (fun y ↦ ∫ v in E i, f (x j - x i) * h v * starRingEnd ℂ (h y) ∂μ) =
                fun y ↦ (f (x j - x i) * c i) * starRingEnd ℂ (h y) := funext fun y ↦ by
              rw [show (fun v ↦ f (x j - x i) * h v * starRingEnd ℂ (h y)) =
                  fun v ↦ (f (x j - x i) * starRingEnd ℂ (h y)) * h v by ext v; ring,
                integral_const_mul]
              dsimp [c]; ring
            rw [heq_b]
            exact (((map_continuous h).star.const_mul
              (f (x j - x i) * c i)).integrable_of_hasCompactSupport
              ((h.hasCompactSupport.comp_left (star_zero (R := ℂ))).mul_left)).integrableOn
          rw [← integral_sub (hint_a j i) hint_b]
          refine (norm_integral_le_of_norm_le_const (C := δ * M ^ 2 * μ.real (E i))
            ((ae_restrict_iff' (hE_meas j)).mpr (ae_of_all _ fun y hy ↦ ?_))).trans ?_
          · have hin_a : IntegrableOn (fun v ↦ f (y - v) * h v * starRingEnd ℂ (h y)) (E i) μ :=
              (hin_int y).integrableOn
            have hin_b : IntegrableOn
                (fun v ↦ f (x j - x i) * h v * starRingEnd ℂ (h y)) (E i) μ :=
              ((((map_continuous h).integrable_of_hasCompactSupport
                h.hasCompactSupport).integrableOn.const_mul (f (x j - x i))).mul_const
                  (starRingEnd ℂ (h y))).congr (ae_of_all _ fun v ↦ by ring)
            rw [← integral_sub hin_a hin_b]
            refine (norm_integral_le_of_norm_le_const (C := δ * M ^ 2)
              ((ae_restrict_iff' (hE_meas i)).mpr (ae_of_all _ fun v hv ↦ ?_))).trans ?_
            · have hyx : y - x j ∈ U₁ := (hE_mem j y hy).1
              have hvx : v - x i ∈ U₂ := (hE_mem i v hv).2
              have hWf_in : (y - v) - (x j - x i) ∈ Wf := by
                have hsub_mem := hU_sub (Set.mk_mem_prod hyx hvx)
                simp only [Set.mem_preimage, Pi.sub_apply] at hsub_mem
                convert hsub_mem using 1; abel
              have hf_diff : ‖f (y - v) - f (x j - x i)‖ ≤ δ :=
                (hWf (x j - x i) (Set.sub_mem_sub (hxK j) (hxK i)) (y - v) hWf_in).le
              rw [show f (y - v) * h v * starRingEnd ℂ (h y) -
                  f (x j - x i) * h v * starRingEnd ℂ (h y) =
                  (f (y - v) - f (x j - x i)) * h v * starRingEnd ℂ (h y) by ring,
                norm_mul, norm_mul, RCLike.norm_conj]
              calc ‖f (y - v) - f (x j - x i)‖ * ‖h v‖ * ‖h y‖
                  ≤ δ * M * M := mul_le_mul (mul_le_mul hf_diff (hM v) (norm_nonneg _)
                    hδ_pos.le) (hM y) (norm_nonneg _) (by positivity)
                _ = δ * M ^ 2 := by ring
            · simp [Measure.real]
          · simp [Measure.real, mul_assoc]
      _ = δ * M ^ 2 * (μ.real K) ^ 2 := by
          have hfact : (∑ j : Fin N, ∑ i : Fin N, δ * M ^ 2 * μ.real (E i) * μ.real (E j)) =
              (∑ j : Fin N, μ.real (E j)) * (δ * M ^ 2 * ∑ i : Fin N, μ.real (E i)) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hfact, hsum_meas]; ring
      _ < ε := by
          have hle : M ^ 2 * (μ.real K) ^ 2 < A :=
            calc M ^ 2 * (μ.real K) ^ 2 ≤ M ^ 2 * (μ.real K + 1) ^ 2 := by gcongr; linarith
              _ < (M ^ 2 + 1) * (μ.real K + 1) ^ 2 :=
                mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
          calc δ * M ^ 2 * (μ.real K) ^ 2 = δ * (M ^ 2 * (μ.real K) ^ 2) := by ring
            _ < δ * A := mul_lt_mul_of_pos_left hle hδ_pos
            _ = ε := by dsimp [δ]; field_simp [hA_pos.ne']
  rw [Complex.nonneg_iff]
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_,
    (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)).symm⟩
  · obtain ⟨S, hS_nn, hIS⟩ := happrox ε hε
    have hre_le : S.re - I.re ≤ ε :=
      calc S.re - I.re ≤ |I.re - S.re| := by linarith [neg_le_abs (I.re - S.re)]
        _ = |(I - S).re| := by simp
        _ ≤ ‖I - S‖ := Complex.abs_re_le_norm _
        _ ≤ ε := hIS.le
    linarith [(Complex.nonneg_iff.mp hS_nn).1]
  · obtain ⟨S, hS_nn, hIS⟩ := happrox ε hε
    calc |I.im| = |(I - S).im| := by simp [((Complex.nonneg_iff.mp hS_nn).2).symm]
      _ ≤ ‖I - S‖ := Complex.abs_im_le_norm _
      _ ≤ 0 + ε := by linarith [hIS.le]

end ContinuousBridge

end PaperLib.IsPositiveDefiniteSub

/-! ### 3. General multiplicative `L∞` formulation and additive/multiplicative bridge -/

namespace PaperLib.MeasureTheory

section IntegrallyPositiveType

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A function `f : G → ℂ` is *integrally positive definite* with respect to `μ : Measure G` if
it belongs to `L∞(μ)` (is `AEStronglyMeasurable` and essentially bounded) and satisfies
`0 ≤ ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ` (in the complex order: zero imaginary part
and nonnegative real part) for every compactly supported continuous function `φ ∈ C_c(G, ℂ)`. -/
def IsIntegrallyPositiveType (μ : Measure G) (f : G → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
    ∀ φ : C_c(G, ℂ),
      (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).im = 0 ∧
        0 ≤ (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).re

/-- Definitional characterization of `PaperLib.MeasureTheory.IsIntegrallyPositiveType`. -/
theorem isIntegrallyPositiveType_iff (μ : Measure G) (f : G → ℂ) :
    IsIntegrallyPositiveType μ f ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        ∀ φ : C_c(G, ℂ),
          (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).im = 0 ∧
            0 ≤ (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).re :=
  Iff.rfl

section InvolutionConv

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Equivalence between the double-integral form of
`PaperLib.MeasureTheory.IsIntegrallyPositiveType` and the `L¹`-involution convolution form
`0 ≤ ∫ x, (φ* ⋆ φ) x * f x ∂μ` where `φ*(y) = (Measure.modularCharacter y : ℝ) • star (φ y⁻¹)`
(recall Mathlib's `modularCharacter y` equals the reciprocal modular function `Δ_G(y⁻¹)`). -/
theorem isIntegrallyPositiveType_iff_involution_conv (f : G → ℂ) :
    IsIntegrallyPositiveType μ f ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        ∀ φ : C_c(G, ℂ),
          let I := ∫ x,
            (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) *
              f x ∂μ
          I.im = 0 ∧ 0 ≤ I.re := by
  rw [isIntegrallyPositiveType_iff]
  refine and_congr_right fun hf_meas ↦ and_congr_right fun ⟨C₀, hf_bdd0⟩ ↦ ?_
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hf_bdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := hf_bdd0.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hEq : ∀ φ : C_c(G, ℂ),
      (∫ x, (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) *
        f x ∂μ) =
        ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ := fun φ ↦ by
    have hinner : ∀ x : G,
        (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) =
          ∫ y, star (φ y) * φ (y * x) ∂μ := fun x ↦ by
      have hψ_cont : Continuous fun y : G ↦ star (φ y) * φ (y * x) :=
        φ.continuous.star.mul (φ.continuous.comp (continuous_mul_const x))
      have hψ_supp : HasCompactSupport fun y : G ↦ star (φ y) * φ (y * x) :=
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦ by
          by_contra hy_not
          apply hy
          have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy_not
          simp [h0]
      have hmod := TauCeti.integral_modularCharacter_smul_inv_eq_self (μ := μ) hψ_cont hψ_supp
      refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hmod
      rw [Complex.real_smul]
      ring
    simp_rw [hinner]
    let K₁ : Set G := tsupport φ
    let K₂ : Set G := (tsupport φ)⁻¹ * (tsupport φ)
    have hK₁ : IsCompact K₁ := φ.hasCompactSupport
    have hK₂ : IsCompact K₂ := hK₁.inv.mul hK₁
    let μ₁ : Measure G := μ.restrict K₁
    let μ₂ : Measure G := μ.restrict K₂
    have : IsFiniteMeasure μ₁ := ⟨by simpa [μ₁, K₁] using hK₁.measure_lt_top⟩
    have : IsFiniteMeasure μ₂ := ⟨by simpa [μ₂, K₂] using hK₂.measure_lt_top⟩
    have h_res_x :
        (∫ x, (∫ y, star (φ y) * φ (y * x) ∂μ) * f x ∂μ) =
          ∫ x, (∫ y, star (φ y) * φ (y * x) ∂μ₁) * f x ∂μ₂ := by
      have hx_out : ∀ x ∉ K₂, (∫ y, star (φ y) * φ (y * x) ∂μ) * f x = 0 := fun x hx ↦ by
        have h0 : ∫ y, star (φ y) * φ (y * x) ∂μ = 0 := by
          refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ K₁
          · have hyx : y * x ∉ K₁ := fun hmem ↦
              hx (Set.mem_mul.mpr ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * x, hmem, by simp⟩)
            simp [image_eq_zero_of_notMem_tsupport hyx]
          · simp [image_eq_zero_of_notMem_tsupport hy]
        rw [h0, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx_out]
      refine setIntegral_congr_fun hK₂.measurableSet fun x _ ↦ ?_
      congr 1
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hy, star_zero, zero_mul]
    have h_res_y :
        (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ) =
          ∫ y, (∫ x, star (φ y) * φ (y * x) * f x ∂μ₂) ∂μ₁ := by
      have hy_out : ∀ y ∉ K₁, (∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ) = 0 := fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport hy, star_zero]
        simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hy_out]
      refine setIntegral_congr_fun hK₁.measurableSet fun y hy ↦ ?_
      have hshift :
          ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ = ∫ x, star (φ y) * φ (y * x) * f x ∂μ := by
        rw [← integral_mul_left_eq_self (fun x ↦ star (φ y) * φ x * f (y⁻¹ * x)) y]
        simp [inv_mul_cancel_left]
      rw [hshift]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hyx : y * x ∉ K₁ := fun hmem ↦
        hx (Set.mem_mul.mpr ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * x, hmem, by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hyx, mul_zero, zero_mul]
    rw [h_res_x, h_res_y]
    let F : G → G → ℂ := fun y x ↦ star (φ y) * φ (y * x) * f x
    have hG_cont : Continuous fun p : G × G ↦ star (φ p.1) * φ (p.1 * p.2) :=
      (φ.continuous.comp continuous_fst).star.mul
        (φ.continuous.comp (continuous_fst.mul continuous_snd))
    have hG_supp : HasCompactSupport fun p : G × G ↦ star (φ p.1) * φ (p.1 * p.2) :=
      HasCompactSupport.of_support_subset_isCompact (hK₁.prod hK₂) fun ⟨y, x⟩ hne ↦ by
        have hy : y ∈ K₁ := subset_tsupport _ (star_ne_zero.mp (left_ne_zero_of_mul hne))
        have hyx : y * x ∈ K₁ := subset_tsupport _ (right_ne_zero_of_mul hne)
        exact ⟨hy, Set.mem_mul.mpr ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * x, hyx, by simp⟩⟩
    have hG_sm : StronglyMeasurable fun p : G × G ↦ star (φ p.1) * φ (p.1 * p.2) :=
      hG_supp.stronglyMeasurable_of_prod hG_cont
    have hf_prod : AEStronglyMeasurable (fun p : G × G ↦ f p.2) (μ₁.prod μ₂) :=
      (hf_meas.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ₁.prod μ₂) :=
      hG_sm.aestronglyMeasurable.mul hf_prod
    have hM : ∃ M : ℝ, ∀ y x, ‖star (φ y) * φ (y * x)‖ ≤ M := by
      refine ⟨‖φ.toBoundedContinuousFunction‖ ^ 2, fun y x ↦ ?_⟩
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul (φ.toBoundedContinuousFunction.norm_coe_le_norm y)
        (φ.toBoundedContinuousFunction.norm_coe_le_norm (y * x)) (norm_nonneg _) (norm_nonneg _)
    obtain ⟨M, hM_bdd⟩ := hM
    have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
      refine Integrable.of_bound hF_meas (M * C) ?_
      have hf_prod_bdd : ∀ᵐ p : G × G ∂(μ₁.prod μ₂), ‖f p.2‖ ≤ C :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hf_bdd)
      filter_upwards [hf_prod_bdd] with ⟨y, x⟩ hfx
      dsimp only [Function.uncurry, F]
      rw [norm_mul]
      exact mul_le_mul (hM_bdd y x) hfx (norm_nonneg _) (le_trans (norm_nonneg _) (hM_bdd y x))
    have h_res_x' :
        (∫ x, (∫ y, star (φ y) * φ (y * x) ∂μ₁) * f x ∂μ₂) = ∫ x, ∫ y, F y x ∂μ₁ ∂μ₂ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
    rw [h_res_x', integral_integral_swap hF_int]
  simp_rw [hEq]

end InvolutionConv

end IntegrallyPositiveType

section MultiplicativeBridge

private def toMultiplicativeHomeomorph (G : Type*) [TopologicalSpace G] :
    G ≃ₜ Multiplicative G where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd

/-- For an additive commutative locally compact topological group `G` with Haar measure `μ`,
a function `f : G → ℂ` satisfies `IsIntegrallyPositiveDefinite μ f` (together with `L∞`
measurability and essential boundedness) if and only if `f ∘ Multiplicative.toAdd` satisfies
`IsIntegrallyPositiveType` with respect to `μ.map Multiplicative.ofAdd` on `Multiplicative G`. -/
theorem isIntegrallyPositiveType_multiplicative_iff
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular] {f : G → ℂ} :
    IsIntegrallyPositiveType (μ.map Multiplicative.ofAdd)
        (fun x : Multiplicative G ↦ f (Multiplicative.toAdd x)) ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        IsIntegrallyPositiveDefinite μ f := by
  rw [isIntegrallyPositiveType_iff, isIntegrallyPositiveDefinite_def]
  let e : G ≃ₜ Multiplicative G := toMultiplicativeHomeomorph G
  let eₘ : G ≃ᵐ Multiplicative G := e.toMeasurableEquiv
  have heq_map : μ.map Multiplicative.ofAdd = μ.map eₘ := rfl
  have hmeas_iff :
      AEStronglyMeasurable (fun x : Multiplicative G ↦ f (Multiplicative.toAdd x))
          (μ.map Multiplicative.ofAdd) ↔
        AEStronglyMeasurable f μ := by
    rw [heq_map, eₘ.measurableEmbedding.aestronglyMeasurable_map_iff]
    rfl
  have hbdd_iff :
      (∃ C : ℝ, ∀ᵐ x ∂(μ.map Multiplicative.ofAdd), ‖f (Multiplicative.toAdd x)‖ ≤ C) ↔
        ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    refine exists_congr fun C ↦ ?_
    rw [heq_map, eₘ.measurableEmbedding.ae_map_iff]
    rfl
  refine and_congr hmeas_iff (and_congr hbdd_iff ?_)
  let eNeg : G ≃ₜ Multiplicative G := (Homeomorph.neg G).trans e
  have heq_int : ∀ h : C_c(G, ℂ),
      (∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ) =
        ∫ y : Multiplicative G, ∫ x : Multiplicative G,
          star (h (-(Multiplicative.toAdd y))) * h (-(Multiplicative.toAdd x)) *
            f (Multiplicative.toAdd (y⁻¹ * x)) ∂(μ.map Multiplicative.ofAdd)
          ∂(μ.map Multiplicative.ofAdd) := fun h ↦ by
    rw [heq_map, integral_map_equiv eₘ]
    simp_rw [integral_map_equiv eₘ]
    rw [← integral_neg_eq_self _ μ]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_neg_eq_self _ μ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have he_y : eₘ y = Multiplicative.ofAdd y := rfl
    have he_x : eₘ x = Multiplicative.ofAdd x := rfl
    have hsub :
        -y - -x =
          Multiplicative.toAdd ((Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd x) := by
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
      abel
    rw [he_y, he_x, toAdd_ofAdd, toAdd_ofAdd, hsub]
    change f (Multiplicative.toAdd ((Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd x)) *
        h (-x) * starRingEnd ℂ (h (-y)) =
      star (h (-y)) * h (-x) *
        f (Multiplicative.toAdd ((Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd x))
    rw [RCLike.star_def]
    ring
  constructor
  · intro hpos h
    let φ : C_c(Multiplicative G, ℂ) :=
      ⟨⟨fun x ↦ h (eNeg.symm x), h.continuous.comp eNeg.symm.continuous⟩,
        h.hasCompactSupport.comp_homeomorph eNeg.symm⟩
    have h0 := Complex.nonneg_iff.mpr ⟨(hpos φ).2, (hpos φ).1.symm⟩
    change 0 ≤ ∫ y : Multiplicative G, ∫ x : Multiplicative G,
        star (h (-(Multiplicative.toAdd y))) * h (-(Multiplicative.toAdd x)) *
          f (Multiplicative.toAdd (y⁻¹ * x)) ∂(μ.map Multiplicative.ofAdd)
        ∂(μ.map Multiplicative.ofAdd) at h0
    rw [heq_int h]
    exact h0
  · intro hpos φ
    let h : C_c(G, ℂ) :=
      ⟨⟨fun x ↦ φ (eNeg x), φ.continuous.comp eNeg.continuous⟩,
        φ.hasCompactSupport.comp_homeomorph eNeg⟩
    have h0 : 0 ≤ ∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ := hpos h
    rw [heq_int h] at h0
    have h0' : (∫ y : Multiplicative G, ∫ x : Multiplicative G,
        star (φ y) * φ x * f (Multiplicative.toAdd (y⁻¹ * x)) ∂(μ.map Multiplicative.ofAdd)
          ∂(μ.map Multiplicative.ofAdd)) =
        ∫ y : Multiplicative G, ∫ x : Multiplicative G,
          star (h (-(Multiplicative.toAdd y))) * h (-(Multiplicative.toAdd x)) *
            f (Multiplicative.toAdd (y⁻¹ * x)) ∂(μ.map Multiplicative.ofAdd)
          ∂(μ.map Multiplicative.ofAdd) := by
      refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
      have hy : eNeg (-(Multiplicative.toAdd y)) = y := by
        simp [eNeg, e, toMultiplicativeHomeomorph]
      have hx : eNeg (-(Multiplicative.toAdd x)) = x := by
        simp [eNeg, e, toMultiplicativeHomeomorph]
      change star (φ y) * φ x * f (Multiplicative.toAdd (y⁻¹ * x)) =
        star (φ (eNeg (-(Multiplicative.toAdd y)))) * φ (eNeg (-(Multiplicative.toAdd x))) *
          f (Multiplicative.toAdd (y⁻¹ * x))
      rw [hy, hx]
    rw [← h0'] at h0
    have h0'' := Complex.nonneg_iff.mp h0
    exact ⟨h0''.2.symm, h0''.1⟩

end MultiplicativeBridge

end PaperLib.MeasureTheory

