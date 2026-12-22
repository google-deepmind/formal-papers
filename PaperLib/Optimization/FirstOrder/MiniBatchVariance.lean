/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.PopulationSampling.Finite

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Finite-Population Without-Replacement Mini-Batch Variance

Uniform probability law for sampling `B` indices without replacement from a finite population of
size `M` (`TauCeti.Probability.sampleWithoutReplacement`), permutation invariance, unbiasedness of
the mini-batch sample mean on Banach spaces, and the exact finite-population variance identity and
upper bound on real inner product spaces.

## Main declarations

- `Optimization.withoutReplacementBatchLaw`, `Optimization.withoutReplacementBatchLaw_eq_uniformOn`,
  `Optimization.isProbabilityMeasure_withoutReplacementBatchLaw`.
- `Optimization.integral_withoutReplacementBatchLaw_mean`.
- `Optimization.integral_withoutReplacementBatchLaw_norm_sub_sq_eq`,
  `Optimization.integral_withoutReplacementBatchLaw_norm_sub_sq_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Optimization

section WithoutReplacement

/-- **Uniform law of a size-`B` without-replacement mini-batch** drawn from `Fin M`, realized via
`TauCeti.Probability.sampleWithoutReplacement`. -/
noncomputable def withoutReplacementBatchLaw (B M : ℕ) : Measure (Fin B → Fin M) :=
  TauCeti.Probability.sampleWithoutReplacement (ι := Fin B) (Measure.dirac (id : Fin M → Fin M))

theorem withoutReplacementBatchLaw_def (B M : ℕ) :
    withoutReplacementBatchLaw B M = TauCeti.Probability.sampleWithoutReplacement (ι := Fin B)
      (Measure.dirac (id : Fin M → Fin M)) := by rfl

/-- Characterization of `withoutReplacementBatchLaw B M` as `uniformOn` over injective maps. -/
theorem withoutReplacementBatchLaw_eq_uniformOn (B M : ℕ) :
    withoutReplacementBatchLaw B M = uniformOn {k : Fin B → Fin M | Function.Injective k} := by
  rw [withoutReplacementBatchLaw_def, TauCeti.Probability.sampleWithoutReplacement_dirac]
  simp [Measure.map_id']

/-- `withoutReplacementBatchLaw B M` is a probability measure whenever `B ≤ M`. -/
theorem isProbabilityMeasure_withoutReplacementBatchLaw {B M : ℕ} (hBM : B ≤ M) :
    IsProbabilityMeasure (withoutReplacementBatchLaw B M) := by
  exact TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement
    (Measure.dirac (id : Fin M → Fin M)) (Fin.castLEEmb hBM)

private theorem integrable_of_finite_prob {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → E) : Integrable f μ := by
  simpa only [integrableOn_univ] using
    (IntegrableOn.of_finite (s := Set.univ) Set.finite_univ (μ := μ) (f := f))

private theorem withoutReplacementBatchLaw_perm_map (B M : ℕ) (π : Equiv.Perm (Fin M)) :
    (withoutReplacementBatchLaw B M).map (fun k b ↦ π (k b)) =
      withoutReplacementBatchLaw B M := by
  rw [withoutReplacementBatchLaw_eq_uniformOn]
  refine Set.BijOn.map_uniformOn ⟨fun k hk ↦ π.injective.comp hk, ?_, ?_⟩
  · intro k₁ _ k₂ _ heq; funext b; exact π.injective (congrFun heq b)
  · intro k hk; exact ⟨fun b ↦ π.symm (k b), π.symm.injective.comp hk, funext fun b ↦ by simp⟩

private theorem withoutReplacementBatchLaw_single_marginal {B M : ℕ} (hBM : B ≤ M)
    (b : Fin B) (i : Fin M) :
    (withoutReplacementBatchLaw B M).real {k | k b = i} = (M : ℝ)⁻¹ := by
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  have hconst : ∀ j : Fin M, (withoutReplacementBatchLaw B M).real {k | k b = j} =
      (withoutReplacementBatchLaw B M).real {k | k b = i} := fun j ↦ by
    have hpre : (fun k : Fin B → Fin M ↦ fun c ↦ Equiv.swap i j (k c)) ⁻¹' {k | k b = j} =
        {k | k b = i} := by
      ext k; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by simpa [Equiv.swap_apply_right] using congrArg (Equiv.swap i j) h,
        fun h ↦ by simp [h]⟩
    have hmap := congrArg (fun ν : Measure (Fin B → Fin M) ↦ (ν {k | k b = j}).toReal)
      (withoutReplacementBatchLaw_perm_map B M (Equiv.swap i j))
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, hpre] at hmap
    simpa only [measureReal_def] using hmap.symm
  have hsum : ∑ j : Fin M, (withoutReplacementBatchLaw B M).real {k | k b = j} = 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M))
        fun j ↦ {k : Fin B → Fin M | k b = j} := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
      show (⋃ j ∈ (Finset.univ : Finset (Fin M)), {k : Fin B → Fin M | k b = j}) = Set.univ by
        ext k; simp, probReal_univ]
  exact eq_inv_of_mul_eq_one_right (by simpa [hconst, Finset.sum_const, nsmul_eq_mul] using hsum)

private theorem withoutReplacementBatchLaw_pair_marginal {B M : ℕ} (hBM : B ≤ M)
    {b₁ b₂ : Fin B} (hb : b₁ ≠ b₂) {i j : Fin M} (hij : i ≠ j) :
    (withoutReplacementBatchLaw B M).real {k | k b₁ = i ∧ k b₂ = j} =
      ((M : ℝ) * ((M : ℝ) - 1))⁻¹ := by
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  have hM2 : 2 ≤ M :=
    le_trans (by by_contra hlt; push Not at hlt; exact hb (Fin.ext (by omega))) hBM
  have hconst : ∀ j' ∈ (Finset.univ : Finset (Fin M)).erase i,
      (withoutReplacementBatchLaw B M).real {k | k b₁ = i ∧ k b₂ = j'} =
        (withoutReplacementBatchLaw B M).real {k | k b₁ = i ∧ k b₂ = j} := fun j' hj' ↦ by
    let π := Equiv.swap j j'
    have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hij (Finset.mem_erase.mp hj').1.symm
    have hpre : (fun k : Fin B → Fin M ↦ fun c ↦ π (k c)) ⁻¹' {k | k b₁ = i ∧ k b₂ = j'} =
        {k | k b₁ = i ∧ k b₂ = j} := by
      ext k; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨π.injective (h1.trans hπi.symm),
          π.injective (h2.trans (Equiv.swap_apply_left j j').symm)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, hπi], by rw [h2]; exact Equiv.swap_apply_left j j'⟩⟩
    have hmap := congrArg (fun ν : Measure (Fin B → Fin M) ↦
      (ν {k | k b₁ = i ∧ k b₂ = j'}).toReal) (withoutReplacementBatchLaw_perm_map B M π)
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, hpre] at hmap
    simpa only [measureReal_def] using hmap.symm
  have hsum : ∑ j' ∈ (Finset.univ : Finset (Fin M)).erase i,
      (withoutReplacementBatchLaw B M).real {k | k b₁ = i ∧ k b₂ = j'} = (M : ℝ)⁻¹ := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)).erase i)
        fun j' ↦ {k : Fin B → Fin M | k b₁ = i ∧ k b₂ = j'} := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
      ← withoutReplacementBatchLaw_single_marginal hBM b₁ i,
      show (⋃ j' ∈ (Finset.univ : Finset (Fin M)).erase i,
        {k : Fin B → Fin M | k b₁ = i ∧ k b₂ = j'}) =
        {k : Fin B → Fin M | k b₁ = i ∧ k b₂ ≠ i} by ext k; simp [and_comm]]
    have hdiag : (withoutReplacementBatchLaw B M) {k | k b₁ = i ∧ k b₂ = i} = 0 := by
      rw [withoutReplacementBatchLaw_eq_uniformOn, uniformOn_eq_zero_iff (Set.toFinite _)]
      exact Set.eq_empty_of_forall_notMem fun _ hk ↦ hb (hk.1 (hk.2.1.trans hk.2.2.symm))
    have hsplit : {k : Fin B → Fin M | k b₁ = i} =
        {k | k b₁ = i ∧ k b₂ ≠ i} ∪ {k | k b₁ = i ∧ k b₂ = i} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    have hdisj2 : Disjoint {k : Fin B → Fin M | k b₁ = i ∧ k b₂ ≠ i}
        {k : Fin B → Fin M | k b₁ = i ∧ k b₂ = i} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    rw [hsplit, measureReal_union hdisj2 MeasurableSet.of_discrete]
    simp [measureReal_def, hdiag]
  have hcard : (((Finset.univ : Finset (Fin M)).erase i).card : ℝ) = (M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM2; linarith
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := congrArg (fun t ↦ ((M : ℝ) - 1)⁻¹ * t) hsum
  rw [← mul_assoc, inv_mul_cancel₀ hM1, one_mul] at hmul; rw [hmul]; field_simp [hM0, hM1]

private theorem integral_withoutReplacement_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {B M : ℕ} (hBM : B ≤ M) (b : Fin B) (f : Fin M → E) :
    ∫ k, f (k b) ∂(withoutReplacementBatchLaw B M) = (M : ℝ)⁻¹ • ∑ i : Fin M, f i := by
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  rw [integral_fintype (integrable_of_finite_prob _), (Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := fun k : Fin B → Fin M ↦ k b)
    (fun _ _ ↦ Finset.mem_univ _) (f := fun k ↦ (withoutReplacementBatchLaw B M).real {k} •
      f (k b))).symm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin B → Fin M ↦ k b = i),
          (withoutReplacementBatchLaw B M).real {k} • f (k b)
      = (∑ k ∈ Finset.univ.filter (fun k : Fin B → Fin M ↦ k b = i),
          (withoutReplacementBatchLaw B M).real {k}) • f i := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    _ = (withoutReplacementBatchLaw B M).real {k | k b = i} • f i := by
        rw [sum_measureReal_singleton]; congr 2; ext k; simp
    _ = (M : ℝ)⁻¹ • f i := by rw [withoutReplacementBatchLaw_single_marginal hBM b i]

/-- **Unbiasedness of without-replacement mini-batch averages** on any real Banach space. -/
theorem integral_withoutReplacementBatchLaw_mean {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {B M : ℕ} (hB : 0 < B) (hBM : B ≤ M) (v : Fin M → H) :
    ∫ k, ((B : ℝ)⁻¹ • ∑ b : Fin B, v (k b)) ∂(withoutReplacementBatchLaw B M) =
      (M : ℝ)⁻¹ • ∑ i : Fin M, v i := by
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  rw [integral_smul, integral_finsetSum _ (fun _ _ ↦ integrable_of_finite_prob _)]
  simp only [integral_withoutReplacement_eval hBM _ v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.ne'), one_mul]

/-- **Exact finite-population without-replacement mini-batch variance identity** on a real inner
product space whenever `0 < B ≤ M` and `2 ≤ M`. -/
theorem integral_withoutReplacementBatchLaw_norm_sub_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B M : ℕ} (hB : 0 < B) (hBM : B ≤ M) (hM2 : 2 ≤ M) (v : Fin M → H) :
    let vBar : H := (M : ℝ)⁻¹ • ∑ i : Fin M, v i
    ∫ k, ‖((B : ℝ)⁻¹ • ∑ b : Fin B, v (k b)) - vBar‖ ^ 2 ∂(withoutReplacementBatchLaw B M) =
      ((M : ℝ) - (B : ℝ)) / (((M : ℝ) - 1) * (B : ℝ)) *
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - vBar‖ ^ 2) := by
  intro vBar
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  let u : Fin M → H := fun i ↦ v i - vBar
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1ne : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM2; linarith
  have hu_sum : ∑ i : Fin M, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, vBar, smul_smul, mul_inv_cancel₀ hMne, one_smul, sub_self]
  have hrew : ∀ k : Fin B → Fin M, ‖((B : ℝ)⁻¹ • ∑ b : Fin B, v (k b)) - vBar‖ ^ 2 =
      ((B : ℝ) ^ 2)⁻¹ * ∑ b₁ : Fin B, ∑ b₂ : Fin B, ⟪u (k b₁), u (k b₂)⟫ := fun k ↦ by
    have hdiff : ((B : ℝ)⁻¹ • ∑ b : Fin B, v (k b)) - vBar =
        (B : ℝ)⁻¹ • ∑ b : Fin B, u (k b) := by
      simp only [u, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hBne, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)), mul_pow,
      inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  simp_rw [hrew]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ integrable_of_finite_prob _)]
  simp_rw [integral_finsetSum _ (fun _ _ ↦ integrable_of_finite_prob _)]
  have hdiag : ∀ b : Fin B, ∫ k, ⟪u (k b), u (k b)⟫ ∂(withoutReplacementBatchLaw B M) =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i‖ ^ 2 := fun b ↦ by
    simpa only [real_inner_self_eq_norm_sq, smul_eq_mul] using
      integral_withoutReplacement_eval hBM b (fun i : Fin M ↦ ‖u i‖ ^ 2)
  have hoff : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ →
      ∫ k, ⟪u (k b₁), u (k b₂)⟫ ∂(withoutReplacementBatchLaw B M) =
        -(((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ i : Fin M, ‖u i‖ ^ 2) := fun b₁ b₂ hb ↦ by
    rw [integral_fintype (integrable_of_finite_prob _), (Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := fun k : Fin B → Fin M ↦ (k b₁, k b₂))
      (fun _ _ ↦ Finset.mem_univ _) (f := fun k ↦ (withoutReplacementBatchLaw B M).real {k} •
        ⟪u (k b₁), u (k b₂)⟫)).symm, Fintype.sum_prod_type]
    have hterm : ∀ i j : Fin M,
        ∑ k ∈ Finset.univ.filter (fun k : Fin B → Fin M ↦ (k b₁, k b₂) = (i, j)),
            (withoutReplacementBatchLaw B M).real {k} • ⟪u (k b₁), u (k b₂)⟫ =
          if i = j then 0 else ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ⟪u i, u j⟫ := fun i j ↦ by
      have hset : (↑(Finset.univ.filter fun k : Fin B → Fin M ↦ (k b₁, k b₂) = (i, j)) :
          Set (Fin B → Fin M)) = {k | k b₁ = i ∧ k b₂ = j} := by ext k; simp [Prod.ext_iff]
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin B → Fin M ↦ (k b₁, k b₂) = (i, j)),
              (withoutReplacementBatchLaw B M).real {k} • ⟪u (k b₁), u (k b₂)⟫
          = (∑ k ∈ Finset.univ.filter (fun k : Fin B → Fin M ↦ (k b₁, k b₂) = (i, j)),
              (withoutReplacementBatchLaw B M).real {k}) * ⟪u i, u j⟫ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.mp hk).2
            rw [h1, h2, smul_eq_mul]
        _ = (withoutReplacementBatchLaw B M).real {k | k b₁ = i ∧ k b₂ = j} * ⟪u i, u j⟫ := by
            rw [sum_measureReal_singleton, hset]
        _ = if i = j then 0 else ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ⟪u i, u j⟫ := by
            split_ifs with hij
            · subst hij
              have hzero : (withoutReplacementBatchLaw B M) {k | k b₁ = i ∧ k b₂ = i} = 0 := by
                rw [withoutReplacementBatchLaw_eq_uniformOn,
                  uniformOn_eq_zero_iff (Set.toFinite _)]
                exact Set.eq_empty_of_forall_notMem fun _ hk ↦
                  hb (hk.1 (hk.2.1.trans hk.2.2.symm))
              rw [measureReal_def, hzero, ENNReal.toReal_zero, zero_mul]
            · rw [withoutReplacementBatchLaw_pair_marginal hBM hb hij]
    simp_rw [hterm]
    have hinner : ∀ i : Fin M,
        ∑ j : Fin M, (if i = j then (0 : ℝ) else ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ⟪u i, u j⟫) =
          -(((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ‖u i‖ ^ 2) := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [↓reduceIte, zero_add]
      have hcongr : ∑ j ∈ (Finset.univ : Finset (Fin M)).erase i,
          (if i = j then (0 : ℝ) else ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ⟪u i, u j⟫) =
          ((M : ℝ) * ((M : ℝ) - 1))⁻¹ *
            ∑ j ∈ (Finset.univ : Finset (Fin M)).erase i, ⟪u i, u j⟫ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      have herase : ∑ j ∈ (Finset.univ : Finset (Fin M)).erase i, u j = -u i :=
        eq_neg_of_add_eq_zero_left (by rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hu_sum])
      rw [hcongr, ← inner_sum, herase, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg]
    simp_rw [hinner, Finset.sum_neg_distrib, ← Finset.mul_sum]
  set S := ∑ i : Fin M, ‖u i‖ ^ 2
  have hinner_b : ∀ b₁ : Fin B,
      ∑ b₂ : Fin B, ∫ k, ⟪u (k b₁), u (k b₂)⟫ ∂(withoutReplacementBatchLaw B M) =
        (M : ℝ)⁻¹ * S - ((B : ℝ) - 1) * (((M : ℝ) * ((M : ℝ) - 1))⁻¹ * S) := fun b₁ ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁), hdiag b₁,
      Finset.sum_congr rfl fun b₂ hb₂ ↦ hoff b₁ b₂ (Finset.mem_erase.mp hb₂).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₁), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hB, Nat.cast_one]
    ring
  simp_rw [hinner_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hBne, hMne, hM1ne]; ring

/-- **Finite-population without-replacement mini-batch variance bound:** for all `0 < B ≤ M`
and `(M : ℝ)⁻¹ * ∑ i, ‖v i - vBar‖ ^ 2 ≤ ζ ^ 2`, the expected squared error of the mini-batch
average is at most `2 * ((M - B) / (M * B) * ζ ^ 2)` (and vanishes when `B = M`). -/
theorem integral_withoutReplacementBatchLaw_norm_sub_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B M : ℕ} (hB : 0 < B) (hBM : B ≤ M) {ζ : ℝ} (v : Fin M → H)
    (hvar : (M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - (M : ℝ)⁻¹ • ∑ j : Fin M, v j‖ ^ 2 ≤ ζ ^ 2) :
    ∫ k, ‖((B : ℝ)⁻¹ • ∑ b : Fin B, v (k b)) - (M : ℝ)⁻¹ • ∑ i : Fin M, v i‖ ^ 2
        ∂(withoutReplacementBatchLaw B M) ≤
      2 * (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ)) * ζ ^ 2) := by
  by_cases hM2 : 2 ≤ M
  · rw [integral_withoutReplacementBatchLaw_norm_sub_sq_eq hB hBM hM2 v]
    have hM2r : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM2
    have hM1pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have hMB : (0 : ℝ) ≤ (M : ℝ) - (B : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hBM)
    have hfac : ((M : ℝ) - (B : ℝ)) / (((M : ℝ) - 1) * (B : ℝ)) ≤
        2 * (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ))) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 ≤ ((M : ℝ) - (B : ℝ)) * (B : ℝ) by positivity]
    calc ((M : ℝ) - (B : ℝ)) / (((M : ℝ) - 1) * (B : ℝ)) *
            ((M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - (M : ℝ)⁻¹ • ∑ j : Fin M, v j‖ ^ 2)
        ≤ ((M : ℝ) - (B : ℝ)) / (((M : ℝ) - 1) * (B : ℝ)) * ζ ^ 2 :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
      _ ≤ 2 * (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ))) * ζ ^ 2 :=
          mul_le_mul_of_nonneg_right hfac (sq_nonneg ζ)
      _ = 2 * (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ)) * ζ ^ 2) := by ring
  · have hM1 : M = 1 := by omega
    have hB1 : B = 1 := by omega
    subst hM1; subst hB1
    have hzero : ∀ k : Fin 1 → Fin 1,
        ‖((1 : ℝ)⁻¹ • ∑ b : Fin 1, v (k b)) - (1 : ℝ)⁻¹ • ∑ i : Fin 1, v i‖ ^ 2 = 0 := fun k ↦ by
      simp [Fin.eq_zero (k 0)]
    simp_rw [Nat.cast_one, hzero]; simp

end WithoutReplacement

end Optimization
