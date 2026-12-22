module

public import PaperLib.Probability.LevyProcess.BallotSpitzer
public import TauCeti.Probability.Independence.ConvolutionPower

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.IdentDistribIndep

/-!
# Feller–Spitzer Measure-Valued Convolution Factorization

Defines the canonical recursive Spitzer measure sequence `ProbabilityTheory.spitzerMeasure` and
proves its support, convolution factorization, uniqueness, and finite-block independence
factorization for arbitrary i.i.d. real-valued random walks, together with the exponential
generating-function ODE identity `ProbabilityTheory.tsum_pow_mul_eq_exp_of_rec`.

## Main declarations

- `ProbabilityTheory.spitzerMeasure`: recursive Spitzer measure sequence associated with a Borel
  law `μ` and additive subsemigroup `I ⊆ ℝ`.
- `ProbabilityTheory.isFiniteMeasure_spitzerMeasure`, `ProbabilityTheory.nsmul_spitzerMeasure`,
  `ProbabilityTheory.spitzerMeasure_compl_eq_zero`,
  `ProbabilityTheory.sum_spitzerMeasure_conv_eq_convolutionPower`,
  `ProbabilityTheory.spitzerMeasure_unique`: finiteness, recursion, support, convolution
  factorization, and uniqueness of `spitzerMeasure`.
- `ProbabilityTheory.walkSum_hasLaw_convolutionPower`, `ProbabilityTheory.aemeasurable_walkMax`,
  `ProbabilityTheory.spitzer_block_measure_eq`: finite-block convolution factorization and
  uniqueness bridge from i.i.d. random walks to `spitzerMeasure`.
- `ProbabilityTheory.tsum_pow_mul_eq_exp_of_rec`: exponential generating-function identity for
  bounded sequences satisfying a convolution recursion.
-/

@[expose] public section

open Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Finite-sum measure and convolution helpers -/

section MeasureSumHelpers

/-- Evaluation of a finite sum of measures on a set. -/
theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (ν : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Lebesgue integral with respect to a finite sum of measures. -/
theorem lintegral_finset_sum_measure {ι : Type*} (s : Finset ι) (ν : ι → Measure ℝ)
    (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

/-- A finite sum of `SFinite` measures is `SFinite`. -/
theorem sfinite_finset_sum {ι : Type*} (s : Finset ι) (ν : ι → Measure ℝ)
    [∀ i, SFinite (ν i)] : SFinite (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

/-- Left distributivity of convolution over a finite sum of measures. -/
theorem finset_sum_conv {ι : Type*} (s : Finset ι) (ν : ι → Measure ℝ)
    [∀ i, SFinite (ν i)] (ρ : Measure ℝ) [SFinite ρ] :
    (∑ i ∈ s, ν i) ∗ ρ = ∑ i ∈ s, (ν i ∗ ρ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have : SFinite (∑ i ∈ s, ν i) := sfinite_finset_sum s ν
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_conv, ih]

/-- Right distributivity of convolution over a finite sum of measures. -/
theorem conv_finset_sum {ι : Type*} (s : Finset ι) (ρ : Measure ℝ) [SFinite ρ]
    (ν : ι → Measure ℝ) [∀ i, SFinite (ν i)] :
    ρ ∗ (∑ i ∈ s, ν i) = ∑ i ∈ s, (ρ ∗ ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have : SFinite (∑ i ∈ s, ν i) := sfinite_finset_sum s ν
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.conv_add, ih]

/-- Total mass of a convolution of two measures on `ℝ`. -/
theorem conv_apply_univ (μ ν : Measure ℝ) [SFinite ν] :
    (μ ∗ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

/-- Lebesgue integral of a finite sum of a.e.-measurable `ℝ≥0∞`-valued functions. -/
theorem lintegral_finset_sum_ae {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end MeasureSumHelpers

/-! ### 2. Measure-valued Spitzer recursion and uniqueness -/

section SpitzerMeasure

/-- The recursive Feller–Spitzer measure sequence associated with a Borel measure `μ` on `ℝ` and a
subset `I ⊆ ℝ`, defined by `spitzerMeasure μ I 0 = Measure.dirac 0` and
`n • spitzerMeasure μ I n =`
`∑ k ∈ Icc 1 n, (μ.convolutionPower k).restrict I ∗ spitzerMeasure μ I (n - k)`.
-/
noncomputable def spitzerMeasure (μ : Measure ℝ) (I : Set ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 =>
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (n + 1),
        ((μ.convolutionPower (j + 1)).restrict I) ∗ spitzerMeasure μ I (n - j)

@[simp]
theorem spitzerMeasure_zero (μ : Measure ℝ) (I : Set ℝ) :
    spitzerMeasure μ I 0 = Measure.dirac 0 := by rw [spitzerMeasure]

/-- Every measure `spitzerMeasure μ I n` is finite whenever `μ` is finite. -/
theorem isFiniteMeasure_spitzerMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (I : Set ℝ) (n : ℕ) : IsFiniteMeasure (spitzerMeasure μ I n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [spitzerMeasure]; infer_instance
    | succ m =>
      rw [spitzerMeasure]; refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
      refine ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_)
      have : IsFiniteMeasure (spitzerMeasure μ I (m - j)) :=
        ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j))
      exact measure_lt_top (((μ.convolutionPower (j + 1)).restrict I) ∗
        spitzerMeasure μ I (m - j)) Set.univ

/-- Defining convolution recursion for `spitzerMeasure μ I n` at `n ≥ 1`. -/
theorem nsmul_spitzerMeasure (μ : Measure ℝ) (I : Set ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ≥0∞) • spitzerMeasure μ I n =
      ∑ k ∈ Finset.Icc 1 n,
        ((μ.convolutionPower k).restrict I) ∗ spitzerMeasure μ I (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [spitzerMeasure, smul_smul, ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]
  refine Finset.sum_nbij (fun j ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by dsimp; have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ by simp)

/-- If `I` is a measurable additive subsemigroup of `ℝ`, then `spitzerMeasure μ I n` is supported
on `I` for all `n ≥ 1`. -/
theorem spitzerMeasure_compl_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_add : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I)
    {n : ℕ} (hn : 1 ≤ n) : spitzerMeasure μ I n Iᶜ = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [spitzerMeasure, smul_apply, smul_eq_mul, finset_sum_measure_apply]
    suffices hterm : ∀ j ∈ Finset.range (m + 1),
        (((μ.convolutionPower (j + 1)).restrict I) ∗ spitzerMeasure μ I (m - j)) Iᶜ = 0 by
      rw [Finset.sum_eq_zero hterm, mul_zero]
    intro j _
    have : IsFiniteMeasure (spitzerMeasure μ I (m - j)) :=
      isFiniteMeasure_spitzerMeasure μ I (m - j)
    rcases Nat.eq_zero_or_pos (m - j) with hzero | hpos
    · rw [hzero, spitzerMeasure, Measure.conv_dirac_zero, Measure.restrict_apply hI_meas.compl,
        Set.compl_inter_self, measure_empty]
    · have hih := ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)) hpos
      rw [Measure.conv, Measure.map_apply measurable_add hI_meas.compl,
        Measure.prod_apply (measurable_add hI_meas.compl)]
      refine (lintegral_eq_zero_iff
        (measurable_measure_prodMk_left (measurable_add hI_meas.compl))).mpr ?_
      filter_upwards [ae_restrict_mem hI_meas] with x hx
      refine measure_mono_null (fun y hy ↦ ?_) hih
      simp only [Set.mem_preimage, Set.mem_compl_iff] at hy ⊢
      exact fun hyI ↦ hy (hI_add x hx y hyI)

/-- Convolution factorization of `μ.convolutionPower n` into `spitzerMeasure μ Ipos` and
`spitzerMeasure μ Ineg` for any Borel partition `(Ipos, Ineg)` of `ℝ`. -/
theorem sum_spitzerMeasure_conv_eq_convolutionPower (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Ipos Ineg : Set ℝ} (hneg_m : MeasurableSet Ineg)
    (hdisj : Disjoint Ipos Ineg) (huniv : Ipos ∪ Ineg = Set.univ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        spitzerMeasure μ Ipos j ∗ spitzerMeasure μ Ineg (n - j) =
      μ.convolutionPower n := by
  have : ∀ k, IsFiniteMeasure (spitzerMeasure μ Ipos k) := isFiniteMeasure_spitzerMeasure μ Ipos
  have : ∀ k, IsFiniteMeasure (spitzerMeasure μ Ineg k) := isFiniteMeasure_spitzerMeasure μ Ineg
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · suffices hmul : (n : ℝ≥0∞) •
          ∑ j ∈ Finset.range (n + 1), spitzerMeasure μ Ipos j ∗ spitzerMeasure μ Ineg (n - j) =
          (n : ℝ≥0∞) • μ.convolutionPower n by
        have h := congrArg (((n : ℝ≥0∞)⁻¹) • ·) hmul
        simpa [smul_smul, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
          (ENNReal.natCast_ne_top n)] using h
      have hsplit : (n : ℝ≥0∞) • ∑ j ∈ Finset.range (n + 1),
            spitzerMeasure μ Ipos j ∗ spitzerMeasure μ Ineg (n - j) =
          (∑ j ∈ Finset.range (n + 1),
            ((j : ℝ≥0∞) • spitzerMeasure μ Ipos j) ∗ spitzerMeasure μ Ineg (n - j)) +
          (∑ j ∈ Finset.range (n + 1),
            spitzerMeasure μ Ipos j ∗ (((n - j : ℕ) : ℝ≥0∞) • spitzerMeasure μ Ineg (n - j))) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Measure.conv_smul_left, Measure.conv_smul_right, ← add_smul, ← Nat.cast_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      have hside : ∀ (A B : Set ℝ),
          (∀ m < n, ∑ j ∈ Finset.range (m + 1),
              spitzerMeasure μ A j ∗ spitzerMeasure μ B (m - j) = μ.convolutionPower m) →
          (∑ j ∈ Finset.range (n + 1),
              ((j : ℝ≥0∞) • spitzerMeasure μ A j) ∗ spitzerMeasure μ B (n - j)) =
          ∑ k ∈ Finset.Icc 1 n,
              ((μ.convolutionPower k).restrict A) ∗ μ.convolutionPower (n - k) :=
        fun A B hih ↦ by
        have := isFiniteMeasure_spitzerMeasure μ A; have := isFiniteMeasure_spitzerMeasure μ B
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_smul, Measure.zero_conv, add_zero]
        have hrew : (∑ j ∈ Finset.range n,
              (((j + 1 : ℕ) : ℝ≥0∞) • spitzerMeasure μ A (j + 1)) ∗
                spitzerMeasure μ B (n - (j + 1))) =
            ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
              ((μ.convolutionPower k).restrict A) ∗
                (spitzerMeasure μ A (j - k) ∗ spitzerMeasure μ B (n - j)) := by
          refine Finset.sum_nbij (fun j ↦ j + 1)
            (fun j hj ↦ Finset.mem_Icc.mpr
              ⟨Nat.succ_pos j, by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ _ _ h ↦ by dsimp at h; omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
              by dsimp; have := Finset.mem_Icc.mp hj; omega⟩) (fun j _ ↦ ?_)
          rw [nsmul_spitzerMeasure μ A (Nat.succ_pos j), finset_sum_conv]
          exact Finset.sum_congr rfl fun _ _ ↦ Measure.conv_assoc _ _ _
        rw [hrew, Finset.sum_sigma']
        have hswap : (∑ p ∈ (Finset.Icc 1 n).sigma (fun j ↦ Finset.Icc 1 j),
              ((μ.convolutionPower p.2).restrict A) ∗
                (spitzerMeasure μ A (p.1 - p.2) ∗ spitzerMeasure μ B (n - p.1))) =
            ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range (n - k + 1),
              ((μ.convolutionPower k).restrict A) ∗
                (spitzerMeasure μ A r ∗ spitzerMeasure μ B (n - k - r)) := by
          conv_rhs => rw [Finset.sum_sigma']
          refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1 - p.2⟩)
            (fun p hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega)
            (fun ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq ↦ by
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
              have h1 : k₁ = k₂ := congrArg Sigma.fst heq; subst h1
              have h2 : j₁ - k₁ = j₂ - k₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              congr 1; omega)
            (fun ⟨k, r⟩ hq ↦ ⟨⟨k + r, k⟩, by
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
                Finset.mem_range] at hq ⊢; omega,
              Sigma.ext rfl (by simp only [Nat.add_sub_cancel_left]; rfl)⟩)
            (fun ⟨j, k⟩ hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_Icc] at hp; dsimp only; congr 3; omega)
        rw [hswap]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [← conv_finset_sum, hih (n - k) (by omega)]
      have hrefl : ∀ {m : ℕ} (f : ℕ → ℕ → Measure ℝ),
          ∑ j ∈ Finset.range (m + 1), f j (m - j) = ∑ j ∈ Finset.range (m + 1), f (m - j) j :=
        fun {m} f ↦ by
          simpa [Nat.succ_sub_succ_eq_sub] using
            (Finset.sum_range_reflect (fun j ↦ f j (m - j)) (m + 1)).symm.trans
              (Finset.sum_congr rfl fun j hj ↦ by
                simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])
      have hsecond : (∑ j ∈ Finset.range (n + 1),
            spitzerMeasure μ Ipos j ∗ (((n - j : ℕ) : ℝ≥0∞) • spitzerMeasure μ Ineg (n - j))) =
          ∑ k ∈ Finset.Icc 1 n,
            ((μ.convolutionPower k).restrict Ineg) ∗ μ.convolutionPower (n - k) := by
        rw [hrefl (fun a b ↦ spitzerMeasure μ Ipos a ∗ ((b : ℝ≥0∞) • spitzerMeasure μ Ineg b)),
          Finset.sum_congr rfl fun _ _ ↦ Measure.conv_comm _ _]
        refine hside Ineg Ipos fun m hm ↦ ?_
        rw [hrefl (fun a b ↦ spitzerMeasure μ Ineg a ∗ spitzerMeasure μ Ipos b)]
        exact (Finset.sum_congr rfl fun _ _ ↦ Measure.conv_comm _ _).trans (ih m hm)
      rw [hsplit, hside Ipos Ineg ih, hsecond, ← Finset.sum_add_distrib]
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          ((μ.convolutionPower k).restrict Ipos) ∗ μ.convolutionPower (n - k) +
            ((μ.convolutionPower k).restrict Ineg) ∗ μ.convolutionPower (n - k) =
          μ.convolutionPower n := fun k hk ↦ by
        rw [← Measure.add_conv, ← Measure.restrict_union hdisj hneg_m, huniv,
          Measure.restrict_univ, ← Measure.convolutionPower_add,
          Nat.add_sub_of_le (Finset.mem_Icc.mp hk).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]

private lemma eq_of_add_eq_of_disjoint_supp {ν₁ ν₂ ρ₁ ρ₂ : Measure ℝ}
    {I J : Set ℝ} (hI : MeasurableSet I) (hdisj : Disjoint I J)
    (hsum : ν₁ + ρ₁ = ν₂ + ρ₂) (hν₁ : ν₁ Iᶜ = 0) (hν₂ : ν₂ Iᶜ = 0)
    (hρ₁ : ρ₁ Jᶜ = 0) (hρ₂ : ρ₂ Jᶜ = 0) : ν₁ = ν₂ := by
  have hsub : I ⊆ Jᶜ := hdisj.subset_compl_right
  ext s _
  have h3 := congrArg (fun ν : Measure ℝ ↦ ν (s ∩ I)) hsum
  simp only [add_apply, measure_mono_null (Set.inter_subset_right.trans hsub) hρ₁,
    measure_mono_null (Set.inter_subset_right.trans hsub) hρ₂, add_zero] at h3
  rw [← measure_inter_add_sdiff s hI, measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) hν₁,
    ← measure_inter_add_sdiff s hI, measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) hν₂,
    add_zero, add_zero, h3]

/-- Uniqueness of the Feller–Spitzer convolution factorization into additive subsemigroups
`(Ipos, Ineg)` partitioning `ℝ`. -/
theorem spitzerMeasure_unique (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Ipos Ineg : Set ℝ} (hpos_m : MeasurableSet Ipos) (hneg_m : MeasurableSet Ineg)
    (hdisj : Disjoint Ipos Ineg) (huniv : Ipos ∪ Ineg = Set.univ)
    (hpos_add : ∀ x ∈ Ipos, ∀ y ∈ Ipos, x + y ∈ Ipos)
    (hneg_add : ∀ x ∈ Ineg, ∀ y ∈ Ineg, x + y ∈ Ineg)
    (Bpos Bneg : ℕ → Measure ℝ) [∀ k, IsFiniteMeasure (Bpos k)] [∀ k, IsFiniteMeasure (Bneg k)]
    (hB0 : Bpos 0 = Measure.dirac 0 ∧ Bneg 0 = Measure.dirac 0)
    (hBp_supp : ∀ k, 1 ≤ k → Bpos k Iposᶜ = 0) (hBn_supp : ∀ k, 1 ≤ k → Bneg k Inegᶜ = 0)
    (hB_conv : ∀ n, ∑ j ∈ Finset.range (n + 1), Bpos j ∗ Bneg (n - j) = μ.convolutionPower n) :
    ∀ n, Bpos n = spitzerMeasure μ Ipos n ∧ Bneg n = spitzerMeasure μ Ineg n := by
  have : ∀ k, IsFiniteMeasure (spitzerMeasure μ Ipos k) := isFiniteMeasure_spitzerMeasure μ Ipos
  have : ∀ k, IsFiniteMeasure (spitzerMeasure μ Ineg k) := isFiniteMeasure_spitzerMeasure μ Ineg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by simpa [spitzerMeasure] using hB0.1, by simpa [spitzerMeasure] using hB0.2⟩
    · have heq_sum := (hB_conv n).trans
        (sum_spitzerMeasure_conv_eq_convolutionPower μ hneg_m hdisj huniv n).symm
      have hsplit_fn : ∀ (P N : ℕ → Measure ℝ), [∀ k, SFinite (P k)] → [∀ k, SFinite (N k)] →
          P 0 = Measure.dirac 0 → N 0 = Measure.dirac 0 →
          ∑ j ∈ Finset.range (n + 1), P j ∗ N (n - j) =
            N n + P n + ∑ j ∈ Finset.Ico 1 n, P j ∗ N (n - j) := fun P N _ _ hP0 hN0 ↦ by
        rw [Finset.sum_range_succ, Nat.sub_self, hN0, Measure.conv_dirac_zero]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [Finset.sum_range_succ', Nat.sub_zero, hP0, Measure.dirac_zero_conv]
        have hico : ∑ j ∈ Finset.range m, P (j + 1) ∗ N (m + 1 - (j + 1)) =
            ∑ j ∈ Finset.Ico 1 (m + 1), P j ∗ N (m + 1 - j) :=
          Finset.sum_nbij (fun j ↦ j + 1)
            (fun j hj ↦ Finset.mem_Ico.mpr
              ⟨Nat.succ_pos j, by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ _ _ h ↦ by dsimp at h; omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
              by dsimp; have := Finset.mem_Ico.mp hj; omega⟩) (fun _ _ ↦ rfl)
        rw [hico]; abel
      rw [hsplit_fn Bpos Bneg hB0.1 hB0.2,
        hsplit_fn (spitzerMeasure μ Ipos) (spitzerMeasure μ Ineg)
          (by rw [spitzerMeasure]) (by rw [spitzerMeasure])] at heq_sum
      have hmid : ∑ j ∈ Finset.Ico 1 n, Bpos j ∗ Bneg (n - j) =
          ∑ j ∈ Finset.Ico 1 n, spitzerMeasure μ Ipos j ∗ spitzerMeasure μ Ineg (n - j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' := Finset.mem_Ico.mp hj
          rw [(ih j hj'.2).1, (ih (n - j) (by omega)).2]
      rw [hmid] at heq_sum
      have hsum_eq : Bneg n + Bpos n = spitzerMeasure μ Ineg n + spitzerMeasure μ Ipos n := by
        ext s _
        have hM_lt : (∑ j ∈ Finset.Ico 1 n,
            spitzerMeasure μ Ipos j ∗ spitzerMeasure μ Ineg (n - j)) s ≠ ⊤ := by
          rw [finset_sum_measure_apply]
          exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ s).ne
        have hval := congrArg (fun ν : Measure ℝ ↦ ν s) heq_sum
        simp only [add_apply] at hval ⊢
        exact (ENNReal.add_left_inj hM_lt).mp hval
      exact ⟨eq_of_add_eq_of_disjoint_supp hpos_m hdisj (by rw [add_comm, hsum_eq, add_comm])
          (hBp_supp n hn) (spitzerMeasure_compl_eq_zero μ hpos_m hpos_add hn)
          (hBn_supp n hn) (spitzerMeasure_compl_eq_zero μ hneg_m hneg_add hn),
        eq_of_add_eq_of_disjoint_supp hneg_m hdisj.symm hsum_eq
          (hBn_supp n hn) (spitzerMeasure_compl_eq_zero μ hneg_m hneg_add hn)
          (hBp_supp n hn) (spitzerMeasure_compl_eq_zero μ hpos_m hpos_add hn)⟩

end SpitzerMeasure

/-! ### 3. Finite-block i.i.d. factorization and generating-function ODE -/

section BlockFactorization

/-- Partial sum `walkSum X k` of i.i.d. increments has law `(P.map (X 0)).convolutionPower k`. -/
theorem walkSum_hasLaw_convolutionPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (k : ℕ) :
    HasLaw (walkSum X k) ((P.map (X 0)).convolutionPower k) P := by
  have h := hind.hasLaw_finset_sum_convolutionPower
    (fun j ↦ ⟨(hident j).aemeasurable_fst, (hident j).map_eq⟩) (Finset.range k)
  simpa only [Finset.card_range, show (∑ i ∈ Finset.range k, X i) = walkSum X k by
    ext ω; simp [walkSum_def]] using h

/-- The running maximum `walkMax X m` of a.e.-measurable increments is a.e.-measurable. -/
theorem aemeasurable_walkMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hae : ∀ j, AEMeasurable (X j) P) (m : ℕ) :
    AEMeasurable (walkMax X m) P := by
  induction m with
  | zero => exact (show walkMax X 0 = fun _ ↦ (0 : ℝ) by ext; simp) ▸ aemeasurable_const
  | succ k ih =>
    refine (show walkMax X (k + 1) = fun ω ↦ max (walkMax X k ω) (walkSum X (k + 1) ω) from
      funext fun ω ↦ le_antisymm ?_ (max_le ?_ (walkSum_le_walkMax X le_rfl ω))) ▸
      ih.sup (Finset.aemeasurable_fun_sum _ fun i _ ↦ hae i)
    · rw [walkMax_def]; refine Finset.sup'_le _ _ fun r hr ↦ ?_
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) with hlt | rfl
      · exact le_max_of_le_left (walkSum_le_walkMax X (Nat.lt_succ_iff.mp hlt) ω)
      · exact le_max_right _ _
    · rw [walkMax_def]; exact Finset.sup'_le _ _ fun r hr ↦
        walkSum_le_walkMax X (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) ω

/-- Prefix sum of the first `r` coordinates of a finite real vector `x : Fin m → ℝ`. -/
def finPrefSum {m : ℕ} (x : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin m with i.val < r, x i

/-- Definitional expansion of `finPrefSum`. -/
theorem finPrefSum_def {m : ℕ} (x : Fin m → ℝ) (r : ℕ) :
    finPrefSum x r = ∑ i : Fin m with i.val < r, x i := rfl

@[simp, grind =]
theorem finPrefSum_zero {m : ℕ} (x : Fin m → ℝ) :
    finPrefSum x 0 = 0 := by simp [finPrefSum]

@[simp, grind =]
theorem finPrefSum_self {m : ℕ} (x : Fin m → ℝ) :
    finPrefSum x m = ∑ i : Fin m, x i := by simp [finPrefSum]

/-- Measurability of `finPrefSum · r`. -/
theorem measurable_finPrefSum {m : ℕ} (r : ℕ) :
    Measurable (fun x : Fin m → ℝ ↦ finPrefSum x r) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _

/-- Evaluation of `finPrefSum` on a shifted block of `X` agrees with `walkSum`. -/
theorem finPrefSum_eq_walkSum {Ω : Type*} (X : ℕ → Ω → ℝ) (s m r : ℕ) (hr : r ≤ m) (ω : Ω) :
    finPrefSum (fun i : Fin m ↦ X (s + i.val) ω) r = walkSum (fun i ↦ X (s + i)) r ω :=
  Finset.sum_nbij (fun i ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Independence of disjoint contiguous finite blocks of an independent sequence. -/
theorem indepFun_fin_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hae : ∀ i, AEMeasurable (X i) P) (k m : ℕ) :
    IndepFun (fun ω (i : Fin k) ↦ X i.val ω) (fun ω (i : Fin m) ↦ X (k + i.val) ω) P :=
  (hind.indepFun_finset₀ (Finset.range k) (Finset.Ico k (k + m))
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega) hae).comp
    (Measurable.of_eval fun i : Fin k ↦
      measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range k))
    (Measurable.of_eval fun i : Fin m ↦
      measurable_pi_apply (⟨k + i.val, Finset.mem_Ico.mpr
        ⟨Nat.le_add_right k _, Nat.add_lt_add_left i.isLt k⟩⟩ : Finset.Ico k (k + m)))

/-- Stationarity of shifted finite blocks of an i.i.d. sequence. -/
theorem identDistrib_fin_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (k m : ℕ) :
    IdentDistrib (fun ω (i : Fin m) ↦ X (k + i.val) ω) (fun ω (i : Fin m) ↦ X i.val ω) P P :=
  IdentDistrib.pi (fun i ↦ (hident (k + i.val)).trans (hident i.val).symm)
    (hind.precomp (g := fun i : Fin m ↦ k + i.val) fun _ _ h ↦ Fin.ext (by dsimp at h; omega))
    (hind.precomp (g := fun i : Fin m ↦ i.val) fun _ _ h ↦ Fin.ext h)

private lemma lintegral_restrict_map_finSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hae : ∀ i, AEMeasurable (X i) P) {m : ℕ} {A : Set (Fin m → ℝ)}
    (hA : MeasurableSet A) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂((P.restrict ((fun ω (i : Fin m) ↦ X i.val ω) ⁻¹' A)).map (walkSum X m)) =
      ∫⁻ u in A, g (∑ i, u i) ∂(P.map fun ω (i : Fin m) ↦ X i.val ω) := by
  let U : Ω → Fin m → ℝ := fun ω i ↦ X i.val ω
  have hU_ae : AEMeasurable U P := AEMeasurable.of_eval fun i ↦ hae i.val
  have hms : Measurable (fun u : Fin m → ℝ ↦ ∑ i, u i) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have hsum : walkSum X m = (fun u : Fin m → ℝ ↦ ∑ i, u i) ∘ U := by
    ext ω; exact (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) m).symm
  let Ψ : (Fin m → ℝ) → ℝ≥0∞ := A.indicator fun u ↦ g (∑ i, u i)
  have hΨ_m : Measurable Ψ := (hg.comp hms).indicator hA
  rw [lintegral_map' hg.aemeasurable (by rw [hsum]; exact hms.comp_aemeasurable hU_ae.restrict),
    ← lintegral_indicator₀ (hU_ae.nullMeasurableSet_preimage hA)]
  have hrew : (fun ω ↦ (U ⁻¹' A).indicator (fun ω ↦ g (walkSum X m ω)) ω) = fun ω ↦ Ψ (U ω) := by
    ext ω; dsimp only [Ψ]; by_cases h : ω ∈ U ⁻¹' A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show U ω ∈ A from h), hsum]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show U ω ∉ A from h)]
  rw [hrew, ← lintegral_map' hΨ_m.aemeasurable hU_ae, lintegral_indicator hA]

private lemma restrict_map_walkSum_conv_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {k m : ℕ} {A : Set (Fin k → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (P.restrict ({ω | (fun i : Fin k ↦ X i.val ω) ∈ A} ∩
        {ω | (fun i : Fin m ↦ X (k + i.val) ω) ∈ B})).map (walkSum X (k + m)) =
      ((P.restrict {ω | (fun i : Fin k ↦ X i.val ω) ∈ A}).map (walkSum X k)) ∗
      ((P.restrict {ω | (fun i : Fin m ↦ X i.val ω) ∈ B}).map (walkSum X m)) := by
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  let U : Ω → Fin k → ℝ := fun ω i ↦ X i.val ω
  let V : Ω → Fin m → ℝ := fun ω i ↦ X (k + i.val) ω
  let V₀ : Ω → Fin m → ℝ := fun ω i ↦ X i.val ω
  have hU_ae : AEMeasurable U P := AEMeasurable.of_eval fun i ↦ hae i.val
  have hV_ae : AEMeasurable V P := AEMeasurable.of_eval fun i ↦ hae (k + i.val)
  have hV₀_ae : AEMeasurable V₀ P := AEMeasurable.of_eval fun i ↦ hae i.val
  have hindUV : IndepFun U V P := indepFun_fin_blocks hind hae k m
  have hV_id : IdentDistrib V V₀ P P := identDistrib_fin_shift hind hident k m
  have hsum_km : walkSum X (k + m) =
      (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ (∑ i, p.1 i) + (∑ i, p.2 i)) ∘
        (fun ω ↦ (U ω, V ω)) := by
    ext ω; rw [walkSum_add, walkSum_def, walkSum_def]
    exact congrArg₂ (· + ·) (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) k).symm
      (Fin.sum_univ_eq_sum_range (fun i ↦ X (k + i) ω) m).symm
  have hms_k : Measurable (fun x : Fin k → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have hms_m : Measurable (fun x : Fin m → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have hms_km : Measurable (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ (∑ i, p.1 i) + (∑ i, p.2 i)) :=
    (hms_k.comp measurable_fst).add (hms_m.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_ae).mpr inferInstance
  have : IsProbabilityMeasure (P.map V₀) :=
    (Measure.isProbabilityMeasure_map_iff hV₀_ae).mpr inferInstance
  have hlhs : ∫⁻ z, f z ∂((P.restrict (U ⁻¹' A ∩ V ⁻¹' B)).map (walkSum X (k + m))) =
      ∫⁻ p in A ×ˢ B, f ((∑ i, p.1 i) + (∑ i, p.2 i)) ∂((P.map U).prod (P.map V₀)) := by
    rw [lintegral_map' hf.aemeasurable (by
          rw [hsum_km]; exact hms_km.comp_aemeasurable ((hU_ae.prodMk hV_ae).restrict)),
      ← lintegral_indicator₀ ((hU_ae.nullMeasurableSet_preimage hA).inter
        (hV_ae.nullMeasurableSet_preimage hB))]
    let Φ : (Fin k → ℝ) × (Fin m → ℝ) → ℝ≥0∞ :=
      (A ×ˢ B).indicator fun p ↦ f ((∑ i, p.1 i) + (∑ i, p.2 i))
    have hΦ_m : Measurable Φ := (hf.comp hms_km).indicator (hA.prod hB)
    have h2 : (fun ω ↦ (U ⁻¹' A ∩ V ⁻¹' B).indicator (fun ω ↦ f (walkSum X (k + m) ω)) ω) =
        fun ω ↦ Φ (U ω, V ω) := by
      ext ω; dsimp only [Φ]; by_cases h : ω ∈ U ⁻¹' A ∩ V ⁻¹' B
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem (show (U ω, V ω) ∈ A ×ˢ B from h), hsum_km]
        rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (U ω, V ω) ∉ A ×ˢ B from h)]
    rw [h2, ← lintegral_map' hΦ_m.aemeasurable (hU_ae.prodMk hV_ae),
      hindUV.map_prod_eq_prod_map_map hU_ae hV_ae, hV_id.map_eq, lintegral_indicator (hA.prod hB)]
  have hrhs : ∫⁻ z, f z ∂(((P.restrict (U ⁻¹' A)).map (walkSum X k)) ∗
        ((P.restrict (V₀ ⁻¹' B)).map (walkSum X m))) =
      ∫⁻ p in A ×ˢ B, f ((∑ i, p.1 i) + (∑ i, p.2 i)) ∂((P.map U).prod (P.map V₀)) := by
    rw [Measure.lintegral_conv hf]
    simp_rw [show ∀ x : ℝ, ∫⁻ y, f (x + y) ∂((P.restrict (V₀ ⁻¹' B)).map (walkSum X m)) =
        ∫⁻ v in B, f (x + ∑ i, v i) ∂(P.map V₀) from fun x ↦
      lintegral_restrict_map_finSum hae hB (hf.comp (measurable_const_add x))]
    have hmeas_outer : Measurable (fun x : ℝ ↦ ∫⁻ v in B, f (x + ∑ i, v i) ∂(P.map V₀)) :=
      (hf.comp (measurable_fst.add (hms_m.comp measurable_snd))).lintegral_prod_right'
    rw [lintegral_restrict_map_finSum (X := X) (A := A) hae hA hmeas_outer,
      ← lintegral_indicator hA, ← lintegral_indicator (hA.prod hB),
      lintegral_prod (f := (A ×ˢ B).indicator fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦
        f ((∑ i, p.1 i) + ∑ i, p.2 i)) ((hf.comp hms_km).indicator (hA.prod hB)).aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu, ← lintegral_indicator hB]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ B
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mk_mem_prod hu hv)]
      · rw [Set.indicator_of_notMem hv,
          Set.indicator_of_notMem (show (u, v) ∉ A ×ˢ B from fun h ↦ hv h.2)]
    · rw [Set.indicator_of_notMem hu]
      exact ((lintegral_eq_zero_iff
        (((hf.comp hms_km).indicator (hA.prod hB)).comp measurable_prodMk_left)).mpr
        (ae_of_all _ fun v ↦
          Set.indicator_of_notMem (show (u, v) ∉ A ×ˢ B from fun h ↦ hu h.1) _)).symm
  exact hlhs.trans hrhs.symm

/-- Given any unique path-splitting decomposition into positive/negative measurable block events
`(Apos, Aneg)` whose endpoints lie in a Borel additive-semigroup partition `(Ipos, Ineg)` of `ℝ`,
the pushed-forward restricted laws of `walkSum X n` equal both
`spitzerMeasure (P.map (X 0)) Ipos n` and `spitzerMeasure (P.map (X 0)) Ineg n`. -/
theorem spitzer_block_measure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    {Ipos Ineg : Set ℝ} (hpos_m : MeasurableSet Ipos) (hneg_m : MeasurableSet Ineg)
    (hdisj : Disjoint Ipos Ineg) (huniv : Ipos ∪ Ineg = Set.univ)
    (hpos_add : ∀ x ∈ Ipos, ∀ y ∈ Ipos, x + y ∈ Ipos)
    (hneg_add : ∀ x ∈ Ineg, ∀ y ∈ Ineg, x + y ∈ Ineg)
    (Apos : ∀ k, Set (Fin k → ℝ)) (Aneg : ∀ m, Set (Fin m → ℝ))
    (hApos_m : ∀ k, MeasurableSet (Apos k)) (hAneg_m : ∀ m, MeasurableSet (Aneg m))
    (hApos0 : Apos 0 = Set.univ) (hAneg0 : Aneg 0 = Set.univ)
    (hApos_supp : ∀ k, 1 ≤ k → ∀ x ∈ Apos k, ∑ i, x i ∈ Ipos)
    (hAneg_supp : ∀ m, 1 ≤ m → ∀ x ∈ Aneg m, ∑ i, x i ∈ Ineg)
    (hpart : ∀ n ω, ∃! k, k ∈ Finset.range (n + 1) ∧
      (fun i : Fin k ↦ X i.val ω) ∈ Apos k ∧
          (fun i : Fin (n - k) ↦ X (k + i.val) ω) ∈ Aneg (n - k)) :
    ∀ n,
      (P.restrict {ω | (fun i : Fin n ↦ X i.val ω) ∈ Apos n}).map (walkSum X n) =
        spitzerMeasure (P.map (X 0)) Ipos n ∧
      (P.restrict {ω | (fun i : Fin n ↦ X i.val ω) ∈ Aneg n}).map (walkSum X n) =
        spitzerMeasure (P.map (X 0)) Ineg n := by
  let μ : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have haeS : ∀ k, AEMeasurable (walkSum X k) P := fun k ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hae i
  let Epos (k : ℕ) : Set Ω := {ω | (fun i : Fin k ↦ X i.val ω) ∈ Apos k}
  let Eneg (m : ℕ) : Set Ω := {ω | (fun i : Fin m ↦ X i.val ω) ∈ Aneg m}
  let Bpos (k : ℕ) : Measure ℝ := (P.restrict (Epos k)).map (walkSum X k)
  let Bneg (m : ℕ) : Measure ℝ := (P.restrict (Eneg m)).map (walkSum X m)
  have hB0 : Bpos 0 = Measure.dirac 0 ∧ Bneg 0 = Measure.dirac 0 := by
    have hE0p : Epos 0 = Set.univ := by ext ω; simp [Epos, hApos0]
    have hE0n : Eneg 0 = Set.univ := by ext ω; simp [Eneg, hAneg0]
    have hS0 : walkSum X 0 = fun _ ↦ (0 : ℝ) := by ext; simp
    simp [Bpos, Bneg, hE0p, hE0n, hS0]
  have hsupp_gen : ∀ {I : Set ℝ}, MeasurableSet I → ∀ (A : ∀ k, Set (Fin k → ℝ)),
      (∀ k, MeasurableSet (A k)) → (∀ k, 1 ≤ k → ∀ x ∈ A k, ∑ i, x i ∈ I) →
      ∀ k, 1 ≤ k → ((P.restrict {ω | (fun i : Fin k ↦ X i.val ω) ∈ A k}).map (walkSum X k)) Iᶜ =
          0 :=
    fun {I} hI A hAm hAs k hk ↦ by
      have hnull : NullMeasurableSet {ω | (fun i : Fin k ↦ X i.val ω) ∈ A k} P :=
        (AEMeasurable.of_eval fun i : Fin k ↦ hae i.val).nullMeasurableSet_preimage (hAm k)
      rw [Measure.map_apply_of_aemeasurable (haeS k).restrict hI.compl,
        Measure.restrict_apply₀' hnull]
      refine measure_mono_null (fun ω hω ↦ ?_) measure_empty
      exfalso
      have hmem : ∑ i : Fin k, X i.val ω ∈ I := hAs k hk _ hω.2
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) k] at hmem
      exact hω.1 hmem
  have hB_conv : ∀ n,
      ∑ k ∈ Finset.range (n + 1), Bpos k ∗ Bneg (n - k) = μ.convolutionPower n := by
    intro n
    let D (k : ℕ) : Set Ω := Epos k ∩ {ω | (fun i : Fin (n - k) ↦ X (k + i.val) ω) ∈ Aneg (n - k)}
    have hD_null : ∀ k, NullMeasurableSet (D k) P := fun k ↦
      ((AEMeasurable.of_eval fun i : Fin k ↦ hae i.val).nullMeasurableSet_preimage
        (hApos_m k)).inter
        ((AEMeasurable.of_eval fun i : Fin (n - k) ↦ hae (k + i.val)).nullMeasurableSet_preimage
          (hAneg_m (n - k)))
    have hD_fact : ∀ k ∈ Finset.range (n + 1),
        (P.restrict (D k)).map (walkSum X n) = Bpos k ∗ Bneg (n - k) := fun k hk ↦ by
      have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simpa only [hkn] using
        restrict_map_walkSum_conv_factor hind hident (hApos_m k) (hAneg_m (n - k))
    rw [← Finset.sum_congr rfl hD_fact, ← (walkSum_hasLaw_convolutionPower hind hident n).map_eq]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_finset_sum_measure]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫⁻ z, f z ∂((P.restrict (D k)).map (walkSum X n)) =
          ∫⁻ ω, (D k).indicator (fun ω ↦ f (walkSum X n ω)) ω ∂P := fun k _ ↦ by
      rw [lintegral_map' hf.aemeasurable (haeS n).restrict, lintegral_indicator₀ (hD_null k)]
    rw [Finset.sum_congr rfl hterm,
      ← lintegral_finset_sum_ae (f := fun k ω ↦ (D k).indicator (fun ω ↦ f (walkSum X n ω)) ω) _
        (fun k _ ↦ (hf.comp_aemeasurable (haeS n)).indicator₀ (hD_null k)),
      lintegral_map' hf.aemeasurable (haeS n)]
    refine lintegral_congr fun ω ↦ ?_
    obtain ⟨k₀, ⟨hk₀_mem, hk₀_p, hk₀_n⟩, hk₀_uniq⟩ := hpart n ω
    rw [Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem (show ω ∈ D k₀ from ⟨hk₀_p, hk₀_n⟩) _
    · intro k hk hne
      exact Set.indicator_of_notMem
        (show ω ∉ D k from fun h ↦ hne (hk₀_uniq k ⟨hk, h.1, h.2⟩)) _
    · exact fun hnot ↦ absurd hk₀_mem hnot
  exact spitzerMeasure_unique μ hpos_m hneg_m hdisj huniv hpos_add hneg_add
    Bpos Bneg hB0 (hsupp_gen hpos_m Apos hApos_m hApos_supp)
    (hsupp_gen hneg_m Aneg hAneg_m hAneg_supp) hB_conv

/-- Summability of `((n + 1) : ℝ) * r ^ n` for `0 ≤ r < 1`. -/
theorem summable_nat_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) := by
  have hg : Summable (fun n : ℕ ↦ ‖r ^ n‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg hr0 _)] using summable_geometric_of_lt_one hr0 hr1
  refine (summable_norm_sum_mul_range_of_summable_norm hg hg).congr fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.range (n + 1), r ^ k * r ^ (n - k) = ((n + 1 : ℕ) : ℝ) * r ^ n := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, Real.norm_of_nonneg (by positivity)]

/-- Exponential generating-function identity for any bounded sequences `q, p : ℕ → ℝ` satisfying
`q 0 = 1` and `n * q n = ∑ k ∈ Icc 1 n, p k * q (n - k)` for `n ≥ 1`. -/
theorem tsum_pow_mul_eq_exp_of_rec {q p : ℕ → ℝ} (hq0 : q 0 = 1)
    (hq_bd : ∀ n, |q n| ≤ 1) (hp_bd : ∀ k, |p k| ≤ 1)
    (hrec : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * q n = ∑ k ∈ Finset.Icc 1 n, p k * q (n - k))
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, s ^ n * q n =
      Real.exp (∑' k : ℕ, s ^ (k + 1) / (k + 1 : ℝ) * p (k + 1)) := by
  have habs_s : |s| < 1 := abs_lt.mpr hs
  let r : ℝ := (|s| + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hs_mem : s ∈ Set.Ioo (-r) r := by rw [Set.mem_Ioo, ← abs_lt]; dsimp [r]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  let Q (z : ℝ) : ℝ := ∑' n : ℕ, z ^ n * q n
  let Q' (z : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * z ^ n * q (n + 1)
  let L (z : ℝ) : ℝ := ∑' k : ℕ, z ^ (k + 1) / (k + 1 : ℝ) * p (k + 1)
  let L' (z : ℝ) : ℝ := ∑' k : ℕ, z ^ k * p (k + 1)
  have hu_sum : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]; simpa using summable_nat_succ_mul_pow hr_pos.le hr_lt1
  have hQ_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt Q (Q' z) z := fun z hz ↦ by
    have hbd : ∀ (n : ℕ) y, y ∈ Set.Ioo (-r) r →
        ‖(n : ℝ) * y ^ (n - 1) * q n‖ ≤ (n : ℝ) * r ^ (n - 1) := fun n y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      calc (n : ℝ) * |y| ^ (n - 1) * |q n| ≤ (n : ℝ) * r ^ (n - 1) * 1 := by gcongr; exact hq_bd n
        _ = (n : ℝ) * r ^ (n - 1) := mul_one _
    have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected
      (fun n y _ ↦ (hasDerivAt_pow n y).mul_const (q n)) hbd h0_mem
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        have hn0 : n ≠ 0 := by simpa using hn
        simp [zero_pow hn0]) hz
    convert htsum using 1
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hbd n z hz).tsum_eq_zero_add]; simp [Q']
  have hL_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt L (L' z) z := fun z hz ↦
    hasDerivAt_tsum_of_isPreconnected (u := fun k : ℕ ↦ r ^ k)
      (g := fun k y ↦ y ^ (k + 1) / (k + 1 : ℝ) * p (k + 1))
      (g' := fun k y ↦ y ^ k * p (k + 1))
      (summable_geometric_of_lt_one hr_pos.le hr_lt1)
      isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
      (fun k y _ ↦ by
        have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        convert (((hasDerivAt_pow (k + 1) y).div_const ((k : ℝ) + 1)).mul_const (p (k + 1)))
          using 1
        push_cast; field_simp [hk_ne])
      (fun k y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hyr : |y| ≤ r := (abs_lt.mpr hy).le
        calc |y| ^ k * |p (k + 1)| ≤ r ^ k * 1 := by gcongr; exact hp_bd (k + 1)
          _ = r ^ k := mul_one _) h0_mem (by simp [summable_zero]) hz
  have hode : ∀ z ∈ Set.Ioo (-r) r, L' z * Q z = Q' z := fun z hz ↦ by
    have hzr : |z| < 1 := (abs_lt.mpr hz).trans hr_lt1
    have hsum_L' : Summable (fun k ↦ ‖z ^ k * p (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc |z| ^ k * |p (k + 1)| ≤ |z| ^ k * 1 := by gcongr; exact hp_bd (k + 1)
          _ = |z| ^ k := mul_one _) (summable_geometric_of_lt_one (abs_nonneg z) hzr)
    have hsum_Q : Summable (fun n ↦ ‖z ^ n * q n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc |z| ^ n * |q n| ≤ |z| ^ n * 1 := by gcongr; exact hq_bd n
          _ = |z| ^ n := mul_one _) (summable_geometric_of_lt_one (abs_nonneg z) hzr)
    dsimp only [L', Q, Q']
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_L' hsum_Q]
    refine tsum_congr fun n ↦ ?_
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), z ^ j * p (j + 1) * (z ^ (n - j) * q (n - j)) =
        z ^ n * ∑ k ∈ Finset.Icc 1 (n + 1), p k * q (n + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun j ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by dsimp; have := Finset.mem_Icc.mp hk; omega⟩)
        (fun j hj ↦ by
          have hpow : z ^ j * z ^ (n - j) = z ^ n := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          simp only [Nat.succ_sub_succ_eq_sub]; rw [← hpow]; ring)
    rw [hsum_eq, ← hrec (n + 1) (Nat.succ_pos n)]; ring
  let F (z : ℝ) : ℝ := Real.exp (-L z) * Q z
  have hF_deriv : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt F 0 z := fun z hz ↦ by
    convert ((hL_deriv z hz).neg.exp).mul (hQ_deriv z hz) using 1
    rw [← hode z hz]; ring
  have hF_const : F s = F 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hF_deriv z hz).deriv) hs_mem h0_mem
  have hF0 : F 0 = 1 := by
    have hL0 : L 0 = 0 := by simp [L]
    have hQ0 : Q 0 = 1 := by
      dsimp only [Q]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn]), pow_zero, one_mul, hq0]
    simp [F, hL0, hQ0]
  have hFs : Real.exp (-L s) * Q s = 1 := hF_const.trans hF0
  calc Q s = Real.exp (L s) * (Real.exp (-L s) * Q s) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (L s) := by rw [hFs, mul_one]

end BlockFactorization

end ProbabilityTheory
