module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Statistics.Resampling.BootstrapCLTExt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Conditional Bootstrap CLTs and Bootstrap Confidence Interval Coverage

Asymptotic resampling theory on `ProbabilityTheory.bootstrapSampleLaw`, `IsLindebergArray`,
`kolmogorovCdfDist`, and `genInvCdf`: (1) triangular-array and Bickel–Freedman almost-sure,
in-probability, and Studentized conditional bootstrap CLTs factored onto
`PaperLib.Statistics.Resampling.BootstrapCLTExt`; (2) Gaussian $C^1$ stochastic delta method
corollaries; (3) marginal coverage of pivotal, basic (Hall), and percentile bootstrap confidence
intervals; and (4) empirical Lindeberg sharpness witness.

## References

* Michael Pearce, Elena A. Erosheva, *On the validity of bootstrap uncertainty estimates in the
  Mallows-Binomial model*, arXiv:2206.12365 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Triangular-Array and Bickel–Freedman Conditional Bootstrap CLTs -/

section BickelFreedman

private lemma sum_sub_mean_sq_eq_sub_shift {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (μ : ℝ) : ∑ k : κ, (x k - ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, x l) ^ 2 =
      (∑ k : κ, (x k - μ) ^ 2) -
        (Fintype.card κ : ℝ) * (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, x l - μ) ^ 2 := by
  let xbar : ℝ := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ l : κ, x l
  have hκne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ k : κ, (x k - μ) = (Fintype.card κ : ℝ) * (xbar - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [xbar]; field_simp [hκne]
  rw [Finset.sum_congr rfl fun k _ ↦ show (x k - xbar) ^ 2 = (x k - μ) ^ 2 -
      2 * (xbar - μ) * (x k - μ) + (xbar - μ) ^ 2 by dsimp [xbar]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; dsimp [xbar]; ring

private lemma bootstrapArray_memLp_coord {r : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ) (n : ℕ) {j : ℕ} (hj : j < r n + 1) :
    MemLp (fun y : Fin (r n + 1) → ℝ ↦ (√((r n : ℝ) + 1))⁻¹ *
      (y ⟨j, hj⟩ - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, x n k))
      2 (bootstrapSampleLaw (Fin (r n + 1)) (x n)) := by
  let μx : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ)
  have hid : MemLp (id : ℝ → ℝ) 2 μx := by
    rw [memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable]; dsimp only [μx]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
    exact fun k _ ↦ (integrable_dirac' (measurable_id.norm.pow_const 2).stronglyMeasurable
      (by simp)).smul_measure (by simp)
  have hcoord : MemLp (fun y : Fin (r n + 1) → ℝ ↦ y ⟨j, hj⟩) 2
      (bootstrapSampleLaw (Fin (r n + 1)) (x n)) := by
    rw [bootstrapSampleLaw_eq_pi]
    exact hid.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (r n + 1) ↦ μx) ⟨j, hj⟩)
  exact (hcoord.sub (memLp_const _)).const_mul _

private lemma bootstrapArray_iIndepFun {r : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ) (n : ℕ) :
    iIndepFun ((Finset.range (r n + 1)).restrict fun j (y : Fin (r n + 1) → ℝ) ↦
      if h : j < r n + 1 then (√((r n : ℝ) + 1))⁻¹ *
        (y ⟨j, h⟩ - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, x n k) else 0)
      (bootstrapSampleLaw (Fin (r n + 1)) (x n)) := by
  let xbar : ℝ := ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, x n k
  let μx : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ)
  let f : ℝ → ℝ := fun z ↦ (√((r n : ℝ) + 1))⁻¹ * (z - xbar)
  have hpi : iIndepFun (fun i (y : Fin (r n + 1) → ℝ) ↦ f (y i))
      (bootstrapSampleLaw (Fin (r n + 1)) (x n)) := by
    rw [bootstrapSampleLaw_eq_pi]
    exact iIndepFun_pi (μ := fun _ : Fin (r n + 1) ↦ μx) (X := fun _ z ↦ f z)
      (fun _ ↦ ((measurable_id.sub_const xbar).const_mul _).aemeasurable)
  let emb : Finset.range (r n + 1) → Fin (r n + 1) :=
      fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
  have hpre := hpi.precomp (g := emb) fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  rwa [show (Finset.range (r n + 1)).restrict (fun j (y : Fin (r n + 1) → ℝ) ↦
      if h : j < r n + 1 then (√((r n : ℝ) + 1))⁻¹ * (y ⟨j, h⟩ - xbar) else 0) =
      fun j (y : Fin (r n + 1) → ℝ) ↦ f (y (emb j)) from by
    funext j y; change (if h : j.val < r n + 1 then _ else 0) = _
    split_ifs with h <;> [rfl; exact absurd (Finset.mem_range.mp j.property) h]]

private lemma bootstrapArray_integral_eval_eq {r : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ) (n : ℕ) {j : ℕ} (hj : j < r n + 1)
    {φ : ℝ → ℝ} (hφ : StronglyMeasurable φ) :
    ∫ y : Fin (r n + 1) → ℝ, φ (y ⟨j, hj⟩) ∂bootstrapSampleLaw (Fin (r n + 1)) (x n) =
      ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, φ (x n k) := by
  let μx : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ)
  have hmp := measurePreserving_eval (fun _ : Fin (r n + 1) ↦ μx) ⟨j, hj⟩
  rw [bootstrapSampleLaw_eq_pi, ← integral_map hmp.measurable.aemeasurable hφ.aestronglyMeasurable,
    hmp.map_eq, TauCeti.Probability.integral_empiricalMeasureOfFintype hφ, smul_eq_mul]

private lemma bootstrapArray_setIntegral_sq_coord {r : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ) (n : ℕ) {j : ℕ} (hj : j < r n + 1) (ε : ℝ) :
    let xbar : ℝ := ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, x n k
    let f : ℝ → ℝ := fun z ↦ (√((r n : ℝ) + 1))⁻¹ * (z - xbar)
    ∫ y in {y : Fin (r n + 1) → ℝ | ε < |f (y ⟨j, hj⟩)|}, f (y ⟨j, hj⟩) ^ 2
        ∂bootstrapSampleLaw (Fin (r n + 1)) (x n) = ((r n : ℝ) + 1)⁻¹ *
      (((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
        if ε * √((r n : ℝ) + 1) < |x n k - xbar| then (x n k - xbar) ^ 2 else 0) := by
  intro xbar f; have hr_pos : (0 : ℝ) < (r n : ℝ) + 1 := by positivity
  have hsqrt_pos := Real.sqrt_pos.mpr hr_pos; have hf_cont : Continuous f := by fun_prop
  let A : Set ℝ := {z : ℝ | ε < |f z|}; have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (continuous_abs.comp hf_cont)).measurableSet
  have hsm : StronglyMeasurable (A.indicator fun z : ℝ ↦ f z ^ 2) :=
    ((((measurable_id.sub_const xbar).const_mul _).pow_const 2).indicator hA).stronglyMeasurable
  rw [show {y : Fin (r n + 1) → ℝ | ε < |f (y ⟨j, hj⟩)|} =
      (fun y : Fin (r n + 1) → ℝ ↦ y ⟨j, hj⟩) ⁻¹' A from rfl,
    ← integral_indicator (hA.preimage (measurable_pi_apply (⟨j, hj⟩ : Fin (r n + 1)))),
    show ((fun y : Fin (r n + 1) → ℝ ↦ y ⟨j, hj⟩) ⁻¹' A).indicator (fun y ↦ f (y ⟨j, hj⟩) ^ 2) =
      fun y ↦ A.indicator (fun z : ℝ ↦ f z ^ 2) (y ⟨j, hj⟩) from rfl,
    bootstrapArray_integral_eval_eq x n hj hsm]
  rw [show ∑ k : κ n, A.indicator (fun z : ℝ ↦ f z ^ 2) (x n k) = ((r n : ℝ) + 1)⁻¹ *
      ∑ k : κ n, if ε * √((r n : ℝ) + 1) < |x n k - xbar| then (x n k - xbar) ^ 2 else 0 from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : x n k ∈ A ↔ ε * √((r n : ℝ) + 1) < |x n k - xbar| := by
      simp only [A, Set.mem_ofPred_eq, f]
      rw [← div_eq_inv_mul, abs_div, abs_of_pos hsqrt_pos, lt_div_iff₀ hsqrt_pos]
    rw [Set.indicator_apply]; simp only [hiff]; split_ifs
    · dsimp [f]; rw [mul_pow, inv_pow, Real.sq_sqrt hr_pos.le]
    · simp]; ring

private lemma bootstrapArray_sum_eq {r : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (x : (n : ℕ) → κ n → ℝ) (n : ℕ) (y : Fin (r n + 1) → ℝ) :
    let xbar : ℝ := ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, x n k
    let X : ℕ → (Fin (r n + 1) → ℝ) → ℝ := fun j y ↦
      if h : j < r n + 1 then (√((r n : ℝ) + 1))⁻¹ * (y ⟨j, h⟩ - xbar) else 0
    ∑ j ∈ Finset.range (r n + 1), X j y =
      √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i - xbar) := by
  intro xbar X; have hr_pos : (0 : ℝ) < (r n : ℝ) + 1 := by positivity
  rw [show ∑ j ∈ Finset.range (r n + 1), X j y =
      ∑ i : Fin (r n + 1), (√((r n : ℝ) + 1))⁻¹ * (y i - xbar) from by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j y) (r n + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [X]
    split_ifs with h <;> [rfl; exact absurd i.isLt h],
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, mul_sub]
  field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne']; rw [Real.sq_sqrt hr_pos.le]

/-- Under the empirical Lindeberg condition on finite samples `x n : κ n → ℝ` with resample sizes
`r n + 1`, `X n j y = (√(r n + 1))⁻¹ * (y j - x̄_n)` (`j < r n + 1`) satisfies `IsLindebergArray`.
-/
theorem isLindebergArray_bootstrapSampleMean {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ) (r : ℕ → ℕ)
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
      if ε * √((r n : ℝ) + 1) < |x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l|
        then (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2 else 0)
      atTop (𝓝 0)) :
    IsLindebergArray (fun n j (y : Fin (r n + 1) → ℝ) ↦ if h : j < r n + 1 then
      (√((r n : ℝ) + 1))⁻¹ * (y ⟨j, h⟩ - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l)
      else 0) (fun n ↦ r n + 1) (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (x n)) := by
  rw [isLindebergArray_iff]
  refine ⟨fun n j hj ↦ by simpa only [hj, ↓reduceDIte] using bootstrapArray_memLp_coord x n hj,
    fun ε hε ↦ (hlind ε hε).congr fun n ↦ ?_⟩; symm
  rw [Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp only [hj', ↓reduceDIte]
      exact bootstrapArray_setIntegral_sq_coord x n hj' ε, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Deterministic bootstrap triangular-array CLT (`ProbabilityMeasure` weak convergence)**. -/
theorem tendsto_probabilityMeasure_bootstrapSampleLaw_sampleMean_of_lindeberg
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ)
    (r : ℕ → ℕ) {v : ℝ≥0} (hvar : Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ *
      ∑ k : κ n, (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2)
      atTop (𝓝 (v : ℝ))) (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
        ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, if ε * √((r n : ℝ) + 1) <
            |x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l|
          then (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2 else 0)
      atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨(bootstrapSampleLaw (Fin (r n + 1))
      (x n)).map (fun y : Fin (r n + 1) → ℝ ↦ √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ *
        ∑ i : Fin (r n + 1), y i - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l)),
        isProbabilityMeasure_bootstrapLaw_of_measurable (by fun_prop) (x n)⟩)
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  have hmean : ∀ n, ∀ j < r n + 1, ∫ y : Fin (r n + 1) → ℝ,
      (if h : j < r n + 1 then (√((r n : ℝ) + 1))⁻¹ *
        (y ⟨j, h⟩ - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) else 0)
        ∂bootstrapSampleLaw (Fin (r n + 1)) (x n) = 0 := fun n j hj ↦ by
    simp only [hj, ↓reduceDIte]; let xbar : ℝ := ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l
    rw [bootstrapArray_integral_eval_eq x n hj (φ := fun z ↦ (√((r n : ℝ) + 1))⁻¹ * (z - xbar))
        (by fun_prop : Continuous _).stronglyMeasurable, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [xbar]
    field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (κ n) : ℝ) ≠ 0)]; ring
  have hvar' : Tendsto (fun n ↦ ∑ j ∈ Finset.range (r n + 1), ∫ y : Fin (r n + 1) → ℝ,
      (if h : j < r n + 1 then (√((r n : ℝ) + 1))⁻¹ *
        (y ⟨j, h⟩ - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) else 0) ^ 2
        ∂bootstrapSampleLaw (Fin (r n + 1)) (x n)) atTop (𝓝 (v : ℝ)) := by
    refine hvar.congr fun n ↦ ?_; symm
    have hterm : ∀ j ∈ Finset.range (r n + 1), ∫ y : Fin (r n + 1) → ℝ,
        (if h : j < r n + 1 then (√((r n : ℝ) + 1))⁻¹ *
          (y ⟨j, h⟩ - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) else 0) ^ 2
          ∂bootstrapSampleLaw (Fin (r n + 1)) (x n) =
        ((r n : ℝ) + 1)⁻¹ * (((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
          (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2) := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp only [hj', ↓reduceDIte]
      let xbar : ℝ := ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l
      rw [bootstrapArray_integral_eval_eq x n hj'
        (φ := fun z ↦ ((√((r n : ℝ) + 1))⁻¹ * (z - xbar)) ^ 2)
        (by fun_prop : Continuous _).stronglyMeasurable]
      have hr_pos : (0 : ℝ) < (r n : ℝ) + 1 := by positivity
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt hr_pos.le, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simpa only [bootstrapArray_sum_eq x] using
    (isLindebergArray_bootstrapSampleMean x r hlind).tendsto_probabilityMeasure_map_sum
      (fun n ↦ bootstrapArray_iIndepFun (r := r) x n) hmean hvar'

/-- **Deterministic bootstrap triangular-array CLT (`TendstoInDistribution` form)**. -/
theorem tendstoInDistribution_bootstrapSampleLaw_sampleMean_of_lindeberg {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (x : (n : ℕ) → κ n → ℝ) (r : ℕ → ℕ) {Z : Ω' → ℝ} {v : ℝ≥0}
    (hvar : Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
      (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2) atTop (𝓝 (v : ℝ)))
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
      if ε * √((r n : ℝ) + 1) < |x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l|
        then (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2 else 0)
      atTop (𝓝 0)) (hZ : HasLaw Z (gaussianReal 0 v) P') : TendstoInDistribution
      (fun n (y : Fin (r n + 1) → ℝ) ↦ √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ *
        ∑ i : Fin (r n + 1), y i - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l))
      atTop Z (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (x n)) P' where
  forall_aemeasurable _ := (by fun_prop : Measurable _).aemeasurable
  aemeasurable_limit := hZ.aemeasurable
  tendsto := (ProbabilityMeasure.toMeasure_injective hZ.map_eq.symm :
      (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ) =
        (P'.map Z).toProbabilityMeasure) ▸
    tendsto_probabilityMeasure_bootstrapSampleLaw_sampleMean_of_lindeberg x r hvar hlind

private lemma tendsto_kolmogorovCdfDist_gaussianReal_of_tendstoInDistribution {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Z : (i : ι) → Ω i → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hZ : TendstoInDistribution Z l (id : ℝ → ℝ) P (gaussianReal 0 v)) :
    Tendsto (fun i ↦ kolmogorovCdfDist (cdf ((P i).map (Z i))) (cdf (gaussianReal 0 v)))
      l (𝓝 0) := by
  have : NullSingletonClass ((gaussianReal 0 v).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal hv
  simpa only [Measure.map_id] using (tendstoInDistribution_iff_tendsto_kolmogorovCdfDist
    hZ.forall_aemeasurable aemeasurable_id).mp hZ

/-- **Deterministic bootstrap triangular-array CLT (Kolmogorov distance form)** when `v ≠ 0`. -/
theorem tendsto_kolmogorovCdfDist_bootstrapSampleLaw_sampleMean_of_lindeberg
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] (x : (n : ℕ) → κ n → ℝ)
    (r : ℕ → ℕ) {v : ℝ≥0} (hv : v ≠ 0) (hvar : Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ *
      ∑ k : κ n, (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2)
      atTop (𝓝 (v : ℝ))) (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
        ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, if ε * √((r n : ℝ) + 1) <
            |x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l|
          then (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2
          else 0) atTop (𝓝 0)) : Tendsto (fun n ↦ kolmogorovCdfDist
      (cdf ((bootstrapSampleLaw (Fin (r n + 1)) (x n)).map (fun y : Fin (r n + 1) → ℝ ↦
        √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i -
          ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l))))
      (cdf (gaussianReal 0 v))) atTop (𝓝 0) :=
  tendsto_kolmogorovCdfDist_gaussianReal_of_tendstoInDistribution hv
    (tendstoInDistribution_bootstrapSampleLaw_sampleMean_of_lindeberg x r hvar hlind
      (HasLaw.id (μ := gaussianReal 0 v)))

/-- **Truncated-moment empirical Lindeberg criterion**. -/
theorem empiricalLindeberg_tendsto_zero_of_truncated {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (x : (n : ℕ) → κ n → ℝ) (r : ℕ → ℕ) {μ : ℝ} {L : ℕ → ℝ}
    (hxbar : Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) atTop (𝓝 μ))
    (hr : Tendsto r atTop atTop) (htrunc : ∀ M : ℕ, Tendsto (fun n ↦
      ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
        if (M : ℝ) < |x n k - μ| then (x n k - μ) ^ 2 else 0) atTop (𝓝 (L M)))
    (hL : Tendsto L atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n, if ε * √((r n : ℝ) + 1) <
          |x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l|
        then (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2 else 0)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM_lt, hM_pos⟩ := (((tendsto_order.mp (by simpa using hL.const_mul 4 :
    Tendsto (fun M ↦ 4 * L M) atTop (𝓝 0))).2 (η / 2) (half_pos hη)).and
      (eventually_ge_atTop 1)).exists
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  have hsqrt_top : Tendsto (fun n ↦ ε * √((r n : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hr).atTop_add tendsto_const_nhds))
  filter_upwards [(Metric.tendsto_nhds.mp hxbar) 1 zero_lt_one,
    hsqrt_top.eventually (eventually_ge_atTop (2 * (M : ℝ))),
    (tendsto_order.mp (htrunc M)).2 (L M + η / 8) (by linarith)] with n hxn hrtail htr
  let xbar : ℝ := ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l
  have hxbar_le : |xbar - μ| ≤ 1 := by simpa only [Real.dist_eq] using hxn.le
  have hterm_le (k : κ n) : (if ε * √((r n : ℝ) + 1) < |x n k - xbar| then (x n k - xbar) ^ 2
      else 0) ≤ 4 * (if (M : ℝ) < |x n k - μ| then (x n k - μ) ^ 2 else 0) := by
    by_cases hk : ε * √((r n : ℝ) + 1) < |x n k - xbar|
    · have hk2M := hrtail.trans_lt hk
      have htri : |x n k - xbar| ≤ |x n k - μ| + |xbar - μ| := by
        simpa [sub_add_sub_cancel, abs_sub_comm μ xbar] using abs_add_le (x n k - μ) (μ - xbar)
      have hM_lt_k : (M : ℝ) < |x n k - μ| := by linarith
      simpa only [hk, ↓reduceIte, hM_lt_k] using (by
        simpa [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀
          (abs_nonneg _) (by linarith : |x n k - xbar| ≤ 2 * |x n k - μ|) 2 :
          (x n k - xbar) ^ 2 ≤ 4 * (x n k - μ) ^ 2)
    · simp only [hk, ↓reduceIte]; split_ifs <;> positivity
  have havg_nonneg : 0 ≤ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
      if ε * √((r n : ℝ) + 1) < |x n k - xbar| then (x n k - xbar) ^ 2 else 0 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity)
  have havg_le : ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
      (if ε * √((r n : ℝ) + 1) < |x n k - xbar| then (x n k - xbar) ^ 2 else 0) ≤
      4 * (((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
        if (M : ℝ) < |x n k - μ| then (x n k - μ) ^ 2 else 0) := by
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm_le k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nonneg]; linarith

/-- **Deterministic bootstrap CLT via truncated empirical moments**. -/
theorem tendstoInDistribution_bootstrapSampleLaw_sampleMean_of_truncated {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (x : (n : ℕ) → κ n → ℝ) (r : ℕ → ℕ) {Z : Ω' → ℝ} {μ : ℝ}
    {v : ℝ≥0} {L : ℕ → ℝ} (hxbar : Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ *
      ∑ l : κ n, x n l) atTop (𝓝 μ)) (hvar : Tendsto (fun n ↦ ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ *
        ∑ k : κ n, (x n k - ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l) ^ 2)
      atTop (𝓝 (v : ℝ))) (hr : Tendsto r atTop atTop) (htrunc : ∀ M : ℕ, Tendsto (fun n ↦
      ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ k : κ n,
        if (M : ℝ) < |x n k - μ| then (x n k - μ) ^ 2 else 0) atTop (𝓝 (L M)))
    (hL : Tendsto L atTop (𝓝 0)) (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n (y : Fin (r n + 1) → ℝ) ↦ √((r n : ℝ) + 1) *
      (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i -
        ((Fintype.card (κ n) : ℕ) : ℝ)⁻¹ * ∑ l : κ n, x n l))
      atTop Z (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (x n)) P' :=
  tendstoInDistribution_bootstrapSampleLaw_sampleMean_of_lindeberg x r hvar
    (fun _ hε ↦ empiricalLindeberg_tendsto_zero_of_truncated x r hxbar hr htrunc hL hε) hZ

/-- Almost-sure convergence of sample mean, sample variance, and truncated second-moment tails. -/
theorem ae_tendsto_sampleMean_sampleVariance_and_truncated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    let μ : ℝ := ∫ ω, X 0 ω ∂P; let v : ℝ := Var[X 0; P]
    let tail : ℕ → ℝ → ℝ := fun M z ↦ if (M : ℝ) < |z - μ| then (z - μ) ^ 2 else 0
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω) atTop (𝓝 μ) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
        (X k.val ω - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω) ^ 2) atTop (𝓝 v) ∧
      (∀ M : ℕ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), tail M (X k.val ω))
        atTop (𝓝 (∫ ω', tail M (X 0 ω') ∂P)))) ∧
      Tendsto (fun M : ℕ ↦ ∫ ω', tail M (X 0 ω') ∂P) atTop (𝓝 0) := by
  intro μ v tail; have hshift_Lp : MemLp (fun ω ↦ X 0 ω - μ) 2 P := hX.sub (memLp_const μ)
  have hsq_int : Integrable (fun ω ↦ (X 0 ω - μ) ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hshift_Lp.aestronglyMeasurable).mp hshift_Lp
  have hsl_mean : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)
      atTop (𝓝 μ) := by
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
      Nat.cast_add, Nat.cast_one] using ae_tendsto_finiteMean (hX.integrable one_le_two)
        hindep hident
  have hsl_sq : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
      (X k.val ω - μ) ^ 2) atTop (𝓝 v) := by
    have hm : Measurable (fun z : ℝ ↦ (z - μ) ^ 2) := (measurable_id.sub_const μ).pow_const 2
    rw [show v = ∫ ω', (X 0 ω' - μ) ^ 2 ∂P from variance_eq_integral hX.aemeasurable]
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
      Nat.cast_add, Nat.cast_one] using ae_tendsto_finiteMean (X := fun i ω ↦ (X i ω - μ) ^ 2)
        hsq_int (fun _ _ h ↦ (hindep h).comp hm hm) (fun i ↦ (hident i).comp hm)
  have htail_meas (M : ℕ) : Measurable (tail M) := Measurable.ite
    (isOpen_lt continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
    ((measurable_id.sub_const μ).pow_const 2) measurable_const
  have htail_bound (M : ℕ) (ω : Ω) : ‖tail M (X 0 ω)‖ ≤ (X 0 ω - μ) ^ 2 := by
    rw [Real.norm_eq_abs]; dsimp [tail]; split_ifs
    · exact (abs_of_nonneg (sq_nonneg _)).le
    · rw [abs_zero]; exact sq_nonneg _
  have hsl_tail : ∀ᵐ ω ∂P, ∀ M : ℕ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
      tail M (X k.val ω)) atTop (𝓝 (∫ ω', tail M (X 0 ω') ∂P)) := ae_all_iff.mpr fun M ↦ by
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
      Nat.cast_add, Nat.cast_one] using ae_tendsto_finiteMean (X := fun i ω ↦ tail M (X i ω))
        (hsq_int.mono' ((htail_meas M).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
          (ae_of_all _ (htail_bound M)))
        (fun _ _ h ↦ (hindep h).comp (htail_meas M) (htail_meas M))
        (fun i ↦ (hident i).comp (htail_meas M))
  have hvar_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
      (X k.val ω - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω) ^ 2) atTop (𝓝 v) := by
    filter_upwards [hsl_mean, hsl_sq] with ω hmean hsq
    simp_rw [show ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
        (X k.val ω - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω) ^ 2 =
      ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), (X k.val ω - μ) ^ 2 -
        (((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω - μ) ^ 2 from fun n ↦ by
      have hs := sum_sub_mean_sq_eq_sub_shift (fun k : Fin (n + 1) ↦ X k.val ω) μ
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hs
      rw [hs, mul_sub]; congr 1; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]]
    simpa only [sub_zero] using hsq.sub (by
      simpa only [sub_self, zero_pow two_ne_zero] using (hmean.sub_const μ).pow 2 :
      Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω - μ) ^ 2) atTop (𝓝 0))
  refine ⟨hsl_mean.and (hvar_ae.and hsl_tail), (by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun M ω' ↦ tail M (X 0 ω')) (f := fun _ ↦ (0 : ℝ)) (fun ω' ↦ (X 0 ω' - μ) ^ 2)
      (fun M ↦ ((htail_meas M).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable)
      hsq_int (fun M ↦ ae_of_all _ (htail_bound M)) (ae_of_all _ fun ω' ↦
        tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_gt_atTop ⌊|X 0 ω' - μ|⌋₊] with M hM
          have hnot : ¬ (M : ℝ) < |X 0 ω' - μ| := not_lt.mpr <|
            (Nat.lt_floor_add_one |X 0 ω' - μ|).le.trans (by exact_mod_cast Nat.succ_le_of_lt hM)
          simp [tail, hnot]))⟩

/-- **Bickel–Freedman (1981) conditional bootstrap CLT** (`TendstoInDistribution` form). -/
theorem bickelFreedman_ae_tendstoInDistribution_sampleMean
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hZ : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) P') : ∀ᵐ ω ∂P, TendstoInDistribution
      (fun n (y : Fin (r n + 1) → ℝ) ↦ √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ *
        ∑ i : Fin (r n + 1), y i - ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω))
      atTop Z (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n +
          1) ↦ X k.val ω)) P' := by
  have hv_eq : Var[X 0; P].toNNReal = ⟨Var[X 0; P], variance_nonneg (X 0) P⟩ :=
    NNReal.eq (Real.coe_toNNReal _ (variance_nonneg (X 0) P))
  simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
    Nat.cast_add, Nat.cast_one] using
    ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal_of_pairwise hr hindep hident hX
      (hv_eq ▸ hZ)

/-- **Bickel–Freedman (1981) conditional bootstrap CLT (Kolmogorov distance form)**. -/
theorem bickelFreedman_ae_tendsto_kolmogorovCdfDist_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovCdfDist (cdf ((bootstrapSampleLaw (Fin (r n + 1))
      (fun k : Fin (n + 1) ↦ X k.val ω)).map (fun y : Fin (r n + 1) → ℝ ↦ √((r n : ℝ) + 1) *
        (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i -
          ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω))))
      (cdf (gaussianReal 0 Var[X 0; P].toNNReal))) atTop (𝓝 0) :=
  (bickelFreedman_ae_tendstoInDistribution_sampleMean hr hX hindep hident
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal))).mono fun _ hω ↦
      tendsto_kolmogorovCdfDist_gaussianReal_of_tendstoInDistribution
        (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm)).ne' hω

/-- **Studentized Bickel–Freedman conditional bootstrap CLT** (`TendstoInDistribution` form). -/
theorem bickelFreedman_ae_tendstoInDistribution_std_sampleMean
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P)
    (hvar_ne : Var[X 0; P] ≠ 0) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun n (y : Fin (r n + 1) → ℝ) ↦ (√(((n : ℝ) + 1)⁻¹ *
      ∑ k : Fin (n + 1), (X k.val ω - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω) ^ 2))⁻¹ *
        (√((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i -
          ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)))
      atTop Z (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n +
          1) ↦ X k.val ω)) P' := by
  simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
    Nat.cast_add, Nat.cast_one] using
    ae_tendstoInDistribution_bootstrap_std_finiteMean_gaussianReal hr hindep hident hX hvar_ne hZ

/-- **Studentized Bickel–Freedman conditional bootstrap CLT (Kolmogorov distance form)**. -/
theorem bickelFreedman_ae_tendsto_kolmogorovCdfDist_std_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
      (cdf ((bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (r n + 1) → ℝ ↦ (√(((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
            (X k.val ω - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), X l.val ω) ^ 2))⁻¹ *
            (√((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i -
              ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)))))
      (cdf (gaussianReal 0 1))) atTop (𝓝 0) :=
  (bickelFreedman_ae_tendstoInDistribution_std_sampleMean hr hX hvar_ne hindep hident
    (HasLaw.id (μ := gaussianReal 0 1))).mono fun _ hω ↦
      tendsto_kolmogorovCdfDist_gaussianReal_of_tendstoInDistribution one_ne_zero hω

private lemma aemeasurable_bootstrapLaw_cdf_eval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (m r : ℕ) {φ : (Fin (r + 1) → ℝ) → ℝ → ℝ}
    (hφ : Measurable (fun p : (Fin (r + 1) → ℝ) × ℝ ↦ φ p.1 p.2)) {c : Ω → ℝ}
    (hc : AEMeasurable c P) (t : ℝ) : AEMeasurable (fun ω ↦ cdf ((bootstrapSampleLaw (Fin (r + 1))
      (fun k : Fin (m + 1) ↦ X k.val ω)).map (fun y ↦ φ y (c ω))) t) P := by
  have h_eval (ω : Ω) : cdf ((bootstrapSampleLaw (Fin (r + 1))
      (fun k : Fin (m + 1) ↦ X k.val ω)).map (fun y ↦ φ y (c ω))) t =
      ((m + 1 : ℝ) ^ (r + 1))⁻¹ * ∑ k : Fin (r + 1) → Fin (m + 1),
        (Set.Iic t).indicator (1 : ℝ → ℝ) (φ (fun i ↦ X (k i).val ω) (c ω)) := by
    have hmeas_y : Measurable (fun y : Fin (r + 1) → ℝ ↦ φ y (c ω)) :=
      hφ.comp (measurable_id.prodMk measurable_const)
    have hsm : StronglyMeasurable (fun y : Fin (r + 1) → ℝ ↦
        ((fun y ↦ φ y (c ω)) ⁻¹' Set.Iic t).indicator (1 : (Fin (r + 1) → ℝ) → ℝ) y) :=
      (((measurable_const.indicator measurableSet_Iic).comp hmeas_y).stronglyMeasurable)
    rw [cdf_eq_real, MeasureTheory.map_measureReal_apply hmeas_y measurableSet_Iic,
      ← integral_indicator_one (measurableSet_Iic.preimage hmeas_y),
      integral_bootstrapSampleLaw hsm (fun k : Fin (m + 1) ↦ X k.val ω),
      smul_eq_mul, Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_one]; rfl
  simp_rw [h_eval]; refine (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_).const_mul _
  exact (measurable_const.indicator measurableSet_Iic).comp_aemeasurable
    (hφ.comp_aemeasurable ((aemeasurable_pi_iff.mpr fun i ↦ hX (k i).val).prodMk hc))

private lemma tendstoInMeasure_kolmogorovCdfDist_bootstrapSampleLaw_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) {r : ℕ → ℕ} {φ : (n : ℕ) → (Fin (r n + 1) → ℝ) → ℝ → ℝ}
    (hφ : ∀ n, Measurable (fun p : (Fin (r n + 1) → ℝ) × ℝ ↦ φ n p.1 p.2)) {c : ℕ → Ω → ℝ}
    (hc : ∀ n, AEMeasurable (c n) P) {v : ℝ≥0} (hv : v ≠ 0) (hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      kolmogorovCdfDist (cdf ((bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦
        X k.val ω)).map (fun y ↦ φ n y (c n ω)))) (cdf (gaussianReal 0 v))) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ kolmogorovCdfDist (cdf ((bootstrapSampleLaw (Fin (r n + 1))
      (fun k : Fin (n + 1) ↦ X k.val ω)).map (fun y ↦ φ n y (c n ω))))
      (cdf (gaussianReal 0 v))) atTop (fun _ ↦ 0) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  refine tendstoInMeasure_kolmogorovCdfDist_of_pointwise (fun _ _ ↦ monotone_cdf _)
    (fun _ _ t ↦ (isCdf_cdf _).mem_Icc t) (monotone_cdf _)
    (Measure.continuous_cdf_of_noAtoms _) (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) fun t ↦ ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (aemeasurable_bootstrapLaw_cdf_eval
    hX n (r n) (hφ n) (hc n) t).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) hω
  rw [Real.norm_eq_abs]; exact abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_cdf_sub _ _) t

private lemma tendsto_measureReal_gt_of_tendstoInMeasure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (hf_nonneg : ∀ n ω, 0 ≤ f n ω)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ < f n ω}) atTop (𝓝 0) := by
  have hm_real : Tendsto (fun n ↦ P.real {ω | δ ≤ dist (f n ω) 0}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendstoInMeasure_iff_dist.mp hf) δ hδ)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top P _)) hm_real
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg n ω)] at hω ⊢
  exact hω.le

/-- **Bickel–Freedman conditional bootstrap CLT in probability**. -/
theorem bickelFreedman_tendstoInMeasure_kolmogorovCdfDist_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInMeasure P (fun n ω ↦ kolmogorovCdfDist
      (cdf ((bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (r n + 1) → ℝ ↦ √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ *
          ∑ i : Fin (r n + 1), y i - ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω))))
      (cdf (gaussianReal 0 Var[X 0; P].toNNReal))) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_kolmogorovCdfDist_bootstrapSampleLaw_of_ae (fun i ↦ (hident i).aemeasurable_fst)
    (φ := fun n y m ↦ √((r n : ℝ) + 1) * (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i - m))
    (fun _ ↦ measurable_const.mul ((measurable_const.mul (Finset.measurable_fun_sum Finset.univ
      fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)).sub measurable_snd))
    (c := fun n ω ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω) (fun _ ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          (hident k.val).aemeasurable_fst).const_mul _)
    (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm)).ne'
    (bickelFreedman_ae_tendsto_kolmogorovCdfDist_sampleMean hr hX hvar_ne hindep hident)

end BickelFreedman

section GaussianAndBootstrapDelta

private lemma hasLaw_const_mul_gaussianReal {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P') (d : ℝ) :
    HasLaw (fun ω' ↦ d * Z ω') (gaussianReal 0 (d ^ 2 * (v : ℝ)).toNNReal) P' := by
  have h := gaussianReal_const_mul hZ d
  have hv : NNReal.mk (d ^ 2) (sq_nonneg d) * v = (d ^ 2 * (v : ℝ)).toNNReal := by
    ext; exact (Real.coe_toNNReal _ (mul_nonneg (sq_nonneg d) v.val_nonneg)).symm
  rwa [mul_zero, hv] at h

/-- **Scalar Gaussian varying-center $C^1$ delta method**. -/
theorem tendstoInDistribution_mul_sub_gaussianReal_of_hasDerivAt {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {l : Filter ι} [l.IsCountablyGenerated]
    {r : ι → ℝ} {T : (i : ι) → Ω i → ℝ} {μ_seq : ι → ℝ} {μ : ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    {v : ℝ≥0} {g g' : ℝ → ℝ} (hr : Tendsto r l atTop) (hμ : Tendsto μ_seq l (𝓝 μ))
    (hTZ : TendstoInDistribution (fun i ω ↦ r i * (T i ω - μ_seq i)) l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 v) P') (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (P i))
    (hg_deriv : ∀ᶠ x in 𝓝 μ, HasDerivAt g (g' x) x) (hg'_cont : ContinuousAt g' μ)
    (hW : HasLaw W (gaussianReal 0 (g' μ ^ 2 * (v : ℝ)).toNNReal) P'') :
    TendstoInDistribution (fun i ω ↦ r i * (g (T i ω) - g (μ_seq i))) l W P P'' := by
  have hdelta := hTZ.mul_sub_of_hasDerivAt_of_continuousAt hr hμ hgT hg_deriv hg'_cont
  exact ⟨hdelta.forall_aemeasurable, hW.aemeasurable, (ProbabilityMeasure.toMeasure_injective
    ((hasLaw_const_mul_gaussianReal hZ (g' μ)).map_eq.trans hW.map_eq.symm) :
    (P'.map (fun ω' ↦ g' μ * Z ω')).toProbabilityMeasure = (P''.map W).toProbabilityMeasure) ▸
      hdelta.tendsto⟩

/-- **Kolmogorov-distance form of the scalar Gaussian varying-center $C^1$ delta method**. -/
theorem tendsto_kolmogorovCdfDist_mul_sub_gaussianReal_of_hasDerivAt {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    [l.IsCountablyGenerated] {r : ι → ℝ} {T : (i : ι) → Ω i → ℝ} {μ_seq : ι → ℝ} {μ : ℝ}
    {Z : Ω' → ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g g' : ℝ → ℝ} (hr : Tendsto r l atTop)
    (hμ : Tendsto μ_seq l (𝓝 μ))
    (hTZ : TendstoInDistribution (fun i ω ↦ r i * (T i ω - μ_seq i)) l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 v) P') (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (P i))
    (hg_deriv : ∀ᶠ x in 𝓝 μ, HasDerivAt g (g' x) x) (hg'_cont : ContinuousAt g' μ)
    (hg'_ne : g' μ ≠ 0) : Tendsto (fun i ↦ kolmogorovCdfDist
      (cdf ((P i).map (fun ω ↦ r i * (g (T i ω) - g (μ_seq i)))))
      (cdf (gaussianReal 0 (g' μ ^ 2 * (v : ℝ)).toNNReal))) l (𝓝 0) :=
  tendsto_kolmogorovCdfDist_gaussianReal_of_tendstoInDistribution
    (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_ne_zero hg'_ne) (NNReal.coe_pos.mpr hv.bot_lt))).ne'
    (tendstoInDistribution_mul_sub_gaussianReal_of_hasDerivAt hr hμ hTZ hZ hgT hg_deriv hg'_cont
      (HasLaw.id (μ := gaussianReal 0 _)))

/-- **Conditional Bickel–Freedman $C^1$ bootstrap delta method**. -/
theorem bickelFreedman_ae_tendstoInDistribution_comp_sampleMean
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g g' : ℝ → ℝ} (hg_meas : Measurable g) (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P),
      HasDerivAt g (g' x) x) (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P))
    (hZ : HasLaw Z (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal) P') :
    ∀ᵐ ω ∂P, TendstoInDistribution (fun n (y : Fin (r n + 1) → ℝ) ↦ √((r n : ℝ) + 1) *
      (g (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i) -
        g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)))
      atTop Z (fun n ↦ bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n +
          1) ↦ X k.val ω)) P' := by
  have hr_sqrt : Tendsto (fun n : ℕ ↦ √((r n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hr).atTop_add tendsto_const_nhds)
  have hZ' : HasLaw Z (gaussianReal 0
      (g' (∫ ω, X 0 ω ∂P) ^ 2 * (Var[X 0; P].toNNReal : ℝ)).toNNReal) P' := by
    rwa [Real.coe_toNNReal _ (variance_nonneg (X 0) P)]
  have hmean_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)
      atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by
    simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
      Nat.cast_add, Nat.cast_one] using ae_tendsto_finiteMean (hX.integrable one_le_two)
        hindep hident
  filter_upwards [hmean_ae, bickelFreedman_ae_tendstoInDistribution_sampleMean hr hX hindep hident
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal))] with ω hmean hboot
  exact tendstoInDistribution_mul_sub_gaussianReal_of_hasDerivAt hr_sqrt hmean hboot HasLaw.id
    (fun _ ↦ (hg_meas.comp (by fun_prop : Measurable _)).aemeasurable) hg_deriv hg'_cont hZ'

/-- **Kolmogorov-distance form of the conditional Bickel–Freedman $C^1$ bootstrap delta method**. -/
theorem bickelFreedman_ae_tendsto_kolmogorovCdfDist_comp_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g g' : ℝ → ℝ} (hg_meas : Measurable g) (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P),
      HasDerivAt g (g' x) x) (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P))
    (hg'_ne : g' (∫ ω, X 0 ω ∂P) ≠ 0) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
      (cdf ((bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (r n + 1) → ℝ ↦ √((r n : ℝ) + 1) *
          (g (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i) -
            g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)))))
      (cdf (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal))) atTop (𝓝 0) :=
  (bickelFreedman_ae_tendstoInDistribution_comp_sampleMean hr hX hindep hident hg_meas hg_deriv
    hg'_cont (HasLaw.id (μ := gaussianReal 0 _))).mono fun _ hω ↦
      tendsto_kolmogorovCdfDist_gaussianReal_of_tendstoInDistribution
        (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_ne_zero hg'_ne)
          (lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm))).ne' hω

/-- **In-probability conditional Bickel–Freedman $C^1$ bootstrap delta method**. -/
theorem bickelFreedman_tendstoInMeasure_kolmogorovCdfDist_comp_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g g' : ℝ → ℝ} (hg_meas : Measurable g) (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P),
      HasDerivAt g (g' x) x) (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P))
    (hg'_ne : g' (∫ ω, X 0 ω ∂P) ≠ 0) : TendstoInMeasure P (fun n ω ↦ kolmogorovCdfDist
      (cdf ((bootstrapSampleLaw (Fin (r n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (r n + 1) → ℝ ↦ √((r n : ℝ) + 1) *
          (g (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i) -
            g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)))))
      (cdf (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal))) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_kolmogorovCdfDist_bootstrapSampleLaw_of_ae (fun i ↦ (hident i).aemeasurable_fst)
    (φ := fun n y m ↦ √((r n : ℝ) + 1) * (g (((r n : ℝ) + 1)⁻¹ * ∑ i : Fin (r n + 1), y i) - g m))
    (fun _ ↦ measurable_const.mul ((hg_meas.comp (measurable_const.mul
      (Finset.measurable_fun_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst))).sub (hg_meas.comp measurable_snd)))
    (c := fun n ω ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω) (fun _ ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          (hident k.val).aemeasurable_fst).const_mul _)
    (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_ne_zero hg'_ne)
      (lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm))).ne'
    (bickelFreedman_ae_tendsto_kolmogorovCdfDist_comp_sampleMean hr hX hvar_ne hindep hident
      hg_meas hg_deriv hg'_cont hg'_ne)

end GaussianAndBootstrapDelta

end ProbabilityTheory

/-! ### 2. Asymptotic Marginal Bootstrap Quantile and Confidence Interval Coverage -/

namespace MeasureTheory

section RandomEndpointCoverage

/-- **Random-endpoint coverage stability under weak convergence to an atomless law**. -/
theorem TendstoInDistribution.tendsto_measureReal_mem_Icc_of_tendsto_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z L U : ℕ → Ω → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    [NullSingletonClass μ_lim] {l u : ℝ} (hlu : l ≤ u)
    (hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) μ_lim)
    (hL : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < |L n ω - l|}) atTop (𝓝 0))
    (hU : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < |U n ω - u|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)}) atTop
      (𝓝 (cdf μ_lim u - cdf μ_lim l)) := by
  let F_lim := cdf μ_lim; have hF_cont : Continuous F_lim := Measure.continuous_cdf_of_noAtoms μ_lim
  have hF_mono : Monotone F_lim := monotone_cdf μ_lim
  have hnull_id : NullSingletonClass (μ_lim.map (id : ℝ → ℝ)) := by rwa [Measure.map_id]
  have hF_tendsto (x : ℝ) : Tendsto (fun n ↦ cdf (P.map (Z n)) x) atTop (𝓝 (F_lim x)) := by
    have hkol := (tendstoInDistribution_iff_tendsto_kolmogorovCdfDist
      hZ.forall_aemeasurable aemeasurable_id).mp hZ
    rw [Measure.map_id] at hkol
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hkol
    rw [Real.norm_eq_abs]; exact abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_cdf_sub _ _) x
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := l)) (ε / 8)
    (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := u)) (ε / 8)
    (by positivity)
  let δ : ℝ := min (δ₁ / 3) (δ₂ / 3); have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ_pos : 0 < 2 * δ := by positivity
  have hδ_le₁ : 2 * δ < δ₁ := by linarith [min_le_left (δ₁ / 3) (δ₂ / 3)]
  have hδ_le₂ : 2 * δ < δ₂ := by linarith [min_le_right (δ₁ / 3) (δ₂ / 3)]
  have hFl_sub : F_lim l - F_lim (l - 2 * δ) < ε / 8 := by
    have h := hδ₁ (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos h2δ_pos]; exact hδ_le₁)
    rw [Real.dist_eq, abs_sub_comm] at h; exact (le_abs_self _).trans_lt h
  have hFl_add : F_lim (l + 2 * δ) - F_lim l < ε / 8 := (le_abs_self _).trans_lt (Real.dist_eq _ _ ▸
    hδ₁ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h2δ_pos]; exact hδ_le₁))
  have hFl_one : F_lim (l + δ) - F_lim l < ε / 8 :=
    (sub_le_sub_right (hF_mono (by linarith)) _).trans_lt hFl_add
  have hFu_add : F_lim (u + δ) - F_lim u < ε / 8 := (le_abs_self _).trans_lt (Real.dist_eq _ _ ▸
    hδ₂ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; linarith))
  have hFu_sub : F_lim u - F_lim (u - δ) < ε / 8 := by
    have h := hδ₂ (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; linarith)
    rw [Real.dist_eq, abs_sub_comm] at h; exact (le_abs_self _).trans_lt h
  have hIoc_mass (n : ℕ) {a b : ℝ} (hab : a ≤ b) : P.real {ω | a < Z n ω ∧ Z n ω ≤ b} =
      cdf (P.map (Z n)) b - cdf (P.map (Z n)) a := by
    rw [show {ω : Ω | a < Z n ω ∧ Z n ω ≤ b} = Z n ⁻¹' Set.Ioc a b from rfl, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n) measurableSet_Ioc]
    exact (P.map (Z n)).measureReal_Ioc_eq_cdf_sub hab
  filter_upwards [(hL δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < ε / 8)),
    (hU δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < ε / 8)),
    (Metric.tendsto_nhds.mp (hF_tendsto (l - 2 * δ))) (ε / 8) (by positivity),
    (Metric.tendsto_nhds.mp (hF_tendsto (u + δ))) (ε / 8) (by positivity),
    (Metric.tendsto_nhds.mp (hF_tendsto (l + δ))) (ε / 8) (by positivity),
    (Metric.tendsto_nhds.mp (hF_tendsto (u - δ))) (ε / 8) (by positivity)]
    with n hnL hnU hcl_lo hcu_hi hcl_hi hcu_lo
  have hL_lt : P.real {ω | δ < |L n ω - l|} < ε / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnL
  have hU_lt : P.real {ω | δ < |U n ω - u|} < ε / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hnU
  have h3 := measureReal_union_le (μ := P) {ω | δ < |L n ω - l|} {ω | δ < |U n ω - u|}
  have hupper : P.real {ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)} < (F_lim u - F_lim l) + ε := by
    have hsub : {ω : Ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)} ⊆ {ω : Ω | l - 2 * δ < Z n ω ∧
        Z n ω ≤ u + δ} ∪ ({ω | δ < |L n ω - l|} ∪ {ω | δ < |U n ω - u|}) := fun ω hω ↦ by
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_cases h1 : δ < |L n ω - l|; · exact Or.inr (Or.inl h1)
      · by_cases h2 : δ < |U n ω - u|; · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨by linarith [(abs_le.mp (not_lt.mp h1)).1, hω.1],
            by linarith [(abs_le.mp (not_lt.mp h2)).2, hω.2]⟩
    linarith [measureReal_mono hsub (measure_ne_top P _),
      measureReal_union_le (μ := P) {ω | l - 2 * δ < Z n ω ∧ Z n ω ≤ u + δ}
        ({ω | δ < |L n ω - l|} ∪ {ω | δ < |U n ω - u|}),
      hIoc_mass n (by linarith : l - 2 * δ ≤ u + δ),
      (le_abs_self _).trans_lt (Real.dist_eq _ _ ▸ hcu_hi),
      (le_abs_self _).trans_lt (by rwa [Real.dist_eq, abs_sub_comm] at hcl_lo :
        |F_lim (l - 2 * δ) - cdf (P.map (Z n)) (l - 2 * δ)| < ε / 8)]
  have hlower : (F_lim u - F_lim l) - ε < P.real {ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)} := by
    by_cases hgap : l + δ ≤ u - δ
    · have hsub : {ω : Ω | l + δ < Z n ω ∧ Z n ω ≤ u - δ} ⊆
          {ω : Ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)} ∪
            ({ω | δ < |L n ω - l|} ∪ {ω | δ < |U n ω - u|}) := fun ω hω ↦ by
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
        by_cases h1 : δ < |L n ω - l|; · exact Or.inr (Or.inl h1)
        · by_cases h2 : δ < |U n ω - u|; · exact Or.inr (Or.inr h2)
          · exact Or.inl ⟨by linarith [(abs_le.mp (not_lt.mp h1)).2, hω.1],
              by linarith [(abs_le.mp (not_lt.mp h2)).1, hω.2]⟩
      linarith [measureReal_mono hsub (measure_ne_top P _),
        measureReal_union_le (μ := P) {ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)}
          ({ω | δ < |L n ω - l|} ∪ {ω | δ < |U n ω - u|}), hIoc_mass n hgap,
        (le_abs_self _).trans_lt (by rwa [Real.dist_eq, abs_sub_comm] at hcu_lo :
          |F_lim (u - δ) - cdf (P.map (Z n)) (u - δ)| < ε / 8),
        (le_abs_self _).trans_lt (Real.dist_eq _ _ ▸ hcl_hi)]
    · linarith [(sub_le_sub_right (hF_mono (by linarith [not_le.mp hgap] : u ≤ l + 2 * δ))
          _).trans_lt hFl_add,
        show 0 ≤ P.real {ω | Z n ω ∈ Set.Icc (L n ω) (U n ω)} from measureReal_nonneg]
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

end RandomEndpointCoverage

end MeasureTheory

namespace ProbabilityTheory

section BootstrapConfidenceIntervals

private lemma mem_Icc_sub_inv_mul_iff {r : ℝ} (hr : 0 < r) (c a b x : ℝ) :
    x ∈ Set.Icc (c - r⁻¹ * b) (c - r⁻¹ * a) ↔ r * (c - x) ∈ Set.Icc a b := by
  simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩
  · have ha := mul_le_mul_of_nonneg_left h2 hr.le; have hb := mul_le_mul_of_nonneg_left h1 hr.le
    rw [mul_sub, mul_inv_cancel_left₀ hr.ne'] at ha hb; exact ⟨by linarith, by linarith⟩
  · have ha := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    have hb := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hr).le
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at ha hb; exact ⟨by linarith, by linarith⟩

/-- **Asymptotic marginal coverage of pivotal bootstrap confidence intervals**. -/
theorem tendsto_measureReal_mem_Icc_pivotalBootstrapCI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    {θ₀ : ℝ} {θ_hat : ℕ → Ω → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    [NullSingletonClass μ_lim] (h_strict : StrictMono (cdf μ_lim)) {F_boot : ℕ → Ω → ℝ → ℝ}
    (hF : ∀ n ω, IsCdf (F_boot n ω)) (h_uncond : TendstoInDistribution
      (fun n ω ↦ r n * (θ_hat n ω - θ₀)) atTop (id : ℝ → ℝ) (fun _ ↦ P) μ_lim)
    (h_boot : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_boot n ω)
      (cdf μ_lim)}) atTop (𝓝 0)) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc
      (θ_hat n ω - (r n)⁻¹ * genInvCdf (F_boot n ω) (1 - α₂))
      (θ_hat n ω - (r n)⁻¹ * genInvCdf (F_boot n ω) α₁)}) atTop (𝓝 (1 - α₁ - α₂)) := by
  have hH := isCdf_cdf μ_lim; have hH_cont := Measure.continuous_cdf_of_noAtoms μ_lim
  have hcov := h_uncond.tendsto_measureReal_mem_Icc_of_tendsto_prob
    (hH.genInvCdf_mono hα₁ (by linarith) (by linarith))
    (fun _ hδ ↦ hH.tendsto_prob_genInvCdf hH_cont h_strict (fun _ ↦ P) hF h_boot hα₁
      (by linarith) hδ) (fun _ hδ ↦ hH.tendsto_prob_genInvCdf hH_cont h_strict (fun _ ↦ P) hF
        h_boot (α := 1 - α₂) (by linarith) (by linarith) hδ)
  rw [show cdf μ_lim (genInvCdf (cdf μ_lim) (1 - α₂)) - cdf μ_lim (genInvCdf (cdf μ_lim) α₁) =
      1 - α₁ - α₂ by rw [hH.apply_genInvCdf hH_cont (by linarith) (by linarith),
        hH.apply_genInvCdf hH_cont hα₁ (by linarith)]; ring] at hcov
  refine hcov.congr' ?_; filter_upwards [hr] with n hrn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; exact (mem_Icc_sub_inv_mul_iff hrn _ _ _ _).symm

/-- **Asymptotic marginal coverage of basic (Hall) bootstrap confidence intervals**. -/
theorem tendsto_measureReal_mem_Icc_basicBootstrapCI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    {θ₀ : ℝ} {θ_hat : ℕ → Ω → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    [NullSingletonClass μ_lim] (h_strict : StrictMono (cdf μ_lim))
    {F_boot G_boot : ℕ → Ω → ℝ → ℝ} (hF : ∀ n ω, IsCdf (F_boot n ω))
    (hFG : ∀ᶠ n in atTop, ∀ ω t, G_boot n ω t = F_boot n ω (r n * (t - θ_hat n ω)))
    (h_uncond : TendstoInDistribution (fun n ω ↦ r n * (θ_hat n ω - θ₀)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) μ_lim) (h_boot : ∀ δ > 0, Tendsto (fun n ↦ P.real
      {ω | δ < kolmogorovCdfDist (F_boot n ω) (cdf μ_lim)}) atTop (𝓝 0))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc (2 * θ_hat n ω - genInvCdf (G_boot n ω) (1 - α₂))
      (2 * θ_hat n ω - genInvCdf (G_boot n ω) α₁)}) atTop (𝓝 (1 - α₁ - α₂)) := by
  refine (tendsto_measureReal_mem_Icc_pivotalBootstrapCI hr h_strict hF h_uncond
    h_boot hα₁ hα₂ hα_sum).congr' ?_; filter_upwards [hr, hFG] with n hrn hFGn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [show G_boot n ω = fun t ↦ F_boot n ω (r n * (t - θ_hat n ω)) from funext (hFGn ω),
    (hF n ω).genInvCdf_comp_mul_sub (θ_hat n ω) hrn (by linarith) (by linarith),
    (hF n ω).genInvCdf_comp_mul_sub (θ_hat n ω) hrn hα₁ (by linarith)]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Asymptotic marginal coverage of percentile bootstrap confidence intervals**. -/
theorem tendsto_measureReal_mem_Icc_percentileBootstrapCI
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θ₀ : ℝ} {θ_hat : ℕ → Ω → ℝ}
    {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim] [NullSingletonClass μ_lim]
    (h_strict : StrictMono (cdf μ_lim)) (h_symm : ∀ x : ℝ, cdf μ_lim (-x) = 1 - cdf μ_lim x)
    {F_boot G_boot : ℕ → Ω → ℝ → ℝ} (hF : ∀ n ω, IsCdf (F_boot n ω))
    (hFG : ∀ᶠ n in atTop, ∀ ω t, G_boot n ω t = F_boot n ω (r n * (t - θ_hat n ω)))
    (h_uncond : TendstoInDistribution (fun n ω ↦ r n * (θ_hat n ω - θ₀)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) μ_lim) (h_boot : ∀ δ > 0,
      Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_boot n ω) (cdf μ_lim)}) atTop (𝓝 0))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc
      (genInvCdf (G_boot n ω) α₁) (genInvCdf (G_boot n ω) (1 - α₂))}) atTop (𝓝 (1 - α₁ - α₂)) := by
  have hH := isCdf_cdf μ_lim; have hH_cont := Measure.continuous_cdf_of_noAtoms μ_lim
  have hsymm1 : -genInvCdf (cdf μ_lim) (1 - α₂) = genInvCdf (cdf μ_lim) α₂ := by
    rw [hH.genInvCdf_one_sub_eq_neg_of_symm hH_cont h_strict h_symm hα₂ (by linarith), neg_neg]
  have hsymm2 : -genInvCdf (cdf μ_lim) α₁ = genInvCdf (cdf μ_lim) (1 - α₁) :=
    (hH.genInvCdf_one_sub_eq_neg_of_symm hH_cont h_strict h_symm hα₁ (by linarith)).symm
  have hL : ∀ δ > 0, Tendsto (fun n ↦ P.real
      {ω | δ < |-genInvCdf (F_boot n ω) (1 - α₂) - genInvCdf (cdf μ_lim) α₂|}) atTop (𝓝 0) :=
    fun δ hδ ↦ (hH.tendsto_prob_genInvCdf hH_cont h_strict (fun _ ↦ P) hF h_boot
      (α := 1 - α₂) (by linarith) (by linarith) hδ).congr fun n ↦ by
        congr 2; ext ω; rw [← hsymm1, neg_sub_neg, abs_sub_comm]
  have hU : ∀ δ > 0, Tendsto (fun n ↦ P.real
      {ω | δ < |-genInvCdf (F_boot n ω) α₁ - genInvCdf (cdf μ_lim) (1 - α₁)|}) atTop (𝓝 0) :=
    fun δ hδ ↦ (hH.tendsto_prob_genInvCdf hH_cont h_strict (fun _ ↦ P) hF h_boot
      (α := α₁) hα₁ (by linarith) hδ).congr fun n ↦ by
        congr 2; ext ω; rw [← hsymm2, neg_sub_neg, abs_sub_comm]
  have hcov := h_uncond.tendsto_measureReal_mem_Icc_of_tendsto_prob
    (hH.genInvCdf_mono hα₂ (by linarith) (by linarith)) hL hU
  rw [show cdf μ_lim (genInvCdf (cdf μ_lim) (1 - α₁)) - cdf μ_lim (genInvCdf (cdf μ_lim) α₂) =
      1 - α₁ - α₂ by rw [hH.apply_genInvCdf hH_cont (by linarith) (by linarith),
        hH.apply_genInvCdf hH_cont hα₂ (by linarith)]] at hcov
  refine hcov.congr' ?_; filter_upwards [hr, hFG] with n hrn hFGn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [show G_boot n ω = fun t ↦ F_boot n ω (r n * (t - θ_hat n ω)) from funext (hFGn ω),
    (hF n ω).genInvCdf_comp_mul_sub (θ_hat n ω) hrn hα₁ (by linarith),
    (hF n ω).genInvCdf_comp_mul_sub (θ_hat n ω) hrn (by linarith) (by linarith)]
  simpa only [mul_neg, sub_neg_eq_add, add_comm _ (θ_hat n ω)] using
    (mem_Icc_sub_inv_mul_iff hrn (θ_hat n ω) (-genInvCdf (F_boot n ω) (1 - α₂))
      (-genInvCdf (F_boot n ω) α₁) θ₀).symm

/-- **Gaussian pushforward-measure percentile bootstrap CI coverage**. -/
theorem tendsto_measureReal_mem_Icc_percentileBootstrapCI_of_map {Ω : Type*} {Ω_boot : ℕ → Type*}
    [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ω_boot n)] {P : Measure Ω} [IsProbabilityMeasure P]
    (P_boot : (n : ℕ) → Ω → Measure (Ω_boot n)) [∀ n ω, IsProbabilityMeasure (P_boot n ω)]
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θ₀ : ℝ} {θ_hat : ℕ → Ω → ℝ}
    (θ_boot : (n : ℕ) → Ω → Ω_boot n → ℝ) (hθ_boot : ∀ n ω, AEMeasurable (θ_boot n ω) (P_boot n ω))
    {v : ℝ≥0} (hv : v ≠ 0) (h_uncond : TendstoInDistribution (fun n ω ↦ r n * (θ_hat n ω - θ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v))
    (h_boot : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist
      (cdf ((P_boot n ω).map (fun y ↦ r n * (θ_boot n ω y - θ_hat n ω))))
      (cdf (gaussianReal 0 v))}) atTop (𝓝 0))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc (genInvCdf (cdf ((P_boot n ω).map (θ_boot n ω))) α₁)
      (genInvCdf (cdf ((P_boot n ω).map (θ_boot n ω))) (1 - α₂))}) atTop (𝓝 (1 - α₁ - α₂)) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  refine tendsto_measureReal_mem_Icc_percentileBootstrapCI hr
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv) (fun x ↦ by
      simp [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, neg_div,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg])
    (fun _ _ ↦ isCdf_cdf _) ?_ h_uncond h_boot hα₁ hα₂ hα_sum
  filter_upwards [hr] with n hrn ω t; exact cdf_map_comp_mul_sub (hθ_boot n ω) (θ_hat n ω) hrn t

/-- **Gaussian pushforward-measure basic (Hall) bootstrap CI coverage**. -/
theorem tendsto_measureReal_mem_Icc_basicBootstrapCI_of_map {Ω : Type*} {Ω_boot : ℕ → Type*}
    [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ω_boot n)] {P : Measure Ω} [IsProbabilityMeasure P]
    (P_boot : (n : ℕ) → Ω → Measure (Ω_boot n)) [∀ n ω, IsProbabilityMeasure (P_boot n ω)]
    {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) {θ₀ : ℝ} {θ_hat : ℕ → Ω → ℝ}
    (θ_boot : (n : ℕ) → Ω → Ω_boot n → ℝ) (hθ_boot : ∀ n ω, AEMeasurable (θ_boot n ω) (P_boot n ω))
    {v : ℝ≥0} (hv : v ≠ 0) (h_uncond : TendstoInDistribution (fun n ω ↦ r n * (θ_hat n ω - θ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v))
    (h_boot : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist
      (cdf ((P_boot n ω).map (fun y ↦ r n * (θ_boot n ω y - θ_hat n ω))))
      (cdf (gaussianReal 0 v))}) atTop (𝓝 0))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc
      (2 * θ_hat n ω - genInvCdf (cdf ((P_boot n ω).map (θ_boot n ω))) (1 - α₂))
      (2 * θ_hat n ω - genInvCdf (cdf ((P_boot n ω).map (θ_boot n ω))) α₁)})
      atTop (𝓝 (1 - α₁ - α₂)) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  refine tendsto_measureReal_mem_Icc_basicBootstrapCI hr
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv) (fun _ _ ↦ isCdf_cdf _) ?_
    h_uncond h_boot hα₁ hα₂ hα_sum
  filter_upwards [hr] with n hrn ω t; exact cdf_map_comp_mul_sub (hθ_boot n ω) (θ_hat n ω) hrn t

private lemma tendstoInDistribution_comp_sampleMean_uncond
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {g g' : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω) - g (∫ ω', X 0 ω' ∂P)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal)) hX hindep hident
  have huncond : TendstoInDistribution (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω - ∫ ω', X 0 ω' ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 Var[X 0; P].toNNReal) := by
    rw [show (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) *
        (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω - ∫ ω', X 0 ω' ∂P)) =
        fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (n + 1), X k ω - ((n + 1 : ℕ) : ℝ) * P[X 0]) from by
      funext n ω; rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1), Nat.cast_add, Nat.cast_one]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]]
    exact ⟨fun n ↦ hclt.forall_aemeasurable (n + 1), hclt.aemeasurable_limit,
      hclt.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hW : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * (Var[X 0; P].toNNReal : ℝ)).toNNReal)
      (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal) := by
    rw [Real.coe_toNNReal _ (variance_nonneg (X 0) P)]; exact HasLaw.id
  exact tendstoInDistribution_mul_sub_gaussianReal_of_hasDerivAt
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    tendsto_const_nhds huncond HasLaw.id (fun _ ↦ hg_meas.comp_aemeasurable
      ((Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        (hident k.val).aemeasurable_fst).const_mul _)) hg_deriv hg'_cont hW

private lemma comp_sampleMean_boot_kolmogorov_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g g' : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P)) (hg'_ne : g' (∫ ω, X 0 ω ∂P) ≠ 0) :
    ∀ δ > 0, Tendsto (fun n : ℕ ↦ P.real {ω | δ < kolmogorovCdfDist
      (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) * (g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i) -
            g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω)))))
      (cdf (gaussianReal 0 (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal))}) atTop (𝓝 0) :=
  fun _ hδ ↦ tendsto_measureReal_gt_of_tendstoInMeasure_zero (fun _ _ ↦ by
      rw [kolmogorovCdfDist_def]; exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _))
    (bickelFreedman_tendstoInMeasure_kolmogorovCdfDist_comp_sampleMean (r := id) tendsto_id
      hX hvar_ne (fun _ _ hij ↦ hindep.indepFun hij) hident hg_meas hg_deriv hg'_cont hg'_ne) hδ

/-- **Asymptotic marginal coverage of the i.i.d. percentile bootstrap confidence interval for a
smooth functional $g(\bar{X}_n)$**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_percentileCI_comp_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {g g' : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P)) (hg'_ne : g' (∫ ω, X 0 ω ∂P) ≠ 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω | g (∫ ω', X 0 ω' ∂P) ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i)))) α₁)
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i)))) (1 - α₂))})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_measureReal_mem_Icc_percentileBootstrapCI_of_map
    (fun n ω ↦ bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω))
    (Eventually.of_forall fun _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun n _ y ↦ g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i))
    (fun _ _ ↦ (hg_meas.comp (by fun_prop : Measurable _)).aemeasurable)
    (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_ne_zero hg'_ne)
      (lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm))).ne'
    (tendstoInDistribution_comp_sampleMean_uncond hX hindep hident hg_meas hg_deriv hg'_cont)
    (comp_sampleMean_boot_kolmogorov_prob hX hvar_ne hindep hident hg_meas hg_deriv hg'_cont hg'_ne)
    hα₁ hα₂ hα_sum

/-- **Asymptotic marginal coverage of the i.i.d. basic (Hall) bootstrap confidence interval for a
smooth functional $g(\bar{X}_n)$**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_basicCI_comp_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {g g' : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P)) (hg'_ne : g' (∫ ω, X 0 ω ∂P) ≠ 0)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω | g (∫ ω', X 0 ω' ∂P) ∈ Set.Icc
      (2 * g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω) - genInvCdf (cdf ((bootstrapSampleLaw
        (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i)))) (1 - α₂))
      (2 * g (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω) - genInvCdf (cdf ((bootstrapSampleLaw
        (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i)))) α₁)})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_measureReal_mem_Icc_basicBootstrapCI_of_map
    (fun n ω ↦ bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω))
    (Eventually.of_forall fun _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun n _ y ↦ g (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i))
    (fun _ _ ↦ (hg_meas.comp (by fun_prop : Measurable _)).aemeasurable)
    (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_ne_zero hg'_ne)
      (lt_of_le_of_ne (variance_nonneg (X 0) P) hvar_ne.symm))).ne'
    (tendstoInDistribution_comp_sampleMean_uncond hX hindep hident hg_meas hg_deriv hg'_cont)
    (comp_sampleMean_boot_kolmogorov_prob hX hvar_ne hindep hident hg_meas hg_deriv hg'_cont hg'_ne)
    hα₁ hα₂ hα_sum

/-- **Asymptotic marginal coverage of the i.i.d. percentile bootstrap CI for the mean**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_percentileCI_sampleMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : MemLp (X 0) 2 P) (hvar_ne : Var[X 0; P] ≠ 0) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∫ ω', X 0 ω' ∂P ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i))) α₁)
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
        (fun y : Fin (n + 1) → ℝ ↦ ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i))) (1 - α₂))})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_measureReal_mem_Icc_bootstrap_percentileCI_comp_sampleMean hX hvar_ne hindep hident
    measurable_id (Eventually.of_forall fun x ↦ hasDerivAt_id x) continuousAt_const one_ne_zero
    hα₁ hα₂ hα_sum

end BootstrapConfidenceIntervals

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem exists_bickelFreedman_rademacher_witness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ), Var[X 0; P] = 1 ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
          (fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i -
              ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω))))
        (cdf (gaussianReal 0 1))) atTop (𝓝 0)) ∧ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
          (fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) *
            ((((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i + 1) ^ 2 -
              (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), X k.val ω + 1) ^ 2))))
        (cdf (gaussianReal 0 4))) atTop (𝓝 0)) ∧ Tendsto (fun n : ℕ ↦ P.real {ω | (1 : ℝ) ∈ Set.Icc
        (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
          (fun y : Fin (n + 1) → ℝ ↦ (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i + 1) ^ 2))) (1 / 20))
        (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ X k.val ω)).map
          (fun y : Fin (n + 1) → ℝ ↦ (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i + 1) ^ 2)))
          (1 - 1 / 20))}) atTop (𝓝 (9 / 10 : ℝ)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hmp0 := measurePreserving_eval_infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure) 0
  have hindep : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  have hident (i) : IdentDistrib (X i) (X 0) P P :=
    Measure.identDistrib_eval_infinitePi TauCeti.Probability.rademacherMeasure i 0
  have hLp : MemLp (X 0) 2 P := ((memLp_two_iff_integrable_sq_norm
    aemeasurable_id.aestronglyMeasurable).mpr (TauCeti.Probability.integrable_rademacherMeasure
      _)).comp_measurePreserving hmp0
  have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
    change ∫ ω, id (X 0 ω) ∂P = 0; rw [← integral_map hmp0.measurable.aemeasurable
      stronglyMeasurable_id.aestronglyMeasurable, hmp0.map_eq]
    simpa only [id_eq] using TauCeti.Probability.integral_id_rademacherMeasure
  have hvar1 : Var[X 0; P] = 1 := by
    rw [variance_eq_integral (measurable_pi_apply 0).aemeasurable, hmean0]; simp_rw [sub_zero]
    rw [← integral_map (φ := X 0) (f := fun z : ℝ ↦ z ^ 2) hmp0.measurable.aemeasurable
      (measurable_id.pow_const 2).stronglyMeasurable.aestronglyMeasurable, hmp0.map_eq]
    exact TauCeti.Probability.integral_pow_rademacherMeasure 2
  have hvar_ne : Var[X 0; P] ≠ 0 := by rw [hvar1]; exact one_ne_zero
  let g : ℝ → ℝ := fun x ↦ (x + 1) ^ 2; let g' : ℝ → ℝ := fun x ↦ 2 * (x + 1)
  have hg_meas : Measurable g := (measurable_id.add_const 1).pow_const 2
  have hg_deriv : ∀ᶠ x in 𝓝 (∫ ω, X 0 ω ∂P), HasDerivAt g (g' x) x :=
    Eventually.of_forall fun x ↦ by
    have h1 := ((hasDerivAt_id x).add_const (1 : ℝ)).mul ((hasDerivAt_id x).add_const (1 : ℝ))
    convert h1 using 1
    · funext t; dsimp [g]; ring
    · dsimp [g']; ring
  have hg'_cont : ContinuousAt g' (∫ ω, X 0 ω ∂P) := by dsimp [g']; fun_prop
  have hg'_val : g' (∫ ω, X 0 ω ∂P) = 2 := by simp [g', hmean0]
  have hg'_ne : g' (∫ ω, X 0 ω ∂P) ≠ 0 := by rw [hg'_val]; norm_num
  refine ⟨P, inferInstance, X, hvar1, ?_, ?_, ?_⟩
  · simpa only [show Var[X 0; P].toNNReal = 1 by rw [hvar1]; simp, id_eq] using
      bickelFreedman_ae_tendsto_kolmogorovCdfDist_sampleMean (r := id) tendsto_id hLp hvar_ne
        (fun _ _ hij ↦ hindep.indepFun hij) hident
  · simpa only [show (g' (∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]).toNNReal = 4 by
        rw [hg'_val, hvar1]; norm_num, g, id_eq] using
      bickelFreedman_ae_tendsto_kolmogorovCdfDist_comp_sampleMean (r := id) tendsto_id hLp hvar_ne
        (fun _ _ hij ↦ hindep.indepFun hij) hident hg_meas hg_deriv hg'_cont hg'_ne
  · simpa only [show g (∫ ω, X 0 ω ∂P) = 1 by simp [g, hmean0],
        show (1 : ℝ) - 1 / 20 - 1 / 20 = 9 / 10 by norm_num] using
      tendsto_measureReal_mem_Icc_bootstrap_percentileCI_comp_sampleMean hLp hvar_ne hindep hident
        hg_meas hg_deriv hg'_cont hg'_ne (by norm_num : (0 : ℝ) < 1 / 20)
        (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) + 1 / 20 < 1)

private theorem exists_bootstrap_degenerate_variance_witness : ∃ x : (n : ℕ) → Fin (n + 1) → ℝ,
      ∀ n : ℕ,
      (bootstrapSampleLaw (Fin (n + 1)) (x n)).map (fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) *
        (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i -
          ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k)) = Measure.dirac 0 ∧
      1 / 2 ≤ kolmogorovCdfDist (cdf ((bootstrapSampleLaw (Fin (n + 1)) (x n)).map
        (fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i -
          ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k)))) (cdf (gaussianReal 0 1)) := by
  classical
  let x : (n : ℕ) → Fin (n + 1) → ℝ := fun _ _ ↦ 0; refine ⟨x, fun n ↦ ?_⟩
  have heq : (bootstrapSampleLaw (Fin (n + 1)) (x n)).map (fun y : Fin (n + 1) → ℝ ↦
      √((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i -
        ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k)) = Measure.dirac 0 := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) hs, Measure.dirac_apply' _ hs]
    have hae : ∀ᵐ y ∂bootstrapSampleLaw (Fin (n + 1)) (x n), ∀ i : Fin (n + 1), y i = 0 :=
      ae_all_iff.mpr fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦
          (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ)) i
        rw [bootstrapSampleLaw_eq_pi, ae_iff,
          show {y : Fin (n + 1) → ℝ | ¬ y i = 0} = (Function.eval i) ⁻¹' ({0}ᶜ : Set ℝ) from rfl,
          hmp.measure_preimage (measurableSet_singleton 0).compl.nullMeasurableSet,
          TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]; simp [x]
    rw [measure_congr (hae.mono fun y hy ↦ by
      by_cases hs0 : (0 : ℝ) ∈ s <;> simp [hs0, x, hy] :
      ((fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i, y i -
        ((n : ℝ) + 1)⁻¹ * ∑ k, x n k)) ⁻¹' s) =ᵐ[bootstrapSampleLaw (Fin (n + 1)) (x n)]
        if (0 : ℝ) ∈ s then Set.univ else ∅)]
    split_ifs with hs0 <;> simp [measure_univ, Set.indicator_of_mem, hs0]
  refine ⟨heq, ?_⟩; rw [heq, kolmogorovCdfDist_cdf]; have h0 := abs_sub_le_kolmogorovCdfDist
    (bddAbove_range_abs_cdf_sub (Measure.dirac 0) (gaussianReal 0 1)) 0
  rw [show cdf (Measure.dirac (0 : ℝ)) 0 = 1 from by
    rw [cdf_eq_real, Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic]; simp,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, kolmogorovCdfDist_cdf] at h0
  norm_num at h0; exact h0

private lemma cdf_gaussianReal_zero_one_neg_one_le : cdf (gaussianReal 0 1) (-1) ≤ 2 / 9 := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hdiff : cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0 =
      ∫ t in Set.Ioc (0 : ℝ) 1, gaussianPDFReal 0 1 t := by
    rw [← (gaussianReal 0 1).measureReal_Ioc_eq_cdf_sub zero_le_one, Measure.real_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal (setIntegral_nonneg
        measurableSet_Ioc fun t _ ↦ gaussianPDFReal_nonneg 0 1 t)]
  have hsqrt : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) < 3 := (Real.sqrt_lt_sqrt (by positivity)
    (by norm_num; linarith [Real.pi_lt_four])).trans_eq (Real.sqrt_sq (by norm_num))
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 / 3 : ℝ) * (1 - t ^ 2 / 2) ≤ gaussianPDFReal 0 1 t := by
    intro t _; rw [gaussianPDFReal]
    have hinv : (1 / 3 : ℝ) ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt.le
    have hexp : 1 - t ^ 2 / 2 ≤ Real.exp (-(t - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      simpa only [sub_zero, NNReal.coe_one, mul_one, neg_div] using by
        linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
    exact (mul_le_mul_of_nonneg_left hexp (by nlinarith [Real.exp_pos (-(t ^ 2 / 2))])).trans
      (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le)
  have hint_poly : ∫ t in Set.Ioc (0 : ℝ) 1, (1 / 3 : ℝ) * (1 - t ^ 2 / 2) = 5 / 18 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous fun t : ℝ ↦
        t ^ 2 / 2).intervalIntegrable 0 1), intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_pow]; norm_num
  have hlow := hint_poly ▸ setIntegral_mono_on (by fun_prop : Continuous _).integrableOn_Ioc
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hpt
  have h0 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero; linarith

/-- **Sharpness witness (empirical Lindeberg failure)**. -/
theorem exists_deterministic_spike_not_lindeberg_not_gaussian : ∃ x : (n : ℕ) → Fin (n + 1) → ℝ,
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
        (x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2) atTop (𝓝 1) ∧
      (¬ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), if (1 / 2 : ℝ) * √((n : ℝ) + 1) <
            |x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l|
          then (x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 else 0) atTop (𝓝 0)) ∧
      (∀ n : ℕ, 6 ≤ n → (4 / 63 : ℝ) ≤ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (x n)).map (fun y : Fin (n + 1) → ℝ ↦
          √((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i -
            ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k)))) (cdf (gaussianReal 0 1))) := by
  let x : (n : ℕ) → Fin (n + 1) → ℝ := fun n k ↦ if k = 0 then √((n : ℝ) + 1) else 0
  have hxbar_val (n : ℕ) : ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k = (√((n : ℝ) + 1))⁻¹ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ∑ k : Fin (n + 1), x n k = √((n : ℝ) + 1) from by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun k _ hk ↦ by simp [x, hk]]
      simp [x]]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; exact Real.sq_sqrt hpos.le
  have hvar_val (n : ℕ) : ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1),
      (x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 = 1 - ((n : ℝ) + 1)⁻¹ := by
    have hs := sum_sub_mean_sq_eq_sub_shift (x n) 0
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, sub_zero] at hs
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hs, show ∑ k : Fin (n + 1), (x n k) ^ 2 = (n : ℝ) + 1 from by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun k _ hk ↦ by simp [x, hk]]
      simp [x, Real.sq_sqrt hpos.le], hxbar_val]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · simp_rw [hxbar_val]; exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  · simp_rw [hvar_val, ← one_div]; simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · intro hlind
    obtain ⟨n, hn_ev, hn_ge⟩ :=
      (((tendsto_order.mp hlind).2 (1 / 8 : ℝ) (by norm_num)).and (eventually_ge_atTop 2)).exists
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs_pos := Real.sqrt_pos.mpr hpos
    have hsq2 : 3 ≤ √((n : ℝ) + 1) * √((n : ℝ) + 1) := by
      rw [Real.mul_self_sqrt hpos.le]; exact_mod_cast (by omega : 3 ≤ n + 1)
    have h1le : 1 ≤ √((n : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith)
    have hhalf : (1 / 2 : ℝ) * √((n : ℝ) + 1) < √((n : ℝ) + 1) - (√((n : ℝ) + 1))⁻¹ := by
      nlinarith [inv_mul_cancel₀ hs_pos.ne']
    have hlt : (1 / 2 : ℝ) * √((n : ℝ) + 1) <
        |x n 0 - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l| := by
      rw [hxbar_val]; simp only [x, ↓reduceIte]; rwa [abs_of_nonneg (by nlinarith)]
    have hterm0 : (1 / 4 : ℝ) ≤
        ((n : ℝ) + 1)⁻¹ * (x n 0 - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 := by
      rw [hxbar_val]; simp only [x, ↓reduceIte]
      exact (show ((n : ℝ) + 1)⁻¹ * ((1 / 2 : ℝ) * √((n : ℝ) + 1)) ^ 2 = 1 / 4 by
        rw [mul_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; norm_num).ge.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf.le 2)
          (inv_nonneg.mpr hpos.le))
    have hsum_ge : ((n : ℝ) + 1)⁻¹ * (x n 0 - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 ≤
        ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), if (1 / 2 : ℝ) * √((n : ℝ) + 1) <
            |x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l|
          then (x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 else 0 := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
      rw [← (ite_eq_left hlt : (if (1 / 2 : ℝ) * √((n : ℝ) + 1) <
          |x n 0 - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l|
          then (x n 0 - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 else 0) =
          (x n 0 - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2)]
      exact Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ if (1 / 2 : ℝ) * √((n : ℝ) + 1) <
          |x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l|
          then (x n k - ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), x n l) ^ 2 else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ 0)
    linarith
  · intro n hn6
    let S : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ √((n : ℝ) + 1) *
      (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), y i - ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), x n k)
    have hS_meas : Measurable S := by fun_prop
    have h_cdf_at : (2 / 7 : ℝ) ≤ cdf ((bootstrapSampleLaw (Fin (n + 1)) (x n)).map S) (-1) := by
      have hsm : StronglyMeasurable (fun y : Fin (n + 1) → ℝ ↦
          (S ⁻¹' Set.Iic (-1)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) y) :=
        (measurable_const.indicator (measurableSet_Iic.preimage hS_meas)).stronglyMeasurable
      rw [cdf_eq_real, MeasureTheory.map_measureReal_apply hS_meas measurableSet_Iic,
        ← integral_indicator_one (measurableSet_Iic.preimage hS_meas),
        integral_bootstrapSampleLaw hsm (x n), smul_eq_mul, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one]
      let A : Finset (Fin (n + 1) → Fin (n + 1)) :=
        Fintype.piFinset fun _ ↦ Finset.univ.erase (0 : Fin (n + 1))
      have hA_card : A.card = n ^ (n + 1) := by
        simp [A, Fintype.card_piFinset,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1)))]
      have hS_neg_one : ∀ κ ∈ A, S (fun i ↦ x n (κ i)) = -1 := fun κ hκ ↦ by
        have hx0 : ∀ i, x n (κ i) = 0 :=
          fun i ↦ by simp [x, (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hκ i)).1]
        simp only [S, hx0, Finset.sum_const_zero, mul_zero, zero_sub, hxbar_val]
        field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne']
      have hsum_ge : (n : ℝ) ^ (n + 1) ≤ ∑ κ : Fin (n + 1) → Fin (n + 1),
          (S ⁻¹' Set.Iic (-1)).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (fun i ↦ x n (κ i)) :=
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hA_card, Nat.cast_pow] :
          (n : ℝ) ^ (n + 1) = ∑ _κ ∈ A, (1 : ℝ)).trans_le <|
          (Finset.sum_congr rfl fun κ hκ ↦ by
            rw [Set.indicator_of_mem (by simp [hS_neg_one κ hκ]), Pi.one_apply]).symm.le.trans <|
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hpow_le : (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) ≤ (7 / 2 : ℝ) := by
        have hexp_n : (((n : ℝ) + 1) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
          rw [show ((n : ℝ) + 1) / (n : ℝ) = 1 + (n : ℝ)⁻¹ by field_simp [hn_pos.ne']]
          exact (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((n : ℝ)⁻¹)] :
              1 + (n : ℝ)⁻¹ ≤ Real.exp ((n : ℝ)⁻¹)) n).trans_eq
            (by rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hn_pos.ne'])
        have hstep : ((n : ℝ) + 1) / (n : ℝ) ≤ 7 / 6 := by
          rw [div_le_iff₀ hn_pos]; linarith [show (6 : ℝ) ≤ n from by exact_mod_cast hn6]
        rw [pow_succ]; linarith [mul_le_mul hexp_n hstep (by positivity) (Real.exp_pos 1).le,
          Real.exp_one_lt_d9]
      rw [show (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) =
          (((n : ℝ) ^ (n + 1)) / (((n : ℝ) + 1) ^ (n + 1)))⁻¹ by rw [div_pow, inv_div]] at hpow_le
      have hratio := inv_anti₀ (by positivity : 0 <
        (((n : ℝ) ^ (n + 1)) / (((n : ℝ) + 1) ^ (n + 1)))⁻¹) hpow_le
      rw [inv_inv] at hratio; norm_num at hratio
      exact (hratio.trans_eq (by ring :
        ((n : ℝ) ^ (n + 1)) / (((n : ℝ) + 1) ^ (n + 1)) =
          (((n : ℝ) + 1) ^ (n + 1))⁻¹ * (n : ℝ) ^ (n + 1))).trans
        (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
    have hkol := abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_cdf_sub
      ((bootstrapSampleLaw (Fin (n + 1)) (x n)).map S) (gaussianReal 0 1)) (-1)
    have hgauss := cdf_gaussianReal_zero_one_neg_one_le
    exact (show (4 / 63 : ℝ) ≤ |cdf ((bootstrapSampleLaw (Fin (n + 1)) (x n)).map S) (-1) -
      cdf (gaussianReal 0 1) (-1)| from (by linarith : (4 / 63 : ℝ) ≤ _).trans
      (le_abs_self _)).trans hkol

end Witnesses

end ProbabilityTheory
