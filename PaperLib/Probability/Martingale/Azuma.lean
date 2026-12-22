module

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.QueueDrift

/-!
# Azuma–Hoeffding Concentration Inequalities for Submartingales and Supermartingales

This module extends the martingale-difference Azuma–Hoeffding machinery to discrete-time
real-valued `MeasureTheory.Submartingale` and `MeasureTheory.Supermartingale` processes on a
probability space, together with conditional-indicator submartingale constructions:

1. One-step conditional Hoeffding exponential moment bounds for bounded-increment submartingales
   and supermartingales (`MeasureTheory.Submartingale.condExp_exp_mul_sub_le`,
   `MeasureTheory.Supermartingale.condExp_exp_mul_sub_le`).
2. Multi-step exponential moment bounds (`MeasureTheory.Submartingale.integral_exp_mul_sub_le`,
   `MeasureTheory.Supermartingale.integral_exp_mul_sub_le`) and one-sided Azuma–Hoeffding tail
   inequalities with time-dependent and constant increment bounds
   (`MeasureTheory.Submartingale.measureReal_sub_le_neg_le_exp`,
   `MeasureTheory.Submartingale.measureReal_sub_le_neg_le_exp_const`,
   `MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp`,
   `MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp_const`).
3. Conditional-indicator submartingale and supermartingale constructors and tail bounds
   (`MeasureTheory.submartingale_sum_sub_mul_of_condExp_ge`,
   `MeasureTheory.supermartingale_sum_sub_mul_of_condExp_le`,
   `MeasureTheory.measureReal_sum_range_le_mul_le_exp_of_condExp_ge`,
   `MeasureTheory.measureReal_sum_range_lt_mul_le_exp_of_condExp_ge`).
4. Domain-authentic `[Nontrivial]` positive and sharpness witnesses on `Bool`.

## Main declarations

* `MeasureTheory.Submartingale.condExp_exp_mul_sub_le`,
  `MeasureTheory.Supermartingale.condExp_exp_mul_sub_le`
* `MeasureTheory.Submartingale.integral_exp_mul_sub_le`,
  `MeasureTheory.Supermartingale.integral_exp_mul_sub_le`
* `MeasureTheory.Submartingale.measureReal_sub_le_neg_le_exp`,
  `MeasureTheory.Submartingale.measureReal_sub_le_neg_le_exp_const`
* `MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp`,
  `MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp_const`
* `MeasureTheory.submartingale_sum_sub_mul_of_condExp_ge`,
  `MeasureTheory.supermartingale_sum_sub_mul_of_condExp_le`,
  `MeasureTheory.measureReal_sum_range_le_mul_le_exp_of_condExp_ge`,
  `MeasureTheory.measureReal_sum_range_lt_mul_le_exp_of_condExp_ge`
* `MeasureTheory.exists_nontrivial_submartingale_azuma_witness`,
  `MeasureTheory.exists_nontrivial_submartingale_sum_sub_mul_witness`,
  `MeasureTheory.exists_nontrivial_supermartingale_violating_submartingale_azuma`,
  `MeasureTheory.exists_nontrivial_unbounded_martingale_violating_azuma`,
  `MeasureTheory.exists_nontrivial_not_submartingale_of_condExp_lt`

## References

* Geyang Wang, Qi Wang, *On the size distribution of Levenshtein balls with radius one*,
  arXiv:2204.02201 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### One-step conditional Hoeffding bounds -/

section OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **One-step conditional Hoeffding bound for a submartingale**: if `X` is a submartingale with
respect to `(ℱ, μ)` on a probability space and `|X (k + 1) - X k| ≤ c` `μ`-a.e. for `0 ≤ c`,
then for every `lam ≥ 0`,
`μ[fun ω ↦ Real.exp (lam * (X k ω - X (k + 1) ω)) | ℱ k]` is a.e. at most
`fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 2)`. -/
theorem Submartingale.condExp_exp_mul_sub_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {k : ℕ} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hbound : ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c) :
    μ[fun ω ↦ Real.exp (lam * (X k ω - X (k + 1) ω)) | ℱ k] ≤ᵐ[μ]
      fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  have hD_int : Integrable (fun ω ↦ X k ω - X (k + 1) ω) μ :=
    (hX.integrable k).sub (hX.integrable (k + 1))
  have hD_bdd : ∀ᵐ ω ∂μ, |X k ω - X (k + 1) ω| ≤ c :=
    hbound.mono fun _ hω ↦ by simpa only [abs_sub_comm] using hω
  have hD_drift : μ[fun ω ↦ X k ω - X (k + 1) ω | ℱ k] ≤ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    have hneg : (fun ω ↦ X k ω - X (k + 1) ω) = -(X (k + 1) - X k) := by
      ext ω; simp only [Pi.neg_apply, Pi.sub_apply, neg_sub]
    rw [hneg]
    filter_upwards [condExp_neg (X (k + 1) - X k) (ℱ k),
      hX.condExp_sub_nonneg (Nat.le_succ k)] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2
    linarith
  simpa only [mul_zero, zero_add] using
    ProbabilityTheory.condExp_exp_mul_le_of_condExp_le_of_abs_le (ℱ.le k) hc hlam hD_int hD_bdd
      hD_drift

/-- **One-step conditional Hoeffding bound for a supermartingale**: dual to
`Submartingale.condExp_exp_mul_sub_le`, bounding the upper increment `X (k + 1) - X k`. -/
theorem Supermartingale.condExp_exp_mul_sub_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    {k : ℕ} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hbound : ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ c) :
    μ[fun ω ↦ Real.exp (lam * (X (k + 1) ω - X k ω)) | ℱ k] ≤ᵐ[μ]
      fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  have hbound' : ∀ᵐ ω ∂μ, |(-X) (k + 1) ω - (-X) k ω| ≤ c :=
    hbound.mono fun _ hω ↦ by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  simpa only [Pi.neg_apply, neg_sub_neg] using
    hX.neg.condExp_exp_mul_sub_le hc hlam hbound'

end OneStep

/-! ### Multi-step exponential moment bounds and Azuma–Hoeffding inequalities -/

section AzumaHoeffding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Multi-step exponential moment bound for a submartingale**: if `X` is a submartingale on a
probability space with `|X (k + 1) - X k| ≤ b k` `μ`-a.e. for all `k < T`, then for every
`lam ≥ 0`, `∫ ω, Real.exp (lam * (X 0 ω - X T ω)) ∂μ` is at most
`Real.exp (lam ^ 2 * (∑ k ∈ Finset.range T, (b k : ℝ) ^ 2) / 2)`. -/
theorem Submartingale.integral_exp_mul_sub_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {b : ℕ → ℝ≥0} (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * (X 0 ω - X T ω)) ∂μ ≤
      Real.exp (lam ^ 2 * (∑ k ∈ Finset.range T, (b k : ℝ) ^ 2) / 2) := by
  let D : ℕ → Ω → ℝ := fun k ω ↦ X k ω - X (k + 1) ω
  have hsum : ∀ (n : ℕ) (ω : Ω), ∑ k ∈ Finset.Ico 0 n, D k ω = X 0 ω - X n ω := by
    intro n ω
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (Nat.zero_le n), ih]
      simp only [D]
      ring
  have hD_meas : ∀ k ∈ Finset.Ico 0 (0 + T), StronglyMeasurable[ℱ (k + 1)] (D k) :=
    fun k _ ↦ ((hX.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k))).sub
      (hX.stronglyMeasurable (k + 1))
  have hD_bdd : ∀ k ∈ Finset.Ico 0 (0 + T), ∀ᵐ ω ∂μ, |D k ω| ≤ (b k : ℝ) :=
    fun k hk ↦ by
      rw [zero_add, Finset.mem_Ico] at hk
      filter_upwards [hbound k hk.2] with ω hω
      simpa only [D, abs_sub_comm] using hω
  have hD_drift : ∀ k ∈ Finset.Ico 0 (0 + T), μ[D k | ℱ k] ≤ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    fun k _ ↦ by
      have hneg : D k = -(X (k + 1) - X k) := by
        ext ω; simp only [D, Pi.neg_apply, Pi.sub_apply, neg_sub]
      rw [hneg]
      filter_upwards [condExp_neg (X (k + 1) - X k) (ℱ k),
        hX.condExp_sub_nonneg (Nat.le_succ k)] with ω h1 h2
      simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2
      linarith
  have hce := ProbabilityTheory.condExp_exp_mul_sum_Ico_le_of_condExp_le
    (P := μ) (μ := fun _ ↦ (0 : ℝ)) (c := fun k ↦ (b k : ℝ)) hlam 0 T
    (fun k _ ↦ (b k).coe_nonneg) hD_meas hD_bdd hD_drift
  simp only [zero_add, Finset.sum_const_zero, mul_zero, Nat.Ico_zero_eq_range] at hce
  have hsum_range : ∀ ω, ∑ k ∈ Finset.range T, D k ω = X 0 ω - X T ω := fun ω ↦ by
    simpa only [Nat.Ico_zero_eq_range] using hsum T ω
  simp_rw [hsum_range] at hce
  have hint_ce : Integrable μ[fun ω ↦ Real.exp (lam * (X 0 ω - X T ω)) | ℱ 0] μ :=
    integrable_condExp
  have hint_const : Integrable (fun _ : Ω ↦
      Real.exp (lam ^ 2 / 2 * ∑ k ∈ Finset.range T, (b k : ℝ) ^ 2)) μ :=
    integrable_const _
  have hint_le := integral_mono_ae hint_ce hint_const hce
  rw [integral_condExp (ℱ.le 0), integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, one_mul] at hint_le
  refine hint_le.trans_eq ?_
  congr 1
  ring

/-- **Multi-step exponential moment bound for a supermartingale**: dual to
`Submartingale.integral_exp_mul_sub_le`. -/
theorem Supermartingale.integral_exp_mul_sub_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    {b : ℕ → ℝ≥0} (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * (X T ω - X 0 ω)) ∂μ ≤
      Real.exp (lam ^ 2 * (∑ k ∈ Finset.range T, (b k : ℝ) ^ 2) / 2) := by
  have hbound' : ∀ k < T, ∀ᵐ ω ∂μ, |(-X) (k + 1) ω - (-X) k ω| ≤ (b k : ℝ) :=
    fun k hk ↦ (hbound k hk).mono fun _ hω ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  simpa only [Pi.neg_apply, neg_sub_neg] using
    hX.neg.integral_exp_mul_sub_le T hbound' hlam

private lemma integrable_exp_mul_sub_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) {b : ℕ → ℝ≥0} (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.exp (lam * (X 0 ω - X T ω))) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * (X 0 ω - X T ω))) μ := by
    have hdiff : StronglyMeasurable[ℱ T] (fun ω ↦ X 0 ω - X T ω) :=
      ((hX 0).mono (ℱ.mono (Nat.zero_le T))).sub (hX T)
    exact (Real.continuous_exp.comp_stronglyMeasurable (hdiff.const_mul lam)).mono
      (ℱ.le T) |>.aestronglyMeasurable
  have htel : ∀ (n : ℕ) (ω : Ω),
      X 0 ω - X n ω = ∑ k ∈ Finset.range n, (X k ω - X (k + 1) ω) := by
    intro n ω
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  refine Integrable.of_bound hmeas (Real.exp (lam * ∑ k ∈ Finset.range T, (b k : ℝ))) ?_
  have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range T, |X (k + 1) ω - X k ω| ≤ (b k : ℝ) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hbound k (Finset.mem_range.mp hk)
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hle : X 0 ω - X T ω ≤ ∑ k ∈ Finset.range T, (b k : ℝ) := by
    rw [htel T ω]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact (le_abs_self _).trans (by simpa only [abs_sub_comm] using hω k hk)
  exact mul_le_mul_of_nonneg_left hle hlam

/-- **Azuma–Hoeffding inequality for submartingales (time-varying bounds)**: if `X` is a
submartingale on a probability space with `|X (k + 1) - X k| ≤ b k` `μ`-a.e. for all `k < T`,
then for every `ε ≥ 0`,
`μ.real {ω | X T ω - X 0 ω ≤ -ε}` is at most
`Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range T, (b k : ℝ) ^ 2))`. -/
theorem Submartingale.measureReal_sub_le_neg_le_exp [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {b : ℕ → ℝ≥0} (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | X T ω - X 0 ω ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range T, (b k : ℝ) ^ 2)) := by
  set V : ℝ := ∑ k ∈ Finset.range T, (b k : ℝ) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hV : V = 0
  · rw [hV, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV)
    by_cases hε0 : ε = 0
    · subst hε0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero]
      exact measureReal_le_one
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      set lam : ℝ := ε / V
      have hlam : 0 ≤ lam := div_nonneg hε_pos.le hV_pos.le
      have hint := integrable_exp_mul_sub_of_bounded hX.stronglyAdapted T hbound hlam
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint (Real.exp (lam * ε))
      have hsub : {ω | X T ω - X 0 ω ≤ -ε} ⊆
          {ω | Real.exp (lam * ε) ≤ Real.exp (lam * (X 0 ω - X T ω))} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam)
      have hmeas_le : Real.exp (lam * ε) * μ.real {ω | X T ω - X 0 ω ≤ -ε} ≤
          Real.exp (lam ^ 2 * V / 2) := by
        refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
          (Real.exp_pos _).le).trans ?_
        exact hmarkov.trans (hX.integral_exp_mul_sub_le T hbound hlam)
      have hdiv : μ.real {ω | X T ω - X 0 ω ≤ -ε} ≤
          Real.exp (lam ^ 2 * V / 2 - lam * ε) := by
        rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hmeas_le
      refine hdiv.trans_eq ?_
      congr 1
      dsimp only [lam]
      field_simp [hV_pos.ne']
      ring

/-- **Azuma–Hoeffding inequality for submartingales (constant increment bound)**: if `X` is a
submartingale on a probability space with `|X (k + 1) - X k| ≤ p` `μ`-a.e. for all `k < T`
(`0 ≤ p`), then for every `ε ≥ 0`,
`μ.real {ω | X T ω - X 0 ω ≤ -ε} ≤ Real.exp (-ε ^ 2 / (2 * (T : ℝ) * p ^ 2))`. -/
theorem Submartingale.measureReal_sub_le_neg_le_exp_const [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {p : ℝ} (hp : 0 ≤ p) (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ p)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | X T ω - X 0 ω ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * (T : ℝ) * p ^ 2)) := by
  let b : ℕ → ℝ≥0 := fun _ ↦ ⟨p, hp⟩
  have h := hX.measureReal_sub_le_neg_le_exp (b := b) T hbound hε
  refine h.trans_eq ?_
  have hb : ∀ k, (b k : ℝ) = p := fun _ ↦ rfl
  simp [hb, ← mul_assoc]

/-- **Azuma–Hoeffding inequality for supermartingales (time-varying bounds)**: dual to
`Submartingale.measureReal_sub_le_neg_le_exp`, bounding the upper tail
`{ω | ε ≤ X T ω - X 0 ω}`. -/
theorem Supermartingale.measureReal_sub_ge_le_exp [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    {b : ℕ → ℝ≥0} (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (b k : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X T ω - X 0 ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range T, (b k : ℝ) ^ 2)) := by
  have hbound' : ∀ k < T, ∀ᵐ ω ∂μ, |(-X) (k + 1) ω - (-X) k ω| ≤ (b k : ℝ) :=
    fun k hk ↦ (hbound k hk).mono fun _ hω ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  have h := hX.neg.measureReal_sub_le_neg_le_exp T hbound' hε
  have hset : {ω | ε ≤ X T ω - X 0 ω} = {ω | (-X) T ω - (-X) 0 ω ≤ -ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    constructor <;> intro hω <;> linarith
  rwa [hset]

/-- **Azuma–Hoeffding inequality for supermartingales (constant increment bound)**: dual to
`Submartingale.measureReal_sub_le_neg_le_exp_const`. -/
theorem Supermartingale.measureReal_sub_ge_le_exp_const [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    {p : ℝ} (hp : 0 ≤ p) (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ p)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X T ω - X 0 ω} ≤
      Real.exp (-ε ^ 2 / (2 * (T : ℝ) * p ^ 2)) := by
  let b : ℕ → ℝ≥0 := fun _ ↦ ⟨p, hp⟩
  have h := hX.measureReal_sub_ge_le_exp (b := b) T hbound hε
  refine h.trans_eq ?_
  have hb : ∀ k, (b k : ℝ) = p := fun _ ↦ rfl
  simp [hb, ← mul_assoc]

end AzumaHoeffding

/-! ### Conditional-indicator submartingale and tail helpers -/

section ConditionalIndicator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `I : ℕ → Ω → ℝ` is shifted-adapted (`StronglyMeasurable[ℱ (k + 1)] (I k)`),
integrable, and satisfies conditional lower bound `p ≤ μ[I k | ℱ k]` `μ`-a.e., then the
compensated partial sum `n ↦ (∑ k ∈ Finset.range n, I k) - n * p` is a `Submartingale` with
respect to `(ℱ, μ)`. -/
theorem submartingale_sum_sub_mul_of_condExp_ge [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → ℝ} {p : ℝ}
    (hI_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (I k))
    (hI_int : ∀ k, Integrable (I k) μ)
    (hI_ge : ∀ k, (fun _ ↦ p) ≤ᵐ[μ] μ[I k | ℱ k]) :
    Submartingale (fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * p) ℱ μ := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * p
  have hadp : StronglyAdapted ℱ X := fun n ↦ by
    have hsum : StronglyMeasurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, I k ω) := by
      have hfn : (fun ω ↦ ∑ k ∈ Finset.range n, I k ω) = ∑ k ∈ Finset.range n, I k := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hI_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    exact hsum.sub stronglyMeasurable_const
  have hint : ∀ n, Integrable (X n) μ := fun n ↦ by
    have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, I k ω) μ := by
      have hfn : (fun ω ↦ ∑ k ∈ Finset.range n, I k ω) = ∑ k ∈ Finset.range n, I k := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      exact integrable_finsetSum' _ fun k _ ↦ hI_int k
    exact hsum.sub (integrable_const _)
  refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
  have hstep : X (k + 1) - X k = fun ω ↦ I k ω - p := by
    ext ω
    simp only [X, Pi.sub_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [hstep]
  have hsub :
      μ[fun ω ↦ I k ω - p | ℱ k] =ᵐ[μ] μ[I k | ℱ k] - μ[fun _ : Ω ↦ p | ℱ k] :=
    condExp_sub (hI_int k) (integrable_const p) (ℱ k)
  rw [condExp_const (ℱ.le k)] at hsub
  filter_upwards [hsub, hI_ge k] with ω h1 h2
  simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- Dual to `submartingale_sum_sub_mul_of_condExp_ge`: if `μ[I k | ℱ k] ≤ p` `μ`-a.e., then
`n ↦ (∑ k ∈ Finset.range n, I k) - n * p` is a `Supermartingale` for `(ℱ, μ)`. -/
theorem supermartingale_sum_sub_mul_of_condExp_le [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → ℝ} {p : ℝ}
    (hI_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (I k))
    (hI_int : ∀ k, Integrable (I k) μ)
    (hI_le : ∀ k, μ[I k | ℱ k] ≤ᵐ[μ] fun _ ↦ p) :
    Supermartingale (fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * p) ℱ μ := by
  have hneg : ∀ k, (fun _ ↦ -p) ≤ᵐ[μ] μ[-I k | ℱ k] := fun k ↦ by
    filter_upwards [condExp_neg (I k) (ℱ k), hI_le k] with ω h1 h2
    simp only [Pi.neg_apply] at h1 h2
    linarith
  have hsub := submartingale_sum_sub_mul_of_condExp_ge
    (fun k ↦ (hI_meas k).neg) (fun k ↦ (hI_int k).neg) hneg
  have heq : (fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * p) =
      -(fun n ω ↦ (∑ k ∈ Finset.range n, (-I k) ω) - (n : ℝ) * (-p)) := by
    ext n ω
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  rw [heq]
  exact hsub.neg

/-- **Conditional-indicator Azuma–Hoeffding lower tail bound** (non-strict threshold): if
`I : ℕ → Ω → ℝ` is shifted-adapted (`StronglyMeasurable[ℱ (k + 1)] (I k)`), integrable,
takes values in `[0, 1]` `μ`-a.e. for `k < T`, and satisfies `p ≤ μ[I k | ℱ k]` `μ`-a.e. with
`1 / 2 ≤ p`, then for any `q ≤ p`,
`μ.real {ω | ∑ k ∈ Finset.range T, I k ω ≤ q * T}` is at most
`Real.exp (-((p - q) * T) ^ 2 / (2 * T * p ^ 2))`. -/
theorem measureReal_sum_range_le_mul_le_exp_of_condExp_ge [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → ℝ} {p q : ℝ} (T : ℕ)
    (hp_half : 1 / 2 ≤ p) (hq : q ≤ p)
    (hI_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (I k))
    (hI_int : ∀ k, Integrable (I k) μ)
    (hI_mem : ∀ k < T, ∀ᵐ ω ∂μ, I k ω ∈ Set.Icc 0 1)
    (hI_ge : ∀ k, (fun _ ↦ p) ≤ᵐ[μ] μ[I k | ℱ k]) :
    μ.real {ω | ∑ k ∈ Finset.range T, I k ω ≤ q * (T : ℝ)} ≤
      Real.exp (-((p - q) * (T : ℝ)) ^ 2 / (2 * (T : ℝ) * p ^ 2)) := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * p
  have hX := submartingale_sum_sub_mul_of_condExp_ge hI_meas hI_int hI_ge
  have hp_nonneg : 0 ≤ p := by linarith
  have hbound : ∀ k < T, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ p := fun k hk ↦ by
    filter_upwards [hI_mem k hk] with ω hω
    have hdiff : X (k + 1) ω - X k ω = I k ω - p := by
      simp only [X, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, abs_le]
    constructor <;> linarith [hω.1, hω.2]
  have hε : 0 ≤ (p - q) * (T : ℝ) := mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg T)
  have h := hX.measureReal_sub_le_neg_le_exp_const hp_nonneg T hbound hε
  have hset : {ω | ∑ k ∈ Finset.range T, I k ω ≤ q * (T : ℝ)} =
      {ω | X T ω - X 0 ω ≤ -((p - q) * (T : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      zero_mul, sub_self, sub_zero]
    constructor <;> intro hω <;> linarith
  rwa [hset]

/-- **Conditional-indicator Azuma–Hoeffding lower tail bound** (strict threshold): under the
hypotheses of `measureReal_sum_range_le_mul_le_exp_of_condExp_ge`,
`μ.real {ω | ∑ k ∈ Finset.range T, I k ω < q * T}` is at most
`Real.exp (-((p - q) * T) ^ 2 / (2 * T * p ^ 2))`. -/
theorem measureReal_sum_range_lt_mul_le_exp_of_condExp_ge [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → ℝ} {p q : ℝ} (T : ℕ)
    (hp_half : 1 / 2 ≤ p) (hq : q ≤ p)
    (hI_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (I k))
    (hI_int : ∀ k, Integrable (I k) μ)
    (hI_mem : ∀ k < T, ∀ᵐ ω ∂μ, I k ω ∈ Set.Icc 0 1)
    (hI_ge : ∀ k, (fun _ ↦ p) ≤ᵐ[μ] μ[I k | ℱ k]) :
    μ.real {ω | ∑ k ∈ Finset.range T, I k ω < q * (T : ℝ)} ≤
      Real.exp (-((p - q) * (T : ℝ)) ^ 2 / (2 * (T : ℝ) * p ^ 2)) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (measureReal_sum_range_le_mul_le_exp_of_condExp_ge T hp_half hq
      hI_meas hI_int hI_mem hI_ge)

end ConditionalIndicator

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def azumaCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure azumaCoinMeasure := by
  dsimp only [azumaCoinMeasure]
  infer_instance

private def azumaCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]

private lemma stronglyMeasurable_bool_succ (f : Bool → ℝ) (k : ℕ) :
    StronglyMeasurable[azumaCoinFiltration (k + 1)] f := by
  change StronglyMeasurable f
  exact (measurable_of_finite f).stronglyMeasurable

private lemma adapted_azumaCoinFiltration {X : ℕ → Bool → ℝ}
    (h0 : ∃ c, X 0 = fun _ ↦ c) : StronglyAdapted azumaCoinFiltration X := fun n ↦ by
  cases n with
  | zero =>
    rcases h0 with ⟨c, hc⟩
    change StronglyMeasurable[⊥] (X 0)
    rw [hc]
    exact stronglyMeasurable_const
  | succ k => exact stronglyMeasurable_bool_succ (X (k + 1)) k

/-- Positive `[Nontrivial]` fair-coin witness on `Bool` realizing
`Submartingale.measureReal_sub_le_neg_le_exp_const`: a strict non-constant submartingale with
`X 1 true ≠ X 1 false`, increments bounded by `2`, and strictly positive lower-tail probability
`1 / 2 ≤ Real.exp (-1 ^ 2 / (2 * 1 * 2 ^ 2))`. -/
theorem exists_nontrivial_submartingale_azuma_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Submartingale X ℱ μ ∧
      X 1 true ≠ X 1 false ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (2 : ℝ)) ∧
      0 < μ.real {ω | X 1 ω - X 0 ω ≤ -1} ∧
      μ.real {ω | X 1 ω - X 0 ω ≤ -1} ≤
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 : ℝ) * 2 ^ 2)) := by
  let X : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 2 else -1
  have hadp : StronglyAdapted azumaCoinFiltration X :=
    adapted_azumaCoinFiltration ⟨0, rfl⟩
  have hint : ∀ n, Integrable (X n) azumaCoinMeasure := fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hsub : Submartingale X azumaCoinFiltration azumaCoinMeasure := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[fun ω ↦ X 1 ω - X 0 ω | ⊥]
      have hconst : azumaCoinMeasure[fun ω ↦ X 1 ω - X 0 ω | ⊥] =
          fun _ ↦ ∫ ω, (X 1 ω - X 0 ω) ∂azumaCoinMeasure := by
        simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ ↦ ?_
      have hval : ∫ ω, (X 1 ω - X 0 ω) ∂azumaCoinMeasure = (1 / 2 : ℝ) := by
        simp only [X, ↓reduceIte, one_ne_zero, sub_zero]
        dsimp only [azumaCoinMeasure]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]
      norm_num
    | succ k =>
      have h0 : X (k + 1 + 1) - X (k + 1) = 0 := by
        ext b; simp [X]
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[X (k + 1 + 1) - X (k + 1) | azumaCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hbound :
      ∀ k < 1, ∀ᵐ ω ∂azumaCoinMeasure, |X (k + 1) ω - X k ω| ≤ (2 : ℝ) := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    refine ae_of_all _ fun b ↦ ?_
    cases b <;> norm_num [X]
  have hset : {ω : Bool | X 1 ω - X 0 ω ≤ -1} = {false} := by
    ext b
    cases b <;> simp [X]; norm_num
  have hprob : azumaCoinMeasure.real {ω | X 1 ω - X 0 ω ≤ -1} = 1 / 2 := by
    rw [hset]
    dsimp only [azumaCoinMeasure]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    norm_num
  refine ⟨azumaCoinMeasure, azumaCoinFiltration, X, inferInstance, hsub,
    by simp [X]; norm_num, hbound, ?_, ?_⟩
  · rw [hprob]; norm_num
  · simpa using hsub.measureReal_sub_le_neg_le_exp_const (by norm_num : (0 : ℝ) ≤ 2) 1 hbound
      (by norm_num : (0 : ℝ) ≤ 1)

/-- Positive `[Nontrivial]` fair-coin witness on `Bool` realizing
`submartingale_sum_sub_mul_of_condExp_ge` with a non-constant indicator `I 0 true ≠ I 0 false`. -/
theorem exists_nontrivial_submartingale_sum_sub_mul_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (I : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      I 0 true ≠ I 0 false ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (I k)) ∧
      (∀ k, Integrable (I k) μ) ∧
      (∀ k, (fun _ ↦ (1 / 2 : ℝ)) ≤ᵐ[μ] μ[I k | ℱ k]) ∧
      Submartingale
        (fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * (1 / 2)) ℱ μ := by
  let I : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then (if b then 1 else 0) else 1
  have hmeas : ∀ k, StronglyMeasurable[azumaCoinFiltration (k + 1)] (I k) :=
    fun k ↦ stronglyMeasurable_bool_succ (I k) k
  have hint : ∀ k, Integrable (I k) azumaCoinMeasure := fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hge : ∀ k, (fun _ ↦ (1 / 2 : ℝ)) ≤ᵐ[azumaCoinMeasure]
      azumaCoinMeasure[I k | azumaCoinFiltration k] := fun k ↦ by
    cases k with
    | zero =>
      change (fun _ ↦ (1 / 2 : ℝ)) ≤ᵐ[azumaCoinMeasure] azumaCoinMeasure[I 0 | ⊥]
      have hconst : azumaCoinMeasure[I 0 | ⊥] = fun _ ↦ ∫ ω, I 0 ω ∂azumaCoinMeasure := by
        simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ ↦ ?_
      have hval : ∫ ω, I 0 ω ∂azumaCoinMeasure = (1 / 2 : ℝ) := by
        simp only [I, ↓reduceIte]
        dsimp only [azumaCoinMeasure]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]
    | succ k =>
      change (fun _ ↦ (1 / 2 : ℝ)) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[I (k + 1) | inferInstance]
      have h1 : I (k + 1) = fun _ ↦ (1 : ℝ) := by ext b; simp [I]
      rw [h1, condExp_const le_rfl]
      exact ae_of_all _ fun _ ↦ by norm_num
  exact ⟨azumaCoinMeasure, azumaCoinFiltration, I, inferInstance, by norm_num [I], hmeas, hint,
    hge, submartingale_sum_sub_mul_of_condExp_ge hmeas hint hge⟩

/-- Sharpness witness on `Bool` showing the `Submartingale` hypothesis cannot be dropped from
`Submartingale.measureReal_sub_le_neg_le_exp_const`: a bounded-increment supermartingale with
`X 1 true ≠ X 1 false` violates the submartingale lower-tail bound. -/
theorem exists_nontrivial_supermartingale_violating_submartingale_azuma :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Supermartingale X ℱ μ ∧
      ¬ Submartingale X ℱ μ ∧
      X 1 true ≠ X 1 false ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ (3 : ℝ)) ∧
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 : ℝ) * 3 ^ 2)) <
        μ.real {ω | X 1 ω - X 0 ω ≤ -1} := by
  let X : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then -1 else -3
  have hadp : StronglyAdapted azumaCoinFiltration X :=
    adapted_azumaCoinFiltration ⟨0, rfl⟩
  have hint : ∀ n, Integrable (X n) azumaCoinMeasure := fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hsup : Supermartingale X azumaCoinFiltration azumaCoinMeasure := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[fun ω ↦ X 0 ω - X 1 ω | ⊥]
      have hconst : azumaCoinMeasure[fun ω ↦ X 0 ω - X 1 ω | ⊥] =
          fun _ ↦ ∫ ω, (X 0 ω - X 1 ω) ∂azumaCoinMeasure := by
        simp [condExp_bot]
      rw [hconst]
      refine ae_of_all _ fun _ ↦ ?_
      have hval : ∫ ω, (X 0 ω - X 1 ω) ∂azumaCoinMeasure = 2 := by
        simp only [X, ↓reduceIte, one_ne_zero, zero_sub]
        dsimp only [azumaCoinMeasure]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]
      norm_num
    | succ k =>
      have h0 : X (k + 1) - X (k + 1 + 1) = 0 := by
        ext b; simp [X]
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[X (k + 1) - X (k + 1 + 1) | azumaCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hnot : ¬ Submartingale X azumaCoinFiltration azumaCoinMeasure := by
    intro hsub
    have hle := hsub.setIntegral_le (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hle
    have h0 : ∫ ω, X 0 ω ∂azumaCoinMeasure = 0 := by simp [X]
    have h1 : ∫ ω, X 1 ω ∂azumaCoinMeasure = -2 := by
      simp only [X, one_ne_zero, ↓reduceIte]
      dsimp only [azumaCoinMeasure]
      rw [ProbabilityTheory.integral_bernoulliMeasure]
      norm_num
    linarith
  have hbound :
      ∀ k < 1, ∀ᵐ ω ∂azumaCoinMeasure, |X (k + 1) ω - X k ω| ≤ (3 : ℝ) := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    refine ae_of_all _ fun b ↦ ?_
    cases b <;> norm_num [X]
  have hset : {ω : Bool | X 1 ω - X 0 ω ≤ -1} = Set.univ := by
    ext b
    cases b <;> simp [X]
  have hprob : azumaCoinMeasure.real {ω | X 1 ω - X 0 ω ≤ -1} = 1 := by
    rw [hset, Measure.real, measure_univ, ENNReal.toReal_one]
  refine ⟨azumaCoinMeasure, azumaCoinFiltration, X, inferInstance, hsup, hnot,
    by simp [X], hbound, ?_⟩
  rw [hprob, Real.exp_lt_one_iff]
  norm_num

/-- Sharpness witness on `Bool` showing the increment bound `|X (k + 1) - X k| ≤ p` cannot be
dropped from `Submartingale.measureReal_sub_le_neg_le_exp_const`: a fair-coin martingale with
step size `2` violates the `p = 1` Azuma–Hoeffding bound. -/
theorem exists_nontrivial_unbounded_martingale_violating_azuma :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      X 1 true ≠ X 1 false ∧
      Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) * 1 ^ 2)) <
        μ.real {ω | X 1 ω - X 0 ω ≤ -2} := by
  let X : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 2 else -2
  have hadp : StronglyAdapted azumaCoinFiltration X :=
    adapted_azumaCoinFiltration ⟨0, rfl⟩
  have hint : ∀ n, Integrable (X n) azumaCoinMeasure := fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hsub : Submartingale X azumaCoinFiltration azumaCoinMeasure := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[fun ω ↦ X 1 ω - X 0 ω | ⊥]
      have hconst : azumaCoinMeasure[fun ω ↦ X 1 ω - X 0 ω | ⊥] =
          fun _ ↦ ∫ ω, (X 1 ω - X 0 ω) ∂azumaCoinMeasure := by
        simp [condExp_bot]
      rw [hconst]
      have hval : ∫ ω, (X 1 ω - X 0 ω) ∂azumaCoinMeasure = 0 := by
        simp only [X, ↓reduceIte, one_ne_zero, sub_zero]
        dsimp only [azumaCoinMeasure]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]
      exact EventuallyLE.rfl
    | succ k =>
      have h0 : X (k + 1 + 1) - X (k + 1) = 0 := by ext b; simp [X]
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[X (k + 1 + 1) - X (k + 1) | azumaCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hsup : Supermartingale X azumaCoinFiltration azumaCoinMeasure := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[fun ω ↦ X 0 ω - X 1 ω | ⊥]
      have hconst : azumaCoinMeasure[fun ω ↦ X 0 ω - X 1 ω | ⊥] =
          fun _ ↦ ∫ ω, (X 0 ω - X 1 ω) ∂azumaCoinMeasure := by
        simp [condExp_bot]
      rw [hconst]
      have hval : ∫ ω, (X 0 ω - X 1 ω) ∂azumaCoinMeasure = 0 := by
        simp only [X, ↓reduceIte, one_ne_zero, zero_sub]
        dsimp only [azumaCoinMeasure]
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hval]
      exact EventuallyLE.rfl
    | succ k =>
      have h0 : X (k + 1) - X (k + 1 + 1) = 0 := by ext b; simp [X]
      change (0 : Bool → ℝ) ≤ᵐ[azumaCoinMeasure]
        azumaCoinMeasure[X (k + 1) - X (k + 1 + 1) | azumaCoinFiltration (k + 1)]
      rw [h0, condExp_zero]
  have hmg : Martingale X azumaCoinFiltration azumaCoinMeasure :=
    martingale_iff.mpr ⟨hsup, hsub⟩
  have hset : {ω : Bool | X 1 ω - X 0 ω ≤ -2} = {false} := by
    ext b
    cases b <;> simp [X]
  have hprob : azumaCoinMeasure.real {ω | X 1 ω - X 0 ω ≤ -2} = 1 / 2 := by
    rw [hset]
    dsimp only [azumaCoinMeasure]
    rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    norm_num
  refine ⟨azumaCoinMeasure, azumaCoinFiltration, X, inferInstance, hmg,
    by simp [X]; norm_num, ?_⟩
  rw [hprob]
  have hexp : Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 : ℝ) * 1 ^ 2)) = Real.exp (-2) := by
    congr 1; norm_num
  rw [hexp, Real.exp_neg]
  have he2 : (2 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
  linarith

/-- Sharpness witness on `Bool` showing the conditional lower bound
`(fun _ ↦ p) ≤ᵐ[μ] μ[I k | ℱ k]` cannot be dropped from
`submartingale_sum_sub_mul_of_condExp_ge`. -/
theorem exists_nontrivial_not_submartingale_of_condExp_lt :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (I : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      I 0 true ≠ I 0 false ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (I k)) ∧
      (∀ k, Integrable (I k) μ) ∧
      ¬ Submartingale
        (fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * (3 / 4)) ℱ μ := by
  let I : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hmeas : ∀ k, StronglyMeasurable[azumaCoinFiltration (k + 1)] (I k) :=
    fun k ↦ stronglyMeasurable_bool_succ (I k) k
  have hint : ∀ k, Integrable (I k) azumaCoinMeasure := fun _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hnot : ¬ Submartingale
      (fun n ω ↦ (∑ k ∈ Finset.range n, I k ω) - (n : ℝ) * (3 / 4))
      azumaCoinFiltration azumaCoinMeasure := by
    intro hsub
    have hle := hsub.setIntegral_le (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      zero_mul, sub_self, integral_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
      one_mul] at hle
    have h1 : ∫ ω, (I 0 ω - 3 / 4) ∂azumaCoinMeasure = -(1 / 4 : ℝ) := by
      rw [integral_sub (hint 0) (integrable_const _)]
      dsimp only [I, azumaCoinMeasure]
      rw [ProbabilityTheory.integral_bernoulliMeasure, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one]
      simp only [smul_eq_mul]
      norm_num
    linarith
  exact ⟨azumaCoinMeasure, azumaCoinFiltration, I, inferInstance, by norm_num [I], hmeas, hint,
    hnot⟩

end Witnesses

end MeasureTheory
