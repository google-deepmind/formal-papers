module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's Inequality for Bounded Independent Random Variables

One-sided, two-sided, and empirical-mean Hoeffding concentration inequalities for finite families of
independent almost-surely `[a, b]`-bounded random variables on top of Mathlib's sub-Gaussian MGF
API (`Mathlib.Probability.Moments.SubGaussian`):

1. **Finite-sum Hoeffding tail bounds**:
   - `ProbabilityTheory.hoeffding_sum_sub_integral_ge_le` and
     `ProbabilityTheory.hoeffding_sum_sub_integral_le_neg_le`: upper and lower tail bounds
     `P.real {ω | t ≤ ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)} ≤ exp (-2 * t ^ 2 / (#s * (b - a) ^ 2))`
     and the symmetric lower-tail inequality.
   - `ProbabilityTheory.hoeffding_sum_abs_sub_integral_ge_le`: two-sided tail bound
     `P.real {ω | t ≤ |∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)|} ≤ 2 * exp (...)`.
2. **Empirical-mean Hoeffding inequalities**:
   - `ProbabilityTheory.hoeffding_empiricalMean_ge_le`,
     `ProbabilityTheory.hoeffding_empiricalMean_le_neg_le`, and
     `ProbabilityTheory.hoeffding_empiricalMean_abs_ge_le`: upper, lower, and two-sided tail bounds
     for empirical averages of `n` independent `[a, b]`-bounded observations (covering both `n = 0`
     and `0 < n`).
   - `ProbabilityTheory.hoeffding_mean_lt_empiricalMean_add` and
     `ProbabilityTheory.hoeffding_mean_le_empiricalMean_add`: high-probability upper confidence
     bounds on the common expectation `μ` in terms of the empirical mean plus slack `t`.
3. **Nontrivial witness**:
   - `ProbabilityTheory.exists_nontrivial_hoeffding_witness`: concrete `[Nontrivial]` witness on
     `Fin 2 → Bool` under fair coin flips jointly verifying non-vacuity of the Hoeffding bounds.

## Main declarations

- `ProbabilityTheory.hoeffding_sum_sub_integral_ge_le`,
  `ProbabilityTheory.hoeffding_sum_sub_integral_le_neg_le`,
  `ProbabilityTheory.hoeffding_sum_abs_sub_integral_ge_le`.
- `ProbabilityTheory.hoeffding_empiricalMean_ge_le`,
  `ProbabilityTheory.hoeffding_empiricalMean_le_neg_le`,
  `ProbabilityTheory.hoeffding_empiricalMean_abs_ge_le`.
- `ProbabilityTheory.hoeffding_mean_lt_empiricalMean_add`,
  `ProbabilityTheory.hoeffding_mean_le_empiricalMean_add`.
- `ProbabilityTheory.exists_nontrivial_hoeffding_witness`.

## References

* A. A. Balinsky, A. D. Balinsky, *When Can We Reuse a Calibration Set for Multiple Conformal
  Predictions?*, arXiv:2506.19689 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

/-! ### Finite-sum Hoeffding tail bounds -/

section SumBounds

/-- **One-sided upper-tail Hoeffding inequality** for a finite sum of independent random
variables `Z i` taking values in `Set.Icc a b` almost surely. -/
theorem hoeffding_sum_sub_integral_ge_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i ∈ s, AEMeasurable (Z i) P)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)} ≤
      Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hY_indep : iIndepFun (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂P) P :=
    h_indep.comp (fun i x ↦ x - ∫ ω', Z i ω' ∂P)
      (fun _ ↦ measurable_id.sub measurable_const)
  have hY_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂P) c P :=
    fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_mem i hi)
  have h_bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hY_indep (c := fun _ ↦ c) hY_subG ht
  refine h_bound.trans_eq ?_
  have h_nnnorm : (‖b - a‖₊ : ℝ) = b - a := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  have h_den : (2 : ℝ) * ∑ _i ∈ s, (c : ℝ) = ((s.card : ℝ) * (b - a) ^ 2) / 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, h_nnnorm,
      Finset.sum_const, nsmul_eq_mul]
    ring
  push_cast
  rw [h_den, div_div_eq_mul_div]
  ring_nf

/-- **One-sided lower-tail Hoeffding inequality** for a finite sum of independent random
variables `Z i` taking values in `Set.Icc a b` almost surely. -/
theorem hoeffding_sum_sub_integral_le_neg_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i ∈ s, AEMeasurable (Z i) P)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  have h_neg_indep : iIndepFun (fun i ω ↦ -Z i ω) P :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_neg_meas : ∀ i ∈ s, AEMeasurable (fun ω ↦ -Z i ω) P :=
    fun i hi ↦ (h_meas i hi).neg
  have h_neg_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, -Z i ω ∈ Set.Icc (-b) (-a) :=
    fun i hi ↦ (h_mem i hi).mono fun ω hω ↦ ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have h_bound := hoeffding_sum_sub_integral_ge_le (s := s)
    h_neg_indep h_neg_meas h_neg_mem (neg_le_neg hab) ht
  have h_set : {ω | ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} =
      {ω | t ≤ ∑ i ∈ s, (-Z i ω - ∫ ω', -Z i ω' ∂P)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, integral_neg, sub_neg_eq_add]
    have h_sum : ∑ i ∈ s, (-Z i ω + ∫ ω', Z i ω' ∂P) =
        -∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h_sum, le_neg]
  have h_sq : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
  rw [h_sq] at h_bound
  rwa [h_set]

/-- **Two-sided Hoeffding inequality** for a finite sum of independent random variables `Z i`
taking values in `Set.Icc a b` almost surely. -/
theorem hoeffding_sum_abs_sub_integral_ge_le
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} {s : Finset ι} {a b t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i ∈ s, AEMeasurable (Z i) P)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_sub : {ω | t ≤ |∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)|} ⊆
      {ω | t ≤ ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)} ∪
        {ω | ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} := by
    intro ω hω
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hω) with h | h
    · exact Or.inl h
    · exact Or.inr (le_neg.mp h)
  have h_union := (measureReal_mono h_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have h_up := hoeffding_sum_sub_integral_ge_le h_indep h_meas h_mem hab ht
  have h_lo := hoeffding_sum_sub_integral_le_neg_le h_indep h_meas h_mem hab ht
  linarith

end SumBounds

/-! ### Empirical-mean Hoeffding inequalities -/

section EmpiricalMeanBounds

/-- **Upper-tail empirical-mean Hoeffding inequality** for `n` independent random variables
taking values in `Set.Icc a b` almost surely. -/
theorem hoeffding_empiricalMean_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {a b t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i, AEMeasurable (Z i) P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P)} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    exact measureReal_le_one
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h_set : {ω | t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P)} =
        {ω | (n : ℝ) * t ≤ ∑ i ∈ Finset.univ, (Z i ω - ∫ ω', Z i ω' ∂P)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [le_inv_mul_iff₀ hn_pos, mul_comm]
    have h_bound := hoeffding_sum_sub_integral_ge_le (s := Finset.univ)
      h_indep (fun i _ ↦ h_meas i) (fun i _ ↦ h_mem i) hab (mul_nonneg hn_pos.le ht)
    have h_exp : -2 * ((n : ℝ) * t) ^ 2 / (((Finset.univ : Finset (Fin n)).card : ℝ) *
        (b - a) ^ 2) = -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 := by
      simp only [Finset.card_univ, Fintype.card_fin]
      have h_num : -2 * ((n : ℝ) * t) ^ 2 = (n : ℝ) * (-2 * (n : ℝ) * t ^ 2) := by ring
      rw [h_num, mul_div_mul_left _ _ hn_pos.ne']
    rw [h_exp] at h_bound
    rwa [h_set]

/-- **Lower-tail empirical-mean Hoeffding inequality** for `n` independent random variables
taking values in `Set.Icc a b` almost surely. -/
theorem hoeffding_empiricalMean_le_neg_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {a b t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i, AEMeasurable (Z i) P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    P.real {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    exact measureReal_le_one
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h_set : {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} =
        {ω | ∑ i ∈ Finset.univ, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -((n : ℝ) * t)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [inv_mul_le_iff₀ hn_pos, mul_neg]
    have h_bound := hoeffding_sum_sub_integral_le_neg_le (s := Finset.univ)
      h_indep (fun i _ ↦ h_meas i) (fun i _ ↦ h_mem i) hab (mul_nonneg hn_pos.le ht)
    have h_exp : -2 * ((n : ℝ) * t) ^ 2 / (((Finset.univ : Finset (Fin n)).card : ℝ) *
        (b - a) ^ 2) = -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 := by
      simp only [Finset.card_univ, Fintype.card_fin]
      have h_num : -2 * ((n : ℝ) * t) ^ 2 = (n : ℝ) * (-2 * (n : ℝ) * t ^ 2) := by ring
      rw [h_num, mul_div_mul_left _ _ hn_pos.ne']
    rw [h_exp] at h_bound
    rwa [h_set]

/-- **Two-sided empirical-mean Hoeffding inequality** for `n` independent random variables
taking values in `Set.Icc a b` almost surely. -/
theorem hoeffding_empiricalMean_abs_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {a b t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i, AEMeasurable (Z i) P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_sub : {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P)|} ⊆
      {ω | t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P)} ∪
        {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} := by
    intro ω hω
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hω) with h | h
    · exact Or.inl h
    · exact Or.inr (le_neg.mp h)
  have h_union := (measureReal_mono h_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have h_up := hoeffding_empiricalMean_ge_le h_indep h_meas h_mem hab ht
  have h_lo := hoeffding_empiricalMean_le_neg_le h_indep h_meas h_mem hab ht
  linarith

/-- High-probability strict lower confidence bound for the empirical mean plus slack `t` above
the common expectation `μ`. -/
theorem hoeffding_mean_lt_empiricalMean_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {a b μ t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i, AEMeasurable (Z i) P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, Z i ω ∂P = μ) (ht : 0 ≤ t) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P.real {ω | μ < (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω + t} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero, sub_self]
    exact measureReal_nonneg
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let E : Set Ω := {ω | μ < (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω + t}
    have h_sum_meas : AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω + t) P :=
      ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ h_meas i).const_mul _).add_const _
    have hE_null : NullMeasurableSet E P :=
      nullMeasurableSet_lt aemeasurable_const h_sum_meas
    have h_compl_eq : Eᶜ =
        {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂P) ≤ -t} := by
      ext ω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, h_mean,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
      constructor <;> intro h <;> linarith
    have h_tail := hoeffding_empiricalMean_le_neg_le h_indep h_meas h_mem hab ht
    rw [← h_compl_eq, probReal_compl_eq_one_sub₀ hE_null] at h_tail
    linarith

/-- High-probability non-strict lower confidence bound for the empirical mean plus slack `t`
above the common expectation `μ`. -/
theorem hoeffding_mean_le_empiricalMean_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} {a b μ t : ℝ}
    (h_indep : iIndepFun Z P)
    (h_meas : ∀ i, AEMeasurable (Z i) P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    (hab : a ≤ b) (h_mean : ∀ i, ∫ ω, Z i ω ∂P = μ) (ht : 0 ≤ t) :
    1 - Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      P.real {ω | μ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω + t} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (hoeffding_mean_lt_empiricalMean_add h_indep h_meas h_mem hab h_mean ht).trans
    (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt))

end EmpiricalMeanBounds

/-! ### Nontrivial witness -/

section Witness

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- Concrete `[Nontrivial]` non-vacuity witness for Hoeffding's empirical-mean inequalities on
`n = 2` independent fair coin flips in `[0, 1]` with slack `t = 1 / 2`. -/
theorem exists_nontrivial_hoeffding_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
        iIndepFun Z P ∧
        (∀ i, AEMeasurable (Z i) P) ∧
        (∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i, ∫ ω, Z i ω ∂P = (1 / 2 : ℝ)) ∧
        0 < 1 - Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) ∧
        P.real {ω | (1 / 2 : ℝ) ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (Z i ω - ∫ ω', Z i ω' ∂P)} ≤
          Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) ∧
        1 - Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) ≤
          P.real {ω | (1 / 2 : ℝ) < (2 : ℝ)⁻¹ * ∑ i : Fin 2, Z i ω + (1 / 2 : ℝ)} := by
  have h_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Z : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ f (ω i)
  have h_indep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ ↦ f) fun _ ↦ (measurable_of_finite f).aemeasurable
  have h_meas : ∀ i, AEMeasurable (Z i) P :=
    fun i ↦ ((measurable_of_finite f).comp (measurable_pi_apply i)).aemeasurable
  have h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ae_of_all _ fun ω ↦ by dsimp [Z, f]; split_ifs <;> norm_num
  have h_mean : ∀ i, ∫ ω, Z i ω ∂P = (1 / 2 : ℝ) := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) i
    change ∫ ω, f (ω i) ∂P = 1 / 2
    rw [← integral_map hmp.measurable.aemeasurable
      (measurable_of_finite f).aestronglyMeasurable, hmp.map_eq, integral_fairCoinMeasure]
    norm_num [f]
  have h_pos : 0 < 1 - Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) := by
    have heq : (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0 : ℝ) ^ 2) = -1 := by norm_num
    rw [heq, Real.exp_neg, inv_eq_one_div]
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hlt : (1 : ℝ) / Real.exp 1 < 1 / 2 := one_div_lt_one_div_of_lt (by positivity) h2
    linarith
  exact ⟨P, hP, Z, inferInstance, inferInstance, h_indep, h_meas, h_mem, h_mean, h_pos,
    hoeffding_empiricalMean_ge_le h_indep h_meas h_mem (by norm_num) (by norm_num),
    hoeffding_mean_lt_empiricalMean_add h_indep h_meas h_mem (by norm_num) h_mean (by norm_num)⟩

end Witness

end ProbabilityTheory
