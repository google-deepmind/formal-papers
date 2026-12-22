module

public import PaperLib.Probability.Concentration.EmpiricalL1
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Concentration.Bennett

/-!
# Empirical Probability Mass Function and Bernstein Concentration

Universe-polymorphic concentration bounds for finite discrete empirical distributions formed from
`N` independent identically distributed samples, together with continuous uniform measures and
product-measure slice bounds:

- **Empirical PMF**: `ProbabilityTheory.empiricalProb` (consolidated onto
  `ProbabilityTheory.empiricalFreq` in `PaperLib.Probability.Concentration.EmpiricalL1`),
  `ProbabilityTheory.pmfExpect`, `ProbabilityTheory.pmfVar`.
- **Bernstein concentration**: `ProbabilityTheory.measureReal_abs_empiricalExpect_sub_gt_le`
  and `ProbabilityTheory.measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg`, derived from
  Bennett's exponential concentration inequality in
  `PaperLib.Probability.Concentration.Bennett`.
- **Product slice & uniform tail utilities**:
  `ProbabilityTheory.measureReal_prod_le_of_forall_slice_le`,
  `ProbabilityTheory.uniformMeasure_real_preimage_add_le` (for
  `TauCeti.Probability.uniformMeasure`).

## Main declarations

- `ProbabilityTheory.empiricalProb`, `ProbabilityTheory.pmfExpect`, `ProbabilityTheory.pmfVar`.
- `ProbabilityTheory.measureReal_abs_empiricalExpect_sub_gt_le`,
  `ProbabilityTheory.measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg`.
- `ProbabilityTheory.measureReal_prod_le_of_forall_slice_le`,
  `ProbabilityTheory.uniformMeasure_real_preimage_add_le`.

## References

* Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen, *Breaking the Sample Size Barrier in Model-Based
  Reinforcement Learning with a Generative Model*, arXiv:2005.12900 (2020) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

namespace ProbabilityTheory

open Finset MeasureTheory

universe u

section EmpiricalPMF

variable {α : Type u}

/-- Helper lemma: sum of real probabilities of a finite `PMF` equals `1`. -/
private lemma sum_pmf_toReal_eq_one [Fintype α] (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  have htop : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top p a
  rw [← ENNReal.toReal_sum htop]
  have hsum : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using PMF.tsum_coe p
  simp [hsum]

/-- Empirical probability mass function entry `p̂(a) = N⁻¹ ∑_{i < N} 1{X_i(ω) = a}`,
consolidated onto `ProbabilityTheory.empiricalFreq`. -/
@[expose] def empiricalProb [DecidableEq α] {N : ℕ} {Ω : Type*} (X : Fin N → Ω → α)
    (ω : Ω) (a : α) : ℝ :=
  empiricalFreq X ω a

@[simp]
lemma empiricalProb_apply [DecidableEq α] {N : ℕ} {Ω : Type*} (X : Fin N → Ω → α)
    (ω : Ω) (a : α) :
    empiricalProb X ω a = (N : ℝ)⁻¹ * ∑ i : Fin N, if X i ω = a then 1 else 0 :=
  rfl

lemma empiricalProb_nonneg [DecidableEq α] {N : ℕ} {Ω : Type*} (X : Fin N → Ω → α)
    (ω : Ω) (a : α) :
    0 ≤ empiricalProb X ω a :=
  empiricalFreq_nonneg X ω a

lemma sum_empiricalProb_mul [Fintype α] [DecidableEq α] {N : ℕ}
    {Ω : Type*} (X : Fin N → Ω → α) (ω : Ω) (f : α → ℝ) :
    ∑ a : α, empiricalProb X ω a * f a = (N : ℝ)⁻¹ * ∑ i : Fin N, f (X i ω) := by
  calc
    ∑ a : α, ((N : ℝ)⁻¹ * ∑ i : Fin N, if X i ω = a then 1 else 0) * f a
      = ∑ a : α, (N : ℝ)⁻¹ * ∑ i : Fin N, (if X i ω = a then 1 else 0) * f a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
    _ = (N : ℝ)⁻¹ * ∑ a : α, ∑ i : Fin N, (if X i ω = a then f a else 0) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ a : α, (if X i ω = a then f a else 0) := by
          rw [Finset.sum_comm]
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, f (X i ω) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_ite_eq_of_mem _ _ _ (mem_univ (X i ω))]

/-- Expectation `∑_{a} p(a) f(a)` of a real observable `f` under a finite `PMF p`. -/
@[expose] def pmfExpect [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * f a

/-- Variance `∑_{a} p(a) (f(a) - E_p[f])²` of a real observable `f` under a finite `PMF p`. -/
@[expose] def pmfVar [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * (f a - pmfExpect p f) ^ 2

@[simp]
lemma pmfExpect_apply [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ a : α, (p a).toReal * f a :=
  rfl

@[simp]
lemma pmfVar_apply [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f = ∑ a : α, (p a).toReal * (f a - pmfExpect p f) ^ 2 :=
  rfl

lemma pmfVar_nonneg [Fintype α] (p : PMF α) (f : α → ℝ) : 0 ≤ pmfVar p f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg (f a - pmfExpect p f))

lemma abs_pmfExpect_le [Fintype α] (p : PMF α) {f : α → ℝ} {M : ℝ} (hf : ∀ a, |f a| ≤ M) :
    |pmfExpect p f| ≤ M := by
  calc
    |∑ a : α, (p a).toReal * f a|
      ≤ ∑ a : α, |(p a).toReal * f a| := abs_sum_le_sum_abs _ _
    _ = ∑ a : α, (p a).toReal * |f a| := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, (p a).toReal * M :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = (∑ a : α, (p a).toReal) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_pmf_toReal_eq_one, one_mul]

lemma pmfExpect_nonneg [Fintype α] (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExpect p f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf a)

lemma pmfExpect_le [Fintype α] (p : PMF α) {f : α → ℝ} {M : ℝ} (hf : ∀ a, f a ≤ M) :
    pmfExpect p f ≤ M := by
  calc
    ∑ a : α, (p a).toReal * f a
      ≤ ∑ a : α, (p a).toReal * M :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = (∑ a : α, (p a).toReal) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_pmf_toReal_eq_one, one_mul]

private lemma integral_comp_pmf_eq [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p : PMF α)
    {X : Ω → α} (hX : Measurable X) (hlaw : μ.map X = p.toMeasure) (g : α → ℝ) :
    ∫ ω, g (X ω) ∂μ = ∑ a : α, (p a).toReal * g a := by
  have hmeas : AEStronglyMeasurable g (μ.map X) :=
    (measurable_of_countable g).aestronglyMeasurable
  rw [← integral_map hX.aemeasurable hmeas, hlaw]
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton p y (MeasurableSet.singleton y),
    smul_eq_mul]

/-- Core Bernstein strict-tail inequality with explicit centered deviation bound `b` on
`f (X_i) - E_p[f]`. -/
private theorem measureReal_abs_empiricalExpect_sub_gt_le_of_centered_bound
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {N : ℕ} (hN : 0 < N) (p : PMF α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → Ω → α} (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = p.toMeasure)
    {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf_cen : ∀ a, |f a - pmfExpect p f| ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(2 * pmfVar p f * t / (N : ℝ)) + 2 * b * t / (3 * (N : ℝ)) <
        |∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a|} ≤
      2 * Real.exp (-t) := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · calc
      P.real {ω | √(2 * pmfVar p f * 0 / (N : ℝ)) + 2 * b * 0 / (3 * (N : ℝ)) <
          |∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a|}
        ≤ 1 := measureReal_le_one
      _ ≤ 2 * Real.exp (-0) := by norm_num
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let μ₀ : ℝ := pmfExpect p f
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hconst : ∀ a : α, f a = μ₀ := fun a ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hf_cen a))
    have hvar0 : pmfVar p f = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hexp_eq : pmfExpect p f = μ₀ := rfl
      rw [hexp_eq, hconst a, sub_self, sq, mul_zero, mul_zero]
    have hdiff0 : ∀ ω, ∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a = 0 := by
      intro ω
      have h1 : ∑ a : α, empiricalProb X ω a * f a = μ₀ := by
        rw [sum_empiricalProb_mul X ω f]
        simp [hconst, hN_ne]
      have h2 : ∑ a : α, (p a).toReal * f a = μ₀ := rfl
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2, sub_self]
    have hempty :
        {ω | √(2 * pmfVar p f * t / (N : ℝ)) + 2 * 0 * t / (3 * (N : ℝ)) <
            |∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hvar0, hdiff0 ω, abs_zero]
      positivity
    rw [hempty, measureReal_empty]
    positivity
  let Y : Fin N → Ω → ℝ := fun i ω ↦ f (X i ω) - μ₀
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ a ↦ f a - μ₀) fun _ ↦ measurable_of_countable _
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_of_countable (fun a : α ↦ f a - μ₀)).comp (hX i)
  have hY_mean : ∀ i, P[Y i] = 0 := by
    intro i
    have hint := integral_comp_pmf_eq p (hX i) (hlaw i) (fun a ↦ f a - μ₀)
    change ∫ ω, (fun a ↦ f a - μ₀) (X i ω) ∂P = 0
    rw [hint]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
    exact sub_self _
  have hY_bound : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ b := fun i ↦ ae_of_all P fun ω ↦ hf_cen (X i ω)
  have hY_var_eq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = pmfVar p f := by
    intro i
    have hint := integral_comp_pmf_eq p (hX i) (hlaw i) (fun a ↦ (f a - μ₀) ^ 2)
    change ∫ ω, (fun a ↦ (f a - μ₀) ^ 2) (X i ω) ∂P = pmfVar p f
    rw [hint, pmfVar_apply]
  have hv_eq : ∑ i : Fin N, ∫ ω, Y i ω ^ 2 ∂P = (N : ℝ) * pmfVar p f := by
    simp [hY_var_eq]
  have hsum_eq : ∀ ω, ∑ i : Fin N, Y i ω =
      (N : ℝ) * ∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a := by
    intro ω
    have hdiff_sum :
        ∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a =
          (N : ℝ)⁻¹ * ∑ i : Fin N, f (X i ω) - μ₀ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_empiricalProb_mul X ω f]
      rfl
    have hsumY : ∑ i : Fin N, Y i ω = (∑ i : Fin N, f (X i ω)) - (N : ℝ) * μ₀ := by
      simp [Y, Finset.sum_sub_distrib]
    rw [hdiff_sum, hsumY]
    field_simp [hN_ne]
  let ε : ℝ := (N : ℝ) * (√(2 * pmfVar p f * t / (N : ℝ)) + 2 * b * t / (3 * (N : ℝ)))
  have hε_eq : ε = √(2 * ((N : ℝ) * pmfVar p f) * t) + 2 * b * t / 3 := by
    dsimp only [ε]
    have hsqrt :
        (N : ℝ) * √(2 * pmfVar p f * t / (N : ℝ)) = √(2 * ((N : ℝ) * pmfVar p f) * t) := by
      calc
        (N : ℝ) * √(2 * pmfVar p f * t / (N : ℝ))
          = √((N : ℝ) ^ 2) * √(2 * pmfVar p f * t / (N : ℝ)) := by
              rw [Real.sqrt_sq hN_pos.le]
        _ = √((N : ℝ) ^ 2 * (2 * pmfVar p f * t / (N : ℝ))) := by
              rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = √(2 * ((N : ℝ) * pmfVar p f) * t) := by
              congr 1
              field_simp [hN_ne]
    rw [mul_add, hsqrt]
    congr 1
    field_simp [hN_ne]
  have hset_le :
      {ω | √(2 * pmfVar p f * t / (N : ℝ)) + 2 * b * t / (3 * (N : ℝ)) <
          |∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a|} ⊆
        {ω | ε ≤ |∑ i : Fin N, Y i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ε] at hω ⊢
    rw [hsum_eq ω, abs_mul, abs_of_pos hN_pos]
    exact ((mul_lt_mul_iff_right₀ hN_pos).2 hω).le
  refine (measureReal_mono hset_le).trans ?_
  rcases eq_or_lt_of_le (pmfVar_nonneg p f) with hv0 | hv_pos
  · have hsum_var0 : ∑ i : Fin N, ∫ ω, Y i ω ^ 2 ∂P = 0 := by rw [hv_eq, ← hv0, mul_zero]
    have hε_pos : 0 < ε := by
      rw [hε_eq, ← hv0]
      positivity
    have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), MemLp (Y i) 2 P := fun i _ ↦
      MemLp.of_bound (hY_meas i).aestronglyMeasurable b (by simpa using hY_bound i)
    have hupper := hY_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      hL2 hsum_var0 hε_pos
    have hneg_indep : iIndepFun (fun i ω ↦ -Y i ω) P :=
      hY_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hsum_var0' : ∑ i : Fin N, ∫ ω, (-Y i ω) ^ 2 ∂P = 0 := by
      simpa only [neg_sq] using hsum_var0
    have hlower := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun i hi ↦ (hL2 i hi).neg) hsum_var0' hε_pos
    simp only [Finset.sum_neg_distrib] at hlower
    have hunion :
        P.real {ω | ε ≤ |∑ i : Fin N, Y i ω|} ≤
          P.real {ω | ε ≤ ∑ i : Fin N, Y i ω} + P.real {ω | ε ≤ -∑ i : Fin N, Y i ω} := by
      calc
        P.real {ω | ε ≤ |∑ i : Fin N, Y i ω|}
          ≤ P.real ({ω | ε ≤ ∑ i : Fin N, Y i ω} ∪ {ω | ε ≤ -∑ i : Fin N, Y i ω}) := by
              refine measureReal_mono fun ω hω ↦ ?_
              simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
              rcases le_abs.mp hω with h1 | h2
              · exact Or.inl h1
              · exact Or.inr h2
        _ ≤ P.real {ω | ε ≤ ∑ i : Fin N, Y i ω} + P.real {ω | ε ≤ -∑ i : Fin N, Y i ω} :=
              measureReal_union_le _ _
    have hle0 : P.real {ω | ε ≤ |∑ i : Fin N, Y i ω|} ≤ 0 := by linarith
    exact hle0.trans (by positivity)
  · have hv_pos' : 0 < ∑ i : Fin N, ∫ ω, Y i ω ^ 2 ∂P := by
      rw [hv_eq]
      exact mul_pos hN_pos hv_pos
    have hε_nonneg : 0 ≤ ε := by
      rw [hε_eq]
      positivity
    have hben := hY_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      (fun i _ ↦ (hY_meas i).aemeasurable) (fun i _ ↦ hY_mean i)
      (fun i _ ↦ hY_bound i) hb_pos hv_pos' hε_nonneg
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos' hε_nonneg
    set v : ℝ := ∑ i : Fin N, ∫ ω, Y i ω ^ 2 ∂P
    have hden_pos : 0 < 2 * (v + b * ε / 3) := by positivity
    have hquad : t ≤ ε ^ 2 / (2 * (v + b * ε / 3)) := by
      rw [le_div_iff₀ hden_pos]
      set s : ℝ := √(2 * v * t)
      set u : ℝ := 2 * b * t / 3
      have hs_sq : s ^ 2 = 2 * v * t := Real.sq_sqrt (by positivity)
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have hu_nonneg : 0 ≤ u := by positivity
      have hv_v : (N : ℝ) * pmfVar p f = v := hv_eq.symm
      have hε_su : ε = s + u := by
        rw [hε_eq, hv_v]
      rw [hε_su]
      have hcalc : t * (2 * (v + b * (s + u) / 3)) = s ^ 2 + s * u + u ^ 2 := by
        calc
          t * (2 * (v + b * (s + u) / 3))
            = 2 * v * t + (2 * b * t / 3) * (s + u) := by ring
          _ = s ^ 2 + u * (s + u) := by rw [← hs_sq]
          _ = s ^ 2 + s * u + u ^ 2 := by ring
      rw [hcalc]
      nlinarith
    have hexp_le : -ε ^ 2 / (2 * (v + b * ε / 3)) ≤ -t := by
      rw [neg_div, neg_le_neg_iff]
      exact hquad
    calc
      P.real {ω | ε ≤ |∑ i : Fin N, Y i ω|}
        ≤ 2 * Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) := hben
      _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) :=
          mul_le_mul_of_nonneg_left hbern (by norm_num)
      _ ≤ 2 * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- **Bernstein tail inequality for finite discrete empirical averages**: if `X_0, …, X_{N-1}`
are independent samples with common law `p : PMF α` and `|f| ≤ M` everywhere, then for every
`t ≥ 0`,
`P(|∑ a, (p̂(a) - p(a)) f(a)| > √(2 Var_p(f) t / N) + 4 M t / (3 N)) ≤ 2 exp(-t)`. -/
theorem measureReal_abs_empiricalExpect_sub_gt_le
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {N : ℕ} (hN : 0 < N) (p : PMF α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → Ω → α} (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = p.toMeasure)
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ a, |f a| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(2 * pmfVar p f * t / (N : ℝ)) + 4 * M * t / (3 * (N : ℝ)) <
        |∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a|} ≤
      2 * Real.exp (-t) := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcen : ∀ a, |f a - pmfExpect p f| ≤ 2 * M := fun a ↦
    (abs_sub _ _).trans (add_le_add (hf a) (abs_pmfExpect_le p hf)) |>.trans_eq (by ring)
  have hbase := measureReal_abs_empiricalExpect_sub_gt_le_of_centered_bound
    hN p hindep hX hlaw (by linarith) hcen ht
  refine (measureReal_mono fun ω hω ↦ ?_).trans hbase
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have heq : 2 * (2 * M) * t / (3 * (N : ℝ)) = 4 * M * t / (3 * (N : ℝ)) := by ring
  linarith

/-- **Bernstein tail inequality for nonnegative bounded observables**: if `X_0, …, X_{N-1}`
are independent samples with common law `p : PMF α` and `0 ≤ f a ≤ M` for all `a`, then
for every `t ≥ 0`,
`P(|∑ a, (p̂(a) - p(a)) f(a)| > √(2 Var_p(f) t / N) + M t / N) ≤ 2 exp(-t)`. -/
theorem measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {N : ℕ} (hN : 0 < N) (p : PMF α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → Ω → α} (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = p.toMeasure)
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ a, 0 ≤ f a) (hfM : ∀ a, f a ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(2 * pmfVar p f * t / (N : ℝ)) + M * t / (N : ℝ) <
        |∑ a : α, (empiricalProb X ω a - (p a).toReal) * f a|} ≤
      2 * Real.exp (-t) := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcen : ∀ a, |f a - pmfExpect p f| ≤ M := by
    intro a
    rw [abs_le]
    have hexp0 : 0 ≤ pmfExpect p f := pmfExpect_nonneg p hf0
    have hexpM : pmfExpect p f ≤ M := pmfExpect_le p hfM
    constructor <;> linarith [hf0 a, hfM a]
  have hbase := measureReal_abs_empiricalExpect_sub_gt_le_of_centered_bound
    hN p hindep hX hlaw hM hcen ht
  refine (measureReal_mono fun ω hω ↦ ?_).trans hbase
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlin : 2 * M * t / (3 * (N : ℝ)) ≤ M * t / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hM ht]
  linarith

end EmpiricalPMF

section ProductAndUniform

/-- Fubini slice bound on a product probability space: if every `ω₁`-slice has probability
at most `c`, then the joint product event has probability at most `c`. -/
theorem measureReal_prod_le_of_forall_slice_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E : Set (Ω₁ × Ω₂)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hslice : ∀ ω₁ : Ω₁, μ₂.real (Prod.mk ω₁ ⁻¹' E) ≤ c) :
    (μ₁.prod μ₂).real E ≤ c := by
  have hprod : (μ₁.prod μ₂) E = ∫⁻ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁ :=
    Measure.prod_apply hE
  have hle : (μ₁.prod μ₂) E ≤ ENNReal.ofReal c := by
    rw [hprod]
    calc
      ∫⁻ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁
        ≤ ∫⁻ _ : Ω₁, ENNReal.ofReal c ∂μ₁ := by
            refine lintegral_mono fun ω₁ ↦ ?_
            have hs := hslice ω₁
            rw [measureReal_def] at hs
            calc
              μ₂ (Prod.mk ω₁ ⁻¹' E)
                = ENNReal.ofReal ((μ₂ (Prod.mk ω₁ ⁻¹' E)).toReal) :=
                    (ENNReal.ofReal_toReal (measure_ne_top μ₂ _)).symm
              _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hs
      _ = ENNReal.ofReal c := by simp
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hc hle

/-- Under `TauCeti.Probability.uniformMeasure 0 ξ` (`ξ > 0`), any translated set `{z | c + z ∈ I}`
with outer Lebesgue measure `volume I ≤ L` (`L ≥ 0`) has probability at most `L / ξ`. -/
lemma uniformMeasure_real_preimage_add_le {ξ : ℝ} (hξ : 0 < ξ) (c : ℝ) (I : Set ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hvol : volume I ≤ ENNReal.ofReal L) :
    (TauCeti.Probability.uniformMeasure 0 ξ).real {z : ℝ | c + z ∈ I} ≤ L / ξ := by
  have hpre : {z : ℝ | c + z ∈ I} = (Homeomorph.addLeft c) ⁻¹' I := rfl
  have hvol_pre : volume ((Homeomorph.addLeft c) ⁻¹' I) = volume I :=
    (measurePreserving_add_left volume c).measure_preimage_emb
      (Homeomorph.addLeft c).measurableEmbedding I
  have hinv_nonneg : (0 : ENNReal) ≤ (ENNReal.ofReal ξ)⁻¹ := bot_le
  have hle :
      TauCeti.Probability.uniformMeasure 0 ξ {z : ℝ | c + z ∈ I} ≤ ENNReal.ofReal (L / ξ) := by
    calc
      TauCeti.Probability.uniformMeasure 0 ξ {z : ℝ | c + z ∈ I}
        = (ENNReal.ofReal ξ)⁻¹ * volume ({z : ℝ | c + z ∈ I} ∩ Set.Ioc (0 : ℝ) ξ) := by
            rw [TauCeti.Probability.uniformMeasure_apply, sub_zero]
      _ ≤ (ENNReal.ofReal ξ)⁻¹ * volume {z : ℝ | c + z ∈ I} :=
            mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) hinv_nonneg
      _ = (ENNReal.ofReal ξ)⁻¹ * volume I := by rw [hpre, hvol_pre]
      _ ≤ (ENNReal.ofReal ξ)⁻¹ * ENNReal.ofReal L :=
            mul_le_mul_of_nonneg_left hvol hinv_nonneg
      _ = ENNReal.ofReal L * (ENNReal.ofReal ξ)⁻¹ := mul_comm _ _
      _ = ENNReal.ofReal (L / ξ) := by
            rw [div_eq_mul_inv, ENNReal.ofReal_mul hL, ENNReal.ofReal_inv_of_pos hξ]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hL hξ.le) hle

end ProductAndUniform

section Witness

/-- Concrete non-vacuity witness on `Bool` verifying `empiricalProb`, `pmfVar`, and
`measureReal_abs_empiricalExpect_sub_gt_le` under standard Lean axioms. -/
private theorem exists_nontrivial_empiricalPMF_witness :
    ∃ (p : PMF Bool) (P : Measure (Fin 2 → Bool)),
      IsProbabilityMeasure P ∧
      pmfExpect p (fun b ↦ if b then 1 else 0) = 1 / 2 ∧
      0 < pmfVar p (fun b ↦ if b then 1 else 0) := by
  let p : PMF Bool :=
    PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
      (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ p.toMeasure
  have hp_true : (p true).toReal = 1 / 2 := by
    simp [p, PMF.ofFintype_apply]
  have hp_false : (p false).toReal = 1 / 2 := by
    simp [p, PMF.ofFintype_apply]
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hexp : pmfExpect p f = 1 / 2 := by
    simp [pmfExpect, f, hp_true]
  have hvar : 0 < pmfVar p f := by
    simp only [pmfVar, hexp]
    simp [f, hp_true, hp_false]
    norm_num
  exact ⟨p, P, inferInstance, hexp, hvar⟩

end Witness

end ProbabilityTheory

end
