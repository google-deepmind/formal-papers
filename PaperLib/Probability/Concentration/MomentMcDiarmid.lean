module

public import PaperLib.Probability.Concentration.MomentEfronStein

import TauCeti.MeasureTheory.Integral.Pi

/-!
# The $L^q$ McDiarmid Moment Inequality

This module proves the two-sided $L^q$ ($q \ge 2$) McDiarmid bounded-differences moment
inequality from the moment Efron--Stein inequality
(`ProbabilityTheory.iIndepFun.moment_efronStein_posPart`), together with its product-measure
specialization and domain-authentic `[Nontrivial]` Rademacher non-vacuity and sharpness
witnesses.

## Main declarations

* `ProbabilityTheory.moment_efronStein_boundedDiff`: $L^q$ ($q \ge 2$) McDiarmid moment bound
  `‖f(X) - E[f(X)]‖_{L^q(ν)} ≤ 2 ^ (1 / q) * √(2 * bblmKappa * q * ∑ i, c i ^ 2)` for mutually
  independent random variables `X : ∀ i, Ω → α i`.
* `ProbabilityTheory.moment_efronStein_boundedDiff_pi`: product-measure specialization on
  `Measure.pi μ`.
* `ProbabilityTheory.exists_nontrivial_moment_mcdiarmid_witness`: `[Nontrivial]` product
  Rademacher witness on `Fin 2 → ℝ` with strictly positive $L^q$ deviation for all `q ≥ 2` and
  exact $L^2$ deviation `√2`.
* `ProbabilityTheory.not_forall_moment_efronStein_boundedDiff_without_q`: sharpness witness
  showing the `√q` scaling in the $L^q$ McDiarmid bound cannot be replaced by a constant
  independent of `q` and `n`.

## References

* Nikita Puchkin, Nikita Zhivotovskiy, *Exploring Local Norms in Exp-concave Statistical
  Learning*, arXiv:2302.10726 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma rpow_add_rpow_le_two_mul {a b R q : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hq0 : 0 < q)
    (ha : a ≤ R) (hb : b ≤ R) :
    (a ^ q + b ^ q) ^ (1 / q) ≤ (2 : ℝ) ^ (1 / q) * R := by
  have hR0 : 0 ≤ R := ha0.trans ha
  have hsum : a ^ q + b ^ q ≤ 2 * R ^ q := by
    linarith [Real.rpow_le_rpow ha0 ha hq0.le, Real.rpow_le_rpow hb0 hb hq0.le]
  calc (a ^ q + b ^ q) ^ (1 / q)
      ≤ (2 * R ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (by positivity) hsum (one_div_nonneg.mpr hq0.le)
    _ = (2 : ℝ) ^ (1 / q) * (R ^ q) ^ (1 / q) :=
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hR0 q)
    _ = (2 : ℝ) ^ (1 / q) * R := by
        rw [← Real.rpow_mul hR0, mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma efronSteinVPlus_le_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (i : ι) (x : ∀ j, α j) (y : α i), |f (Function.update x i y) - f x| ≤ c i)
    (x : ∀ i, α i) :
    efronSteinVPlus μ f x ≤ ∑ i : ι, c i ^ 2 := by
  rw [efronSteinVPlus_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ∀ y : α i, (max (f x - f (Function.update x i y)) 0) ^ 2 ≤ c i ^ 2 := fun y ↦ by
    have h1 : max (f x - f (Function.update x i y)) 0 ≤ c i := by
      refine max_le ?_ (hc i)
      calc f x - f (Function.update x i y)
          ≤ |f x - f (Function.update x i y)| := le_abs_self _
        _ = |f (Function.update x i y) - f x| := abs_sub_comm _ _
        _ ≤ c i := hdiff i x y
    exact pow_le_pow_left₀ (le_max_right _ _) h1 2
  have hmeas : Measurable (fun y : α i ↦ f (Function.update x i y)) :=
    hf.comp (measurable_update' (a := i) |>.comp (measurable_const.prodMk measurable_id))
  have hint : Integrable (fun y : α i ↦ (max (f x - f (Function.update x i y)) 0) ^ 2)
      (μ i) := by
    refine Integrable.of_bound
      (((measurable_const.sub hmeas).max measurable_const).pow_const 2).aestronglyMeasurable
      (c i ^ 2) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle y
  simpa using integral_mono hint (integrable_const (c i ^ 2)) hle

/-- **$L^q$ McDiarmid moment bound via Moment Efron--Stein**: if `X : ∀ i, Ω → α i` are mutually
independent measurable random variables on a probability space `(Ω, ν)` and `f` is measurable with
coordinatewise update oscillation at most `c i ≥ 0`, then for every `q ≥ 2`,
`‖f(X) - E[f(X)]‖_{L^q(ν)} ≤ 2 ^ (1 / q) * √(2 * bblmKappa * q * ∑ i, c i ^ 2)`. -/
theorem moment_efronStein_boundedDiff {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : ∀ i, Ω → α i}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X ν)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (i : ι) (x : ∀ j, α j) (y : α i), |f (Function.update x i y) - f x| ≤ c i)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ ω, |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂ν| ^ q ∂ν) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * ∑ i : ι, c i ^ 2) := by
  have hq0 : 0 < q := by linarith
  set μ : ∀ i, Measure (α i) := fun i ↦ ν.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  set Φ : Ω → ∀ i, α i := fun ω i ↦ X i ω
  have hΦ : Measurable Φ := Measurable.of_eval hX
  have hf_bdd : ∀ x x' : ∀ i, α i, |f x - f x'| ≤ ∑ i : ι, c i := by
    intro x x'
    have hstep : ∀ s : Finset ι,
        |f (fun i ↦ if i ∈ s then x i else x' i) - f x'| ≤ ∑ i ∈ s, c i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hupd : (fun i ↦ if i ∈ insert a s then x i else x' i) =
            Function.update (fun i ↦ if i ∈ s then x i else x' i) a (x a) := by
          ext i; by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        rw [hupd, Finset.sum_insert ha]
        calc |f (Function.update (fun i ↦ if i ∈ s then x i else x' i) a (x a)) - f x'|
            ≤ |f (Function.update (fun i ↦ if i ∈ s then x i else x' i) a (x a)) -
                f (fun i ↦ if i ∈ s then x i else x' i)| +
              |f (fun i ↦ if i ∈ s then x i else x' i) - f x'| := abs_sub_le _ _ _
          _ ≤ c a + ∑ i ∈ s, c i := add_le_add (hdiff a _ _) ih
    simpa using hstep Finset.univ
  have hf_memLp : MemLp (fun ω ↦ f (Φ ω)) (ENNReal.ofReal q) ν := by
    rcases isEmpty_or_nonempty (∀ i, α i) with hemp | hne
    · exact MemLp.of_bound (hf.comp hΦ).aestronglyMeasurable 0
        (ae_of_all _ fun ω ↦ hemp.elim (Φ ω))
    · obtain ⟨x₀⟩ := hne
      refine MemLp.of_bound (hf.comp hΦ).aestronglyMeasurable (|f x₀| + ∑ i : ι, c i)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (f (Φ ω)) (f x₀), hf_bdd (Φ ω) x₀]
  set V : (∀ i, α i) → ℝ := fun x ↦ Real.sqrt (efronSteinVPlus μ f x)
  set Vneg : (∀ i, α i) → ℝ := fun x ↦ Real.sqrt (efronSteinVPlus μ (-f) x)
  have hV_le : ∀ x, V x ≤ Real.sqrt (∑ i : ι, c i ^ 2) := fun x ↦
    Real.sqrt_le_sqrt (efronSteinVPlus_le_sum_sq μ hf hc hdiff x)
  have hVneg_le : ∀ x, Vneg x ≤ Real.sqrt (∑ i : ι, c i ^ 2) := fun x ↦
    Real.sqrt_le_sqrt (efronSteinVPlus_le_sum_sq μ hf.neg hc (fun i y z ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hdiff i y z) x)
  have hvq : MemLp (fun ω ↦ V (Φ ω)) (ENNReal.ofReal q) ν :=
    MemLp.of_bound ((measurable_efronSteinVPlus μ hf).sqrt.comp hΦ).aestronglyMeasurable
      (Real.sqrt (∑ i : ι, c i ^ 2)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hV_le (Φ ω))
  have hvnegq : MemLp (fun ω ↦ Vneg (Φ ω)) (ENNReal.ofReal q) ν :=
    MemLp.of_bound ((measurable_efronSteinVPlus μ hf.neg).sqrt.comp hΦ).aestronglyMeasurable
      (Real.sqrt (∑ i : ι, c i ^ 2)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hVneg_le (Φ ω))
  have hpos := hindep.moment_efronStein_posPart hX hq hf hf_memLp hvq
  have hneg := hindep.moment_efronStein_posPart hX hq hf.neg hf_memLp.neg hvnegq
  have hV_int_le : (∫ ω, V (Φ ω) ^ q ∂ν) ^ (1 / q) ≤ Real.sqrt (∑ i : ι, c i ^ 2) := by
    have hint1 : Integrable (fun ω ↦ V (Φ ω) ^ q) ν :=
      Integrable.of_bound
        (((measurable_efronSteinVPlus μ hf).sqrt.comp hΦ).pow_const q).aestronglyMeasurable
        (Real.sqrt (∑ i : ι, c i ^ 2) ^ q) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hV_le (Φ ω)) hq0.le)
    calc (∫ ω, V (Φ ω) ^ q ∂ν) ^ (1 / q)
        ≤ (∫ _ : Ω, Real.sqrt (∑ i : ι, c i ^ 2) ^ q ∂ν) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q)
            (integral_mono hint1 (integrable_const _) fun ω ↦
              Real.rpow_le_rpow (Real.sqrt_nonneg _) (hV_le (Φ ω)) hq0.le)
            (one_div_nonneg.mpr hq0.le)
      _ = Real.sqrt (∑ i : ι, c i ^ 2) := by
          rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (Real.sqrt_nonneg _),
            mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hVneg_int_le : (∫ ω, Vneg (Φ ω) ^ q ∂ν) ^ (1 / q) ≤ Real.sqrt (∑ i : ι, c i ^ 2) := by
    have hint1 : Integrable (fun ω ↦ Vneg (Φ ω) ^ q) ν :=
      Integrable.of_bound
        (((measurable_efronSteinVPlus μ hf.neg).sqrt.comp hΦ).pow_const q).aestronglyMeasurable
        (Real.sqrt (∑ i : ι, c i ^ 2) ^ q) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hVneg_le (Φ ω)) hq0.le)
    calc (∫ ω, Vneg (Φ ω) ^ q ∂ν) ^ (1 / q)
        ≤ (∫ _ : Ω, Real.sqrt (∑ i : ι, c i ^ 2) ^ q ∂ν) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q)
            (integral_mono hint1 (integrable_const _) fun ω ↦
              Real.rpow_le_rpow (Real.sqrt_nonneg _) (hVneg_le (Φ ω)) hq0.le)
            (one_div_nonneg.mpr hq0.le)
      _ = Real.sqrt (∑ i : ι, c i ^ 2) := by
          rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (Real.sqrt_nonneg _),
            mul_one_div_cancel hq0.ne', Real.rpow_one]
  set D : Ω → ℝ := fun ω ↦ f (Φ ω) - ∫ ω', f (Φ ω') ∂ν
  have hpos_bound : (∫ ω, (max (D ω) 0) ^ q ∂ν) ^ (1 / q) ≤
      Real.sqrt (2 * bblmKappa * q * ∑ i : ι, c i ^ 2) :=
    (hpos.trans (mul_le_mul_of_nonneg_left hV_int_le (Real.sqrt_nonneg _))).trans_eq
      (Real.sqrt_mul (by have := bblmKappa_pos; positivity) _).symm
  have hneg_bound : (∫ ω, (max (-D ω) 0) ^ q ∂ν) ^ (1 / q) ≤
      Real.sqrt (2 * bblmKappa * q * ∑ i : ι, c i ^ 2) := by
    have hmean_neg : ∫ ω', (-f) (fun i ↦ X i ω') ∂ν = -(∫ ω', f (Φ ω') ∂ν) := integral_neg _
    have hsub_neg : ∀ ω, (-f) (fun i ↦ X i ω) - ∫ ω', (-f) (fun i ↦ X i ω') ∂ν = -D ω :=
      fun ω ↦ by
        rw [hmean_neg]; simp only [Pi.neg_apply, D, Φ]; ring
    simp_rw [hsub_neg] at hneg
    exact (hneg.trans (mul_le_mul_of_nonneg_left hVneg_int_le (Real.sqrt_nonneg _))).trans_eq
      (Real.sqrt_mul (by have := bblmKappa_pos; positivity) _).symm
  have hD_meas : Measurable D := (hf.comp hΦ).sub measurable_const
  have hD_int : Integrable (fun ω ↦ |D ω| ^ q) ν := by
    have h1 := (hf_memLp.sub (memLp_const (∫ ω', f (Φ ω') ∂ν))).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq0.le] at h1
  have hint_pos : Integrable (fun ω ↦ (max (D ω) 0) ^ q) ν :=
    hD_int.mono' ((hD_meas.max measurable_const).pow_const q).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) q)]
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hq0.le)
  have hint_neg : Integrable (fun ω ↦ (max (-D ω) 0) ^ q) ν :=
    hD_int.mono' ((hD_meas.neg.max measurable_const).pow_const q).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) q)]
        exact Real.rpow_le_rpow (le_max_right _ _)
          (max_le (by rw [← abs_neg]; exact le_abs_self _) (abs_nonneg _)) hq0.le)
  set A := (∫ ω, (max (D ω) 0) ^ q ∂ν) ^ (1 / q)
  set B := (∫ ω, (max (-D ω) 0) ^ q ∂ν) ^ (1 / q)
  have hint_le : ∫ ω, |D ω| ^ q ∂ν ≤ A ^ q + B ^ q := by
    calc ∫ ω, |D ω| ^ q ∂ν
        ≤ ∫ ω, ((max (D ω) 0) ^ q + (max (-D ω) 0) ^ q) ∂ν :=
          integral_mono hD_int (hint_pos.add hint_neg) fun ω ↦ by
            rcases le_total 0 (D ω) with h | h
            · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith),
                Real.zero_rpow hq0.ne', add_zero]
            · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith),
                Real.zero_rpow hq0.ne', zero_add]
      _ = (∫ ω, (max (D ω) 0) ^ q ∂ν) + (∫ ω, (max (-D ω) 0) ^ q ∂ν) :=
          integral_add hint_pos hint_neg
      _ = A ^ q + B ^ q := by
          rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q),
            ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q),
            one_div_mul_cancel hq0.ne', Real.rpow_one, Real.rpow_one]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hint_le
    (one_div_nonneg.mpr hq0.le)).trans
    (rpow_add_rpow_le_two_mul
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) q) _)
      hq0 hpos_bound hneg_bound)

/-- Product-measure specialization of `moment_efronStein_boundedDiff` on `Measure.pi μ`. -/
theorem moment_efronStein_boundedDiff_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (i : ι) (x : ∀ j, α j) (y : α i), |f (Function.update x i y) - f x| ≤ c i)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ x, |f x - ∫ y, f y ∂Measure.pi μ| ^ q ∂Measure.pi μ) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * ∑ i : ι, c i ^ 2) :=
  moment_efronStein_boundedDiff (ν := Measure.pi μ) (X := fun i x ↦ x i)
    (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    hf hc hdiff hq

private noncomputable def clipUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma measurable_clipUnit : Measurable clipUnit :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma abs_clipUnit_le_one (x : ℝ) : |clipUnit x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clipUnit_neg_one : clipUnit (-1) = -1 := by norm_num [clipUnit]

private lemma clipUnit_one : clipUnit 1 = 1 := by norm_num [clipUnit]

/-- Domain-authentic `[Nontrivial]` witness for `moment_efronStein_boundedDiff_pi` on `Fin 2 → ℝ`
equipped with the product Rademacher law: `f(x) = clip(x 0) + clip(x 1)` satisfies the bounded
differences hypothesis with `c = ![2, 2]`, has strictly positive $L^q$ deviation for all `q ≥ 2`,
and attains exact $L^2$ deviation `√2`. -/
theorem exists_nontrivial_moment_mcdiarmid_witness :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      Measurable f ∧
      (∀ (i : Fin 2) (x : Fin 2 → ℝ) (y : ℝ), |f (Function.update x i y) - f x| ≤ 2) ∧
      (∀ q : ℝ, 2 ≤ q →
        0 < (∫ x, |f x - ∫ y, f y ∂Measure.pi fun _ : Fin 2 ↦
            TauCeti.Probability.rademacherMeasure| ^ q
          ∂Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ^ (1 / q)) ∧
      (∫ x, |f x - ∫ y, f y ∂Measure.pi fun _ : Fin 2 ↦
          TauCeti.Probability.rademacherMeasure| ^ (2 : ℝ)
        ∂Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ^ (1 / 2 : ℝ) =
        Real.sqrt 2 := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi μ
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ clipUnit (x 0) + clipUnit (x 1)
  have hf_meas : Measurable f :=
    (measurable_clipUnit.comp (measurable_pi_apply 0)).add
      (measurable_clipUnit.comp (measurable_pi_apply 1))
  have hdiff : ∀ (i : Fin 2) (x : Fin 2 → ℝ) (y : ℝ), |f (Function.update x i y) - f x| ≤ 2 := by
    intro i x y
    fin_cases i
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      simp only [f, h0, Function.update_self, Function.update_of_ne h10,
        add_sub_add_right_eq_sub]
      linarith [abs_sub (clipUnit y) (clipUnit (x 0)), abs_clipUnit_le_one y,
        abs_clipUnit_le_one (x 0)]
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      simp only [f, h1, Function.update_self, Function.update_of_ne h01,
        add_sub_add_left_eq_sub]
      linarith [abs_sub (clipUnit y) (clipUnit (x 1)), abs_clipUnit_le_one y,
        abs_clipUnit_le_one (x 1)]
  have hint_P : ∀ (φ : (Fin 2 → ℝ) → ℝ), Measurable φ →
      ∫ x, φ x ∂P = (1 / 4 : ℝ) * (φ ![(-1 : ℝ), -1] + φ ![(-1 : ℝ), 1] +
        φ ![(1 : ℝ), -1] + φ ![(1 : ℝ), 1]) := fun φ hφ ↦ by
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e P
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
      have hcomp := ((MeasurePreserving.id _).prod
        (measurePreserving_piUnique (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure))).comp
          (measurePreserving_piFinSuccAbove μ 0)
      convert hcomp using 1; ext x <;> rfl
    have hinv : ∀ p : ℝ × ℝ, e.symm p = ![p.1, p.2] := fun p ↦ by
      ext i; fin_cases i <;> simp [e, MeasurableEquiv.finTwoArrow]
    have hgm : Integrable (fun p : ℝ × ℝ ↦ φ (e.symm p))
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
      refine Integrable.of_bound (hφ.comp e.symm.measurable).aestronglyMeasurable
        (max (max |φ ![(-1 : ℝ), -1]| |φ ![(-1 : ℝ), 1]|)
          (max |φ ![(1 : ℝ), -1]| |φ ![(1 : ℝ), 1]|)) ?_
      have hfin_supp : ∀ᵐ p ∂(TauCeti.Probability.rademacherMeasure.prod
          TauCeti.Probability.rademacherMeasure),
          (p.1 = -1 ∨ p.1 = 1) ∧ (p.2 = -1 ∨ p.2 = 1) := by
        have h1 : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, y = -1 ∨ y = 1 := by
          rw [ae_iff, show {x : ℝ | ¬ (x = -1 ∨ x = 1)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ from rfl,
            prob_compl_eq_one_sub (by measurability)]
          rw [TauCeti.Probability.rademacherMeasure_eq]
          simp only [one_div, add_apply, smul_apply, measurableSet_insert,
            MeasurableSet.singleton, Measure.dirac_apply', mem_insert_iff, mem_singleton_iff,
            true_or, indicator_of_mem, Pi.one_apply, ENNReal.smul_one, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, or_true]
          rw [ENNReal.inv_two_add_inv_two, tsub_self]
        rw [Measure.ae_prod_iff_ae_ae (by measurability)]
        filter_upwards [h1] with a ha; filter_upwards [h1] with b hb; exact ⟨ha, hb⟩
      filter_upwards [hfin_supp] with ⟨a, b⟩ ⟨ha, hb⟩
      rw [hinv, Real.norm_eq_abs]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
    rw [← (hmp.symm e).integral_comp' φ, integral_prod _ hgm]
    simp_rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, hinv]; ring
  have hmean : ∫ y, f y ∂P = 0 := by
    rw [hint_P f hf_meas]
    simp [f, clipUnit_neg_one, clipUnit_one]
  refine ⟨f, hf_meas, hdiff, fun q hq ↦ ?_, ?_⟩
  · have hq0 : 0 < q := by linarith
    change 0 < (∫ x, |f x - ∫ y, f y ∂P| ^ q ∂P) ^ (1 / q)
    rw [hmean, hint_P (fun x ↦ |f x - 0| ^ q)
      ((continuous_abs.measurable.comp (hf_meas.sub measurable_const)).pow_const q)]
    simp only [sub_zero, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      clipUnit_neg_one, clipUnit_one]
    norm_num [Real.zero_rpow hq0.ne']
    exact Real.rpow_pos_of_pos (by positivity) _
  · change (∫ x, |f x - ∫ y, f y ∂P| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt 2
    rw [hmean, hint_P (fun x ↦ |f x - 0| ^ (2 : ℝ))
      ((continuous_abs.measurable.comp (hf_meas.sub measurable_const)).pow_const 2)]
    simp only [sub_zero, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      clipUnit_neg_one, clipUnit_one, Real.rpow_two]
    norm_num [Real.sqrt_eq_rpow]

/-- Sharpness witness for `moment_efronStein_boundedDiff_pi`: the `√q` factor cannot be dropped
in favor of a universal constant `C > 0` independent of `q` and `n`. -/
theorem not_forall_moment_efronStein_boundedDiff_without_q :
    ¬ ∃ C > 0, ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ),
        Measurable f → (∀ i, 0 ≤ c i) →
        (∀ (i : Fin n) (x : Fin n → ℝ) (y : ℝ), |f (Function.update x i y) - f x| ≤ c i) →
        ∀ q : ℝ, 2 ≤ q →
          (∫ x, |f x - ∫ y, f y ∂Measure.pi fun _ : Fin n ↦
              TauCeti.Probability.rademacherMeasure| ^ q
            ∂Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ^ (1 / q) ≤
            C * Real.sqrt (∑ i : Fin n, c i ^ 2) := by
  rintro ⟨C, hC0, hbound⟩
  let k : ℕ := Nat.ceil (4 * C) + 2
  let N : ℕ := k ^ 2
  have hN2 : 2 ≤ N := by
    have hk2 : 2 ≤ k := by dsimp only [k]; omega
    dsimp only [N]; nlinarith
  let μ : Fin N → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin N → ℝ) := Measure.pi μ
  let f : (Fin N → ℝ) → ℝ := fun x ↦ ∑ i : Fin N, clipUnit (x i)
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_clipUnit.comp (measurable_pi_apply i)
  have hdiff : ∀ (i : Fin N) (x : Fin N → ℝ) (y : ℝ), |f (Function.update x i y) - f x| ≤ 2 := by
    intro i x y
    dsimp only [f]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [Function.update_self]
      linarith [abs_sub (clipUnit y) (clipUnit (x i)), abs_clipUnit_le_one y,
        abs_clipUnit_le_one (x i)]
    · intro j _ hji; rw [Function.update_of_ne hji, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmean : ∫ y, f y ∂P = 0 := by
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun y : Fin N → ℝ ↦ clipUnit (y i)) P := fun i _ ↦
      Integrable.of_bound (measurable_clipUnit.comp (measurable_pi_apply i)).aestronglyMeasurable
        1 (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_clipUnit_le_one _)
    rw [integral_finsetSum _ hint_i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmap : P.map (fun y : Fin N → ℝ ↦ y i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval μ i).map_eq
    have hsm : AEStronglyMeasurable clipUnit (P.map (fun y : Fin N → ℝ ↦ y i)) := by
      rw [hmap]; exact measurable_clipUnit.aestronglyMeasurable
    rw [← integral_map (measurable_pi_apply i).aemeasurable hsm, hmap,
      TauCeti.Probability.integral_rademacherMeasure]
    simp [clipUnit_neg_one, clipUnit_one]
  have hspec := hbound N (by omega) f (fun _ ↦ 2) hf_meas (fun _ ↦ by norm_num) hdiff (N : ℝ)
    (by exact_mod_cast hN2)
  rw [hmean] at hspec
  simp only [sub_zero] at hspec
  let A : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N ↦ ({1} : Set ℝ)
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 1
  have hA_prob : P.real A = (1 / 2 : ℝ) ^ N := by
    rw [Measure.real_def, show P = Measure.pi μ from rfl, Measure.pi_pi]
    simp [μ, TauCeti.Probability.rademacherMeasure_singleton]
  have hf_int : Integrable (fun x ↦ |f x| ^ (N : ℝ)) P :=
    Integrable.of_bound (hf_meas.norm.pow_const (N : ℝ)).aestronglyMeasurable ((N : ℝ) ^ (N : ℝ))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (Nat.cast_nonneg N)
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ abs_clipUnit_le_one (x i)).trans (by simp))
  have hlow_int : (1 / 2 : ℝ) ^ N * (N : ℝ) ^ (N : ℝ) ≤ ∫ x, |f x| ^ (N : ℝ) ∂P := by
    have hset : ∫ x in A, |f x| ^ (N : ℝ) ∂P = (1 / 2 : ℝ) ^ N * (N : ℝ) ^ (N : ℝ) := by
      have hcongr : Set.EqOn (fun x ↦ |f x| ^ (N : ℝ)) (fun _ ↦ (N : ℝ) ^ (N : ℝ)) A := by
        intro x hx
        have hx1 : ∀ i : Fin N, x i = 1 := fun i ↦ by simpa [A] using hx i (Set.mem_univ i)
        simp [f, hx1, clipUnit_one]
      rw [setIntegral_congr_fun hA_meas hcongr, setIntegral_const, smul_eq_mul, hA_prob]
    rw [← hset]
    exact setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow_norm : (N : ℝ) / 2 ≤ (∫ x, |f x| ^ (N : ℝ) ∂P) ^ (1 / (N : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity) hlow_int (one_div_nonneg.mpr hN_pos.le)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_natCast (1 / 2 : ℝ) N,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hN_pos.le,
      mul_one_div_cancel hN_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
    linarith
  have hrhs_eq : C * Real.sqrt (∑ _ : Fin N, (2 : ℝ) ^ 2) = 2 * C * (k : ℝ) := by
    have hsum : ∑ _ : Fin N, (2 : ℝ) ^ 2 = (2 * (k : ℝ)) ^ 2 := by
      simp [N]; ring
    rw [hsum, Real.sqrt_sq (by positivity)]
    ring
  rw [hrhs_eq] at hspec
  have hle_final : (k : ℝ) ^ 2 / 2 ≤ 2 * C * (k : ℝ) := by
    have hN_eq : (N : ℝ) = (k : ℝ) ^ 2 := by push_cast [N]; rfl
    change (∫ x, |f x| ^ (N : ℝ) ∂P) ^ (1 / (N : ℝ)) ≤ 2 * C * (k : ℝ) at hspec
    rw [hN_eq] at hlow_norm hspec
    exact hlow_norm.trans hspec
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ 4 * C := by
    nlinarith [sq_nonneg ((k : ℝ) - 4 * C)]
  have hceil := Nat.le_ceil (4 * C)
  have hk_gt : 4 * C < (k : ℝ) := by
    dsimp only [k]; push_cast; linarith
  linarith

end ProbabilityTheory

end
