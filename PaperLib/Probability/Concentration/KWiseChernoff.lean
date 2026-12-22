module

public import PaperLib.Probability.Independence.Tuplewise

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Schmidt–Siegel–Srinivasan Chernoff–Hoeffding Bounds under $k$-Tuplewise Independence

This module establishes the Schmidt–Siegel–Srinivasan (1995) Chernoff–Hoeffding concentration
inequalities for sums of $[0, 1]$-valued random variables satisfying $k$-tuplewise independence,
proved via the even-moment product-space transfer and moment-generating-function comparison method:

- **Elementary Stirling factorial bound**:
  `r! ≤ exp 1 * r * (r / exp 1) ^ r` for `1 ≤ r` (`ProbabilityTheory.factorial_le_exp_mul_pow`).
- **Even-moment transfer to the independent product space**:
  whenever every subset `t ⊆ s` of size at most `2 * m` is mutually independent, the `(2 * m)`-th
  central moment of `∑ i ∈ s, X i` equals the `(2 * m)`-th central moment of the coordinate sum on
  the independent product space `Measure.pi fun i : s ↦ μ.map (X i)`
  (`ProbabilityTheory.integral_sum_sub_pow_eq_pi`).
- **Even-moment MGF majorant**:
  for every `t > 0`, the `(2 * m)`-th central moment is bounded by
  `2 * (2 * m)! / t ^ (2 * m) * exp (m₀ * (exp t - 1 - t))`, where `m₀ = ∑ i ∈ s, ∫ ω, X i ω ∂μ`
  (`ProbabilityTheory.integral_sum_sub_pow_even_le_mgf`).
- **Two-sided tail inequalities via `(2 * m)`-th moment Markov**:
  - Small/moderate deviation (`0 < γ ≤ 1`, `γ ^ 2 * m₀ ≤ k`):
    `μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ 400 * exp (-γ ^ 2 * m₀ / 3)`, tightening to
    `exp (-γ ^ 2 * m₀ / 3)` whenever `400 ≤ γ ^ 2 * m₀`.
  - Large deviation (`1 ≤ γ`, `γ * m₀ ≤ k`):
    `μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ 400 * exp (-γ * m₀ / 3)`, tightening to
    `exp (-γ * m₀ / 3)` whenever `400 ≤ γ * m₀`.
  - Limited-$k$ / large-mean regime (`0 < γ ≤ 1`, `1 ≤ m`, `2 * m ≤ k`, `4 * m ≤ γ ^ 2 * m₀`):
    `μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ 2 * exp 1 * (2 * m) * exp (-m / 2)`.
  - Wrapper corollaries accepting `ProbabilityTheory.IsTuplewiseIndepFun k X μ` on a `[Fintype ι]`
    index type with `k ≤ Fintype.card ι`.
- **Sharpness & non-vacuity**:
  single fair Bernoulli counterexample refuting the unthresholded `exp (-γ ^ 2 * m₀ / 3)` bound
  (`ProbabilityTheory.exists_bernoulli_not_kWiseChernoff_unthresholded`) and a nontrivial positive
  witness on a genuinely non-mutually-independent $k$-tuplewise independent family
  (`ProbabilityTheory.exists_nontrivial_kWiseChernoff_witness`).

## Main declarations

- `ProbabilityTheory.factorial_le_exp_mul_pow`: elementary Stirling upper bound
  `r! ≤ exp 1 * r * (r / exp 1) ^ r` for `1 ≤ r`.
- `ProbabilityTheory.integral_sum_sub_pow_eq_pi`: `(2 * m)`-th central-moment transfer from a
  `(2 * m)`-wise independent family to `Measure.pi fun i : s ↦ μ.map (X i)`.
- `ProbabilityTheory.integral_sum_sub_pow_even_le_mgf`: `(2 * m)`-th central-moment Poissonian MGF
  majorant for all `t > 0`.
- `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_small`,
  `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_exp_small`: small/moderate deviation bounds
  (`0 < γ ≤ 1`, `γ ^ 2 * m₀ ≤ k`).
- `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_large`,
  `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_exp_large`: large deviation bounds
  (`1 ≤ γ`, `γ * m₀ ≤ k`).
- `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_limited_k`: limited-$k$ / large-mean tail bound
  (`0 < γ ≤ 1`, `1 ≤ m`, `2 * m ≤ k`, `4 * m ≤ γ ^ 2 * m₀`).
- `ProbabilityTheory.IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_small`,
  `ProbabilityTheory.IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_exp_small`,
  `ProbabilityTheory.IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_large`,
  `ProbabilityTheory.IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_exp_large`,
  `ProbabilityTheory.IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_limited_k`:
  `IsTuplewiseIndepFun` wrapper corollaries on finite index types with `k ≤ Fintype.card ι`.
- `ProbabilityTheory.exists_bernoulli_not_kWiseChernoff_unthresholded`,
  `ProbabilityTheory.exists_nontrivial_kWiseChernoff_witness`: sharpness counterexample and
  positive non-vacuity witness.

## References

* Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, Kuldeep S. Meel, *Approximate Model
  Counting: Is SAT Oracle More Powerful than NP Oracle?*, arXiv:2306.10281 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Elementary Stirling factorial upper bound -/

section FactorialBound

/-- Elementary Stirling upper bound: for every natural number `1 ≤ r`,
`r! ≤ exp 1 * r * (r / exp 1) ^ r`. -/
theorem factorial_le_exp_mul_pow {r : ℕ} (hr : 1 ≤ r) :
    (r.factorial : ℝ) ≤ Real.exp 1 * (r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
    rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep_base : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
      have h := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
      have heq : -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      rwa [heq] at h
    have hstep_pow : ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) ≤ (Real.exp 1)⁻¹ := by
      calc ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1)
          ≤ Real.exp (-(1 / ((k : ℝ) + 1))) ^ (k + 1) :=
            pow_le_pow_left₀ (div_nonneg hk_pos.le hk1_pos.le) hstep_base (k + 1)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-(1 / ((k : ℝ) + 1)))) := by rw [← exp_natCast_mul]
        _ = Real.exp (-1) := by congr 1; push_cast; field_simp [hk1_pos.ne']
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have he_le : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
      have hinv := inv_anti₀ (pow_pos (div_pos hk_pos hk1_pos) (k + 1)) hstep_pow
      rw [inv_inv, ← inv_pow, inv_div] at hinv
      exact hinv
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hrhs_eq :
        Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) =
          (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) *
            (((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
      rw [div_pow, div_pow, div_pow, pow_succ (Real.exp 1), pow_succ (k : ℝ)]
      field_simp [he_pos.ne', hk_pos.ne']
    rw [hfac]
    push_cast
    rw [hrhs_eq]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = Real.exp 1 * (((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by ring
      _ ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) *
            (((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_right he_le (by positivity)

end FactorialBound

/-! ### Even-moment transfer to the independent product space and MGF majorant -/

section EvenMomentTransfer

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integral_mem_Icc_of_ae_mem_Icc {f : Ω → ℝ} (hf : Measurable f)
    (h01 : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω', f ω' ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae (h01.mono fun _ hω ↦ hω.1), ?_⟩
  have hfi : Integrable f μ := Integrable.of_mem_Icc 0 1 hf.aemeasurable h01
  calc ∫ ω', f ω' ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono_ae hfi (integrable_const 1) (h01.mono fun _ hω ↦ hω.2)
    _ = 1 := by simp

private lemma integrable_prod_pow_of_ae_mem_Icc {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {t : Finset ι} (ht : t ⊆ s) (e : ι → ℕ) :
    Integrable (fun ω ↦ ∏ i ∈ t, (X i ω - ∫ ω', X i ω' ∂μ) ^ e i) μ := by
  have hmeas : Measurable (fun ω ↦ ∏ i ∈ t, (X i ω - ∫ ω', X i ω' ∂μ) ^ e i) :=
    Finset.measurable_prod t fun i hi ↦ ((hX i (ht hi)).sub measurable_const).pow_const (e i)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ t, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    (Filter.eventually_all_finset t).2 fun i hi ↦ h01 i (ht hi)
  filter_upwards [hall] with ω hω
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
  have hm := integral_mem_Icc_of_ae_mem_Icc (hX i (ht hi)) (h01 i (ht hi))
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [(hω i hi).1, hm.2], by linarith [(hω i hi).2, hm.1]⟩)

private lemma ae_mem_Icc_eval_pi {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (i : s) :
    ∀ᵐ y ∂(Measure.pi fun j : s ↦ μ.map (X j)), y i ∈ Set.Icc (0 : ℝ) 1 := by
  have hmp := measurePreserving_eval (fun j : s ↦ μ.map (X j)) i
  have hset : MeasurableSet (Set.Icc (0 : ℝ) 1) := isClosed_Icc.measurableSet
  rw [ae_iff]
  change (Measure.pi fun j : s ↦ μ.map (X j)) ((fun y : s → ℝ ↦ y i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
  rw [hmp.measure_preimage hset.compl.nullMeasurableSet,
    Measure.map_apply (hX i.val i.property) hset.compl]
  exact ae_iff.mp (h01 i.val i.property)

private lemma integral_eval_pi_eq {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) (i : s) :
    ∫ y, y i ∂(Measure.pi fun j : s ↦ μ.map (X j)) = ∫ ω, X i ω ∂μ := by
  have hmp := measurePreserving_eval (fun j : s ↦ μ.map (X j)) i
  calc ∫ y, y i ∂(Measure.pi fun j : s ↦ μ.map (X j))
      = ∫ x : ℝ, x ∂((Measure.pi fun j : s ↦ μ.map (X j)).map fun y : s → ℝ ↦ y i) :=
        (integral_map (μ := Measure.pi fun j : s ↦ μ.map (X j))
          (φ := fun y : s → ℝ ↦ y i) (f := fun x : ℝ ↦ x)
          (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂(μ.map (X i)) := by rw [hmp.map_eq]
    _ = ∫ ω, X i ω ∂μ := integral_map (hX i.val i.property).aemeasurable aestronglyMeasurable_id

private lemma integral_pow_eval_pi_eq {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) (i : s) (c : ℝ) (n : ℕ) :
    ∫ y, (y i - c) ^ n ∂(Measure.pi fun j : s ↦ μ.map (X j)) =
      ∫ ω, (X i ω - c) ^ n ∂μ := by
  have hmp := measurePreserving_eval (fun j : s ↦ μ.map (X j)) i
  have hmeas : Measurable (fun x : ℝ ↦ (x - c) ^ n) :=
    (measurable_id.sub measurable_const).pow_const n
  calc ∫ y, (y i - c) ^ n ∂(Measure.pi fun j : s ↦ μ.map (X j))
      = ∫ x : ℝ, (x - c) ^ n
          ∂((Measure.pi fun j : s ↦ μ.map (X j)).map fun y : s → ℝ ↦ y i) :=
        (integral_map (μ := Measure.pi fun j : s ↦ μ.map (X j))
          (φ := fun y : s → ℝ ↦ y i) (f := fun x : ℝ ↦ (x - c) ^ n)
          (measurable_pi_apply i).aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ x, (x - c) ^ n ∂(μ.map (X i)) := by rw [hmp.map_eq]
    _ = ∫ ω, (X i ω - c) ^ n ∂μ :=
        integral_map (hX i.val i.property).aemeasurable hmeas.aestronglyMeasurable

private lemma prod_tuple_eq_prod_image [DecidableEq ι] {n : ℕ} (p : Fin n → ι) (f : ι → ℝ) :
    ∏ r : Fin n, f (p r) =
      ∏ i ∈ Finset.univ.image p, f i ^ (Finset.univ.filter fun r : Fin n ↦ p r = i).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
    (fun r _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ r))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ p r = i), f (p r)
      = ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ p r = i), f i :=
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    _ = f i ^ (Finset.univ.filter fun r : Fin n ↦ p r = i).card := Finset.prod_const _

/-- **Even-moment transfer to the independent product space**: if `(X i)_{i ∈ s}` are measurable
`[0, 1]`-valued random variables on a probability space `(Ω, μ)` such that every subset `t ⊆ s` of
cardinality at most `2 * m` is mutually independent, then the `(2 * m)`-th central moment of
`∑ i ∈ s, X i` under `μ` equals the `(2 * m)`-th central moment of the coordinate sum under the
independent product measure `Measure.pi fun i : s ↦ μ.map (X i)`. -/
theorem integral_sum_sub_pow_eq_pi (s : Finset ι) (X : ι → Ω → ℝ) (m : ℕ)
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ 2 * m → iIndepFun (fun i : t ↦ X i) μ) :
    ∫ ω, (∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) ^ (2 * m) ∂μ =
      ∫ y, (∑ i : s, (y i - ∫ ω', X i ω' ∂μ)) ^ (2 * m)
        ∂(Measure.pi fun i : s ↦ μ.map (X i)) := by
  classical
  let ν : Measure (s → ℝ) := Measure.pi fun i : s ↦ μ.map (X i)
  let c : ι → ℝ := fun i ↦ ∫ ω', X i ω' ∂μ
  let P : Finset (Fin (2 * m) → ι) := Fintype.piFinset fun _ : Fin (2 * m) ↦ s
  let P' : Finset (Fin (2 * m) → s) := Fintype.piFinset fun _ : Fin (2 * m) ↦ Finset.univ
  have hlhs_exp : ∀ ω : Ω,
      (∑ i ∈ s, (X i ω - c i)) ^ (2 * m) = ∑ p ∈ P, ∏ r : Fin (2 * m), (X (p r) ω - c (p r)) :=
    fun ω ↦ Finset.sum_pow' s (fun i ↦ X i ω - c i) (2 * m)
  have hrhs_exp : ∀ y : s → ℝ,
      (∑ i : s, (y i - c i.val)) ^ (2 * m) = ∑ p ∈ P', ∏ r : Fin (2 * m), (y (p r) - c (p r).val) :=
    fun y ↦ Finset.sum_pow' Finset.univ (fun i : s ↦ y i - c i.val) (2 * m)
  have hlhs_int : ∀ p ∈ P, Integrable (fun ω ↦ ∏ r : Fin (2 * m), (X (p r) ω - c (p r))) μ := by
    intro p hp
    have hsub : Finset.univ.image p ⊆ s := by
      intro i hi
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
      exact Fintype.mem_piFinset.mp hp r
    have heq : (fun ω ↦ ∏ r : Fin (2 * m), (X (p r) ω - c (p r))) =
        fun ω ↦ ∏ i ∈ Finset.univ.image p,
          (X i ω - c i) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ p r = i).card :=
      funext fun ω ↦ prod_tuple_eq_prod_image p (fun i ↦ X i ω - c i)
    rw [heq]
    exact integrable_prod_pow_of_ae_mem_Icc hX h01 hsub _
  have hrhs_int : ∀ p ∈ P', Integrable (fun y ↦ ∏ r : Fin (2 * m), (y (p r) - c (p r).val)) ν := by
    intro p _
    have hmeas : Measurable (fun y : s → ℝ ↦ ∏ r : Fin (2 * m), (y (p r) - c (p r).val)) :=
      Finset.measurable_prod Finset.univ fun r _ ↦
        (measurable_pi_apply (p r)).sub measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    have hall : ∀ᵐ y ∂ν, ∀ i ∈ (Finset.univ : Finset s), y i ∈ Set.Icc (0 : ℝ) 1 :=
      (Filter.eventually_all_finset Finset.univ).2 fun i _ ↦ ae_mem_Icc_eval_pi hX h01 i
    filter_upwards [hall] with y hy
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
    have hm := integral_mem_Icc_of_ae_mem_Icc (hX _ (p r).property) (h01 _ (p r).property)
    have hyr := hy (p r) (Finset.mem_univ _)
    exact abs_le.mpr ⟨by linarith [hyr.1, hm.2], by linarith [hyr.2, hm.1]⟩
  change ∫ ω, (∑ i ∈ s, (X i ω - c i)) ^ (2 * m) ∂μ =
      ∫ y, (∑ i : s, (y i - c i.val)) ^ (2 * m) ∂ν
  simp_rw [hlhs_exp, hrhs_exp]
  rw [integral_finsetSum P hlhs_int, integral_finsetSum P' hrhs_int]
  refine Finset.sum_bij (fun (p : Fin (2 * m) → ι) (hp : p ∈ P) (r : Fin (2 * m)) ↦
      (⟨p r, Fintype.mem_piFinset.mp hp r⟩ : s))
    (fun _ _ ↦ Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ funext fun r ↦ congrArg Subtype.val (congrFun h r))
    (fun q _ ↦ ⟨fun r ↦ (q r).val, Fintype.mem_piFinset.mpr fun r ↦ (q r).property,
      funext fun _ ↦ Subtype.ext rfl⟩)
    (fun p hp ↦ ?_)
  let t : Finset ι := Finset.univ.image p
  let q : Fin (2 * m) → s := fun r ↦ ⟨p r, Fintype.mem_piFinset.mp hp r⟩
  let t' : Finset s := Finset.univ.image q
  have ht_sub : t ⊆ s := by
    intro i hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    exact Fintype.mem_piFinset.mp hp r
  have ht_card : t.card ≤ 2 * m := Finset.card_image_le.trans (by simp)
  have hind_t : iIndepFun (fun i : t ↦ X i) μ := hIndep t ht_sub ht_card
  have hind_pi : iIndepFun (fun (i : t') (y : s → ℝ) ↦ y i.val) ν :=
    (iIndepFun_pi (μ := fun i : s ↦ μ.map (X i)) fun _ ↦ aemeasurable_id).precomp
      Subtype.val_injective
  have hlhs_prod : (fun ω ↦ ∏ r : Fin (2 * m), (X (p r) ω - c (p r))) =
      fun ω ↦ ∏ i : t,
        (X i.val ω - c i.val) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ p r = i.val).card :=
    funext fun ω ↦ by
      rw [prod_tuple_eq_prod_image p (fun i ↦ X i ω - c i), ← Finset.prod_coe_sort t]
  have hrhs_prod : (fun y : s → ℝ ↦ ∏ r : Fin (2 * m), (y (q r) - c (q r).val)) =
      fun y ↦ ∏ i : t',
        (y i.val - c i.val.val) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ q r = i.val).card :=
    funext fun y ↦ by
      rw [prod_tuple_eq_prod_image q (fun i : s ↦ y i - c i.val), ← Finset.prod_coe_sort t']
  rw [hlhs_prod, hrhs_prod]
  rw [hind_t.integral_fun_prod_comp
      (f := fun (i : t) (x : ℝ) ↦
        (x - c i.val) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ p r = i.val).card)
      (fun i ↦ (hX i.val (ht_sub i.property)).aemeasurable)
      (fun i ↦ ((measurable_id.sub measurable_const).pow_const _).aestronglyMeasurable)]
  rw [hind_pi.integral_fun_prod_comp
      (f := fun (i : t') (x : ℝ) ↦
        (x - c i.val.val) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ q r = i.val).card)
      (fun i ↦ (measurable_pi_apply i.val).aemeasurable)
      (fun i ↦ ((measurable_id.sub measurable_const).pow_const _).aestronglyMeasurable)]
  rw [Finset.prod_coe_sort t (fun i ↦
        ∫ ω, (X i ω - c i) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ p r = i).card ∂μ),
      Finset.prod_coe_sort t' (fun i ↦
        ∫ ω : s → ℝ,
          (ω i - c i.val) ^ (Finset.univ.filter fun r : Fin (2 * m) ↦ q r = i).card ∂ν)]
  refine Finset.prod_bij (fun (i : ι) (hi : i ∈ t) ↦ (⟨i, ht_sub hi⟩ : s))
    (fun i hi ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem q (Finset.mem_univ r))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j hj ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨p r, Finset.mem_image_of_mem p (Finset.mem_univ r), Subtype.ext rfl⟩)
    (fun i hi ↦ ?_)
  have hfilt : (Finset.univ.filter fun r : Fin (2 * m) ↦ q r = ⟨i, ht_sub hi⟩) =
      Finset.univ.filter fun r : Fin (2 * m) ↦ p r = i := by
    ext r
    simp [q, Subtype.ext_iff]
  rw [hfilt, integral_pow_eval_pi_eq hX ⟨i, ht_sub hi⟩ (c i)]

private lemma pow_even_le_factorial_div_mul_exp_add (z t : ℝ) (ht : 0 < t) (m : ℕ) :
    z ^ (2 * m) ≤
      ((2 * m).factorial : ℝ) / t ^ (2 * m) * (Real.exp (t * z) + Real.exp (-t * z)) := by
  have htz : 0 ≤ t * |z| := mul_nonneg ht.le (abs_nonneg z)
  have h1 := Real.pow_div_factorial_le_exp (t * |z|) htz (2 * m)
  have habs_pow : (t * |z|) ^ (2 * m) = t ^ (2 * m) * z ^ (2 * m) := by
    rw [mul_pow, (even_two_mul m).pow_abs]
  have hexp_abs : Real.exp (t * |z|) ≤ Real.exp (t * z) + Real.exp (-t * z) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      linarith [Real.exp_pos (-t * z)]
    · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (t * z)]
  have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have htpow_pos : (0 : ℝ) < t ^ (2 * m) := pow_pos ht (2 * m)
  rw [habs_pow] at h1
  have h2 : t ^ (2 * m) * z ^ (2 * m) ≤ ((2 * m).factorial : ℝ) * Real.exp (t * |z|) :=
    ((div_le_iff₀ hfac_pos).mp h1).trans_eq (mul_comm _ _)
  have h3 : z ^ (2 * m) ≤ ((2 * m).factorial : ℝ) / t ^ (2 * m) * Real.exp (t * |z|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ htpow_pos, mul_comm]
    exact h2
  exact h3.trans (mul_le_mul_of_nonneg_left hexp_abs (div_nonneg hfac_pos.le htpow_pos.le))

private lemma exp_neg_sub_one_add_le (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) - 1 + t ≤ Real.exp t - 1 - t := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    ring
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun x ↦ (hg_deriv x).differentiableAt)
    fun x ↦ by
      rw [(hg_deriv x).deriv]
      have hprod : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      nlinarith
  have hg0 : g 0 ≤ g t := hg_mono ht
  dsimp only [g] at hg0
  simp only [neg_zero, Real.exp_zero, mul_zero, sub_self] at hg0
  linarith

/-- **Even-moment MGF majorant under `(2 * m)`-wise independence**: for measurable `[0, 1]`-valued
random variables `(X i)_{i ∈ s}` whose subsets of size at most `2 * m` are mutually independent,
with total expectation `m₀ = ∑ i ∈ s, ∫ ω, X i ω ∂μ`, and for every `t > 0`,
`∫ ω, (∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) ^ (2 * m) ∂μ ≤
  2 * (2 * m)! / t ^ (2 * m) * exp (m₀ * (exp t - 1 - t))`. -/
theorem integral_sum_sub_pow_even_le_mgf (s : Finset ι) (X : ι → Ω → ℝ) (m : ℕ)
    {t : ℝ} (ht : 0 < t)
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ 2 * m → iIndepFun (fun i : t ↦ X i) μ) :
    ∫ ω, (∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) ^ (2 * m) ∂μ ≤
      2 * ((2 * m).factorial : ℝ) / t ^ (2 * m) *
        Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
  rw [integral_sum_sub_pow_eq_pi s X m hX h01 hIndep]
  let ν : Measure (s → ℝ) := Measure.pi fun i : s ↦ μ.map (X i)
  let m₀ : ℝ := ∑ i ∈ s, ∫ ω', X i ω' ∂μ
  let Z : (s → ℝ) → ℝ := fun y ↦ ∑ i : s, (y i - ∫ ω', X i ω' ∂μ)
  have hpi_ind : iIndepFun (fun (i : s) (y : s → ℝ) ↦ y i) ν :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hpi_meas : ∀ i ∈ (Finset.univ : Finset s), AEMeasurable (fun y : s → ℝ ↦ y i) ν :=
    fun i _ ↦ (measurable_pi_apply i).aemeasurable
  have hpi_01 : ∀ i ∈ (Finset.univ : Finset s), ∀ᵐ y ∂ν, y i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_mem_Icc_eval_pi hX h01 i
  have hsum_mean : ∑ i ∈ (Finset.univ : Finset s), ∫ y, y i ∂ν = m₀ := by
    have hcoord : ∀ i : s, ∫ y, y i ∂ν = ∫ ω', X i.val ω' ∂μ := fun i ↦ integral_eval_pi_eq hX i
    simp_rw [hcoord]
    exact Finset.sum_coe_sort s (fun i ↦ ∫ ω', X i ω' ∂μ)
  have hZ_eq : ∀ y : s → ℝ, Z y = (∑ i ∈ (Finset.univ : Finset s), y i) - m₀ := fun y ↦ by
    dsimp only [Z, m₀]
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s (fun i ↦ ∫ ω', X i ω' ∂μ)]
  have hmgf_bound : ∀ u : ℝ,
      Integrable (fun y ↦ Real.exp (u * Z y)) ν ∧
        ∫ y, Real.exp (u * Z y) ∂ν ≤ Real.exp (m₀ * (Real.exp u - 1 - u)) := fun u ↦ by
    have hintS := hpi_ind.integrable_exp_mul_sum_of_ae_mem_Icc hpi_meas hpi_01 u
    have hfactor : (fun y ↦ Real.exp (u * Z y)) =
        fun y ↦ Real.exp (-u * m₀) * Real.exp (u * ∑ i ∈ (Finset.univ : Finset s), y i) := by
      ext y
      rw [hZ_eq y, ← Real.exp_add]
      congr 1
      ring
    refine ⟨?_, ?_⟩
    · rw [hfactor]
      exact hintS.const_mul _
    · rw [hfactor, integral_const_mul]
      have hmgf := hpi_ind.mgf_sum_le_exp_mul_exp_sub_one hpi_meas hpi_01 u
      rw [hsum_mean] at hmgf
      calc Real.exp (-u * m₀) * ∫ y, Real.exp (u * ∑ i ∈ (Finset.univ : Finset s), y i) ∂ν
          ≤ Real.exp (-u * m₀) * Real.exp (m₀ * (Real.exp u - 1)) :=
            mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
        _ = Real.exp (m₀ * (Real.exp u - 1 - u)) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hZ_pow_int : Integrable (fun y ↦ Z y ^ (2 * m)) ν := by
    have hZ_meas : Measurable (fun y : s → ℝ ↦ Z y ^ (2 * m)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).sub measurable_const).pow_const (2 * m)
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable ((s.card : ℝ) ^ (2 * m)) ?_
    have hall : ∀ᵐ y ∂ν, ∀ i ∈ (Finset.univ : Finset s), y i ∈ Set.Icc (0 : ℝ) 1 :=
      (Filter.eventually_all_finset Finset.univ).2 fun i _ ↦ ae_mem_Icc_eval_pi hX h01 i
    filter_upwards [hall] with y hy
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * m)
    calc |Z y| ≤ ∑ i : s, |y i - ∫ ω', X i ω' ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hm := integral_mem_Icc_of_ae_mem_Icc (hX i.val i.property) (h01 i.val i.property)
          have hyi := hy i (Finset.mem_univ _)
          exact abs_le.mpr ⟨by linarith [hyi.1, hm.2], by linarith [hyi.2, hm.1]⟩
      _ = (s.card : ℝ) := by simp
  have hpos_int := (hmgf_bound t).1
  have hneg_int := (hmgf_bound (-t)).1
  have hpos_le := (hmgf_bound t).2
  have hneg_le := (hmgf_bound (-t)).2
  have hm0_nn : 0 ≤ m₀ :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ h ↦ h.1)
  have hneg_le' : ∫ y, Real.exp (-t * Z y) ∂ν ≤ Real.exp (m₀ * (Real.exp t - 1 - t)) := by
    refine hneg_le.trans (Real.exp_le_exp.mpr ?_)
    have hcmp := exp_neg_sub_one_add_le t ht.le
    rw [sub_neg_eq_add]
    exact mul_le_mul_of_nonneg_left hcmp hm0_nn
  have hC_nn : 0 ≤ ((2 * m).factorial : ℝ) / t ^ (2 * m) := by positivity
  calc ∫ y, Z y ^ (2 * m) ∂ν
      ≤ ∫ y, (((2 * m).factorial : ℝ) / t ^ (2 * m) *
          (Real.exp (t * Z y) + Real.exp (-t * Z y))) ∂ν :=
        integral_mono hZ_pow_int ((hpos_int.add hneg_int).const_mul _) fun y ↦
          pow_even_le_factorial_div_mul_exp_add (Z y) t ht m
    _ = ((2 * m).factorial : ℝ) / t ^ (2 * m) *
          ((∫ y, Real.exp (t * Z y) ∂ν) + ∫ y, Real.exp (-t * Z y) ∂ν) := by
        rw [integral_const_mul, integral_add hpos_int hneg_int]
    _ ≤ ((2 * m).factorial : ℝ) / t ^ (2 * m) *
          (Real.exp (m₀ * (Real.exp t - 1 - t)) + Real.exp (m₀ * (Real.exp t - 1 - t))) :=
        mul_le_mul_of_nonneg_left (add_le_add hpos_le hneg_le') hC_nn
    _ = 2 * ((2 * m).factorial : ℝ) / t ^ (2 * m) *
          Real.exp (m₀ * (Real.exp t - 1 - t)) := by ring

end EvenMomentTransfer

/-! ### Schmidt–Siegel–Srinivasan tail inequalities via `(2 * m)`-th moment Markov -/

section TailBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma measureReal_abs_sum_sub_ge_le_of_even_moment
    (s : Finset ι) (X : ι → Ω → ℝ) (m : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ 2 * m → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * ((2 * m).factorial : ℝ) / (a * t) ^ (2 * m) *
        Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)
  have hS_eq : ∀ ω, ∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ = S ω := fun ω ↦ by
    dsimp only [S]
    rw [Finset.sum_sub_distrib]
  have hS_meas : Measurable (fun ω ↦ S ω ^ (2 * m)) :=
    (Finset.measurable_sum s fun i hi ↦ (hX i hi).sub measurable_const).pow_const (2 * m)
  have hS_int : Integrable (fun ω ↦ S ω ^ (2 * m)) μ := by
    refine Integrable.of_bound hS_meas.aestronglyMeasurable ((s.card : ℝ) ^ (2 * m)) ?_
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      (Filter.eventually_all_finset s).2 h01
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * m)
    calc |S ω| ≤ ∑ i ∈ s, |X i ω - ∫ ω', X i ω' ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          have hm := integral_mem_Icc_of_ae_mem_Icc (hX i hi) (h01 i hi)
          exact abs_le.mpr ⟨by linarith [(hω i hi).1, hm.2], by linarith [(hω i hi).2, hm.1]⟩
      _ = (s.card : ℝ) := by simp
  have hS_nn : 0 ≤ᵐ[μ] fun ω ↦ S ω ^ (2 * m) :=
    Filter.Eventually.of_forall fun ω ↦ Even.pow_nonneg (even_two_mul m) (S ω)
  have hsub : {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ⊆
      {ω | a ^ (2 * m) ≤ S ω ^ (2 * m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hS_eq ω] at hω
    have hpow := pow_le_pow_left₀ ha.le hω (2 * m)
    rwa [Even.pow_abs (even_two_mul m)] at hpow
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nn hS_int (a ^ (2 * m))
  have ha_pow : 0 < a ^ (2 * m) := pow_pos ha (2 * m)
  have hmono : μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      μ.real {ω | a ^ (2 * m) ≤ S ω ^ (2 * m)} :=
    measureReal_mono hsub
  have hdiv : μ.real {ω | a ^ (2 * m) ≤ S ω ^ (2 * m)} ≤
      (∫ ω, S ω ^ (2 * m) ∂μ) / a ^ (2 * m) := by
    rw [le_div_iff₀ ha_pow, mul_comm]
    exact hmarkov
  have hmgf := integral_sum_sub_pow_even_le_mgf s X m ht hX h01 hIndep
  calc μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|}
      ≤ (∫ ω, S ω ^ (2 * m) ∂μ) / a ^ (2 * m) := hmono.trans hdiv
    _ ≤ (2 * ((2 * m).factorial : ℝ) / t ^ (2 * m) *
          Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t))) / a ^ (2 * m) :=
        div_le_div_of_nonneg_right hmgf ha_pow.le
    _ = 2 * ((2 * m).factorial : ℝ) / (a * t) ^ (2 * m) *
          Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
        rw [mul_pow]
        ring

private lemma measureReal_abs_sum_sub_ge_le_stirling
    (s : Finset ι) (X : ι → Ω → ℝ) {m : ℕ} (hm : 1 ≤ m) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ 2 * m → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 1 * (2 * m : ℝ) *
        ((2 * m : ℝ) / (Real.exp 1 * a * t)) ^ (2 * m) *
        Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
  have hbase := measureReal_abs_sum_sub_ge_le_of_even_moment s X m ha ht hX h01 hIndep
  have hfac := factorial_le_exp_mul_pow (r := 2 * m) (by omega)
  have hcast : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
  rw [hcast] at hfac
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have halg : 2 * (Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / Real.exp 1) ^ (2 * m)) /
      (a * t) ^ (2 * m) =
      2 * Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / (Real.exp 1 * a * t)) ^ (2 * m) := by
    simp only [div_pow, mul_pow]
    field_simp [he_pos.ne', ha.ne', ht.ne']
  refine hbase.trans ?_
  calc 2 * ((2 * m).factorial : ℝ) / (a * t) ^ (2 * m) *
        Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t))
      ≤ 2 * (Real.exp 1 * (2 * m : ℝ) * ((2 * m : ℝ) / Real.exp 1) ^ (2 * m)) /
          (a * t) ^ (2 * m) *
          Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
        gcongr
    _ = 2 * Real.exp 1 * (2 * m : ℝ) *
          ((2 * m : ℝ) / (Real.exp 1 * a * t)) ^ (2 * m) *
          Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
        rw [halg]

private lemma half_mul_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : u * (1 / 2 : ℝ) = u / 2 := by ring
  rw [harg] at hconv
  nlinarith

private lemma exp_sub_one_sub_le_of_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 - t ≤ (5 / 8 : ℝ) * t ^ 2 := by
  have h := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat, abs_of_nonneg ht0] at h
  have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [h3] at h
  have hup := (abs_le.mp h).2
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

private lemma two_mul_exp_three_mul_exp_neg_div_24_le_400 {y : ℝ} :
    2 * Real.exp 3 * y * Real.exp (-(y / 24)) ≤ 400 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : y / 24 ≤ Real.exp (y / 24 - 1) := by
    linarith [Real.add_one_le_exp (y / 24 - 1)]
  have h2 : y * Real.exp (-(y / 24)) ≤ 24 * Real.exp (-1) := by
    rw [Real.exp_sub] at h1
    have hmul : y / 24 * Real.exp 1 ≤ Real.exp (y / 24) :=
      (le_div_iff₀ (Real.exp_pos 1)).mp h1
    rw [Real.exp_neg, Real.exp_neg]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos 1)]
    linarith
  have hexp3 : Real.exp 3 * Real.exp (-1) = Real.exp 1 ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    norm_num
  calc 2 * Real.exp 3 * y * Real.exp (-(y / 24))
      = 2 * Real.exp 3 * (y * Real.exp (-(y / 24))) := by ring
    _ ≤ 2 * Real.exp 3 * (24 * Real.exp (-1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 48 * (Real.exp 3 * Real.exp (-1)) := by ring
    _ = 48 * Real.exp 1 ^ 2 := by rw [hexp3]
    _ ≤ 48 * (2.72 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    _ ≤ 400 := by norm_num

private lemma two_mul_exp_three_mul_exp_neg_div_24_le_one {y : ℝ} (hy : 400 ≤ y) :
    2 * Real.exp 3 * y * Real.exp (-(y / 24)) ≤ 1 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 < (2.72 : ℝ) ^ 3 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← exp_natCast_mul]
      norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hpow := Real.pow_div_factorial_le_exp (x := y / 24) (by linarith) 6
  have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
  rw [hfac6] at hpow
  have hpoly : 2 * (2.72 : ℝ) ^ 3 * y ≤ (y / 24) ^ 6 / 720 := by
    have h1 : (400 : ℝ) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy 5
    have h2 : (y / 24) ^ 6 / 720 = y * (y ^ 5 / (24 ^ 6 * 720)) := by ring
    rw [h2]
    have h3 : 2 * (2.72 : ℝ) ^ 3 ≤ (400 : ℝ) ^ 5 / (24 ^ 6 * 720) := by norm_num
    have h4 : (400 : ℝ) ^ 5 / (24 ^ 6 * 720) ≤ y ^ 5 / (24 ^ 6 * 720) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    nlinarith
  have hbound : 2 * Real.exp 3 * y ≤ Real.exp (y / 24) := by
    have hmul : 2 * Real.exp 3 * y ≤ 2 * (2.72 : ℝ) ^ 3 * y := by nlinarith
    exact (hmul.trans hpoly).trans hpow
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact hbound

private lemma measureReal_abs_sum_sub_ge_le_of_tilt
    (s : Finset ι) (X : ι → Ω → ℝ) {k : ℕ} {a t y : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hy_ge : 6 ≤ y)
    (hat_lo : y / 2 ≤ a * t) (hat_hi : a * t ≤ y) (hyk : y ≤ (k : ℝ))
    (hrate : (3 / 8 : ℝ) * y ≤ a * t - (∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 3 * y * Real.exp (-(y / 24)) * Real.exp (-y / 3) := by
  let m : ℕ := Nat.floor (a * t / 2)
  have hm_ge_one : 1 ≤ m := Nat.le_floor (by linarith)
  have h2m_le_at : (2 * m : ℝ) ≤ a * t := by
    have hfl := Nat.floor_le (show 0 ≤ a * t / 2 by positivity)
    linarith
  have hat_sub_two : a * t - 2 < (2 * m : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (a * t / 2)
    linarith
  have h2m_le_k : 2 * m ≤ k := by
    have hreal : ((2 * m : ℕ) : ℝ) ≤ (k : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hIndep_m : ∀ u : Finset ι, u ⊆ s → u.card ≤ 2 * m → iIndepFun (fun i : u ↦ X i) μ :=
    fun u hu huc ↦ hIndep u hu (huc.trans h2m_le_k)
  have hst := measureReal_abs_sum_sub_ge_le_stirling s X hm_ge_one ha ht hX h01 hIndep_m
  have hratio_le : ((2 * m : ℝ) / (Real.exp 1 * a * t)) ^ (2 * m) ≤ Real.exp (-(2 * m : ℝ)) := by
    have hsplit : (2 * m : ℝ) / (Real.exp 1 * a * t) =
        ((2 * m : ℝ) / (a * t)) * Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne', ha.ne', ht.ne']
    have hle1 : (2 * m : ℝ) / (a * t) ≤ 1 := (div_le_one (mul_pos ha ht)).mpr h2m_le_at
    have hpow1 : ((2 * m : ℝ) / (a * t)) ^ (2 * m) ≤ 1 :=
      pow_le_one₀ (by positivity) hle1
    rw [hsplit, mul_pow, ← exp_natCast_mul]
    have hexp_eq : ((2 * m : ℕ) : ℝ) * (-1 : ℝ) = -(2 * m : ℝ) := by push_cast; ring
    rw [hexp_eq]
    simpa using mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
  have h2m_le_y : (2 * m : ℝ) ≤ y := h2m_le_at.trans hat_hi
  have hexp_comb : -(2 * m : ℝ) + (∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t) ≤
      2 - (3 / 8 : ℝ) * y := by
    linarith
  calc μ.real {ω | a ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|}
      ≤ 2 * Real.exp 1 * (2 * m : ℝ) *
          ((2 * m : ℝ) / (Real.exp 1 * a * t)) ^ (2 * m) *
          Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := hst
    _ ≤ 2 * Real.exp 1 * y * Real.exp (-(2 * m : ℝ)) *
          Real.exp ((∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
        have h1 : 2 * Real.exp 1 * (2 * m : ℝ) ≤ 2 * Real.exp 1 * y := by
          have : 0 ≤ 2 * Real.exp 1 := by positivity
          nlinarith
        have h2 := mul_le_mul h1 hratio_le (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 * Real.exp 1 * y *
          Real.exp (-(2 * m : ℝ) + (∑ i ∈ s, ∫ ω', X i ω' ∂μ) * (Real.exp t - 1 - t)) := by
        rw [mul_assoc (2 * Real.exp 1 * y), ← Real.exp_add]
    _ ≤ 2 * Real.exp 1 * y * Real.exp (2 - (3 / 8 : ℝ) * y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_comb) (by positivity)
    _ = 2 * Real.exp 3 * y * Real.exp (-(y / 24)) * Real.exp (-y / 3) := by
        have h3 : Real.exp 1 * Real.exp (2 - (3 / 8 : ℝ) * y) =
            Real.exp 3 * Real.exp (-(y / 24)) * Real.exp (-y / 3) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc 2 * Real.exp 1 * y * Real.exp (2 - (3 / 8 : ℝ) * y)
            = 2 * y * (Real.exp 1 * Real.exp (2 - (3 / 8 : ℝ) * y)) := by ring
          _ = 2 * y * (Real.exp 3 * Real.exp (-(y / 24)) * Real.exp (-y / 3)) := by rw [h3]
          _ = 2 * Real.exp 3 * y * Real.exp (-(y / 24)) * Real.exp (-y / 3) := by ring

private lemma one_le_400_mul_exp_neg_div_three {y : ℝ} (hy : y < 6) :
    1 ≤ 400 * Real.exp (-y / 3) := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp (-2 : ℝ) ≤ Real.exp (-y / 3) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-2 : ℝ) = (Real.exp 1 ^ 2)⁻¹ := by
    rw [Real.exp_neg, sq, ← Real.exp_add]
    norm_num
  have h3 : (1 : ℝ) ≤ 400 * (Real.exp 1 ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (sq_pos_of_pos (Real.exp_pos 1))]
    nlinarith [Real.exp_pos 1]
  rw [← h2] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

private lemma small_regime_ge_six (s : Finset ι) (X : ι → Ω → ℝ)
    {k : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h6 : 6 ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 3 * (γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ)) *
        Real.exp (-(γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 24)) *
        Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) := by
  let m₀ : ℝ := ∑ i ∈ s, ∫ ω', X i ω' ∂μ
  let y : ℝ := γ ^ 2 * m₀
  let t : ℝ := Real.log (1 + γ)
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have ht_le : t ≤ γ := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + γ)
    linarith
  have ht_ge : γ / 2 ≤ t := half_mul_le_log_one_add hγ0.le hγ1
  have hrate : (3 / 8 : ℝ) * y ≤ (γ * m₀) * t - m₀ * (Real.exp t - 1 - t) := by
    have hexp : Real.exp t = 1 + γ := Real.exp_log (by linarith)
    have hid : (γ * m₀) * t - m₀ * (Real.exp t - 1 - t) = m₀ * bennettRate γ := by
      rw [hexp, bennettRate_def]
      ring
    have hbern := bernstein_rate_le_bennettRate hγ0.le
    have h38 : (3 / 8 : ℝ) * γ ^ 2 ≤ γ ^ 2 / (2 * (1 + γ / 3)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg γ]
    rw [hid]
    dsimp only [y]
    have hcomb : (3 / 8 : ℝ) * γ ^ 2 ≤ bennettRate γ := h38.trans hbern
    nlinarith
  have hres := measureReal_abs_sum_sub_ge_le_of_tilt s X (a := γ * m₀) (t := t) (y := y)
    (mul_pos hγ0 hm₀) ht_pos h6
    (by dsimp only [y]; nlinarith)
    (by dsimp only [y]; nlinarith)
    hk hrate hX h01 hIndep
  simpa [y, m₀, neg_mul] using hres

private lemma large_regime_ge_six (s : Finset ι) (X : ι → Ω → ℝ)
    {k : ℕ} {γ : ℝ}
    (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h6 : 6 ≤ γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 3 * (γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ)) *
        Real.exp (-(γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 24)) *
        Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) := by
  let m₀ : ℝ := ∑ i ∈ s, ∫ ω', X i ω' ∂μ
  let y : ℝ := γ * m₀
  let t : ℝ := Real.log 2
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  have ht_le : t ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ht_ge : (1 / 2 : ℝ) ≤ t := by linarith [Real.log_two_gt_d9]
  have hrate : (3 / 8 : ℝ) * y ≤ (γ * m₀) * t - m₀ * (Real.exp t - 1 - t) := by
    have hexp : Real.exp t = 2 := Real.exp_log (by norm_num)
    have hphi_nn : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
    have hm_le_ym : m₀ ≤ γ * m₀ := le_mul_of_one_le_left hm₀.le hγ1
    have h1 : m₀ * (Real.exp t - 1 - t) ≤ (γ * m₀) * (Real.exp t - 1 - t) :=
      mul_le_mul_of_nonneg_right hm_le_ym hphi_nn
    have h2 : (3 / 8 : ℝ) ≤ 2 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
    have h3 : (γ * m₀) * t - (γ * m₀) * (Real.exp t - 1 - t) = y * (2 * Real.log 2 - 1) := by
      dsimp only [y, t]
      rw [hexp]
      ring
    have hy_pos : 0 < y := mul_pos (by linarith) hm₀
    nlinarith
  have hres := measureReal_abs_sum_sub_ge_le_of_tilt s X (a := γ * m₀) (t := t) (y := y)
    (mul_pos (by linarith) hm₀) ht_pos h6
    (by dsimp only [y]; nlinarith)
    (by dsimp only [y]; nlinarith)
    hk hrate hX h01 hIndep
  simpa [y, m₀, neg_mul] using hres

/-- **Small/moderate deviation Schmidt–Siegel–Srinivasan Chernoff bound**: for measurable
`[0, 1]`-valued random variables `(X i)_{i ∈ s}` with total expectation
`m₀ = ∑ i ∈ s, ∫ ω, X i ω ∂μ > 0`, `0 < γ ≤ 1`, `γ ^ 2 * m₀ ≤ k`, and every subset `t ⊆ s` of
cardinality at most `k` mutually independent,
`μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ 400 * exp (-γ ^ 2 * m₀ / 3)`. -/
theorem measureReal_abs_sum_sub_ge_le_small (s : Finset ι) (X : ι → Ω → ℝ)
    {k : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      400 * Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) := by
  by_cases h6 : 6 ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ)
  · refine (small_regime_ge_six s X hγ0 hγ1 hm₀ h6 hk hX h01 hIndep).trans ?_
    exact mul_le_mul_of_nonneg_right two_mul_exp_three_mul_exp_neg_div_24_le_400
      (Real.exp_pos _).le
  · push Not at h6
    have h1 := one_le_400_mul_exp_neg_div_three h6
    have halg : -(γ ^ 2 * ∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3 =
        -γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3 := by ring
    rw [halg] at h1
    exact measureReal_le_one.trans h1

/-- **Thresholded unit-prefactor small/moderate deviation Schmidt–Siegel–Srinivasan bound**: under
the hypotheses of `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_small` with the additional
threshold `400 ≤ γ ^ 2 * m₀`,
`μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ exp (-γ ^ 2 * m₀ / 3)`. -/
theorem measureReal_abs_sum_sub_ge_le_exp_small (s : Finset ι) (X : ι → Ω → ℝ)
    {k : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h400 : 400 ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) := by
  refine (small_regime_ge_six s X hγ0 hγ1 hm₀ (by linarith) hk hX h01 hIndep).trans ?_
  simpa using mul_le_mul_of_nonneg_right
    (two_mul_exp_three_mul_exp_neg_div_24_le_one h400) (Real.exp_pos _).le

/-- **Large deviation Schmidt–Siegel–Srinivasan Chernoff bound**: for measurable `[0, 1]`-valued
random variables `(X i)_{i ∈ s}` with total expectation `m₀ = ∑ i ∈ s, ∫ ω, X i ω ∂μ > 0`,
`1 ≤ γ`, `γ * m₀ ≤ k`, and every subset `t ⊆ s` of cardinality at most `k` mutually independent,
`μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ 400 * exp (-γ * m₀ / 3)`. -/
theorem measureReal_abs_sum_sub_ge_le_large (s : Finset ι) (X : ι → Ω → ℝ)
    {k : ℕ} {γ : ℝ}
    (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      400 * Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) := by
  by_cases h6 : 6 ≤ γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ)
  · refine (large_regime_ge_six s X hγ1 hm₀ h6 hk hX h01 hIndep).trans ?_
    exact mul_le_mul_of_nonneg_right two_mul_exp_three_mul_exp_neg_div_24_le_400
      (Real.exp_pos _).le
  · push Not at h6
    have h1 := one_le_400_mul_exp_neg_div_three h6
    have halg : -(γ * ∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3 =
        -γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3 := by ring
    rw [halg] at h1
    exact measureReal_le_one.trans h1

/-- **Thresholded unit-prefactor large deviation Schmidt–Siegel–Srinivasan bound**: under the
hypotheses of `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_large` with the additional
threshold `400 ≤ γ * m₀`,
`μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ exp (-γ * m₀ / 3)`. -/
theorem measureReal_abs_sum_sub_ge_le_exp_large (s : Finset ι) (X : ι → Ω → ℝ)
    {k : ℕ} {γ : ℝ}
    (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h400 : 400 ≤ γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) := by
  refine (large_regime_ge_six s X hγ1 hm₀ (by linarith) hk hX h01 hIndep).trans ?_
  simpa using mul_le_mul_of_nonneg_right
    (two_mul_exp_three_mul_exp_neg_div_24_le_one h400) (Real.exp_pos _).le

/-- **Large-mean / limited-$k$ Schmidt–Siegel–Srinivasan tail bound**: for measurable
`[0, 1]`-valued random variables `(X i)_{i ∈ s}` with total expectation
`m₀ = ∑ i ∈ s, ∫ ω, X i ω ∂μ > 0`, `0 < γ ≤ 1`, `1 ≤ m`, `2 * m ≤ k`, `(4 * m : ℝ) ≤ γ ^ 2 * m₀`,
and every subset `t ⊆ s` of cardinality at most `k` mutually independent,
`μ.real {ω | γ * m₀ ≤ |∑ i ∈ s, X i ω - m₀|} ≤ 2 * exp 1 * (2 * m) * exp (-m / 2)`. -/
theorem measureReal_abs_sum_sub_ge_le_limited_k (s : Finset ι) (X : ι → Ω → ℝ)
    {k m : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm : 1 ≤ m) (hmk : 2 * m ≤ k)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hlim : (4 * m : ℝ) ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hIndep : ∀ t : Finset ι, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2)) := by
  let m₀ : ℝ := ∑ i ∈ s, ∫ ω', X i ω' ∂μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let t : ℝ := (2 * m : ℝ) / (γ * m₀)
  have ha_pos : 0 < γ * m₀ := mul_pos hγ0 hm₀
  have ht_pos : 0 < t := div_pos (by positivity) ha_pos
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 2)]
    have hγ_le : γ ^ 2 * m₀ ≤ γ * m₀ := by nlinarith
    linarith
  have hIndep_m : ∀ u : Finset ι, u ⊆ s → u.card ≤ 2 * m → iIndepFun (fun i : u ↦ X i) μ :=
    fun u hu huc ↦ hIndep u hu (huc.trans hmk)
  have hst := measureReal_abs_sum_sub_ge_le_stirling s X hm ha_pos ht_pos hX h01 hIndep_m
  have hat_eq : γ * m₀ * t = (2 * m : ℝ) := by
    dsimp only [t]
    exact mul_div_cancel₀ _ ha_pos.ne'
  have hratio : (2 * m : ℝ) / (Real.exp 1 * (γ * m₀) * t) = Real.exp (-1) := by
    rw [mul_assoc, hat_eq, Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', hm_pos.ne']
  have hpow_eq : ((2 * m : ℝ) / (Real.exp 1 * (γ * m₀) * t)) ^ (2 * m) =
      Real.exp (-(2 * m : ℝ)) := by
    rw [hratio, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hphi : m₀ * (Real.exp t - 1 - t) ≤ (5 / 8 : ℝ) * (m : ℝ) := by
    have h1 := exp_sub_one_sub_le_of_le_half ht_pos.le ht_le_half
    have ht_sq : m₀ * t ^ 2 = (4 * (m : ℝ) ^ 2) / (γ ^ 2 * m₀) := by
      dsimp only [t]
      field_simp [hγ0.ne', hm₀.ne']
      ring
    have hdiv_le : (4 * (m : ℝ) ^ 2) / (γ ^ 2 * m₀) ≤ (m : ℝ) := by
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hγ0) hm₀)]
      nlinarith
    calc m₀ * (Real.exp t - 1 - t)
        ≤ m₀ * ((5 / 8 : ℝ) * t ^ 2) := mul_le_mul_of_nonneg_left h1 hm₀.le
      _ = (5 / 8 : ℝ) * (m₀ * t ^ 2) := by ring
      _ = (5 / 8 : ℝ) * ((4 * (m : ℝ) ^ 2) / (γ ^ 2 * m₀)) := by rw [ht_sq]
      _ ≤ (5 / 8 : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
  refine hst.trans ?_
  rw [hpow_eq, mul_assoc (2 * Real.exp 1 * (2 * m : ℝ)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith

end TailBounds

/-! ### `IsTuplewiseIndepFun` wrapper corollaries on finite index types -/

section TuplewiseWrappers

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma iIndepFun_of_isTuplewiseIndepFun_le_card [Fintype ι] {k : ℕ} {X : ι → Ω → ℝ}
    (hIndep : IsTuplewiseIndepFun k X μ) (hk_card : k ≤ Fintype.card ι)
    {t : Finset ι} (ht : t.card ≤ k) :
    iIndepFun (fun i : t ↦ X i) μ :=
  (hIndep.mono_of_le_card ht hk_card).iIndepFun_finset rfl

variable [IsProbabilityMeasure μ]

/-- Small/moderate deviation Schmidt–Siegel–Srinivasan Chernoff bound from
`ProbabilityTheory.IsTuplewiseIndepFun k X μ` on a finite index type with `k ≤ Fintype.card ι`. -/
theorem IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_small [Fintype ι]
    {k : ℕ} {X : ι → Ω → ℝ} (hIndep : IsTuplewiseIndepFun k X μ)
    (hk_card : k ≤ Fintype.card ι) (s : Finset ι) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      400 * Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  ProbabilityTheory.measureReal_abs_sum_sub_ge_le_small s X hγ0 hγ1 hm₀ hk hX h01
    fun _ _ htc ↦ iIndepFun_of_isTuplewiseIndepFun_le_card hIndep hk_card htc

/-- Thresholded unit-prefactor small/moderate deviation Schmidt–Siegel–Srinivasan bound from
`ProbabilityTheory.IsTuplewiseIndepFun k X μ` on a finite index type with `k ≤ Fintype.card ι`. -/
theorem IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_exp_small [Fintype ι]
    {k : ℕ} {X : ι → Ω → ℝ} (hIndep : IsTuplewiseIndepFun k X μ)
    (hk_card : k ≤ Fintype.card ι) (s : Finset ι) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h400 : 400 ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  ProbabilityTheory.measureReal_abs_sum_sub_ge_le_exp_small s X hγ0 hγ1 hm₀ h400 hk hX h01
    fun _ _ htc ↦ iIndepFun_of_isTuplewiseIndepFun_le_card hIndep hk_card htc

/-- Large deviation Schmidt–Siegel–Srinivasan Chernoff bound from
`ProbabilityTheory.IsTuplewiseIndepFun k X μ` on a finite index type with `k ≤ Fintype.card ι`. -/
theorem IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_large [Fintype ι]
    {k : ℕ} {X : ι → Ω → ℝ} (hIndep : IsTuplewiseIndepFun k X μ)
    (hk_card : k ≤ Fintype.card ι) (s : Finset ι) {γ : ℝ}
    (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      400 * Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  ProbabilityTheory.measureReal_abs_sum_sub_ge_le_large s X hγ1 hm₀ hk hX h01
    fun _ _ htc ↦ iIndepFun_of_isTuplewiseIndepFun_le_card hIndep hk_card htc

/-- Thresholded unit-prefactor large deviation Schmidt–Siegel–Srinivasan bound from
`ProbabilityTheory.IsTuplewiseIndepFun k X μ` on a finite index type with `k ≤ Fintype.card ι`. -/
theorem IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_exp_large [Fintype ι]
    {k : ℕ} {X : ι → Ω → ℝ} (hIndep : IsTuplewiseIndepFun k X μ)
    (hk_card : k ≤ Fintype.card ι) (s : Finset ι) {γ : ℝ}
    (hγ1 : 1 ≤ γ)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (h400 : 400 ≤ γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hk : γ * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      Real.exp (-γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) :=
  ProbabilityTheory.measureReal_abs_sum_sub_ge_le_exp_large s X hγ1 hm₀ h400 hk hX h01
    fun _ _ htc ↦ iIndepFun_of_isTuplewiseIndepFun_le_card hIndep hk_card htc

/-- Large-mean / limited-$k$ Schmidt–Siegel–Srinivasan tail bound from
`ProbabilityTheory.IsTuplewiseIndepFun k X μ` on a finite index type with `k ≤ Fintype.card ι`. -/
theorem IsTuplewiseIndepFun.measureReal_abs_sum_sub_ge_le_limited_k [Fintype ι]
    {k m : ℕ} {X : ι → Ω → ℝ} (hIndep : IsTuplewiseIndepFun k X μ)
    (hk_card : k ≤ Fintype.card ι) (s : Finset ι) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hm : 1 ≤ m) (hmk : 2 * m ≤ k)
    (hm₀ : 0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ)
    (hlim : (4 * m : ℝ) ≤ γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ))
    (hX : ∀ i ∈ s, Measurable (X i))
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} ≤
      2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2)) :=
  ProbabilityTheory.measureReal_abs_sum_sub_ge_le_limited_k s X hγ0 hγ1 hm hmk hm₀ hlim hX h01
    fun _ _ htc ↦ iIndepFun_of_isTuplewiseIndepFun_le_card hIndep hk_card htc

end TuplewiseWrappers

/-! ### Sharpness counterexample and positive non-vacuity witness -/

section SharpnessAndWitnesses

/-- **Sharpness of the prefactor / threshold**: for a single fair Bernoulli random variable on
`Bool` under `(PMF.uniformFintype Bool).toMeasure`, with `s = {()}`, `m₀ = 1 / 2`, `γ = 1`, and
`k = 2`, all hypotheses of `ProbabilityTheory.measureReal_abs_sum_sub_ge_le_small` hold (and
`γ ^ 2 * m₀ = 1 / 2 ≤ 2`), yet the tail probability equals `1`, strictly exceeding the
unthresholded unit-prefactor bound `exp (-γ ^ 2 * m₀ / 3)`. -/
theorem exists_bernoulli_not_kWiseChernoff_unthresholded :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X : Unit → Ω → ℝ)
      (s : Finset Unit) (k : ℕ) (γ : ℝ),
      0 < γ ∧ γ ≤ 1 ∧
      0 < ∑ i ∈ s, ∫ ω, X i ω ∂μ ∧
      γ ^ 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) ≤ (k : ℝ) ∧
      (∀ i ∈ s, Measurable (X i)) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : Finset Unit, t ⊆ s → t.card ≤ k → iIndepFun (fun i : t ↦ X i) μ) ∧
      μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} = 1 ∧
      Real.exp (-γ ^ 2 * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) / 3) <
        μ.real {ω | γ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) ≤
          |∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ|} := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let X : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  let s : Finset Unit := {()}
  have hmean : ∫ b : Bool, X () b ∂μ = 1 / 2 := by
    change ∫ b : Bool, X () b ∂((PMF.uniformFintype Bool).toMeasure) = 1 / 2
    rw [PMF.integral_eq_sum]
    simp [X, PMF.uniformFintype_apply]
  have hsum_mean : ∑ i ∈ s, ∫ b : Bool, X i b ∂μ = 1 / 2 := by
    simp [s, hmean]
  have hevent : {b : Bool | 1 * (∑ i ∈ s, ∫ b', X i b' ∂μ) ≤
      |∑ i ∈ s, X i b - ∑ i ∈ s, ∫ b', X i b' ∂μ|} = Set.univ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hsum_mean, one_mul, s,
      Finset.sum_singleton]
    cases b <;> norm_num [X]
  have hprob : μ.real {b : Bool | 1 * (∑ i ∈ s, ∫ b', X i b' ∂μ) ≤
      |∑ i ∈ s, X i b - ∑ i ∈ s, ∫ b', X i b' ∂μ|} = 1 := by
    rw [hevent, probReal_univ]
  refine ⟨Bool, inferInstance, inferInstance, μ, inferInstance, X, s, 2, 1,
    one_pos, le_rfl, ?_, ?_, ?_, ?_, ?_, hprob, ?_⟩
  · rw [hsum_mean]; norm_num
  · rw [hsum_mean]; norm_num
  · intro _ _; exact measurable_of_countable _
  · intro _ _
    exact Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [X]
  · intro t _ _
    have : Subsingleton t := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
    exact iIndepFun.of_subsingleton
  · rw [hprob, hsum_mean]
    have hneg : -(1 : ℝ) ^ 2 * (1 / 2 : ℝ) / 3 < 0 := by norm_num
    simpa using Real.exp_lt_one_iff.mpr hneg

/-- **Positive nontrivial witness**: on the nontrivial carrier `Fin 96 → ℝ` equipped with
`rademacherTupleMeasure 96`, shifting and rescaling `rademacherParityFamily 96` into `[0, 1]`
yields a $97$-variable family `X : Fin 97 → (Fin 96 → ℝ) → ℝ` that is $96$-tuplewise independent
yet not mutually independent, has total expectation `97 / 2`, and satisfies the limited-$k$
Schmidt–Siegel–Srinivasan tail bound at `m = 12`, `γ = 1` with a strictly nontrivial (`< 1`) upper
bound `2 * exp 1 * 24 * exp (-6) < 1`. -/
theorem exists_nontrivial_kWiseChernoff_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n k m : ℕ) (X : Fin n → Ω → ℝ) (γ : ℝ),
      1 ≤ k ∧ k ≤ n ∧ 1 ≤ m ∧ 2 * m ≤ k ∧
      0 < γ ∧ γ ≤ 1 ∧
      IsTuplewiseIndepFun k X μ ∧
      ¬ iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂μ ∧
      (4 * m : ℝ) ≤ γ ^ 2 * (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂μ) ∧
      μ.real {ω | γ * (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω', X i ω' ∂μ) ≤
        |∑ i ∈ (Finset.univ : Finset (Fin n)), X i ω -
          ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω', X i ω' ∂μ|} ≤
        2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2)) ∧
      2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2)) < 1 := by
  let K : ℕ := 96
  let m : ℕ := 12
  let Ω := Fin K → ℝ
  let μ : Measure Ω := rademacherTupleMeasure K
  let f : ℝ → ℝ := fun x ↦ (x + 1) / 2
  let X : Fin (K + 1) → Ω → ℝ := fun i ω ↦ f (rademacherParityFamily K i ω)
  have hf_meas : Measurable f := (measurable_id.add measurable_const).div_const 2
  have hK_pos : 1 ≤ K := by norm_num [K]
  have hnt : Nontrivial Ω := (rademacherParityFamily_separation hK_pos).1
  have htuple : IsTuplewiseIndepFun K X μ :=
    (isTuplewiseIndepFun_rademacherParityFamily K).comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hnot_mut : ¬ iIndepFun X μ := by
    intro hind
    let g : ℝ → ℝ := fun y ↦ 2 * y - 1
    have hg_meas : Measurable g := (measurable_const.mul measurable_id).sub measurable_const
    have hback : iIndepFun (rademacherParityFamily K) μ := by
      have hcomp := hind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
      convert hcomp using 1
      ext i ω
      simp only [Function.comp_apply, X, f, g]
      ring
    exact not_iIndepFun_rademacherParityFamily hK_pos hback
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    hf_meas.comp (measurable_rademacherParityFamily i)
  have hX_01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hmap := map_rademacherParityFamily hK_pos i
    have hset : MeasurableSet (Set.Icc (0 : ℝ) 1) := isClosed_Icc.measurableSet
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ X i ω ∈ Set.Icc (0 : ℝ) 1} =
        rademacherParityFamily K i ⁻¹' (f ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) := by
      ext ω
      simp [X]
    rw [hpre, ← Measure.map_apply (measurable_rademacherParityFamily i) (hf_meas hset.compl),
      hmap, TauCeti.Probability.rademacherMeasure_eq]
    simp only [_root_.add_apply, _root_.smul_apply,
      Measure.dirac_apply' _ (hf_meas hset.compl), f]
    have hneg : (-1 : ℝ) ∉ (fun x : ℝ ↦ (x + 1) / 2) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by norm_num
    have hpos : (1 : ℝ) ∉ (fun x : ℝ ↦ (x + 1) / 2) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by norm_num
    rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hpos]
    norm_num
  have hX_mean : ∀ i : Fin (K + 1), ∫ ω, X i ω ∂μ = 1 / 2 := fun i ↦ by
    have hmap := map_rademacherParityFamily hK_pos i
    change ∫ ω, f (rademacherParityFamily K i ω) ∂μ = 1 / 2
    rw [← integral_map (measurable_rademacherParityFamily i).aemeasurable
      hf_meas.aestronglyMeasurable, hmap, TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, f]
    norm_num
  have hsum_mean : ∑ i ∈ (Finset.univ : Finset (Fin (K + 1))), ∫ ω, X i ω ∂μ = 97 / 2 := by
    simp [hX_mean, K]
    norm_num
  have htail := htuple.measureReal_abs_sum_sub_ge_le_limited_k
    (by rw [Fintype.card_fin]; omega) Finset.univ (m := m) (γ := 1)
    one_pos le_rfl (by norm_num [m]) (by norm_num [m, K])
    (by rw [hsum_mean]; norm_num)
    (by rw [hsum_mean]; norm_num [m])
    (fun i _ ↦ hX_meas i) (fun i _ ↦ hX_01 i)
  have hlt_one : 2 * Real.exp 1 * (2 * m : ℝ) * Real.exp (-((m : ℝ) / 2)) < 1 := by
    have hnum : (2 * m : ℝ) = 24 := by norm_num [m]
    have hexp_eq : -((m : ℝ) / 2) = -6 := by norm_num [m]
    rw [hnum, hexp_eq]
    have hcomb : 2 * Real.exp 1 * 24 * Real.exp (-6) = 48 * Real.exp (-5) := by
      have : Real.exp 1 * Real.exp (-6) = Real.exp (-5) := by rw [← Real.exp_add]; norm_num
      linarith
    rw [hcomb, Real.exp_neg]
    have hgt : (48 : ℝ) < Real.exp 5 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
      rw [hpow]
      have h2 : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      linarith [show (48 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]
    rw [mul_inv_lt_iff₀ (Real.exp_pos 5), one_mul]
    exact hgt
  refine ⟨Ω, inferInstance, hnt, μ, inferInstance, K + 1, K, m, X, 1,
    by norm_num [K], by norm_num [K], by norm_num [m], by norm_num [m, K],
    one_pos, le_rfl, htuple, hnot_mut, hX_meas, hX_01,
    by rw [hsum_mean]; norm_num, by rw [hsum_mean]; norm_num [m], htail, hlt_one⟩

end SharpnessAndWitnesses

end ProbabilityTheory
