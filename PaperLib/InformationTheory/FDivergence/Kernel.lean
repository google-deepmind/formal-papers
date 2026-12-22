module

public import PaperLib.InformationTheory.FDivergence.Basic

import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Kernel Disintegration and Bernoulli Monotonicity for $f$-Divergences

This module establishes measurability and composition-product disintegration of Csiszár
$f$-divergences along Markov and finite kernels, together with convexity of the canonical
shifted integrand and one-sided monotonicity and parameter-inversion bounds for Bernoulli
distributions.

## Main declarations

* `InformationTheory.measurable_fDiv`: Borel measurability of `a ↦ fDiv f (κ a) (η a)` for
  finite kernels into a countably generated space (or from a countable space).
* `InformationTheory.fDiv_compProd_right`: kernel disintegration
  `fDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, fDiv f (κ a) (η a) ∂μ`.
* `InformationTheory.fDiv_compProd_prod`: product specialization
  `fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, fDiv f (κ a) Q ∂μ`.
* `InformationTheory.fDivIntegrand_convex_comb`: convexity of `fDivIntegrand f` on `[0, ∞)`.
* `InformationTheory.fDiv_bernoulliMeasure_mono_left_of_le`: monotonicity of
  `q ↦ fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p)` for `p ≤ q ≤ r`.
* `InformationTheory.fDiv_bernoulliMeasure_antitone_left_of_le`: antitonicity of
  `q ↦ fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p)` for `r ≤ q ≤ p`.
* `InformationTheory.bernoulliMeasure_lt_of_fDiv_lt`: strict upper-tail parameter inversion
  `(r : ℝ) < q` from a strict Bernoulli $f$-divergence bound.
* `InformationTheory.exists_bernoulli_fDiv_strictMono_witness`: explicit non-vacuity witness on
  `Bool` for `f(t) = (t - 1) ^ 2`.

## References

* Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund, *Risk level dependent
  Minimax Quantile lower bounds for Interactive Statistical Decision Making*, arXiv:2510.05808
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Measurability and kernel disintegration of $f$-divergences -/

section KernelDisintegration

private lemma fDiv_kernel_eq_lintegral_of_ac {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountableOrCountablyGenerated α β]
    (f : ℝ → ℝ) {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η]
    {a : α} (h : κ a ≪ η a) :
    fDiv f (κ a) (η a) = ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂η a := by
  rw [fDiv_of_ac f h]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
  rw [hb]

/-- For any `f` convex on `(0, ∞)` and finite kernels `κ, η : Kernel α β` where `α` is
countable or `β` is countably generated, `a ↦ fDiv f (κ a) (η a)` is measurable. -/
@[fun_prop]
theorem measurable_fDiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a ↦ fDiv f (κ a) (η a) := by
  classical
  have h : (fun a ↦ fDiv f (κ a) (η a)) = fun a ↦
      if κ a ≪ η a then ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂η a else ∞ := by
    ext a
    split_ifs with ha
    · exact fDiv_kernel_eq_lintegral_of_ac f ha
    · exact fDiv_of_not_ac f ha
  rw [h]
  refine Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact Measurable.lintegral_kernel_prod_right
    ((measurable_fDivIntegrand hf).comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal)

/-- **Kernel disintegration of $f$-divergence along a common first marginal**: for `f` convex
on `(0, ∞)`, a finite measure `μ`, and finite kernels `κ, η : Kernel α β` where `α` is
countable or `β` is countably generated,
`fDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, fDiv f (κ a) (η a) ∂μ`. -/
theorem fDiv_compProd_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    fDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, fDiv f (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [fDiv_of_ac f (Measure.absolutelyContinuous_compProd_right_iff.mpr h)]
    calc ∫⁻ p, fDivIntegrand f ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal ∂(μ ⊗ₘ η)
      _ = ∫⁻ p, fDivIntegrand f (κ.rnDeriv η p.1 p.2).toReal ∂(μ ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
          rw [hp]
      _ = ∫⁻ a, ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂η a ∂μ :=
          Measure.lintegral_compProd
            ((measurable_fDivIntegrand hf).comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal)
      _ = ∫⁻ a, fDiv f (κ a) (η a) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [h] with a ha
          rw [fDiv_kernel_eq_lintegral_of_ac f ha]
  · rw [fDiv_of_not_ac f (mt Measure.absolutelyContinuous_compProd_right_iff.mp h), eq_comm]
    exact lintegral_eq_top_of_measure_eq_top_ne_zero (measurable_fDiv hf κ η).aemeasurable
      fun h0 ↦ h (ae_iff.mpr (measure_mono_null (fun a ha ↦ fDiv_of_not_ac f ha) h0))

/-- **Product specialization of kernel disintegration**: for `f` convex on `(0, ∞)`, finite
measures `μ, Q`, and a finite kernel `κ : Kernel α β` where `α` is countable or `β` is
countably generated, `fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, fDiv f (κ a) Q ∂μ`. -/
theorem fDiv_compProd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ]
    (Q : Measure β) [IsFiniteMeasure Q] :
    fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, fDiv f (κ a) Q ∂μ := by
  rw [← Measure.compProd_const, fDiv_compProd_right hf μ κ (Kernel.const α Q)]
  simp only [Kernel.const_apply]

end KernelDisintegration

/-! ### Convexity of the shifted integrand and Bernoulli monotonicity -/

section BernoulliMonotonicity

/-- **Convexity of the canonical $f$-divergence integrand on `[0, ∞)`**: for `f` convex on
`(0, ∞)` with `f 1 = 0`, nonnegative `u, v ≥ 0`, and weights `a, b ≥ 0` with `a + b = 1`,
`fDivIntegrand f (a * u + b * v) ≤ ENNReal.ofReal a * fDivIntegrand f u +
ENNReal.ofReal b * fDivIntegrand f v`. -/
theorem fDivIntegrand_convex_comb {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    fDivIntegrand f (a * u + b * v) ≤
      ENNReal.ofReal a * fDivIntegrand f u + ENNReal.ofReal b * fDivIntegrand f v := by
  have ha_sub : ∀ t > 0, fDivSubgrad f * (t - 1) ≤ f t := fun _ ht ↦ fDivSubgrad_spec hf hf1 ht
  have huv : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  simp_rw [fDivIntegrand_def]
  rw [fDivShifted_eq_iSup_affine hf hf1 ha_sub huv,
    fDivShifted_eq_iSup_affine hf hf1 ha_sub hu,
    fDivShifted_eq_iSup_affine hf hf1 ha_sub hv]
  refine iSup_le fun q ↦ ?_
  set c : ℝ := f q - fDivSubgrad f * ((q : ℝ) - 1)
  set m : ℝ := fDivRightSlope f (fDivSubgrad f) q
  have hlin : c + m * (a * u + b * v - q) =
      a * (c + m * (u - q)) + b * (c + m * (v - q)) := by
    linear_combination -(c - m * (q : ℝ)) * hab
  have hreal : max 0 (c + m * (a * u + b * v - q)) ≤
      a * max 0 (c + m * (u - q)) + b * max 0 (c + m * (v - q)) := by
    rw [hlin]
    exact max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  calc ENNReal.ofReal (max 0 (c + m * (a * u + b * v - q)))
      ≤ ENNReal.ofReal (a * max 0 (c + m * (u - q)) + b * max 0 (c + m * (v - q))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal a * ENNReal.ofReal (max 0 (c + m * (u - q))) +
          ENNReal.ofReal b * ENNReal.ofReal (max 0 (c + m * (v - q))) := by
        rw [ENNReal.ofReal_add (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ ≤ ENNReal.ofReal a * (⨆ r : {r : ℚ // (0 : ℝ) < r},
            ENNReal.ofReal (max 0 (f r - fDivSubgrad f * ((r : ℝ) - 1) +
              fDivRightSlope f (fDivSubgrad f) r * (u - r)))) +
          ENNReal.ofReal b * (⨆ r : {r : ℚ // (0 : ℝ) < r},
            ENNReal.ofReal (max 0 (f r - fDivSubgrad f * ((r : ℝ) - 1) +
              fDivRightSlope f (fDivSubgrad f) r * (v - r)))) := by
        gcongr
        · exact le_iSup (fun r : {r : ℚ // (0 : ℝ) < r} ↦ ENNReal.ofReal
            (max 0 (f r - fDivSubgrad f * ((r : ℝ) - 1) +
              fDivRightSlope f (fDivSubgrad f) r * (u - r)))) q
        · exact le_iSup (fun r : {r : ℚ // (0 : ℝ) < r} ↦ ENNReal.ofReal
            (max 0 (f r - fDivSubgrad f * ((r : ℝ) - 1) +
              fDivRightSlope f (fDivSubgrad f) r * (v - r)))) q

private lemma not_ac_bernoulliMeasure_zero {s : unitInterval} (hs : 0 < (s : ℝ)) :
    ¬ (bernoulliMeasure true false s ≪ bernoulliMeasure true false 0) := by
  intro h_ac
  have h0 : bernoulliMeasure true false 0 {true} = 0 := by
    rw [bernoulliMeasure_zero, Measure.dirac_apply' _ (measurableSet_singleton true)]
    simp
  have hs0 : bernoulliMeasure true false s {true} = 0 := h_ac h0
  rw [bernoulliMeasure_apply_of_mem_of_notMem s (measurableSet_singleton true) rfl (by simp),
    ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal] at hs0
  exact (ENNReal.ofReal_pos.mpr hs).ne' hs0

private lemma not_ac_bernoulliMeasure_one {s : unitInterval} (hs : (s : ℝ) < 1) :
    ¬ (bernoulliMeasure true false s ≪ bernoulliMeasure true false 1) := by
  intro h_ac
  have h1 : bernoulliMeasure true false 1 {false} = 0 := by
    rw [bernoulliMeasure_one, Measure.dirac_apply' _ (measurableSet_singleton false)]
    simp
  have hs0 : bernoulliMeasure true false s {false} = 0 := h_ac h1
  rw [bernoulliMeasure_apply_of_notMem_of_mem s (measurableSet_singleton false) (by simp) rfl,
    ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at hs0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne' hs0

private lemma fDiv_bernoulliMeasure_eq_of_pos_lt_one (f : ℝ → ℝ)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (s : unitInterval) :
    fDiv f (bernoulliMeasure true false s) (bernoulliMeasure true false p) =
      ENNReal.ofReal p * fDivIntegrand f ((s : ℝ) / (p : ℝ)) +
        ENNReal.ofReal (1 - p) * fDivIntegrand f ((1 - (s : ℝ)) / (1 - (p : ℝ))) := by
  let P : Measure Bool := bernoulliMeasure true false s
  let Q : Measure Bool := bernoulliMeasure true false p
  have hQ_true : Q {true} = ENNReal.ofReal p := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
  have hQ_false : Q {false} = ENNReal.ofReal (1 - p) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hQ_pos : ∀ b : Bool, Q {b} ≠ 0 := by
    intro b; cases b
    · rw [hQ_false]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)).ne'
    · rw [hQ_true]; exact (ENNReal.ofReal_pos.mpr hp0).ne'
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hrn_true : (P.rnDeriv Q true).toReal = (s : ℝ) / (p : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos true) (measure_ne_top Q {true}),
      ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem s (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
  have hrn_false : (P.rnDeriv Q false).toReal = (1 - (s : ℝ)) / (1 - (p : ℝ)) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos false) (measure_ne_top Q {false}),
      ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem s (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
  rw [fDiv_of_ac f hPQ, lintegral_fintype, Fintype.sum_bool, hrn_true, hrn_false, hQ_true, hQ_false,
    mul_comm (fDivIntegrand f ((s : ℝ) / (p : ℝ))),
    mul_comm (fDivIntegrand f ((1 - (s : ℝ)) / (1 - (p : ℝ))))]

private lemma fDiv_bernoulliMeasure_le_of_convex_comb {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p q r : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : (q : ℝ) = a * (r : ℝ) + (1 - a) * (p : ℝ)) :
    fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p) ≤
      fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p) := by
  have hb0 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hab : a + (1 - a) = 1 := by ring
  have h1p : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hratio_t : (q : ℝ) / (p : ℝ) = a * ((r : ℝ) / (p : ℝ)) + (1 - a) * 1 := by
    field_simp [hp0.ne']; linarith
  have hratio_f : (1 - (q : ℝ)) / (1 - (p : ℝ)) =
      a * ((1 - (r : ℝ)) / (1 - (p : ℝ))) + (1 - a) * 1 := by
    field_simp [h1p]; linarith
  have h_t : fDivIntegrand f ((q : ℝ) / (p : ℝ)) ≤
      ENNReal.ofReal a * fDivIntegrand f ((r : ℝ) / (p : ℝ)) := by
    rw [hratio_t]
    have hc := fDivIntegrand_convex_comb hf hf1
      (div_nonneg r.property.1 hp0.le) zero_le_one ha0 hb0 hab
    rwa [fDivIntegrand_one hf1, mul_zero, add_zero] at hc
  have h_f : fDivIntegrand f ((1 - (q : ℝ)) / (1 - (p : ℝ))) ≤
      ENNReal.ofReal a * fDivIntegrand f ((1 - (r : ℝ)) / (1 - (p : ℝ))) := by
    rw [hratio_f]
    have hc := fDivIntegrand_convex_comb hf hf1
      (div_nonneg (sub_nonneg.mpr r.property.2) (sub_pos.mpr hp1).le) zero_le_one ha0 hb0 hab
    rwa [fDivIntegrand_one hf1, mul_zero, add_zero] at hc
  rw [fDiv_bernoulliMeasure_eq_of_pos_lt_one f hp0 hp1 q,
    fDiv_bernoulliMeasure_eq_of_pos_lt_one f hp0 hp1 r]
  calc ENNReal.ofReal p * fDivIntegrand f ((q : ℝ) / (p : ℝ)) +
        ENNReal.ofReal (1 - p) * fDivIntegrand f ((1 - (q : ℝ)) / (1 - (p : ℝ)))
      ≤ ENNReal.ofReal p * (ENNReal.ofReal a * fDivIntegrand f ((r : ℝ) / (p : ℝ))) +
          ENNReal.ofReal (1 - p) *
            (ENNReal.ofReal a * fDivIntegrand f ((1 - (r : ℝ)) / (1 - (p : ℝ)))) := by
        gcongr
    _ = ENNReal.ofReal a * (ENNReal.ofReal p * fDivIntegrand f ((r : ℝ) / (p : ℝ)) +
          ENNReal.ofReal (1 - p) * fDivIntegrand f ((1 - (r : ℝ)) / (1 - (p : ℝ)))) := by
        ring
    _ ≤ 1 * (ENNReal.ofReal p * fDivIntegrand f ((r : ℝ) / (p : ℝ)) +
          ENNReal.ofReal (1 - p) * fDivIntegrand f ((1 - (r : ℝ)) / (1 - (p : ℝ)))) := by
        gcongr; exact ENNReal.ofReal_le_one.mpr ha1
    _ = ENNReal.ofReal p * fDivIntegrand f ((r : ℝ) / (p : ℝ)) +
          ENNReal.ofReal (1 - p) * fDivIntegrand f ((1 - (r : ℝ)) / (1 - (p : ℝ))) :=
        one_mul _

/-- **Right-tail monotonicity of Bernoulli $f$-divergences**: for `f` convex on `(0, ∞)`
with `f 1 = 0` and `p, q, r : unitInterval` satisfying `(p : ℝ) ≤ q` and `(q : ℝ) ≤ r`,
`fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p) ≤
fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p)`. -/
theorem fDiv_bernoulliMeasure_mono_left_of_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q r : unitInterval) (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p) ≤
      fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p) := by
  rcases eq_or_lt_of_le hpq with hpq_eq | hpq_lt
  · rw [← Subtype.ext hpq_eq, fDiv_self hf1]; exact zero_le
  rcases eq_or_lt_of_le p.property.1 with hp0 | hp0
  · have hp_zero : p = 0 := Subtype.ext hp0.symm
    rw [hp_zero, fDiv_of_not_ac f (not_ac_bernoulliMeasure_zero (p.property.1.trans_lt hpq_lt)),
      fDiv_of_not_ac f (not_ac_bernoulliMeasure_zero (p.property.1.trans_lt (hpq_lt.trans_le hqr)))]
  have hpr : 0 < (r : ℝ) - p := sub_pos.mpr (hpq_lt.trans_le hqr)
  set a : ℝ := ((q : ℝ) - p) / ((r : ℝ) - p)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hpq_lt.le) hpr.le
  have ha1 : a ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hqr p) hpr.le
  have hcomb : (q : ℝ) = a * (r : ℝ) + (1 - a) * (p : ℝ) := by
    dsimp [a]; field_simp [hpr.ne']; ring
  exact fDiv_bernoulliMeasure_le_of_convex_comb hf hf1 hp0
      (hpq_lt.trans_le q.property.2) ha0 ha1 hcomb

/-- **Left-tail antitonicity of Bernoulli $f$-divergences**: for `f` convex on `(0, ∞)`
with `f 1 = 0` and `p, q, r : unitInterval` satisfying `(r : ℝ) ≤ q` and `(q : ℝ) ≤ p`,
`fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p) ≤
fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p)`. -/
theorem fDiv_bernoulliMeasure_antitone_left_of_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q r : unitInterval) (hrq : (r : ℝ) ≤ q) (hqp : (q : ℝ) ≤ p) :
    fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p) ≤
      fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p) := by
  rcases eq_or_lt_of_le hqp with hqp_eq | hqp_lt
  · rw [Subtype.ext hqp_eq, fDiv_self hf1]; exact zero_le
  rcases eq_or_lt_of_le p.property.2 with hp1 | hp1
  · have hp_one : p = 1 := Subtype.ext hp1
    rw [hp_one, fDiv_of_not_ac f (not_ac_bernoulliMeasure_one (hqp_lt.trans_le p.property.2)),
      fDiv_of_not_ac f (not_ac_bernoulliMeasure_one ((hrq.trans_lt hqp_lt).trans_le p.property.2))]
  have hrp : 0 < (p : ℝ) - r := sub_pos.mpr (hrq.trans_lt hqp_lt)
  set a : ℝ := ((p : ℝ) - q) / ((p : ℝ) - r)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hqp_lt.le) hrp.le
  have ha1 : a ≤ 1 := div_le_one_of_le₀ (sub_le_sub_left hrq p) hrp.le
  have hcomb : (q : ℝ) = a * (r : ℝ) + (1 - a) * (p : ℝ) := by
    dsimp [a]; field_simp [hrp.ne']; ring
  exact fDiv_bernoulliMeasure_le_of_convex_comb hf hf1 (r.property.1.trans_lt (hrq.trans_lt hqp_lt))
    hp1 ha0 ha1 hcomb

/-- **Strict upper-tail parameter inversion from Bernoulli $f$-divergence**: for `f` convex
on `(0, ∞)` with `f 1 = 0` and `p, q, r : unitInterval`, if
`fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p)` is strictly below
`if (p : ℝ) ≤ q then fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p)
else 0`, then `(r : ℝ) < q`. -/
theorem bernoulliMeasure_lt_of_fDiv_lt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p q r : unitInterval}
    (h : fDiv f (bernoulliMeasure true false r) (bernoulliMeasure true false p) <
      if (p : ℝ) ≤ q then fDiv f (bernoulliMeasure true false q) (bernoulliMeasure true false p)
      else 0) :
    (r : ℝ) < q := by
  by_contra! hqr
  by_cases hpq : (p : ℝ) ≤ q
  · simp only [hpq, ↓reduceIte] at h
    exact h.not_ge (fDiv_bernoulliMeasure_mono_left_of_le hf hf1 p q r hpq hqr)
  · simp only [hpq, ↓reduceIte] at h
    exact not_lt_zero h

/-- **Bernoulli strict-monotonicity witness on `Bool`**: for `f(t) = (t - 1) ^ 2`
(`ConvexOn ℝ (Set.Ioi 0) f`, `f 1 = 0`), there exist parameters `p < q < r` in
`unitInterval` whose Bernoulli $f$-divergences relative to `p` strictly increase and stay
finite. -/
theorem exists_bernoulli_fDiv_strictMono_witness :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) ∧
      (fun t : ℝ ↦ (t - 1) ^ 2) 1 = 0 ∧
      ∃ p q r : unitInterval, (p : ℝ) < q ∧ (q : ℝ) < r ∧
        fDiv (fun t : ℝ ↦ (t - 1) ^ 2)
          (bernoulliMeasure true false p) (bernoulliMeasure true false p) <
        fDiv (fun t : ℝ ↦ (t - 1) ^ 2)
          (bernoulliMeasure true false q) (bernoulliMeasure true false p) ∧
        fDiv (fun t : ℝ ↦ (t - 1) ^ 2)
          (bernoulliMeasure true false q) (bernoulliMeasure true false p) <
        fDiv (fun t : ℝ ↦ (t - 1) ^ 2)
          (bernoulliMeasure true false r) (bernoulliMeasure true false p) ∧
        fDiv (fun t : ℝ ↦ (t - 1) ^ 2)
          (bernoulliMeasure true false r) (bernoulliMeasure true false p) < ⊤ := by
  set f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hf1 : f 1 = 0 := by simp [f]
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let r : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  let R : Measure Bool := bernoulliMeasure true false r
  have hP_pos : ∀ b : Bool, P {b} ≠ 0 := by
    intro b; cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
        ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      exact (ENNReal.ofReal_pos.mpr (by norm_num [p])).ne'
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
        ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
      exact (ENNReal.ofReal_pos.mpr (by norm_num [p])).ne'
  have hP_false_real : P.real {false} = 3 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [p]
  have hP_true_real : P.real {true} = 1 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hP_false : P {false} = ENNReal.ofReal (3 / 4) := by
    rw [← ofReal_measureReal, hP_false_real]
  have hP_true : P {true} = ENNReal.ofReal (1 / 4) := by
    rw [← ofReal_measureReal, hP_true_real]
  have hcont : Continuous f := by fun_prop
  have eval_div (s : unitInterval) :
      fDiv f (bernoulliMeasure true false s) P =
        ENNReal.ofReal (((s : ℝ) / (1 / 4) - 1) ^ 2 * (1 / 4) +
          ((1 - (s : ℝ)) / (3 / 4) - 1) ^ 2 * (3 / 4)) := by
    have hac : bernoulliMeasure true false s ≪ P :=
      TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hP_pos
    rw [fDiv_eq_lintegral_of_nonneg hcvx hf1 (fun _ _ ↦ sq_nonneg _)
      ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hac,
      lintegral_fintype, Fintype.sum_bool]
    have hrn_t : ((bernoulliMeasure true false s).rnDeriv P true).toReal = (s : ℝ) / (1 / 4) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hP_pos true) (measure_ne_top P {true}),
        ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hP_true_real,
        bernoulliMeasure_real_apply_of_mem_of_notMem s (measurableSet_singleton true) rfl (by simp)]
    have hrn_f : ((bernoulliMeasure true false s).rnDeriv P false).toReal =
        (1 - (s : ℝ)) / (3 / 4) := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hP_pos false) (measure_ne_top P {false}),
        ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hP_false_real,
        bernoulliMeasure_real_apply_of_notMem_of_mem s (measurableSet_singleton false)
          (by simp) rfl]
    dsimp [f]
    rw [hrn_t, hrn_f, hP_true, hP_false,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (by norm_num))
        (mul_nonneg (sq_nonneg _) (by norm_num))]
  have hPP : fDiv f P P = 0 := fDiv_self hf1 P
  have hQP : fDiv f Q P = ENNReal.ofReal (1 / 3) := by
    dsimp [Q]; rw [eval_div q]; congr 1; norm_num [q]
  have hRP : fDiv f R P = ENNReal.ofReal (4 / 3) := by
    dsimp [R]; rw [eval_div r]; congr 1; norm_num [r]
  refine ⟨hcvx, hf1, p, q, r, by norm_num [p, q], by norm_num [q, r], ?_, ?_, ?_⟩
  · rw [hPP, hQP]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [hQP, hRP]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · rw [hRP]; exact ENNReal.ofReal_lt_top

end BernoulliMonotonicity

end InformationTheory
