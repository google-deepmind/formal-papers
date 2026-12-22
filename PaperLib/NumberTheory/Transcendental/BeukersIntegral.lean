module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Beukers' Triple Integral and Shifted Legendre Representations

This module develops Frits Beukers' (1979) triple-integral machinery for $\zeta(3)$ under
standard Lean axioms:
* `Real.beukersIntegral` ($I_n$ on $(0, 1)^3$) and `Real.beukersMonomialIntegral` ($J_{r, s}$ on
  $(0, 1)^2$);
* strict positivity, base value $I_0 = 2\,\mathrm{Re}\,\zeta(3)$, sharp kernel maximum,
  exponential upper bounds, and asymptotic lower bound for $I_n$;
* $n$-fold Rodrigues integration by parts and involution substitution establishing the shifted
  Legendre triple- and double-integral representations and monomial double-sum expansion of $I_n$;
* exact closed-form evaluations of the logarithmic monomial integrals $J_{r, s}$.

## Main declarations

- `Real.beukersIntegral`, `Real.beukersIntegral_def`, `Real.beukersIntegral_zero`,
  `Real.beukersIntegral_pos`: Beukers' triple integral $I_n$, value at $n = 0$, and positivity.
- `Real.beukersIntegrand_ratio_le`, `Real.beukersIntegrand_ratio_attains_max`,
  `Real.beukersIntegrand_base_le`, `Real.beukersIntegral_le`,
  `Real.beukersIntegral_le_two_mul_riemannZeta_mul`, `Real.eventually_beukersIntegral_ge_exp`:
  pointwise integrand bounds, kernel attainment, and two-sided exponential estimates for $I_n$.
- `Real.beukersMonomialIntegral`, `Real.beukersMonomialIntegral_def`,
  `Real.beukersMonomialIntegral_symm`, `Real.beukersMonomialIntegral_self`,
  `Real.beukersMonomialIntegral_of_lt`, `Real.beukersMonomialIntegral_of_gt`: exact evaluation of
  the logarithmic monomial double integrals $J_{r, s}$.
- `Real.integral_unitSq_mul_div_one_sub`, `Real.integral_shiftedLegendre_div_linear`,
  `Real.integral_unitSq_poly_mul`, `Real.integrableOn_beukersMonomialKernel`: reusable unit-square
  and Rodrigues integration helpers.
- `Real.beukersIntegral_eq_integral_shiftedLegendre_triple`,
  `Real.beukersIntegral_eq_integral_shiftedLegendre`,
  `Real.beukersIntegral_eq_sum_beukersMonomialIntegral`: shifted Legendre integral representations
  and polynomial-coefficient expansion of $I_n$.

## References

* Wilson J. Chen, Vincent Nguyen, *A series involving a product of four consecutive harmonic
  numbers*, arXiv:2507.19502 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial
open scoped Interval Topology

section BeukersDefinitions

namespace Real

/-- Beukers' triple integral
$I_n = \int_0^1 \int_0^1 \int_0^1 \frac{x^n(1-x)^n y^n(1-y)^n w^n(1-w)^n}{(1 - (1 - x y) w)^{n + 1}}
\,dw\,dy\,dx$
on $(0, 1)^3$. -/
@[expose] noncomputable def beukersIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
      (1 - (1 - x * y) * w) ^ (n + 1)

/-- Definitional formula for `Real.beukersIntegral`. -/
lemma beukersIntegral_def (n : ℕ) :
    beukersIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) :=
  rfl

/-- Beukers' logarithmic monomial double integral
$J_{r,s} = \iint_{(0,1)^2} \frac{-\log(x y)}{1 - x y} x^r y^s \,dx\,dy$. -/
@[expose] noncomputable def beukersMonomialIntegral (r s : ℕ) : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
    (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s

/-- Definitional formula for `Real.beukersMonomialIntegral`. -/
lemma beukersMonomialIntegral_def (r s : ℕ) :
    beukersMonomialIntegral r s =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s :=
  rfl

end Real

end BeukersDefinitions

section IntegrabilityAndMonomials

namespace Real

private lemma prod_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_right ha0 hb1).trans ha1

private lemma mul_mem_Ioo {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    x * y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1, (mul_lt_mul_of_pos_right hx.2 hy.1).trans_eq (one_mul y) |>.trans hy.2⟩

private lemma one_sub_one_sub_mul_pos {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - (1 - x * y) * w := by
  have hxy : 0 < x * y := mul_pos hx.1 hy.1
  have h1mw : 0 < 1 - w := sub_pos.mpr hw.2
  nlinarith [hw.1]

private lemma one_sub_one_sub_mul_pos_Icc {a z : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - (1 - a) * z := by
  linarith [mul_le_of_le_one_right (sub_pos.mpr ha.2).le hz.2, ha.1]

private lemma setIntegral_Ioo_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Ioo_swap (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, f (x, y)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioo (0 : ℝ) 1, f (x, y) := by
  rw [Measure.volume_eq_prod] at hf
  have h1 := setIntegral_prod f hf
  have h2 := setIntegral_prod (f ∘ Prod.swap) hf.swap
  dsimp only [Function.comp_apply] at h2
  exact h1.symm.trans ((setIntegral_prod_swap _ _ f).symm.trans h2)

private lemma integrableOn_Ioo_neg_log_mul_pow (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (-Real.log x) * x ^ m) (Set.Ioo (0 : ℝ) 1) := by
  have hmul : IntervalIntegrable (fun x : ℝ ↦ -(Real.log x * x ^ m)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log'.mul_continuousOn
      (continuous_pow m).continuousOn).neg
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hmul).congr_fun
    (fun x _ ↦ (neg_mul (Real.log x) (x ^ m)).symm) measurableSet_Ioo

private lemma integral_Ioo_neg_log_mul_pow (m : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (-Real.log x) * x ^ m = 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [setIntegral_Ioo_eq_intervalIntegral]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    -(x ^ (m + 1) * Real.log x) / ((m : ℝ) + 1) + x ^ (m + 1) / ((m : ℝ) + 1) ^ 2
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((-Real.log x) * x ^ m) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := (hasDerivAt_pow (m + 1) x).fun_mul (hasDerivAt_log hx0)
    have h2 := hasDerivAt_pow (m + 1) x
    refine ((h1.neg.div_const ((m : ℝ) + 1)).add (h2.div_const (((m : ℝ) + 1) ^ 2))).congr_deriv ?_
    have hpow : x ^ (m + 1) * x⁻¹ = x ^ m := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
    rw [Nat.add_sub_cancel]
    push_cast
    rw [hpow]
    field_simp [hm1]
    ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog0 : Tendsto (fun x : ℝ ↦ x ^ (m + 1) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      refine (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := (m : ℝ) + 1) (by positivity)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_Ioi] at hx
      rw [Real.rpow_add hx, Real.rpow_natCast, Real.rpow_one, ← pow_succ]
      ring
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (m + 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp [pow_succ])
    simpa [F] using (hlog0.neg.div_const ((m : ℝ) + 1)).add (hpow0.div_const (((m : ℝ) + 1) ^ 2))
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (1 / ((m : ℝ) + 1) ^ 2)) := by
    have hc : ContinuousAt F 1 := by dsimp only [F]; fun_prop (disch := norm_num)
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_neg_log_mul_pow m)) hlim0 hlim1, sub_zero]

private lemma integrableOn_Ioo_pow (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m) (Set.Ioo (0 : ℝ) 1) :=
  (continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_Ioo_pow (m : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ m = 1 / ((m : ℝ) + 1) := by
  rw [setIntegral_Ioo_eq_intervalIntegral, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m),
    sub_zero]

private lemma integrableOn_Ioo_one_div_one_sub_mul {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z : ℝ ↦ 1 / (1 - (1 - a) * z)) (Set.Ioo (0 : ℝ) 1) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦
    (one_sub_one_sub_mul_pos_Icc ha hz).ne'

private lemma integral_Ioo_one_div_one_sub_mul {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - (1 - a) * z) = (-Real.log a) / (1 - a) := by
  rw [setIntegral_Ioo_eq_intervalIntegral]
  have h1ma_ne : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  let F : ℝ → ℝ := fun z ↦ -Real.log (1 - (1 - a) * z) / (1 - a)
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 - (1 - a) * z)) z := fun z hz ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hpos := (one_sub_one_sub_mul_pos_Icc ha hz).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (1 - a) * t) (-(1 - a)) z := by
      simpa using ((hasDerivAt_id z).const_mul (1 - a)).const_sub 1
    refine ((hlin.log hpos).neg.div_const (1 - a)).congr_deriv ?_
    field_simp [h1ma_ne, hpos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_one_div_one_sub_mul ha))]
  simp only [F, mul_one, mul_zero, sub_zero, Real.log_one, neg_zero, zero_div]; ring_nf

private lemma lintegral_Ioo_one_div_one_sub_mul {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ w in Set.Ioo (0 : ℝ) 1, ‖1 / (1 - (1 - x * y) * w)‖ₑ =
      ENNReal.ofReal ((-Real.log (x * y)) / (1 - x * y)) := by
  have hxy := mul_mem_Ioo hx hy
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun w ↦ 1 / (1 - (1 - x * y) * w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact div_nonneg zero_le_one (one_sub_one_sub_mul_pos hx hy hw).le
  have hcg : ∫⁻ w in Set.Ioo (0 : ℝ) 1, ‖1 / (1 - (1 - x * y) * w)‖ₑ =
      ∫⁻ w in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 - (1 - x * y) * w)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg zero_le_one (one_sub_one_sub_mul_pos hx hy hw).le)]
  rw [hcg, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_one_div_one_sub_mul hxy) hnn,
    integral_Ioo_one_div_one_sub_mul hxy]

private noncomputable def monomialTerm (r s k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (-Real.log p.1) * p.1 ^ (r + k) * p.2 ^ (s + k) +
    p.1 ^ (r + k) * ((-Real.log p.2) * p.2 ^ (s + k))

private lemma integrableOn_monomialTerm (r s k : ℕ) :
    IntegrableOn (monomialTerm r s k) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ((integrableOn_Ioo_neg_log_mul_pow (r + k)).mul_prod (integrableOn_Ioo_pow (s + k))).add
    ((integrableOn_Ioo_pow (r + k)).mul_prod (integrableOn_Ioo_neg_log_mul_pow (s + k)))

private lemma integral_monomialTerm (r s k : ℕ) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, monomialTerm r s k p =
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ (-Real.log p.1 * p.1 ^ (r + k)) * p.2 ^ (s + k))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_Ioo_neg_log_mul_pow (r + k)).mul_prod (integrableOn_Ioo_pow (s + k))
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (r + k) * ((-Real.log p.2) * p.2 ^ (s + k)))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_Ioo_pow (r + k)).mul_prod (integrableOn_Ioo_neg_log_mul_pow (s + k))
  rw [show ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, monomialTerm r s k p =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (-Real.log p.1 * p.1 ^ (r + k)) * p.2 ^ (s + k) +
          p.1 ^ (r + k) * ((-Real.log p.2) * p.2 ^ (s + k)) from rfl,
    integral_add h1 h2, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x ↦ -Real.log x * x ^ (r + k)) (fun y ↦ y ^ (s + k)),
    setIntegral_prod_mul (fun x ↦ x ^ (r + k)) (fun y ↦ -Real.log y * y ^ (s + k)),
    integral_Ioo_neg_log_mul_pow, integral_Ioo_pow, integral_Ioo_pow, integral_Ioo_neg_log_mul_pow]

private lemma summable_monomialTerm_integral (r s : ℕ) :
    Summable fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 3)).mul_left 2)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrk : (k : ℝ) + 1 ≤ ((r + k : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hsk : (k : ℝ) + 1 ≤ ((s + k : ℕ) : ℝ) + 1 := by push_cast; linarith
  have h1 : 1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) ≤
      1 / ((k : ℝ) + 1) ^ 3 := by
    rw [one_div, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) <|
      (show ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) by ring).trans_le
        (mul_le_mul (pow_le_pow_left₀ hk1.le hrk 2) hsk hk1.le (by positivity))
  have h2 : 1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / ((k : ℝ) + 1) ^ 3 := by
    rw [one_div, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) <|
      (show ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 by ring).trans_le
        (mul_le_mul hrk (pow_le_pow_left₀ hk1.le hsk 2) (by positivity) (by positivity))
  linarith

private lemma lintegral_monomialKernel (r s : ℕ) :
    ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        ‖(-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s‖ₑ =
      ENNReal.ofReal (∑' k : ℕ,
        (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
          1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2))) := by
  let f : ℝ × ℝ → ℝ :=
    fun p ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s
  let μ : Measure (ℝ × ℝ) := volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hterm_nn : ∀ (k : ℕ) {p : ℝ × ℝ},
      p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → 0 ≤ monomialTerm r s k p := fun k p hp ↦ by
    have h1 : 0 ≤ -Real.log p.1 := neg_nonneg.mpr (Real.log_nonpos hp.1.1.le hp.1.2.le)
    have h2 : 0 ≤ -Real.log p.2 := neg_nonneg.mpr (Real.log_nonpos hp.2.1.le hp.2.2.le)
    dsimp only [monomialTerm]; positivity [hp.1.1.le, hp.2.1.le]
  have hcongr : ∫⁻ p, ‖f p‖ₑ ∂μ = ∫⁻ p, ∑' k : ℕ, ‖monomialTerm r s k p‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hm_set] with p hp
    have hxy := mul_mem_Ioo hp.1 hp.2
    have hnn : 0 ≤ f p := by
      have h1 : 0 ≤ -Real.log (p.1 * p.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
      have h2 : 0 < 1 - p.1 * p.2 := sub_pos.mpr hxy.2
      dsimp only [f]; positivity [hp.1.1.le, hp.2.1.le]
    have hgeom := (hasSum_geometric_of_lt_one hxy.1.le hxy.2).mul_left
      ((-Real.log (p.1 * p.2)) * p.1 ^ r * p.2 ^ s)
    rw [show (-Real.log (p.1 * p.2)) * p.1 ^ r * p.2 ^ s * (1 - p.1 * p.2)⁻¹ = f p by
      dsimp only [f]; rw [div_eq_mul_inv]; ring] at hgeom
    have hhas : HasSum (fun k ↦ monomialTerm r s k p) (f p) := hgeom.congr_fun fun k ↦ by
      dsimp only [monomialTerm]; rw [Real.log_mul hp.1.1.ne' hp.2.1.ne', mul_pow, pow_add, pow_add]
      ring
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, ← hhas.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn k hp) hhas.summable]
    exact tsum_congr fun k ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hterm_nn k hp)]
  rw [show (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖f p‖ₑ) = ∫⁻ p, ‖f p‖ₑ ∂μ from rfl,
    hcongr, lintegral_tsum (fun k ↦ (integrableOn_monomialTerm r s k).1.eNorm)]
  have hterm_lint : ∀ k : ℕ, ∫⁻ p, ‖monomialTerm r s k p‖ₑ ∂μ =
      ENNReal.ofReal (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) := fun k ↦ by
    have hnn_k : 0 ≤ᵐ[μ] monomialTerm r s k := by
      filter_upwards [ae_restrict_mem hm_set] with p hp; exact hterm_nn k hp
    have hcg : ∫⁻ p, ‖monomialTerm r s k p‖ₑ ∂μ =
        ∫⁻ p, ENNReal.ofReal (monomialTerm r s k p) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hm_set] with p hp
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hterm_nn k hp)]
    rw [hcg, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_monomialTerm r s k) hnn_k,
      integral_monomialTerm r s k]
  refine (tsum_congr hterm_lint).trans ?_
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (summable_monomialTerm_integral r s)).symm

private lemma integrableOn_monomialKernel (r s : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun p hp ↦ by
    have hxy := mul_mem_Ioo hp.1 hp.2
    exact ((((((continuousAt_id.fst.mul continuousAt_id.snd).log hxy.1.ne').neg.div
      (continuousAt_const.sub (continuousAt_id.fst.mul continuousAt_id.snd))
      (sub_pos.mpr hxy.2).ne').mul (continuousAt_id.fst.pow r)).mul
      (continuousAt_id.snd.pow s))).continuousWithinAt
  refine ⟨hcont.aestronglyMeasurable hm_set, ?_⟩
  change ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
    ‖(-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s‖ₑ < ⊤
  rw [lintegral_monomialKernel]
  exact ENNReal.ofReal_lt_top

private lemma beukersMonomialIntegral_eq_tsum (r s : ℕ) :
    beukersMonomialIntegral r s =
      ∑' k : ℕ,
        (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
          1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) := by
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)]
      fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s := by
    filter_upwards [ae_restrict_mem hm_set] with p hp
    have hxy := mul_mem_Ioo hp.1 hp.2
    have h1 : 0 ≤ -Real.log (p.1 * p.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
    have h2 : 0 < 1 - p.1 * p.2 := sub_pos.mpr hxy.2
    positivity [hp.1.1.le, hp.2.1.le]
  have heq_lint :
      ENNReal.ofReal (beukersMonomialIntegral r s) =
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          ‖(-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s‖ₑ := by
    rw [beukersMonomialIntegral_def,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_monomialKernel r s) hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [hnn] with p hp
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
  rw [lintegral_monomialKernel] at heq_lint
  have htsum_nn : 0 ≤ ∑' k : ℕ,
      (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) :=
    tsum_nonneg fun _ ↦ by positivity
  have hbm_nn : 0 ≤ beukersMonomialIntegral r s := by
    rw [beukersMonomialIntegral_def]
    exact setIntegral_nonneg hm_set fun p hp ↦ by
      have hxy := mul_mem_Ioo hp.1 hp.2
      have h1 : 0 ≤ -Real.log (p.1 * p.2) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
      have h2 : 0 < 1 - p.1 * p.2 := sub_pos.mpr hxy.2
      positivity [hp.1.1.le, hp.2.1.le]
  simpa only [ENNReal.toReal_ofReal hbm_nn, ENNReal.toReal_ofReal htsum_nn] using
    congrArg ENNReal.toReal heq_lint

/-- Symmetry of Beukers' logarithmic monomial integral: $J_{r, s} = J_{s, r}$. -/
theorem beukersMonomialIntegral_symm (r s : ℕ) :
    beukersMonomialIntegral r s = beukersMonomialIntegral s r := by
  rw [beukersMonomialIntegral_def, beukersMonomialIntegral_def, Measure.volume_eq_prod,
    ← setIntegral_prod_swap]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [mul_comm p.2 p.1]; ring

/-- Diagonal evaluation of Beukers' logarithmic monomial integral:
$J_{r, r} = 2\bigl(\mathrm{Re}\,\zeta(3) - \sum_{m=1}^r m^{-3}\bigr)$. -/
theorem beukersMonomialIntegral_self (r : ℕ) :
    beukersMonomialIntegral r r =
      2 * ((riemannZeta 3).re - ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) ^ 3) := by
  rw [beukersMonomialIntegral_eq_tsum]
  have hterm : (fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((r + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((r + k : ℕ) : ℝ) + 1) ^ 2)) =
      fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + (r : ℝ) + 1) ^ 3) := funext fun k ↦ by
    have hpos : (r : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hpos]; ring
  rw [hterm, tsum_mul_left, Harmonic.tsum_one_div_nat_add_pow (by decide : 2 ≤ 3) r,
    Harmonic.genHarmonic_natCast, Nat.cast_ofNat]

/-- Off-diagonal evaluation of Beukers' logarithmic monomial integral for $s < r$:
$J_{r, s} = \frac{1}{r - s} \sum_{m = s + 1}^r m^{-2}$. -/
theorem beukersMonomialIntegral_of_lt {r s : ℕ} (hsr : s < r) :
    beukersMonomialIntegral r s =
      (1 / ((r - s : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (s + 1) r, 1 / (m : ℝ) ^ 2 := by
  rw [beukersMonomialIntegral_eq_tsum]
  have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub hsr.le
  have hdiff_ne : (r : ℝ) - (s : ℝ) ≠ 0 := by
    rw [← hcast]; exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hsr).ne'
  have hterm : (fun k : ℕ ↦
      1 / (((r + k : ℕ) : ℝ) + 1) ^ 2 * (1 / (((s + k : ℕ) : ℝ) + 1)) +
        1 / (((r + k : ℕ) : ℝ) + 1) * (1 / (((s + k : ℕ) : ℝ) + 1) ^ 2)) =
      fun k : ℕ ↦ (1 / ((r - s : ℕ) : ℝ)) *
        (1 / ((k : ℝ) + (s : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + (r : ℝ) + 1) ^ 2) := funext fun k ↦ by
    have h1 : (k : ℝ) + (s : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [hcast]; field_simp [hdiff_ne, h1, h2]; ring
  have hsub := ((Harmonic.hasSum_one_div_nat_add_pow (by decide : 2 ≤ 2) s).sub
    (Harmonic.hasSum_one_div_nat_add_pow (by decide : 2 ≤ 2) r)).mul_left (1 / ((r - s : ℕ) : ℝ))
  rw [hterm, hsub.tsum_eq]
  congr 1
  have hIcc : Finset.Icc 1 r = Finset.Icc 1 s ∪ Finset.Icc (s + 1) r := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) r) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Icc] at hm1 hm2; omega
  rw [show ((riemannZeta ((2 : ℕ) : ℂ)).re - Harmonic.genHarmonic s ((2 : ℕ) : ℝ)) -
      ((riemannZeta ((2 : ℕ) : ℂ)).re - Harmonic.genHarmonic r ((2 : ℕ) : ℝ)) =
      Harmonic.genHarmonic r ((2 : ℕ) : ℝ) - Harmonic.genHarmonic s ((2 : ℕ) : ℝ) by ring,
    Harmonic.genHarmonic_natCast, Harmonic.genHarmonic_natCast, hIcc, Finset.sum_union hdisj,
    add_sub_cancel_left]

/-- Off-diagonal evaluation of Beukers' logarithmic monomial integral for $r < s$:
$J_{r, s} = \frac{1}{s - r} \sum_{m = r + 1}^s m^{-2}$. -/
theorem beukersMonomialIntegral_of_gt {r s : ℕ} (hrs : r < s) :
    beukersMonomialIntegral r s =
      (1 / ((s - r : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (r + 1) s, 1 / (m : ℝ) ^ 2 := by
  rw [beukersMonomialIntegral_symm, beukersMonomialIntegral_of_lt hrs]

private lemma integrableOn_kernel_two_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (1 - (1 - x * p.1) * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 / (1 - (1 - x * p.1) * p.2)
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcont : ContinuousOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      (one_sub_one_sub_mul_pos hx hp.1 hp.2).ne'
  have hf_meas :
      AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable hm_set
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx.2
  let bound : ℝ → ℝ := fun y ↦ (-Real.log x - Real.log y) / (1 - x)
  have hbound_int : IntegrableOn bound (Set.Ioo (0 : ℝ) 1) := by
    have hlog : IntervalIntegrable (fun y : ℝ ↦ (-Real.log x - Real.log y) * (1 - x)⁻¹)
        volume 0 1 :=
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').mul_const (1 - x)⁻¹
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hlog).congr_fun
      (fun _ _ ↦ (div_eq_mul_inv _ _).symm) measurableSet_Ioo
  have hbound_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact div_nonneg (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
      (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le))) h1mx_pos.le
  have hf_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p‖ₑ)
      ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    rw [← Measure.volume_eq_prod]; exact hf_meas.eNorm
  have hlint_le : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖f p‖ₑ ≤
      ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (bound y) := by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hf_aem]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [lintegral_Ioo_one_div_one_sub_mul hx hy]
    apply ENNReal.ofReal_le_ofReal
    have hxy := mul_mem_Ioo hx hy
    have hlog_eq : -Real.log (x * y) = -Real.log x - Real.log y := by
      rw [Real.log_mul hx.1.ne' hy.1.ne']; ring
    have hlog_nn : 0 ≤ -Real.log (x * y) := neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le)
    rw [hlog_eq]
    exact div_le_div_of_nonneg_left (by linarith) h1mx_pos
      (by linarith [mul_le_of_le_one_right hx.1.le hy.2.le])
  refine ⟨hf_meas, ?_⟩
  change ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖f p‖ₑ < ⊤
  refine lt_of_le_of_lt hlint_le ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hbound_int hbound_nn]
  exact ENNReal.ofReal_lt_top

private lemma integrableOn_of_le_kernel_two {x C : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hf_bd : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      |f q| ≤ C / (1 - (1 - x * q.1) * q.2)) :
    IntegrableOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have hm_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  refine ((integrableOn_kernel_two_of_mem_Ioo hx).const_mul C).mono'
    (hf_cont.aestronglyMeasurable hm_set) ?_
  filter_upwards [ae_restrict_mem hm_set] with q hq
  rw [Real.norm_eq_abs]; exact (hf_bd q hq).trans_eq (by ring)

private lemma integrableOn_beukersKernel_three_left :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ 1 / (1 - (1 - p.1.1 * p.1.2) * p.2))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ 1 / (1 - (1 - p.1.1 * p.1.2) * p.2)
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hcont : ContinuousOn f s₃ := ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
    (one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2).ne'
  have hf_meas : AEStronglyMeasurable f (volume.restrict s₃) := hcont.aestronglyMeasurable hm_set
  have hf_aem :
      AEMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ ‖f p‖ₑ) ((volume.prod volume).restrict s₃) := by
    rw [← Measure.volume_eq_prod]; exact hf_meas.eNorm
  have hk0 : IntegrableOn (fun q : ℝ × ℝ ↦ (-Real.log (q.1 * q.2)) / (1 - q.1 * q.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    simpa only [pow_zero, mul_one] using integrableOn_monomialKernel 0 0
  have hlint_eq : ∫⁻ p in s₃, ‖f p‖ₑ =
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        ‖(-Real.log (q.1 * q.2)) / (1 - q.1 * q.2)‖ₑ := by
    rw [show s₃ = (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1 from rfl,
      Measure.volume_eq_prod, setLIntegral_prod _ hf_aem]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    have hxy := mul_mem_Ioo hq.1 hq.2
    rw [lintegral_Ioo_one_div_one_sub_mul hq.1 hq.2, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hxy.1.le hxy.2.le))
        (sub_pos.mpr hxy.2).le)]
  refine ⟨hf_meas, ?_⟩
  change ∫⁻ p in s₃, ‖f p‖ₑ < ⊤
  rw [hlint_eq]
  exact hk0.2

private lemma beukersIntegrand_le_kernel (n : ℕ) {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
        (1 - (1 - x * y) * w) ^ (n + 1) ≤
      1 / (1 - (1 - x * y) * w) := by
  have hden := one_sub_one_sub_mul_pos hx hy hw
  have hnum_nn : 0 ≤ x * (1 - x) * y * (1 - y) * w * (1 - w) := by
    positivity [hx.1.le, (sub_pos.mpr hx.2).le, hy.1.le, (sub_pos.mpr hy.2).le, hw.1.le,
      (sub_pos.mpr hw.2).le]
  have hratio_le : x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤ 1 := by
    rw [div_le_one hden]
    have hx1 : x * (1 - x) ≤ 1 := prod_le_one hx.1.le hx.2.le (by linarith [hx.1])
    have hy1 : y * (1 - y) ≤ 1 := prod_le_one hy.1.le hy.2.le (by linarith [hy.1])
    have hxy1 : x * (1 - x) * (y * (1 - y)) ≤ 1 :=
      prod_le_one (mul_nonneg hx.1.le (sub_pos.mpr hx.2).le) hx1 hy1
    have hprod_le : x * (1 - x) * y * (1 - y) * w ≤ 1 := by
      have hw1 := prod_le_one (by positivity [hx.1.le, (sub_pos.mpr hx.2).le, hy.1.le,
        (sub_pos.mpr hy.2).le]) hxy1 hw.2.le
      linarith
    calc x * (1 - x) * y * (1 - y) * w * (1 - w)
        ≤ 1 * (1 - w) := mul_le_mul_of_nonneg_right hprod_le (sub_pos.mpr hw.2).le
      _ ≤ 1 - (1 - x * y) * w := by nlinarith [mul_pos hx.1 hy.1, hw.1]
  have hde :
      x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) =
        (x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)) ^ n *
          (1 / (1 - (1 - x * y) * w)) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ]
    field_simp [hden.ne']
  rw [hde]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (div_nonneg hnum_nn hden.le) hratio_le)
    (div_nonneg zero_le_one hden.le)).trans_eq (one_mul _)

private lemma integrableOn_beukersIntegrand_three_left (n : ℕ) :
    IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hf_cont : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) s₃ :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2).ne'
  refine integrableOn_beukersKernel_three_left.mono' (hf_cont.aestronglyMeasurable hm_set) ?_
  filter_upwards [ae_restrict_mem hm_set] with p hp
  have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
  have hnn : 0 ≤ p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n *
      (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
      hp.2.1.le, (sub_pos.mpr hp.2.2).le]
  rw [Real.norm_of_nonneg hnn]
  exact beukersIntegrand_le_kernel n hp.1.1 hp.1.2 hp.2

private lemma beukersIntegral_eq_setIntegral_prod_left (n : ℕ) :
    beukersIntegral n =
      ∫ p in (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1,
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
  have h3 : IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1))
      ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrableOn_beukersIntegrand_three_left n
  have h2 : IntegrableOn
      (fun q : ℝ × ℝ ↦ ∫ w in Set.Ioo (0 : ℝ) 1,
        q.1 ^ n * (1 - q.1) ^ n * q.2 ^ n * (1 - q.2) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - q.1 * q.2) * w) ^ (n + 1))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    have h3' := h3
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3'
    have hl := h3'.integral_prod_left
    dsimp only at hl
    rwa [← Measure.volume_eq_prod]
  have h23 := setIntegral_prod
    (fun p : (ℝ × ℝ) × ℝ ↦
      p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) h3
  have h12 := setIntegral_prod
    (fun q : ℝ × ℝ ↦ ∫ w in Set.Ioo (0 : ℝ) 1,
      q.1 ^ n * (1 - q.1) ^ n * q.2 ^ n * (1 - q.2) ^ n * w ^ n * (1 - w) ^ n /
        (1 - (1 - q.1 * q.2) * w) ^ (n + 1)) h2
  dsimp only at h23 h12
  rw [beukersIntegral_def]
  exact h12.symm.trans h23.symm

/-- Base evaluation of Beukers' integral at $n = 0$: $I_0 = 2\,\mathrm{Re}\,\zeta(3)$. -/
theorem beukersIntegral_zero : beukersIntegral 0 = 2 * (riemannZeta 3).re := by
  rw [beukersIntegral_def]
  have houter :
      (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        x ^ 0 * (1 - x) ^ 0 * y ^ 0 * (1 - y) ^ 0 * w ^ 0 * (1 - w) ^ 0 /
          (1 - (1 - x * y) * w) ^ (0 + 1)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
          (-Real.log (x * y)) / (1 - x * y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    simpa only [pow_zero, one_mul, zero_add, pow_one] using
      integral_Ioo_one_div_one_sub_mul (mul_mem_Ioo hx hy)
  have hk0 : IntegrableOn (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [pow_zero, mul_one] using integrableOn_monomialKernel 0 0
  rw [houter, ← setIntegral_prod _ hk0, ← Measure.volume_eq_prod]
  have h00 := beukersMonomialIntegral_self 0
  rw [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, sub_zero,
    beukersMonomialIntegral_def] at h00
  rw [← h00]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
    rw [pow_zero, pow_zero, mul_one, mul_one]

/-- Strict positivity of Beukers' triple integral: $0 < I_n$ for all $n \in \mathbb{N}$. -/
theorem beukersIntegral_pos (n : ℕ) : 0 < beukersIntegral n := by
  rw [beukersIntegral_eq_setIntegral_prod_left]
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict s₃]
      fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
    filter_upwards [ae_restrict_mem hm_set] with p hp
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
      hp.2.1.le, (sub_pos.mpr hp.2.2).le]
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_beukersIntegrand_three_left n)]
  have hsub : s₃ ⊆ Function.support
      (fun p : (ℝ × ℝ) × ℝ ↦
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1)) := fun p hp ↦ by
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    have hpos : 0 < p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n *
        (1 - p.2) ^ n / (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) := by
      positivity [hp.1.1.1, sub_pos.mpr hp.1.1.2, hp.1.2.1, sub_pos.mpr hp.1.2.2,
        hp.2.1, sub_pos.mpr hp.2.2]
    exact hpos.ne'
  rw [Set.inter_eq_self_of_subset_right hsub, show s₃ =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1 from rfl,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  exact zero_lt_one

end Real

end IntegrabilityAndMonomials

section PointwiseAndUpperBound

namespace Real

/-- Elementary pointwise ratio bound on $(0, 1)^3$:
$\frac{x(1 - x) y(1 - y) w(1 - w)}{1 - (1 - x y) w} \le (\sqrt{2} - 1)^4$. -/
theorem beukersIntegrand_ratio_le {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤
      (Real.sqrt 2 - 1) ^ 4 := by
  let u : ℝ := Real.sqrt (x * y)
  have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hxy_pos
  have hu_sq : u ^ 2 = x * y := Real.sq_sqrt hxy_pos.le
  have h1pw_pos : 0 < 1 + u := by linarith
  have hden := one_sub_one_sub_mul_pos hx hy hw
  have hw_bound : w * (1 - w) / (1 - (1 - x * y) * w) ≤ (1 + u)⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ hden (pow_pos h1pw_pos 2), one_mul]
    have hid : (1 - (1 - x * y) * w) - w * (1 - w) * (1 + u) ^ 2 = ((1 - w) - u * w) ^ 2 := by
      rw [← hu_sq]; ring
    linarith [sq_nonneg ((1 - w) - u * w)]
  have hxy_bound : (1 - x) * (1 - y) ≤ (1 - u) ^ 2 := by
    have hdiff : (1 - u) ^ 2 - (1 - x) * (1 - y) = (Real.sqrt x - Real.sqrt y) ^ 2 := by
      calc (1 - u) ^ 2 - (1 - x) * (1 - y)
          = 1 - 2 * u + u ^ 2 - (1 - x - y + x * y) := by ring
        _ = x + y - 2 * u := by rw [hu_sq]; ring
        _ = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 - 2 * (Real.sqrt x * Real.sqrt y) := by
            rw [Real.sq_sqrt hx.1.le, Real.sq_sqrt hy.1.le, ← Real.sqrt_mul hx.1.le y]
        _ = (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    linarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have hu_le1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (mul_mem_Ioo hx hy).2)
  have hu_rat : u * (1 - u) / (1 + u) ≤ (Real.sqrt 2 - 1) ^ 2 := by
    rw [div_le_iff₀ h1pw_pos]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hid : (Real.sqrt 2 - 1) ^ 2 * (1 + u) - u * (1 - u) = (u - (Real.sqrt 2 - 1)) ^ 2 := by
      calc (Real.sqrt 2 - 1) ^ 2 * (1 + u) - u * (1 - u)
          = (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) * (1 + u) - u + u ^ 2 := by ring
        _ = (3 - 2 * Real.sqrt 2) * (1 + u) - u + u ^ 2 := by rw [hsq2]; ring
        _ = u ^ 2 - 2 * (Real.sqrt 2 - 1) * u + (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1) := by
            rw [hsq2]; ring
        _ = (u - (Real.sqrt 2 - 1)) ^ 2 := by ring
    linarith [sq_nonneg (u - (Real.sqrt 2 - 1))]
  have hu_rat_sq : (u * (1 - u) / (1 + u)) ^ 2 ≤ (Real.sqrt 2 - 1) ^ 4 := by
    have hnn : 0 ≤ u * (1 - u) / (1 + u) :=
      div_nonneg (mul_nonneg hu_pos.le (sub_pos.mpr hu_le1).le) h1pw_pos.le
    calc (u * (1 - u) / (1 + u)) ^ 2
        ≤ ((Real.sqrt 2 - 1) ^ 2) ^ 2 := pow_le_pow_left₀ hnn hu_rat 2
      _ = (Real.sqrt 2 - 1) ^ 4 := by ring
  have hmain : x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤
      (u * (1 - u) / (1 + u)) ^ 2 := by
    have h1 : u ^ 2 * ((1 - x) * (1 - y)) ≤ u ^ 2 * (1 - u) ^ 2 :=
      mul_le_mul_of_nonneg_left hxy_bound (sq_nonneg u)
    have h3 : 0 ≤ w * (1 - w) / (1 - (1 - x * y) * w) :=
      div_nonneg (mul_nonneg hw.1.le (sub_pos.mpr hw.2).le) hden.le
    calc x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)
        = (u ^ 2 * ((1 - x) * (1 - y))) * (w * (1 - w) / (1 - (1 - x * y) * w)) := by
            rw [hu_sq]; ring
      _ ≤ (u ^ 2 * (1 - u) ^ 2) * (1 + u)⁻¹ ^ 2 :=
            mul_le_mul h1 hw_bound h3 (mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u)))
      _ = (u * (1 - u) / (1 + u)) ^ 2 := by rw [div_pow, mul_pow, inv_pow, div_eq_mul_inv]
  exact hmain.trans hu_rat_sq

/-- Elementary base bound on $(0, 1)^3$:
$\frac{x(1 - x) y(1 - y) w(1 - w)}{(1 - (1 - x y) w)^2} \le \frac{1}{4}$. -/
theorem beukersIntegrand_base_le {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ^ 2 ≤ 1 / 4 := by
  have hden := one_sub_one_sub_mul_pos hx hy hw
  rw [div_le_div_iff₀ (pow_pos hden 2) (by norm_num : (0 : ℝ) < 4)]
  have hprod : (1 - x) * (1 - y) ≤ 1 :=
    prod_le_one (sub_pos.mpr hx.2).le (by linarith [hx.1]) (by linarith [hy.1])
  have h4ab : 4 * ((1 - w) * (x * y * w)) ≤ (1 - (1 - x * y) * w) ^ 2 := by
    have hid : (1 - (1 - x * y) * w) ^ 2 - 4 * ((1 - w) * (x * y * w)) =
        ((1 - w) - x * y * w) ^ 2 := by ring
    linarith [sq_nonneg ((1 - w) - x * y * w)]
  have hnn : 0 ≤ (1 - w) * (x * y * w) := by
    positivity [(sub_pos.mpr hw.2).le, hx.1.le, hy.1.le, hw.1.le]
  calc x * (1 - x) * y * (1 - y) * w * (1 - w) * 4
      = 4 * (((1 - x) * (1 - y)) * ((1 - w) * (x * y * w))) := by ring
    _ ≤ 4 * (1 * ((1 - w) * (x * y * w))) := by nlinarith [hprod, hnn]
    _ ≤ 1 * (1 - (1 - x * y) * w) ^ 2 := by linarith [h4ab]

private lemma beukersIntegrand_factor {n : ℕ} (hn : 1 ≤ n) (x y w d : ℝ) :
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n / d ^ (n + 1) =
      (x * (1 - x) * y * (1 - y) * w * (1 - w) / d) ^ (n - 1) *
        (x * (1 - x) * y * (1 - y) * w * (1 - w) / d ^ 2) := by
  cases n with
  | zero => omega
  | succ m =>
    have hnum :
        x ^ (m + 1) * (1 - x) ^ (m + 1) * y ^ (m + 1) * (1 - y) ^ (m + 1) *
            w ^ (m + 1) * (1 - w) ^ (m + 1) =
          (x * (1 - x) * y * (1 - y) * w * (1 - w)) ^ m *
            (x * (1 - x) * y * (1 - y) * w * (1 - w)) := by
      rw [← pow_succ]; repeat rw [mul_pow]
    rw [Nat.succ_sub_one, hnum, show m + 1 + 1 = m + 2 by rfl, pow_add d m 2,
      div_pow, div_mul_div_comm]

/-- Exponential decay upper bound on Beukers' integral for $n \ge 1$:
$I_n \le \frac{1}{4}(\sqrt{2} - 1)^{4(n - 1)}$. -/
theorem beukersIntegral_le {n : ℕ} (hn : 1 ≤ n) :
    beukersIntegral n ≤ 1 / 4 * (Real.sqrt 2 - 1) ^ (4 * (n - 1)) := by
  rw [beukersIntegral_eq_setIntegral_prod_left]
  let s₃ : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  let C : ℝ := 1 / 4 * (Real.sqrt 2 - 1) ^ (4 * (n - 1))
  have hvol : volume s₃ = 1 := by
    rw [show s₃ = (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1 from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  have hC_int : IntegrableOn (fun _ : (ℝ × ℝ) × ℝ ↦ C) s₃ := by
    rw [integrableOn_const_iff]; right; rw [hvol]; exact ENNReal.one_lt_top
  have hmono : ∫ p in s₃,
        p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) ≤ ∫ _ in s₃, C := by
    refine setIntegral_mono_on (integrableOn_beukersIntegrand_three_left n) hC_int hm_set
      fun p hp ↦ ?_
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    have hr_nn : 0 ≤ p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
        (1 - (1 - p.1.1 * p.1.2) * p.2) := by
      positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
        hp.2.1.le, (sub_pos.mpr hp.2.2).le, hden.le]
    have hb_nn : 0 ≤ p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
        (1 - (1 - p.1.1 * p.1.2) * p.2) ^ 2 := by
      positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le, (sub_pos.mpr hp.1.2.2).le,
        hp.2.1.le, (sub_pos.mpr hp.2.2).le, hden.le]
    rw [beukersIntegrand_factor hn]
    calc (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
            (1 - (1 - p.1.1 * p.1.2) * p.2)) ^ (n - 1) *
          (p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
            (1 - (1 - p.1.1 * p.1.2) * p.2) ^ 2)
        ≤ ((Real.sqrt 2 - 1) ^ 4) ^ (n - 1) * (1 / 4) :=
          mul_le_mul (pow_le_pow_left₀ hr_nn (beukersIntegrand_ratio_le hp.1.1 hp.1.2 hp.2) _)
            (beukersIntegrand_base_le hp.1.1 hp.1.2 hp.2) hb_nn (by positivity)
      _ = C := by rw [← pow_mul]; dsimp [C]; ring
  exact hmono.trans_eq <| by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, ENNReal.toReal_one, one_mul]

/-- Exact attainment of the sharp Beukers triple-integral kernel maximum $(\sqrt{2} - 1)^4$ at
$(\sqrt{2} - 1, \sqrt{2} - 1, 1/\sqrt{2}) \in (0, 1)^3$. -/
theorem beukersIntegrand_ratio_attains_max :
    Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / Real.sqrt 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      let x := Real.sqrt 2 - 1
      let w := 1 / Real.sqrt 2
      x * (1 - x) * x * (1 - x) * w * (1 - w) / (1 - (1 - x * x) * w) =
        (Real.sqrt 2 - 1) ^ 4 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let x : ℝ := Real.sqrt 2 - 1
  let w : ℝ := 1 / Real.sqrt 2
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  refine ⟨hx, ⟨by positivity, (div_lt_one hs2).mpr hs2_gt1⟩, ?_⟩
  change x * (1 - x) * x * (1 - x) * w * (1 - w) / (1 - (1 - x * x) * w) = x ^ 4
  rw [show 1 - (1 - x * x) * w = x by
        dsimp only [x, w]; field_simp [hs2.ne']; nlinarith [hsq2],
    div_eq_iff hx.1.ne', show 1 - x = Real.sqrt 2 * x by dsimp only [x]; nlinarith [hsq2] ]
  have hw1m : w * (1 - w) = x / 2 := by
    dsimp only [x, w]; field_simp [hs2.ne']; nlinarith [hsq2]
  rw [show x * (Real.sqrt 2 * x) * x * (Real.sqrt 2 * x) * w * (1 - w) =
      x ^ 4 * (Real.sqrt 2 ^ 2 * (w * (1 - w))) by ring, hw1m]
  calc x ^ 4 * (Real.sqrt 2 ^ 2 * (x / 2))
      = x ^ 4 * x * (Real.sqrt 2 ^ 2 / 2) := by ring
    _ = x ^ 4 * x := by rw [hsq2]; ring

private lemma beukersIntegrand_factor_full (n : ℕ) (x y w d : ℝ) :
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n / d ^ (n + 1) =
      (x * (1 - x) * y * (1 - y) * w * (1 - w) / d) ^ n * (1 / d) := by
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_mul_div_comm, mul_one, pow_succ]

/-- Sharp exponential upper bound on Beukers' triple integral for all $n \in \mathbb{N}$:
$I_n \le 2\,\mathrm{Re}\,\zeta(3)\,(\sqrt{2} - 1)^{4n}$. -/
theorem beukersIntegral_le_two_mul_riemannZeta_mul (n : ℕ) :
    beukersIntegral n ≤ 2 * (riemannZeta 3).re * (Real.sqrt 2 - 1) ^ (4 * n) := by
  rw [beukersIntegral_eq_setIntegral_prod_left]
  let s₃ : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have h0 : ∫ p in s₃, 1 / (1 - (1 - p.1.1 * p.1.2) * p.2) = 2 * (riemannZeta 3).re := by
    rw [← beukersIntegral_zero, beukersIntegral_eq_setIntegral_prod_left 0]
    exact setIntegral_congr_fun hm_set fun _ _ ↦ by simp
  have hle : ∀ p ∈ s₃,
      p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
          (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) ≤
        (Real.sqrt 2 - 1) ^ (4 * n) * (1 / (1 - (1 - p.1.1 * p.1.2) * p.2)) := fun p hp ↦ by
    have hden := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
    have hnn : 0 ≤ p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
        (1 - (1 - p.1.1 * p.1.2) * p.2) := by
      positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le,
        (sub_pos.mpr hp.1.2.2).le, hp.2.1.le, (sub_pos.mpr hp.2.2).le]
    rw [beukersIntegrand_factor_full, pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hnn (beukersIntegrand_ratio_le hp.1.1 hp.1.2 hp.2) n)
      (div_nonneg zero_le_one hden.le)
  exact (setIntegral_mono_on (integrableOn_beukersIntegrand_three_left n)
    (integrableOn_beukersKernel_three_left.const_mul _) hm_set hle).trans_eq
    (by rw [integral_const_mul, h0]; ring)

/-- Asymptotic exponential lower bound for Beukers' triple integral: for every $\delta > 0$,
eventually $\exp(-(4\log(1 + \sqrt{2}) + \delta) n) \le I_n$. -/
theorem eventually_beukersIntegral_ge_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(4 * Real.log (1 + Real.sqrt 2) + δ) * (n : ℝ)) ≤ beukersIntegral n := by
  let x₀ : ℝ := Real.sqrt 2 - 1
  let w₀ : ℝ := 1 / Real.sqrt 2
  let p₀ : (ℝ × ℝ) × ℝ := ((x₀, x₀), w₀)
  let M : ℝ := x₀ ^ 4 * Real.exp (-(δ / 2))
  let K : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    p.1.1 * (1 - p.1.1) * p.1.2 * (1 - p.1.2) * p.2 * (1 - p.2) /
      (1 - (1 - p.1.1 * p.1.2) * p.2)
  obtain ⟨hx₀, hw₀, hK_max⟩ := beukersIntegrand_ratio_attains_max
  have hM_pos : 0 < M := mul_pos (pow_pos hx₀.1 4) (Real.exp_pos _)
  have hM_lt : M < K p₀ := (mul_lt_mul_of_pos_left
    (Real.exp_lt_one_iff.mpr (by linarith : -(δ / 2) < 0)) (pow_pos hx₀.1 4)).trans_eq
    ((mul_one _).trans hK_max.symm)
  have hK_cont : ContinuousAt K p₀ := by
    have hd : 1 - (1 - p₀.1.1 * p₀.1.2) * p₀.2 ≠ 0 :=
      (one_sub_one_sub_mul_pos hx₀ hx₀ hw₀).ne'
    dsimp only [K]; fun_prop (disch := exact hd)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds ⟨⟨hx₀, hx₀⟩, hw₀⟩)
    (hK_cont.preimage_mem_nhds (Ioi_mem_nhds hM_lt))
  let B : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Ioo (x₀ - r) (x₀ + r) ×ˢ Set.Ioo (x₀ - r) (x₀ + r)) ×ˢ Set.Ioo (w₀ - r) (w₀ + r)
  let s₃ : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have hB : ∀ p ∈ B, p ∈ s₃ ∧ M < K p := fun p hp ↦ hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt, abs_lt]
    exact ⟨⟨⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩,
      ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hvol : volume B = ENNReal.ofReal (2 * r) ^ 3 := by
    rw [show B = (Set.Ioo (x₀ - r) (x₀ + r) ×ˢ Set.Ioo (x₀ - r) (x₀ + r)) ×ˢ
        Set.Ioo (w₀ - r) (w₀ + r) from rfl, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show x₀ + r - (x₀ - r) = 2 * r by ring, show w₀ + r - (w₀ - r) = 2 * r by ring]; ring
  have h1p : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ := by
    have h : 0 < 1 + Real.sqrt 2 := by positivity
    field_simp [h.ne']; linarith [Real.sq_sqrt zero_le_two]
  have hM_exp : M = Real.exp (-(4 * Real.log (1 + Real.sqrt 2) + δ / 2)) := by
    have h1 : x₀ ^ 4 = Real.exp (-(4 * Real.log (1 + Real.sqrt 2))) := by
      dsimp only [x₀]
      rw [h1p, show (1 + Real.sqrt 2)⁻¹ = Real.exp (-Real.log (1 + Real.sqrt 2)) by
        rw [Real.exp_neg, Real.exp_log (by positivity)], ← exp_natCast_mul]
      congr 1; push_cast; ring
    dsimp only [M]; rw [h1, ← Real.exp_add]; congr 1; ring
  filter_upwards [(Real.tendsto_exp_atBot.comp <|
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (by linarith : -(δ / 2) < 0)).eventually (Iio_mem_nhds (by positivity : 0 < (2 * r) ^ 3))]
    with n hn
  have hsub : B ⊆ s₃ := fun p hp ↦ (hB p hp).1
  have hle_B : (2 * r) ^ 3 * M ^ n ≤ beukersIntegral n := by
    rw [beukersIntegral_eq_setIntegral_prod_left]
    calc (2 * r) ^ 3 * M ^ n = ∫ _p in B, M ^ n := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal (by linarith)]
      _ ≤ ∫ p in B,
            p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
              (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) :=
          setIntegral_mono_on (integrableOn_const (hs := by
            rw [hvol]; exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne))
          ((integrableOn_beukersIntegrand_three_left n).mono_set hsub)
          ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo) fun p hp ↦ by
            have hp₃ := (hB p hp).1; have hKp := (hB p hp).2
            rw [beukersIntegrand_factor_full, ← mul_one (M ^ n)]
            exact mul_le_mul (pow_le_pow_left₀ hM_pos.le hKp.le n)
              ((one_le_div (one_sub_one_sub_mul_pos hp₃.1.1 hp₃.1.2 hp₃.2)).mpr <| by
                linarith [mul_pos (sub_pos.mpr (mul_mem_Ioo hp₃.1.1 hp₃.1.2).2) hp₃.2.1])
              zero_le_one (pow_nonneg (hM_pos.le.trans hKp.le) n)
      _ ≤ ∫ p in s₃,
            p.1.1 ^ n * (1 - p.1.1) ^ n * p.1.2 ^ n * (1 - p.1.2) ^ n * p.2 ^ n * (1 - p.2) ^ n /
              (1 - (1 - p.1.1 * p.1.2) * p.2) ^ (n + 1) :=
          setIntegral_mono_set (integrableOn_beukersIntegrand_three_left n)
            (by filter_upwards [ae_restrict_mem hm_set] with p hp
                have := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2
                positivity [hp.1.1.1.le, (sub_pos.mpr hp.1.1.2).le, hp.1.2.1.le,
                  (sub_pos.mpr hp.1.2.2).le, hp.2.1.le, (sub_pos.mpr hp.2.2).le])
            (Eventually.of_forall hsub)
  refine le_trans ?_ hle_B; rw [hM_exp, ← exp_natCast_mul]
  exact (show Real.exp (-(4 * Real.log (1 + Real.sqrt 2) + δ) * (n : ℝ)) =
      Real.exp (-(δ / 2) * (n : ℝ)) *
        Real.exp ((n : ℝ) * -(4 * Real.log (1 + Real.sqrt 2) + δ / 2)) by
      rw [← Real.exp_add]; congr 1; ring).trans_le
    (mul_le_mul_of_nonneg_right hn.le (Real.exp_pos _).le)

end Real

end PointwiseAndUpperBound

section PolynomialIntegralRepresentation

namespace Real

/-- Term-by-term geometric-series integration of $f(x)g(y)/(1 - x y)$ over $(0, 1)^2$. -/
theorem integral_unitSq_mul_div_one_sub {f g : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x) (hg_nn : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g y)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2 / (1 - p.1 * p.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (hf_i : ∀ k : ℕ, IntegrableOn (fun x ↦ f x * x ^ k) (Set.Ioo (0 : ℝ) 1))
    (hg_i : ∀ k : ℕ, IntegrableOn (fun y ↦ g y * y ^ k) (Set.Ioo (0 : ℝ) 1))
    (hsum : Summable (fun k : ℕ ↦
      (∫ x in Set.Ioo (0 : ℝ) 1, f x * x ^ k) * (∫ y in Set.Ioo (0 : ℝ) 1, g y * y ^ k))) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p.1 * g p.2 / (1 - p.1 * p.2) =
      ∑' k : ℕ,
        (∫ x in Set.Ioo (0 : ℝ) 1, f x * x ^ k) * (∫ y in Set.Ioo (0 : ℝ) 1, g y * y ^ k) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hk : ∀ k : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 * p.1 ^ k) * (g p.2 * p.2 ^ k)) S :=
    fun k ↦ by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hf_i k).mul_prod (hg_i k)
  have hnn : 0 ≤ᵐ[volume.restrict S] fun p : ℝ × ℝ ↦ f p.1 * g p.2 / (1 - p.1 * p.2) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    exact div_nonneg (mul_nonneg (hf_nn _ hp.1) (hg_nn _ hp.2))
      (sub_pos.mpr (mul_mem_Ioo hp.1 hp.2).2).le
  have htn : ∀ k : ℕ,
      0 ≤ (∫ x in Set.Ioo (0 : ℝ) 1, f x * x ^ k) * (∫ y in Set.Ioo (0 : ℝ) 1, g y * y ^ k) :=
    fun k ↦ mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ hx ↦
        mul_nonneg (hf_nn _ hx) (pow_nonneg hx.1.le k))
      (setIntegral_nonneg measurableSet_Ioo fun _ hy ↦
        mul_nonneg (hg_nn _ hy) (pow_nonneg hy.1.le k))
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (tsum_nonneg htn)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.ofReal_tsum_of_nonneg htn hsum,
    lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem hS] with p hp
      have hxy := mul_mem_Ioo hp.1 hp.2
      have hg := (hasSum_geometric_of_lt_one hxy.1.le hxy.2).mul_left (f p.1 * g p.2)
      rw [show f p.1 * g p.2 / (1 - p.1 * p.2) =
          ∑' k : ℕ, (f p.1 * p.1 ^ k) * (g p.2 * p.2 ^ k) by
            rw [div_eq_mul_inv, ← hg.tsum_eq]; exact tsum_congr fun k ↦ by rw [mul_pow]; ring,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg (hf_nn _ hp.1)
          (pow_nonneg hp.1.1.le k)) (mul_nonneg (hg_nn _ hp.2) (pow_nonneg hp.2.1.le k)))
          (hg.summable.congr fun k ↦ by rw [mul_pow]; ring)]),
    lintegral_tsum fun k ↦ (hk k).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine tsum_congr fun k ↦ ?_
  have hknn : 0 ≤ᵐ[volume.restrict S]
      fun p : ℝ × ℝ ↦ (f p.1 * p.1 ^ k) * (g p.2 * p.2 ^ k) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    exact mul_nonneg (mul_nonneg (hf_nn _ hp.1) (pow_nonneg hp.1.1.le k))
      (mul_nonneg (hg_nn _ hp.2) (pow_nonneg hp.2.1.le k))
  rw [← ofReal_integral_eq_lintegral_ofReal (hk k) hknn, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := fun x ↦ f x * x ^ k) (g := fun y ↦ g y * y ^ k)]

private lemma map_iterate_derivative_intCast (k : ℕ) (p : ℤ[X]) :
    (Polynomial.derivative^[k] p).map (Int.castRingHom ℝ) =
      Polynomial.derivative^[k] (p.map (Int.castRingHom ℝ)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply]; rw [ih, Polynomial.derivative_map]

private lemma factorial_mul_aeval_shiftedLegendre (n : ℕ) (t : ℝ) :
    (n.factorial : ℝ) * Polynomial.aeval t (Polynomial.shiftedLegendre n) =
      (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval t := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative_intCast,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X] at h
  have hev := congrArg (Polynomial.eval t) h
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_map,
    ← algebraMap_int_eq ℝ] at hev
  simpa only [Polynomial.aeval_def] using hev

private noncomputable abbrev rodriguesPoly (n : ℕ) : ℝ[X] :=
  Polynomial.X ^ n * (1 - Polynomial.X) ^ n

private lemma exists_mul_eq_iterate_derivative_X_pow_one_sub_pow :
    ∀ (k n : ℕ), k ≤ n →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (rodriguesPoly n) =
        Polynomial.X ^ (n - k) * (1 - Polynomial.X) ^ (n - k) * r
  | 0, _, _ => ⟨1, by simp [rodriguesPoly]⟩
  | k + 1, n, hk => by
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_one_sub_pow k n (Nat.le_of_succ_le hk)
    set u : ℕ := n - (k + 1)
    refine ⟨((Polynomial.C ((u + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
        Polynomial.C ((u + 1 : ℕ) : ℝ) * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, show n - k = u + 1 by omega]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring

private lemma ibp_rodrigues_linear {n : ℕ} {a b : ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a + b * t) : ∀ m ≤ n,
      ∫ t in (0 : ℝ)..1, (rodriguesPoly n).eval t *
          ((n.factorial : ℝ) * b ^ n / (a + b * t) ^ (n + 1)) =
        ∫ t in (0 : ℝ)..1, (Polynomial.derivative^[m] (rodriguesPoly n)).eval t *
          (((n - m).factorial : ℝ) * b ^ (n - m) / (a + b * t) ^ (n - m + 1))
  | 0, _ => by simp
  | m + 1, hm => by
    rw [ibp_rodrigues_linear hpos m (Nat.le_of_succ_le hm)]
    let q : ℝ[X] := Polynomial.derivative^[m] (rodriguesPoly n)
    let k : ℕ := n - (m + 1)
    let v : ℝ → ℝ := fun t ↦ (k.factorial : ℝ) * b ^ k / (a + b * t) ^ (k + 1)
    let v' : ℝ → ℝ := fun t ↦ -(((k + 1).factorial : ℝ) * b ^ (k + 1) / (a + b * t) ^ (k + 2))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (v := v) (v' := v')
      (fun t _ ↦ Polynomial.hasDerivAt q t) (fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; have hd := (hpos t ht).ne'
        refine ((((by simpa using ((hasDerivAt_id t).const_mul b).const_add a :
          HasDerivAt (fun s : ℝ ↦ a + b * s) b t).fun_pow (k + 1)).inv
            (pow_ne_zero (k + 1) hd)).const_mul ((k.factorial : ℝ) * b ^ k)).congr_deriv ?_
        dsimp only [v']; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ b k]
        push_cast; field_simp [hd]; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ q.derivative.eval t).intervalIntegrable 0 1)
      (ContinuousOn.intervalIntegrable <| ContinuousOn.neg <| ContinuousOn.div (by fun_prop)
        (by fun_prop) fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; exact pow_ne_zero (k + 2) (hpos t ht).ne')
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_one_sub_pow m n (by omega)
    rw [show q.eval 0 = 0 by simp [q, hr, zero_pow (by omega : n - m ≠ 0)],
      show q.eval 1 = 0 by simp [q, hr, zero_pow (by omega : n - m ≠ 0)],
      zero_mul, zero_mul, sub_self, zero_sub] at hibp
    rw [show ∫ t in (0 : ℝ)..1, (Polynomial.derivative^[m] (rodriguesPoly n)).eval t *
          (((n - m).factorial : ℝ) * b ^ (n - m) / (a + b * t) ^ (n - m + 1)) =
        -(∫ t in (0 : ℝ)..1, q.eval t * v' t) by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [v', q, k]; rw [show n - m = n - (m + 1) + 1 by omega]; ring, hibp, neg_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [v, k, q]; rw [Function.iterate_succ_apply']

/-- Rodrigues $n$-fold integration by parts for
$\int_0^1 \widetilde{P}_n(t)/(a + b t)\,dt$. -/
theorem integral_shiftedLegendre_div_linear {n : ℕ} {a b : ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a + b * t) :
    ∫ t in Set.Ioo (0 : ℝ) 1, b ^ n * t ^ n * (1 - t) ^ n / (a + b * t) ^ (n + 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval t (Polynomial.shiftedLegendre n) / (a + b * t) := by
  rw [setIntegral_Ioo_eq_intervalIntegral, setIntegral_Ioo_eq_intervalIntegral]
  have hibp := ibp_rodrigues_linear (n := n) hpos n le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add,
    pow_one] at hibp
  rw [show ∫ t in (0 : ℝ)..1, (rodriguesPoly n).eval t *
          ((n.factorial : ℝ) * b ^ n / (a + b * t) ^ (n + 1)) =
        (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1,
          b ^ n * t ^ n * (1 - t) ^ n / (a + b * t) ^ (n + 1) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp [rodriguesPoly]; ring,
    show ∫ t in (0 : ℝ)..1, (Polynomial.derivative^[n] (rodriguesPoly n)).eval t *
          (1 / (a + b * t)) =
        (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1,
          Polynomial.aeval t (Polynomial.shiftedLegendre n) / (a + b * t) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [← factorial_mul_aeval_shiftedLegendre]; ring] at hibp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hibp

/-- Bilinear expansion of $\iint_{(0,1)^2} K(x,y) P(x) Q(y)\,dx\,dy$ for integer polynomials. -/
theorem integral_unitSq_poly_mul {K : ℝ × ℝ → ℝ} (n : ℕ) (P Q : ℤ[X])
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hint : ∀ r s, IntegrableOn (fun p : ℝ × ℝ ↦ K p * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        K (x, y) * Polynomial.aeval x P * Polynomial.aeval y Q) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        ((P.coeff r * Q.coeff s : ℤ) : ℝ) *
          ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, K p * p.1 ^ r * p.2 ^ s := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  let I : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hae : ∀ (R : ℤ[X]), R.natDegree ≤ n → ∀ (t : ℝ),
      (aeval t R : ℝ) = ∑ r ∈ Finset.range (n + 1), (R.coeff r : ℝ) * t ^ r := fun R hR t ↦ by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hR)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.smul_def]
  have hpt : ∀ p ∈ S, K p * aeval p.1 P * aeval p.2 Q =
      ∑ rs ∈ I, ((P.coeff rs.1 * Q.coeff rs.2 : ℤ) : ℝ) * (K p * p.1 ^ rs.1 * p.2 ^ rs.2) :=
    fun p _ ↦ by
      rw [hae P hP p.1, hae Q hQ p.2, Finset.sum_product]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  let g : ℕ × ℕ → ℝ × ℝ → ℝ := fun rs p ↦
    ((P.coeff rs.1 * Q.coeff rs.2 : ℤ) : ℝ) * (K p * p.1 ^ rs.1 * p.2 ^ rs.2)
  have hgi : ∀ rs ∈ I, IntegrableOn (g rs) S := fun rs _ ↦ (hint rs.1 rs.2).const_mul _
  have hsum_int : IntegrableOn (fun p ↦ ∑ rs ∈ I, g rs p) S := integrable_finsetSum I hgi
  have hprod := setIntegral_prod (fun p : ℝ × ℝ ↦ K p * aeval p.1 P * aeval p.2 Q)
    (by rw [← Measure.volume_eq_prod]
        exact hsum_int.congr_fun (fun p hp ↦ (hpt p hp).symm) hS)
  rw [← hprod, ← Measure.volume_eq_prod, setIntegral_congr_fun hS hpt, integral_finsetSum I hgi,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [MeasureTheory.integral_const_mul]

/-- Integrability of the Beukers logarithmic monomial kernel on $(0, 1)^2$. -/
theorem integrableOn_beukersMonomialKernel (r s : ℕ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2) * p.1 ^ r * p.2 ^ s)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
  integrableOn_monomialKernel r s

private lemma shiftedLegendre_bounded_on_Ioo (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Polynomial.aeval t (Polynomial.shiftedLegendre n)| ≤ C := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩)
    (Polynomial.continuous_aeval (Polynomial.shiftedLegendre n)).abs.continuousOn
  exact ⟨|Polynomial.aeval t₀ (Polynomial.shiftedLegendre n)|, abs_nonneg _,
    fun _ ht ↦ ht₀ (Set.Ioo_subset_Icc_self ht)⟩

private lemma integrableOn_inner_of_cube {C : ℝ} (f : (ℝ × ℝ) × ℝ → ℝ)
    (hc : ContinuousOn f ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1))
    (h : ∀ p ∈ ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1),
      |f p| ≤ C / (1 - (1 - p.1.1 * p.1.2) * p.2)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ ∫ w in Set.Ioo (0 : ℝ) 1, f (q, w))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let s₃ : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1
  have hm_set : MeasurableSet s₃ :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have h3 : IntegrableOn f s₃ (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine (integrableOn_beukersKernel_three_left.const_mul C).mono'
      (hc.aestronglyMeasurable hm_set) ?_
    filter_upwards [ae_restrict_mem hm_set] with p hp
    rw [Real.norm_eq_abs]; exact (h p hp).trans_eq (by ring)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h3
  exact h3.integral_prod_left

private lemma integral_Ioo_Pn_div_den3 (n : ℕ) {a w : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval t (Polynomial.shiftedLegendre n) / (1 - (1 - a * t) * w) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (a * w) ^ n * t ^ n * (1 - t) ^ n / (1 - (1 - a * t) * w) ^ (n + 1) := by
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - w) + (a * w) * t := fun t ht ↦ by
    have := mul_pos ha.1 hw.1; nlinarith [hw.2, ht.1]
  simpa only [show ∀ t : ℝ, (1 - w) + a * w * t = 1 - (1 - a * t) * w from fun _ ↦ by ring] using
    (integral_shiftedLegendre_div_linear (n := n) hpos).symm

private lemma integral_Ioo_w_subst (n : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ w in Set.Ioo (0 : ℝ) 1, w ^ n / (1 - (1 - a) * w) ^ (n + 1) =
      ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ n / (a ^ n * (1 - (1 - a) * v)) := by
  rw [setIntegral_Ioo_eq_intervalIntegral, setIntegral_Ioo_eq_intervalIntegral]
  let φ : ℝ → ℝ := fun v ↦ (1 - v) / (1 - (1 - a) * v)
  let φ' : ℝ → ℝ := fun v ↦ -a / (1 - (1 - a) * v) ^ 2
  let g : ℝ → ℝ := fun w ↦ w ^ n / (1 - (1 - a) * w) ^ (n + 1)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := φ') (g := g)
    (fun v hv ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hd := (one_sub_one_sub_mul_pos_Icc ha hv).ne'
      exact ((by simpa using (hasDerivAt_id v).const_sub 1 :
          HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) v).div
        (by simpa using ((hasDerivAt_id v).const_mul (1 - a)).const_sub 1 :
          HasDerivAt (fun t : ℝ ↦ 1 - (1 - a) * t) (-(1 - a)) v) hd).congr_deriv
        (by dsimp only [φ']; field_simp [hd]; ring))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hv
      exact pow_ne_zero 2 (one_sub_one_sub_mul_pos_Icc ha hv).ne')
    ((ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦
      pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos_Icc ha hw).ne').mono <| by
      rintro _ ⟨v, hv, rfl⟩; rw [Set.uIcc_of_le zero_le_one] at hv
      have hd := one_sub_one_sub_mul_pos_Icc ha hv
      exact ⟨div_nonneg (by linarith [hv.2]) hd.le,
        (div_le_one hd).mpr (by nlinarith [ha.1, hv.1])⟩)
  rw [show φ 0 = 1 by simp [φ], show φ 1 = 0 by simp [φ],
    intervalIntegral.integral_symm 0 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  rw [show (fun w : ℝ ↦ w ^ n / (1 - (1 - a) * w) ^ (n + 1)) = g from rfl,
    show ∫ w in (0 : ℝ)..1, g w = ∫ v in (0 : ℝ)..1, -(g (φ v) * φ' v) by
      rw [intervalIntegral.integral_neg]; linarith]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hv; set d : ℝ := 1 - (1 - a) * v
  have hd : d ≠ 0 := (one_sub_one_sub_mul_pos_Icc ha hv).ne'
  have h1m : 1 - (1 - a) * φ v = a / d := by
    change 1 - (1 - a) * ((1 - v) / d) = a / d; field_simp [hd]; dsimp only [d]; ring
  dsimp only [g, φ']; rw [h1m]
  change -(((1 - v) / d) ^ n / (a / d) ^ (n + 1) * (-a / d ^ 2)) = _
  rw [div_pow, div_pow, pow_succ a n, pow_succ d n]; field_simp [ha.1.ne', hd]

private lemma integral_Ioo_mul_eq (c : ℝ) (g : ℝ → ℝ) {f : ℝ → ℝ}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = c * g t) :
    ∫ t in Set.Ioo (0 : ℝ) 1, f t = c * ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
  rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo h

private lemma abs_Pn_mul_one_sub_le {n : ℕ} {C a b c : ℝ}
    (hP : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |Polynomial.aeval t (Polynomial.shiftedLegendre n)| ≤ C)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    |Polynomial.aeval a (Polynomial.shiftedLegendre n) * (1 - b) ^ n * (1 - c) ^ n /
        (1 - (1 - a * b) * c)| ≤ C / (1 - (1 - a * b) * c) := by
  have hd := one_sub_one_sub_mul_pos ha hb hc
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hb.2).le n),
    abs_of_nonneg (pow_nonneg (sub_pos.mpr hc.2).le n), abs_of_pos hd]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
    (pow_nonneg (sub_pos.mpr hb.2).le n))
    (pow_le_one₀ (sub_pos.mpr hc.2).le (by linarith [hc.1]))).trans
    ((mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sub_pos.mpr hb.2).le (by linarith [hb.1]))).trans (hP _ ha))) hd.le

private lemma mul_pow_div_den3_le (n : ℕ) {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) ≤ 1 / (1 - (1 - x * y) * w) := by
  have hd := one_sub_one_sub_mul_pos hx hy hw
  rw [show x ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) =
      (x * y * w / (1 - (1 - x * y) * w)) ^ n / (1 - (1 - x * y) * w) by
    rw [div_pow, mul_pow, mul_pow, pow_succ]; field_simp [hd.ne'] ]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (div_nonneg (mul_nonneg
    (mul_nonneg hx.1.le hy.1.le) hw.1.le) hd.le) ((div_le_one hd).mpr (by linarith [hw.2]))) hd.le

private lemma beukers_triple_ibp_x (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval x (Polynomial.shiftedLegendre n) *
          Polynomial.aeval y (Polynomial.shiftedLegendre n) / (1 - (1 - x * y) * w)) =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ v in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval y (Polynomial.shiftedLegendre n) * (1 - x) ^ n * (1 - v) ^ n /
          (1 - (1 - x * y) * v) := by
  let P : ℝ → ℝ := fun t ↦ Polynomial.aeval t (Polynomial.shiftedLegendre n)
  let I01 : Set ℝ := Set.Ioo (0 : ℝ) 1
  obtain ⟨C, hC, hP⟩ := shiftedLegendre_bounded_on_Ioo n
  have hintA : IntegrableOn (fun q : ℝ × ℝ ↦ P q.1 * P y / (1 - (1 - q.1 * y) * q.2))
      (I01 ×ˢ I01) :=
    integrableOn_of_le_kernel_two (C := C * C) hy
      ((((Polynomial.continuous_aeval _).comp continuous_fst).continuousOn.mul
        continuousOn_const).div (by fun_prop) fun (q : ℝ × ℝ) (hq : q ∈ I01 ×ˢ I01) ↦
        (one_sub_one_sub_mul_pos hq.1 hy hq.2).ne') fun q hq ↦ by
      have hd := one_sub_one_sub_mul_pos hy hq.1 hq.2
      rw [mul_comm q.1 y, abs_div, abs_mul, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (mul_le_mul (hP _ hq.1) (hP _ hy) (abs_nonneg _) hC) hd.le
  have hintB : IntegrableOn (fun q : ℝ × ℝ ↦ P y * q.1 ^ n * (1 - q.1) ^ n * y ^ n * q.2 ^ n /
      (1 - (1 - q.1 * y) * q.2) ^ (n + 1)) (I01 ×ˢ I01) :=
    integrableOn_of_le_kernel_two (C := C) hy
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun (q : ℝ × ℝ) (hq : q ∈ I01 ×ˢ I01) ↦
        pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hq.1 hy hq.2).ne') fun q hq ↦ by
      have hd := one_sub_one_sub_mul_pos hy hq.1 hq.2
      have hnn : 0 ≤ y ^ n * q.1 ^ n * q.2 ^ n / (1 - (1 - y * q.1) * q.2) ^ (n + 1) := by
        have := hy.1.le; have := hq.1.1.le; have := hq.2.1.le; positivity
      rw [show P y * q.1 ^ n * (1 - q.1) ^ n * y ^ n * q.2 ^ n /
            (1 - (1 - q.1 * y) * q.2) ^ (n + 1) = P y * (1 - q.1) ^ n *
            (y ^ n * q.1 ^ n * q.2 ^ n / (1 - (1 - y * q.1) * q.2) ^ (n + 1)) by ring,
        abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sub_pos.mpr hq.1.2).le n), abs_of_nonneg hnn]
      exact (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (sub_pos.mpr hq.1.2).le (by linarith [hq.1.1]))).trans (hP _ hy))
        (mul_pow_div_den3_le n hy hq.1 hq.2) hnn hC).trans_eq (by ring)
  rw [setIntegral_Ioo_swap _ hintA,
    show (∫ w in I01, ∫ x in I01, P x * P y / (1 - (1 - x * y) * w)) =
      ∫ w in I01, ∫ x in I01,
        P y * x ^ n * (1 - x) ^ n * y ^ n * w ^ n / (1 - (1 - x * y) * w) ^ (n + 1) from
      setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
        rw [integral_Ioo_mul_eq (P y) (fun x ↦ P x / (1 - (1 - y * x) * w))
            (fun _ _ ↦ by ring),
          integral_Ioo_Pn_div_den3 n hy hw, ← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [mul_pow]; ring,
    ← setIntegral_Ioo_swap _ hintB]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hxy := mul_mem_Ioo hx hy
  rw [integral_Ioo_mul_eq (P y * (1 - x) ^ n * (x * y) ^ n)
      (fun w ↦ w ^ n / (1 - (1 - x * y) * w) ^ (n + 1)) (fun _ _ ↦ by rw [mul_pow]; ring),
    integral_Ioo_w_subst n hxy, ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    field_simp [(pow_pos hxy.1 n).ne']; dsimp only [P]; ring

private lemma beukers_triple_ibp_y (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ y in Set.Ioo (0 : ℝ) 1, ∫ v in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval y (Polynomial.shiftedLegendre n) * (1 - x) ^ n * (1 - v) ^ n /
          (1 - (1 - x * y) * v)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) := by
  let P : ℝ → ℝ := fun t ↦ Polynomial.aeval t (Polynomial.shiftedLegendre n)
  let I01 : Set ℝ := Set.Ioo (0 : ℝ) 1
  obtain ⟨C, _, hP⟩ := shiftedLegendre_bounded_on_Ioo n
  have hintC : IntegrableOn (fun q : ℝ × ℝ ↦
      P q.1 * (1 - x) ^ n * (1 - q.2) ^ n / (1 - (1 - x * q.1) * q.2)) (I01 ×ˢ I01) :=
    integrableOn_of_le_kernel_two (C := C) hx
      (((((Polynomial.continuous_aeval _).comp continuous_fst).continuousOn.mul
        continuousOn_const).mul (by fun_prop)).div (by fun_prop)
        fun (q : ℝ × ℝ) (hq : q ∈ I01 ×ˢ I01) ↦ (one_sub_one_sub_mul_pos hx hq.1 hq.2).ne')
      fun q hq ↦ by rw [mul_comm x q.1]; exact abs_Pn_mul_one_sub_le hP hq.1 hx hq.2
  have hintD : IntegrableOn (fun q : ℝ × ℝ ↦
      x ^ n * (1 - x) ^ n * q.1 ^ n * (1 - q.1) ^ n * q.2 ^ n * (1 - q.2) ^ n /
        (1 - (1 - x * q.1) * q.2) ^ (n + 1)) (I01 ×ˢ I01) :=
    integrableOn_of_le_kernel_two (C := 1) hx (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun (q : ℝ × ℝ) (hq : q ∈ I01 ×ˢ I01) ↦
        pow_ne_zero (n + 1) (one_sub_one_sub_mul_pos hx hq.1 hq.2).ne') fun q hq ↦ by
      have := one_sub_one_sub_mul_pos hx hq.1 hq.2; have := hx.1.le; have := hq.1.1.le
      have := hq.2.1.le; have := (sub_pos.mpr hx.2).le; have := (sub_pos.mpr hq.1.2).le
      have := (sub_pos.mpr hq.2.2).le
      rw [show x ^ n * (1 - x) ^ n * q.1 ^ n * (1 - q.1) ^ n * q.2 ^ n * (1 - q.2) ^ n /
            (1 - (1 - x * q.1) * q.2) ^ (n + 1) = ((1 - x) ^ n * (1 - q.1) ^ n * (1 - q.2) ^ n) *
            (x ^ n * q.1 ^ n * q.2 ^ n / (1 - (1 - x * q.1) * q.2) ^ (n + 1)) by ring,
        abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) <|
        (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (sub_pos.mpr hq.2.2).le (by linarith [hq.2.1]))).trans
          ((mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (sub_pos.mpr hq.1.2).le (by linarith [hq.1.1]))).trans
            (pow_le_one₀ (sub_pos.mpr hx.2).le (by linarith [hx.1])))).trans
        (mul_pow_div_den3_le n hx hq.1 hq.2)
  rw [setIntegral_Ioo_swap _ hintC, setIntegral_Ioo_swap _ hintD]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  rw [integral_Ioo_mul_eq ((1 - x) ^ n * (1 - v) ^ n) (fun y ↦ P y / (1 - (1 - x * y) * v))
      (fun _ _ ↦ by ring), integral_Ioo_Pn_div_den3 n hx hv, ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [mul_pow]; ring

/-- Shifted Legendre triple-integral representation of Beukers' triple integral:
$I_n = \int_0^1 \int_0^1 \int_0^1 \frac{\widetilde{P}_n(x)\widetilde{P}_n(y)}{1 - (1 - xy)w}
\,dw\,dy\,dx$. -/
theorem beukersIntegral_eq_integral_shiftedLegendre_triple (n : ℕ) :
    beukersIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval x (Polynomial.shiftedLegendre n) *
          Polynomial.aeval y (Polynomial.shiftedLegendre n) / (1 - (1 - x * y) * w) := by
  let P : ℝ → ℝ := fun t ↦ Polynomial.aeval t (Polynomial.shiftedLegendre n)
  let I01 : Set ℝ := Set.Ioo (0 : ℝ) 1
  obtain ⟨C, hC, hP⟩ := shiftedLegendre_bounded_on_Ioo n
  have hint1 := integrableOn_inner_of_cube (C := C * C)
    (fun p : (ℝ × ℝ) × ℝ ↦ P p.1.1 * P p.1.2 / (1 - (1 - p.1.1 * p.1.2) * p.2))
    (((((Polynomial.continuous_aeval _).comp (continuous_fst.comp continuous_fst)).mul
      ((Polynomial.continuous_aeval _).comp (continuous_snd.comp continuous_fst))).continuousOn).div
      (by fun_prop) fun p hp ↦ (one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2).ne') fun p hp ↦ by
    have hd := one_sub_one_sub_mul_pos hp.1.1 hp.1.2 hp.2; rw [abs_div, abs_mul, abs_of_pos hd]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hP _ hp.1.1) (hP _ hp.1.2) (abs_nonneg _) hC) hd.le
  have hint2 := integrableOn_inner_of_cube (C := C)
    (fun p : (ℝ × ℝ) × ℝ ↦
      P p.1.1 * (1 - p.1.2) ^ n * (1 - p.2) ^ n / (1 - (1 - p.1.2 * p.1.1) * p.2))
    (((((Polynomial.continuous_aeval _).comp (continuous_fst.comp continuous_fst)).continuousOn.mul
      (by fun_prop)).mul (by fun_prop)).div (by fun_prop)
      fun p hp ↦ (one_sub_one_sub_mul_pos hp.1.2 hp.1.1 hp.2).ne') fun p hp ↦ by
    rw [mul_comm p.1.2 p.1.1]; exact abs_Pn_mul_one_sub_le hP hp.1.1 hp.1.2 hp.2
  symm; calc
    (∫ x in I01, ∫ y in I01, ∫ w in I01, P x * P y / (1 - (1 - x * y) * w))
      = ∫ y in I01, ∫ x in I01, ∫ w in I01, P x * P y / (1 - (1 - x * y) * w) :=
        setIntegral_Ioo_swap _ hint1
    _ = ∫ y in I01, ∫ x in I01, ∫ v in I01,
          P y * (1 - x) ^ n * (1 - v) ^ n / (1 - (1 - x * y) * v) :=
        setIntegral_congr_fun measurableSet_Ioo fun _ hy ↦ beukers_triple_ibp_x n hy
    _ = ∫ x in I01, ∫ y in I01, ∫ v in I01,
          P y * (1 - x) ^ n * (1 - v) ^ n / (1 - (1 - x * y) * v) :=
        setIntegral_Ioo_swap _ hint2
    _ = beukersIntegral n := by
        rw [beukersIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ beukers_triple_ibp_y n hx

/-- Shifted Legendre polynomial-integral representation of Beukers' triple integral:
$I_n = \int_0^1 \int_0^1 \frac{-\log(x y)}{1 - x y}
\widetilde{P}_n(x)\widetilde{P}_n(y)\,dy\,dx$. -/
theorem beukersIntegral_eq_integral_shiftedLegendre (n : ℕ) :
    beukersIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1,
        (-Real.log (x * y)) / (1 - x * y) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) *
          Polynomial.aeval y (Polynomial.shiftedLegendre n) := by
  rw [beukersIntegral_eq_integral_shiftedLegendre_triple]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [integral_Ioo_mul_eq (Polynomial.aeval x (Polynomial.shiftedLegendre n) *
        Polynomial.aeval y (Polynomial.shiftedLegendre n))
      (fun w ↦ 1 / (1 - (1 - x * y) * w)) (fun _ _ ↦ by ring),
    integral_Ioo_one_div_one_sub_mul (mul_mem_Ioo hx hy)]
  ring

/-- Expansion of Beukers' triple integral $I_n$ in the monomial integrals $J_{r, s}$:
$I_n = \sum_{r=0}^n \sum_{s=0}^n c_{n, r} c_{n, s} J_{r, s}$, where $c_{n, k}$ is the $k$-th
coefficient of `Polynomial.shiftedLegendre n`. -/
theorem beukersIntegral_eq_sum_beukersMonomialIntegral (n : ℕ) :
    beukersIntegral n =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        (((Polynomial.shiftedLegendre n).coeff r *
          (Polynomial.shiftedLegendre n).coeff s : ℤ) : ℝ) *
          beukersMonomialIntegral r s := by
  rw [beukersIntegral_eq_integral_shiftedLegendre n]
  exact integral_unitSq_poly_mul (K := fun p ↦ (-Real.log (p.1 * p.2)) / (1 - p.1 * p.2)) n
    (Polynomial.shiftedLegendre n) (Polynomial.shiftedLegendre n)
    (by rw [Polynomial.natDegree_shiftedLegendre])
    (by rw [Polynomial.natDegree_shiftedLegendre])
    integrableOn_monomialKernel

end Real

end PolynomialIntegralRepresentation

