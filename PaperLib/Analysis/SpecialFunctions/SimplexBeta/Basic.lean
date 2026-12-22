/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Multivariate Simplex Beta Integrals and Gamma-Quotient Evaluation

This module defines the multivariate simplex Beta integrand and integral on the positive orthant
$(0, \infty)^n$ for complex and real parameters, proves real compatibility and Euler's second
Beta integral in $\mathbb{C}$, and establishes multivariate integrability and the Gamma-quotient
evaluation $B(a_0, \dots, a_n) = \prod_{j=0}^{n} \Gamma(a_j) / \Gamma(\sum_{j=0}^{n} a_j)$.

## Main declarations

* `Complex.simplexBetaIntegrand`, `Complex.simplexBetaIntegral`,
  `Complex.simplexBetaIntegrand_zero`, `Complex.simplexBetaIntegral_zero`,
  `Complex.measurable_simplexBetaIntegrand`: complex simplex Beta integrand and integral over
  $(0, \infty)^n$, $n = 0$ base evaluation, and measurability.
* `Real.simplexBetaIntegrand`, `Real.simplexBetaIntegral`,
  `Real.simplexBetaIntegrand_zero`, `Real.simplexBetaIntegral_zero`,
  `Complex.simplexBetaIntegrand_ofReal`, `Complex.simplexBetaIntegral_ofReal`,
  `Complex.norm_simplexBetaIntegrand`: real simplex Beta counterparts and compatibility bridges.
* `Complex.integrableOn_Ioi_cpow_div_one_add_cpow`,
  `Complex.integral_Ioi_cpow_div_one_add_cpow`: Euler's second Beta integral in $\mathbb{C}$.
* `Complex.integrableOn_simplexBetaIntegrand`,
  `Complex.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum`,
  `Real.integrableOn_simplexBetaIntegrand`,
  `Real.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum`: integrability and Gamma-quotient
  evaluation of the multivariate simplex Beta integral.

## References

* Bruno Giménez Umbert, Bernd Sturmfels, *Splitting CEGM Amplitudes*, arXiv:2501.10805 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise

namespace Complex

/-! ### Simplex Beta definitions and real compatibility -/

/-- The integrand of the $n$-dimensional simplex Beta integral over $(0, \infty)^n$. -/
noncomputable def simplexBetaIntegrand {n : ℕ} (a : Fin (n + 1) → ℂ) (t : Fin n → ℝ) : ℂ :=
  (∏ i : Fin n, (t i : ℂ) ^ (a i.castSucc - 1)) /
    (1 + ∑ i : Fin n, (t i : ℂ)) ^ (∑ j : Fin (n + 1), a j)

/-- Definitional unfolding of `Complex.simplexBetaIntegrand`. -/
theorem simplexBetaIntegrand_def {n : ℕ} (a : Fin (n + 1) → ℂ) (t : Fin n → ℝ) :
    simplexBetaIntegrand a t =
      (∏ i : Fin n, (t i : ℂ) ^ (a i.castSucc - 1)) /
        (1 + ∑ i : Fin n, (t i : ℂ)) ^ (∑ j : Fin (n + 1), a j) := rfl

/-- In dimension $0$, `Complex.simplexBetaIntegrand` is identically $1$. -/
@[simp, grind =]
theorem simplexBetaIntegrand_zero (a : Fin 1 → ℂ) (t : Fin 0 → ℝ) :
    simplexBetaIntegrand a t = 1 := by
  simp [simplexBetaIntegrand]

/-- The $n$-dimensional complex simplex Beta integral over $(0, \infty)^n$. -/
noncomputable def simplexBetaIntegral {n : ℕ} (a : Fin (n + 1) → ℂ) : ℂ :=
  ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), simplexBetaIntegrand a t

/-- Definitional unfolding of `Complex.simplexBetaIntegral`. -/
theorem simplexBetaIntegral_def {n : ℕ} (a : Fin (n + 1) → ℂ) :
    simplexBetaIntegral a =
      ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), simplexBetaIntegrand a t := rfl

/-- In dimension $0$, `Complex.simplexBetaIntegral` evaluates to $1$. -/
@[simp, grind =]
theorem simplexBetaIntegral_zero (a : Fin 1 → ℂ) :
    simplexBetaIntegral a = 1 := by
  simp [simplexBetaIntegral, measureReal_def, volume_pi_pi]

end Complex

namespace Real

/-- The real-valued integrand of the $n$-dimensional simplex Beta integral over $(0, \infty)^n$. -/
noncomputable def simplexBetaIntegrand {n : ℕ} (a : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, t i ^ (a i.castSucc - 1)) /
    (1 + ∑ i : Fin n, t i) ^ (∑ j : Fin (n + 1), a j)

/-- Definitional unfolding of `Real.simplexBetaIntegrand`. -/
theorem simplexBetaIntegrand_def {n : ℕ} (a : Fin (n + 1) → ℝ) (t : Fin n → ℝ) :
    simplexBetaIntegrand a t =
      (∏ i : Fin n, t i ^ (a i.castSucc - 1)) /
        (1 + ∑ i : Fin n, t i) ^ (∑ j : Fin (n + 1), a j) := rfl

/-- In dimension $0$, `Real.simplexBetaIntegrand` is identically $1$. -/
@[simp, grind =]
theorem simplexBetaIntegrand_zero (a : Fin 1 → ℝ) (t : Fin 0 → ℝ) :
    simplexBetaIntegrand a t = 1 := by
  simp [simplexBetaIntegrand]

/-- The $n$-dimensional real simplex Beta integral over $(0, \infty)^n$. -/
noncomputable def simplexBetaIntegral {n : ℕ} (a : Fin (n + 1) → ℝ) : ℝ :=
  ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), simplexBetaIntegrand a t

/-- Definitional unfolding of `Real.simplexBetaIntegral`. -/
theorem simplexBetaIntegral_def {n : ℕ} (a : Fin (n + 1) → ℝ) :
    simplexBetaIntegral a =
      ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), simplexBetaIntegrand a t := rfl

/-- In dimension $0$, `Real.simplexBetaIntegral` evaluates to $1$. -/
@[simp, grind =]
theorem simplexBetaIntegral_zero (a : Fin 1 → ℝ) :
    simplexBetaIntegral a = 1 := by
  simp [simplexBetaIntegral, measureReal_def, volume_pi_pi]

end Real

namespace Complex

/-- On the nonnegative orthant, `Complex.simplexBetaIntegrand` for real parameters casts
from `Real.simplexBetaIntegrand`. -/
theorem simplexBetaIntegrand_ofReal {n : ℕ} (a : Fin (n + 1) → ℝ) {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) :
    simplexBetaIntegrand (fun j ↦ (a j : ℂ)) t = (Real.simplexBetaIntegrand a t : ℂ) := by
  have hsum : 0 ≤ 1 + ∑ i : Fin n, t i :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ ht i)
  simp only [simplexBetaIntegrand, Real.simplexBetaIntegrand, ofReal_div, ofReal_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show ((a i.castSucc : ℂ) - 1) = ((a i.castSucc - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (ht i)]
  · rw [show (1 + ∑ i : Fin n, (t i : ℂ)) = ((1 + ∑ i : Fin n, t i : ℝ) : ℂ) by push_cast; rfl,
      show (∑ j : Fin (n + 1), (a j : ℂ)) = ((∑ j : Fin (n + 1), a j : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow hsum]

/-- `Complex.simplexBetaIntegral` for real parameters equals the cast of
`Real.simplexBetaIntegral`. -/
theorem simplexBetaIntegral_ofReal {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (Real.simplexBetaIntegral a : ℂ) = simplexBetaIntegral (fun j ↦ (a j : ℂ)) := by
  rw [Real.simplexBetaIntegral_def, simplexBetaIntegral_def]
  have hcast : ((∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
      Real.simplexBetaIntegrand a t : ℝ) : ℂ) =
      ∫ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        (Real.simplexBetaIntegrand a t : ℂ) :=
    (integral_ofReal (𝕜 := ℂ) (f := Real.simplexBetaIntegrand a)).symm
  rw [hcast]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_
  exact (simplexBetaIntegrand_ofReal a fun i ↦ (ht i (mem_univ i)).le).symm

/-- On the positive orthant, the norm of `Complex.simplexBetaIntegrand a t` equals
`Real.simplexBetaIntegrand` at the real parts of `a`. -/
theorem norm_simplexBetaIntegrand {n : ℕ} (a : Fin (n + 1) → ℂ) {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) :
    ‖simplexBetaIntegrand a t‖ = Real.simplexBetaIntegrand (fun j ↦ (a j).re) t := by
  have hsum : 0 < 1 + ∑ i : Fin n, t i := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (ht i).le]
  simp only [simplexBetaIntegrand, Real.simplexBetaIntegrand, norm_div, norm_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_cpow_eq_rpow_re_of_pos (ht i), sub_re, one_re]
  · rw [show (1 + ∑ i : Fin n, (t i : ℂ)) = ((1 + ∑ i : Fin n, t i : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hsum, re_sum]

/-! ### One-dimensional Euler second Beta integral in `ℂ` -/

/-- On $(0, \infty)$, the norm of $t^{a - 1} / (1 + t)^{a + b}$ equals the real Beta kernel. -/
private lemma norm_cpow_div_one_add_cpow {a b : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b)‖ =
      t ^ (a.re - 1) * (1 + t) ^ (-(a.re + b.re)) := by
  have h1t : 0 < 1 + t := by linarith
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos ht,
    show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos h1t, sub_re, one_re, add_re, div_eq_mul_inv,
    Real.rpow_neg h1t.le]

/-- Measurability of `z ↦ z ^ c` on `ℂ`. -/
private lemma measurable_cpow_const (c : ℂ) : Measurable (fun z : ℂ ↦ z ^ c) := by
  simp_rw [cpow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_exp.measurable.comp (measurable_log.mul_const c))

/-- Measurability of the 1D complex Beta integrand on $\mathbb{R}$. -/
private lemma measurable_cpow_div_one_add_cpow (a b : ℂ) :
    Measurable fun t : ℝ ↦ (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b) :=
  ((measurable_cpow_const (a - 1)).comp continuous_ofReal.measurable).div
    ((measurable_cpow_const (a + b)).comp (continuous_const.add continuous_ofReal).measurable)

/-- Euler's second Beta integrand $t^{a - 1} / (1 + t)^{a + b}$ is integrable on $(0, \infty)$
whenever $\mathrm{Re}(a) > 0$ and $\mathrm{Re}(b) > 0$. -/
theorem integrableOn_Ioi_cpow_div_one_add_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b)) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_one_add_rpow ha hb).mono'
    (measurable_cpow_div_one_add_cpow a b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_cpow_div_one_add_cpow ht]

/-- Under $u \mapsto u / (1 - u)$, Euler's second complex Beta integrand pulls back to the first
Beta integrand $u^{a - 1} (1 - u)^{b - 1}$. -/
private lemma abs_deriv_smul_cpow_div_one_add (a b : ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |((1 - u) ^ 2)⁻¹| •
      (((u / (1 - u) : ℝ) : ℂ) ^ (a - 1) / (1 + ((u / (1 - u) : ℝ) : ℂ)) ^ (a + b)) =
        (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_eq : (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
  have h1u_c : (1 - (u : ℂ)) ≠ 0 := h1u_eq ▸ ofReal_ne_zero.mpr h1u.ne'
  have h1u_arg : (1 - (u : ℂ)).arg ≠ Real.pi := by
    rw [h1u_eq, arg_ofReal_of_nonneg h1u.le]; exact Real.pi_ne_zero.symm
  have hbase : (1 + ((u / (1 - u) : ℝ) : ℂ)) = (1 - (u : ℂ))⁻¹ := by
    push_cast; field_simp; ring
  have hdiv : (((u / (1 - u) : ℝ) : ℂ) ^ (a - 1)) =
      (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (-(a - 1)) := by
    rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow hu.1.le,
      ofReal_inv, ← h1u_eq, inv_cpow _ _ h1u_arg, ← cpow_neg]
  rw [real_smul, abs_of_nonneg (by positivity), ofReal_inv, ofReal_pow, ofReal_sub, ofReal_one,
    hbase, hdiv, show ((1 - (u : ℂ)) ^ 2)⁻¹ = (1 - (u : ℂ)) ^ (-2 : ℂ) by
      rw [← cpow_ofNat, ← cpow_neg],
    inv_cpow _ _ h1u_arg, div_eq_mul_inv, inv_inv, mul_left_comm, mul_assoc,
    ← cpow_add _ _ h1u_c, ← cpow_add _ _ h1u_c]
  congr 2; ring

/-- **Euler's second Beta integral** in $\mathbb{C}$: for $\mathrm{Re}(a) > 0$ and
$\mathrm{Re}(b) > 0$,
$\int_0^\infty t^{a - 1} (1 + t)^{-(a + b)}\,dt = \Gamma(a)\Gamma(b)/\Gamma(a + b)$. -/
theorem integral_Ioi_cpow_div_one_add_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b) =
      Gamma a * Gamma b / Gamma (a + b) := by
  have hchart : (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1) =
      betaIntegral a b := by
    rw [betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  have hΓ : Gamma (a + b) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos ha hb)
  rw [← hchart,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ abs_deriv_smul_cpow_div_one_add a b hu),
    hbeta, Gamma_mul_Gamma_eq_betaIntegral ha hb, mul_div_cancel_left₀ _ hΓ]

/-! ### Multivariate simplex Beta integrability and Gamma quotient -/

/-- Product of `z ^ (f i)` over a finite set when `z ≠ 0`. -/
private lemma prod_cpow_of_ne_zero {ι : Type*} {z : ℂ} (hz : z ≠ 0) (s : Finset ι) (f : ι → ℂ) :
    ∏ i ∈ s, z ^ (f i) = z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, cpow_add _ _ hz]

/-- Positive scalar dilation preserves the positive orthant $(0, \infty)^n$. -/
private lemma smul_posOrthant {n : ℕ} {c : ℝ} (hc : 0 < c) :
    c • (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) =
      Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ) := by
  ext u
  simp only [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_univ_pi, mem_Ioi, Pi.smul_apply,
    smul_eq_mul]
  exact forall_congr' fun _ ↦ mul_pos_iff_of_pos_left (inv_pos.mpr hc)

/-- Scaling a set and argument in `Fin n → ℝ` preserves `IntegrableOn`. -/
private lemma integrableOn_comp_smul_iff {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (f : (Fin n → ℝ) → E) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) {R : ℝ} (hR : R ≠ 0) :
    IntegrableOn (fun x ↦ f (R • x)) s ↔ IntegrableOn f (R • s) := by
  have himg : MeasurableSet (R • s) :=
    (Homeomorph.smul (Units.mk0 R hR)).measurableEmbedding.measurableSet_image.mpr hs
  rw [← integrable_indicator_iff hs, ← integrable_indicator_iff himg,
    ← integrable_comp_smul_iff volume ((R • s).indicator f) hR]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx, smul_mem_smul_set_iff₀ hR]

/-- Measurability of `Complex.simplexBetaIntegrand`. -/
theorem measurable_simplexBetaIntegrand {n : ℕ} (a : Fin (n + 1) → ℂ) :
    Measurable (simplexBetaIntegrand a) :=
  (Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_cpow_const _).comp (continuous_ofReal.comp (continuous_apply i)).measurable).div
    ((measurable_cpow_const _).comp (measurable_const.add (Finset.measurable_sum Finset.univ
      fun i _ ↦ (continuous_ofReal.comp (continuous_apply i)).measurable)))

/-- Splitting `A^(n + 1)` at `Fin.last n` via `piFinSuccAbove` yields `A ×ˢ A^n`. -/
private lemma preimage_piFinSuccAbove_last_pi {n : ℕ} (A : Set ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)) ⁻¹'
        (A ×ˢ Set.pi Set.univ fun _ : Fin n ↦ A) =
      Set.pi Set.univ fun _ : Fin (n + 1) ↦ A := by
  ext t
  simp only [mem_preimage, mem_prod, mem_univ_pi, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.succAbove_last, Fin.forall_fin_succ']
  exact ⟨fun ⟨hl, hi⟩ ↦ ⟨hi, hl⟩, fun ⟨hi, hl⟩ ↦ ⟨hl, hi⟩⟩

/-- Transfer `IntegrableOn` on `U = e ⁻¹' (s ×ˢ t)` to product integrability via
`piFinSuccAbove`. -/
private lemma integrable_prod_piFinSuccAbove {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (k : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → E} {s : Set ℝ} {t : Set (Fin n → ℝ)}
    {U : Set (Fin (n + 1) → ℝ)}
    (hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k) ⁻¹' (s ×ˢ t) = U)
    (hf : IntegrableOn f U) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm p))
      ((volume.restrict s).prod (volume.restrict t)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  rw [show f = (fun p ↦ f (e.symm p)) ∘ e from funext fun x ↦ by simp,
    ← hpre, he.integrableOn_comp_preimage e.measurableEmbedding] at hf
  change Integrable _ (volume.restrict (s ×ˢ t)) at hf
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf

/-- Fubini decomposition over `U = e ⁻¹' (s ×ˢ t)` via `piFinSuccAbove`. -/
private lemma setIntegral_piFinSuccAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (k : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → E} {s : Set ℝ} {t : Set (Fin n → ℝ)}
    {U : Set (Fin (n + 1) → ℝ)} (hU : MeasurableSet U)
    (hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k) ⁻¹' (s ×ˢ t) = U)
    (hf : IntegrableOn f U) :
    ∫ x in U, f x = ∫ y in s, ∫ u in t,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm (y, u)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  rw [setIntegral_congr_fun hU (fun x _ ↦ congrArg f (e.symm_apply_apply x).symm), ← hpre,
    he.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ f (e.symm p)) (s ×ˢ t),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ (integrable_prod_piFinSuccAbove k hpre hf)

/-- Sum of the collapsed parameter tuple `Fin.snoc`. -/
private lemma sum_snoc_add {n : ℕ} (a : Fin (n + 2) → ℂ) :
    ∑ j : Fin (n + 1), Fin.snoc (fun i : Fin n ↦ a i.castSucc.castSucc)
        (a (Fin.last n).castSucc + a (Fin.last (n + 1))) j =
      ∑ j : Fin (n + 2), a j := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [add_assoc]

/-- Algebraic factorization of `simplexBetaIntegrand` in dimension `n + 1` under splitting off the
last coordinate `y` and scaling the remaining `n` coordinates by `(1 + y)`. -/
private lemma simplexBetaIntegrand_insertNth_last_smul {n : ℕ} (a : Fin (n + 2) → ℂ)
    {y : ℝ} (hy : 0 < y) {u : Fin n → ℝ} (_hu : ∀ i, 0 < u i) :
    ((1 + (y : ℂ)) ^ n) *
        simplexBetaIntegrand a
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
            (y, (1 + y) • u)) =
      ((y : ℂ) ^ (a (Fin.last n).castSucc - 1) /
          (1 + (y : ℂ)) ^ (a (Fin.last n).castSucc + a (Fin.last (n + 1)))) *
        simplexBetaIntegrand
          (Fin.snoc (fun i : Fin n ↦ a i.castSucc.castSucc)
            (a (Fin.last n).castSucc + a (Fin.last (n + 1)))) u := by
  let b : Fin (n + 1) → ℂ := Fin.snoc (fun i : Fin n ↦ a i.castSucc.castSucc)
    (a (Fin.last n).castSucc + a (Fin.last (n + 1)))
  let v : Fin (n + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last n) y ((1 + y) • u)
  change (1 + (y : ℂ)) ^ n * simplexBetaIntegrand a v = _
  have h1y : 0 < 1 + y := by linarith
  have h1yc_eq : (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) := by push_cast; rfl
  have h1yc : (1 + (y : ℂ)) ≠ 0 := h1yc_eq ▸ ofReal_ne_zero.mpr h1y.ne'
  have hden : 1 + ∑ i : Fin (n + 1), (v i : ℂ) =
      (1 + (y : ℂ)) * (1 + ∑ i : Fin n, (u i : ℂ)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [v, Fin.insertNth_apply_same, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove,
      Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_add, ofReal_one, ← Finset.mul_sum]; ring
  have hden_pow : (1 + ∑ i : Fin (n + 1), (v i : ℂ)) ^ (∑ j : Fin (n + 2), a j) =
      (1 + (y : ℂ)) ^ (∑ j : Fin (n + 2), a j) *
        (1 + ∑ i : Fin n, (u i : ℂ)) ^ (∑ j : Fin (n + 1), b j) := by
    rw [hden, sum_snoc_add, h1yc_eq, ofReal_mul_cpow h1y.le]
  have hnum : (∏ i : Fin (n + 1), (v i : ℂ) ^ (a i.castSucc - 1)) =
      (y : ℂ) ^ (a (Fin.last n).castSucc - 1) *
        (1 + (y : ℂ)) ^ (∑ i : Fin n, (a i.castSucc.castSucc - 1)) *
          (∏ i : Fin n, (u i : ℂ) ^ (b i.castSucc - 1)) := by
    rw [Fin.prod_univ_castSucc]; simp only [v, Fin.insertNth_apply_same]
    have hprod : (∏ i : Fin n, (v i.castSucc : ℂ) ^ (a i.castSucc.castSucc - 1)) =
        (∏ i : Fin n, (1 + (y : ℂ)) ^ (a i.castSucc.castSucc - 1)) *
          (∏ i : Fin n, (u i : ℂ) ^ (b i.castSucc - 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show v i.castSucc = (1 + y) * u i by simp [v, Fin.snoc_castSucc], ofReal_mul, h1yc_eq,
        ofReal_mul_cpow h1y.le]
      simp [b]
    rw [hprod, prod_cpow_of_ne_zero h1yc]; ring
  have hpow1y : ((1 + (y : ℂ)) ^ n) * (1 + (y : ℂ)) ^ (∑ i : Fin n, (a i.castSucc.castSucc - 1)) /
      (1 + (y : ℂ)) ^ (∑ j : Fin (n + 2), a j) =
      ((1 + (y : ℂ)) ^ (a (Fin.last n).castSucc + a (Fin.last (n + 1))))⁻¹ := by
    rw [← cpow_natCast, ← cpow_add _ _ h1yc, div_eq_mul_inv, ← cpow_neg, ← cpow_add _ _ h1yc,
      ← cpow_neg]
    congr 1; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; ring
  simp only [simplexBetaIntegrand, hnum, hden_pow]
  rw [show (1 + (y : ℂ)) ^ n *
      (((y : ℂ) ^ (a (Fin.last n).castSucc - 1) *
          (1 + (y : ℂ)) ^ (∑ i : Fin n, (a i.castSucc.castSucc - 1)) *
          (∏ i : Fin n, (u i : ℂ) ^ (b i.castSucc - 1))) /
        ((1 + (y : ℂ)) ^ (∑ j : Fin (n + 2), a j) *
          (1 + ∑ i : Fin n, (u i : ℂ)) ^ (∑ j : Fin (n + 1), b j))) =
      ((y : ℂ) ^ (a (Fin.last n).castSucc - 1) *
        ((1 + (y : ℂ)) ^ n * (1 + (y : ℂ)) ^ (∑ i : Fin n, (a i.castSucc.castSucc - 1)) /
          (1 + (y : ℂ)) ^ (∑ j : Fin (n + 2), a j))) *
        ((∏ i : Fin n, (u i : ℂ) ^ (b i.castSucc - 1)) /
          (1 + ∑ i : Fin n, (u i : ℂ)) ^ (∑ j : Fin (n + 1), b j)) by ring, hpow1y]
  ring

/-- Positivity of real parts for the collapsed parameter tuple `Fin.snoc`. -/
private lemma re_pos_snoc_add {n : ℕ} {a : Fin (n + 2) → ℂ} (ha : ∀ j, 0 < (a j).re) :
    ∀ j : Fin (n + 1),
      0 < (Fin.snoc (α := fun _ ↦ ℂ) (fun i : Fin n ↦ a i.castSucc.castSucc)
        (a (Fin.last n).castSucc + a (Fin.last (n + 1))) j).re :=
  Fin.lastCases (by simpa using add_pos (ha _) (ha _)) fun i ↦ by simpa using ha _

/-- The multivariate simplex Beta integrand is integrable on $(0, \infty)^n$ whenever every
parameter has positive real part. -/
theorem integrableOn_simplexBetaIntegrand {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) :
    IntegrableOn (simplexBetaIntegrand a) (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  induction n with
  | zero => exact (Integrable.of_finite).integrableOn
  | succ n ih =>
      let S (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioi (0 : ℝ)
      have hS_meas : ∀ m, MeasurableSet (S m) := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      let b : Fin (n + 1) → ℂ := Fin.snoc (fun i : Fin n ↦ a i.castSucc.castSucc)
        (a (Fin.last n).castSucc + a (Fin.last (n + 1)))
      have hbn : IntegrableOn (simplexBetaIntegrand b) (S n) := ih (re_pos_snoc_add ha)
      let g : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (a (Fin.last n).castSucc - 1) /
        (1 + (y : ℂ)) ^ (a (Fin.last n).castSucc + a (Fin.last (n + 1)))
      have hg : IntegrableOn g (Ioi 0) :=
        integrableOn_Ioi_cpow_div_one_add_cpow (ha _) (ha _)
      have hfac (y : ℝ) (hy : 0 < y) {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
          simplexBetaIntegrand a (e.symm (y, (1 + y) • u)) =
            (((1 + (y : ℂ)) ^ n)⁻¹ * g y) * simplexBetaIntegrand b u := by
        have h1y_ne : (1 + (y : ℂ)) ^ n ≠ 0 := by
          rw [show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; rfl]
          exact pow_ne_zero n (ofReal_ne_zero.mpr (by linarith : 0 < 1 + y).ne')
        simpa only [mul_assoc, b, g] using
          (eq_inv_mul_iff_mul_eq₀ h1y_ne).mpr (simplexBetaIntegrand_insertNth_last_smul a hy hu)
      change IntegrableOn (simplexBetaIntegrand a) (S (n + 1))
      dsimp only [S]
      rw [← preimage_piFinSuccAbove_last_pi (Ioi (0 : ℝ)),
        show simplexBetaIntegrand a = (fun p ↦ simplexBetaIntegrand a (e.symm p)) ∘ e from
          funext fun t ↦ by simp, he.integrableOn_comp_preimage e.measurableEmbedding]
      change Integrable (fun p : ℝ × (Fin n → ℝ) ↦ simplexBetaIntegrand a (e.symm p))
        (volume.restrict (Ioi 0 ×ˢ S n))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integrable_prod_iff (f := fun p : ℝ × (Fin n → ℝ) ↦ simplexBetaIntegrand a (e.symm p))
          ((measurable_simplexBetaIntegrand a).comp e.symm.measurable).aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
        have h1y : 0 < 1 + y := by linarith
        change IntegrableOn (fun u ↦ simplexBetaIntegrand a (e.symm (y, u))) (S n)
        have hsm : (1 + y) • S n = S n := smul_posOrthant h1y
        rw [← hsm, ← integrableOn_comp_smul_iff _ (hS_meas n) h1y.ne']
        exact IntegrableOn.congr_fun (hbn.const_mul _)
          (fun u hu ↦ (hfac y hy fun i ↦ hu i (mem_univ i)).symm) (hS_meas n)
      · refine IntegrableOn.congr_fun
          (hg.norm.mul_const (∫ u in S n, ‖simplexBetaIntegrand b u‖))
          (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
        have h1y : 0 < 1 + y := by linarith
        have hsc := Measure.setIntegral_comp_smul_of_pos volume
          (fun u ↦ ‖simplexBetaIntegrand a (e.symm (y, u))‖) (S n) h1y
        have hsm : (1 + y) • S n = S n := smul_posOrthant h1y
        rw [hsm, Module.finrank_fin_fun, smul_eq_mul,
          eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n h1y.ne')] at hsc
        rw [← hsc, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun (hS_meas n) fun u hu ↦ ?_
        rw [hfac y hy fun i ↦ hu i (mem_univ i), norm_mul, norm_mul, norm_inv, norm_pow,
          show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; rfl, norm_real,
          Real.norm_eq_abs, abs_of_nonneg h1y.le, mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero n h1y.ne'), one_mul]

/-- **Gamma-quotient evaluation of the multivariate simplex Beta integral**: for
$a : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$ with $\mathrm{Re}(a_j) > 0$ for all $j$,
$$
  \int_{(0, \infty)^n}
    \frac{\prod_{i=0}^{n-1} t_i^{a_i - 1}}{\left(1 + \sum_{i=0}^{n-1} t_i\right)^{\sum_j a_j}}
    \,\mathrm{d}t
  = \frac{\prod_{j=0}^{n} \Gamma(a_j)}{\Gamma\!\left(\sum_{j=0}^{n} a_j\right)}.
$$ -/
theorem simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum {n : ℕ} {a : Fin (n + 1) → ℂ}
    (ha : ∀ j, 0 < (a j).re) :
    simplexBetaIntegral a = (∏ j : Fin (n + 1), Gamma (a j)) / Gamma (∑ j : Fin (n + 1), a j) := by
  induction n with
  | zero => simp [simplexBetaIntegral_zero, div_self (Gamma_ne_zero_of_re_pos (ha 0))]
  | succ n ih =>
      let S (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Ioi (0 : ℝ)
      have hS_meas : ∀ m, MeasurableSet (S m) := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      let b : Fin (n + 1) → ℂ := Fin.snoc (fun i : Fin n ↦ a i.castSucc.castSucc)
        (a (Fin.last n).castSucc + a (Fin.last (n + 1)))
      let g : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (a (Fin.last n).castSucc - 1) /
        (1 + (y : ℂ)) ^ (a (Fin.last n).castSucc + a (Fin.last (n + 1)))
      have hsplit : simplexBetaIntegral a =
          ∫ y in Ioi (0 : ℝ), ∫ u in S n, simplexBetaIntegrand a (e.symm (y, u)) := by
        rw [simplexBetaIntegral_def]
        exact setIntegral_piFinSuccAbove (Fin.last n) (hS_meas (n + 1))
          (preimage_piFinSuccAbove_last_pi (Ioi (0 : ℝ))) (integrableOn_simplexBetaIntegrand ha)
      have hinner : ∀ y ∈ Ioi (0 : ℝ),
          ∫ u in S n, simplexBetaIntegrand a (e.symm (y, u)) = g y * simplexBetaIntegral b :=
        fun y (hy : 0 < y) ↦ by
          have h1y : 0 < 1 + y := by linarith
          have hsc := Measure.setIntegral_comp_smul_of_pos volume
            (fun u : Fin n → ℝ ↦ simplexBetaIntegrand a (e.symm (y, u))) (S n) h1y
          have hsm : (1 + y) • S n = S n := smul_posOrthant h1y
          rw [hsm, Module.finrank_fin_fun] at hsc
          have hmul_int : (((1 + y) ^ n : ℝ) •
                ∫ u in S n, simplexBetaIntegrand a (e.symm (y, (1 + y) • u))) =
              ∫ u in S n, g y * simplexBetaIntegrand b u := by
            rw [real_smul, ← integral_const_mul]; push_cast
            refine setIntegral_congr_fun (hS_meas n) fun u hu ↦ ?_
            simpa only [b, g] using
              simplexBetaIntegrand_insertNth_last_smul a hy fun i ↦ hu i (mem_univ i)
          rw [hsc, smul_smul, mul_inv_cancel₀ (pow_ne_zero n h1y.ne'), one_smul] at hmul_int
          rw [hmul_int, integral_const_mul, simplexBetaIntegral_def]
      rw [hsplit, setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
        integral_Ioi_cpow_div_one_add_cpow (ha _) (ha _), ih (re_pos_snoc_add ha), sum_snoc_add]
      have hΓ_ab : Gamma (a (Fin.last n).castSucc + a (Fin.last (n + 1))) ≠ 0 :=
        Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos (ha _) (ha _))
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp; field_simp [hΓ_ab]

end Complex

namespace Real

/-- The real multivariate simplex Beta integrand is integrable on $(0, \infty)^n$ whenever every
parameter is positive. -/
theorem integrableOn_simplexBetaIntegrand {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ j, 0 < a j) :
    IntegrableOn (simplexBetaIntegrand a) (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  have hc := Complex.integrableOn_simplexBetaIntegrand (a := fun j ↦ (a j : ℂ)) (by simpa using ha)
  refine (Complex.reCLM.integrable_comp hc).congr ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with t ht
  simp [Complex.simplexBetaIntegrand_ofReal a fun i ↦ (ht i (mem_univ i)).le]

/-- **Gamma-quotient evaluation of the real multivariate simplex Beta integral**: for
$a : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ with $a_j > 0$ for all $j$,
$$
  \int_{(0, \infty)^n}
    \frac{\prod_{i=0}^{n-1} t_i^{a_i - 1}}{\left(1 + \sum_{i=0}^{n-1} t_i\right)^{\sum_j a_j}}
    \,\mathrm{d}t
  = \frac{\prod_{j=0}^{n} \Gamma(a_j)}{\Gamma\!\left(\sum_{j=0}^{n} a_j\right)}.
$$ -/
theorem simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ j, 0 < a j) :
    simplexBetaIntegral a = (∏ j : Fin (n + 1), Gamma (a j)) / Gamma (∑ j : Fin (n + 1), a j) := by
  have h := Complex.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum (a := fun j ↦ (a j : ℂ))
    (by simpa using ha)
  rw [← Complex.simplexBetaIntegral_ofReal] at h
  have hre := congrArg Complex.re h
  simpa [Complex.Gamma_ofReal, ← Complex.ofReal_prod, ← Complex.ofReal_sum,
    ← Complex.ofReal_div] using hre

end Real
