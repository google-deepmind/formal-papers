module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.Series
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Formal Borel Transform, Borel–Laplace Integral, and Resummation

This module develops the formal Borel transform (`borelTransform`), the Borel–Laplace integral
(`borelLaplaceSum`), disk summability and exponential Laplace integrability bounds, the
Borel–Laplace resummation theorem for Gevrey-$1$ formal series in real Banach spaces, and the
concrete resummation witness for Euler's divergent alternating factorial series $c_k = (-1)^k k!$.

## Main declarations

- `Asymptotics.borelTransform`, `Asymptotics.borelTransform_def`,
  `Asymptotics.borelTransform_apply`, `Asymptotics.borelTransform_zero_right`: formal Borel
  transform $\mathcal{B}c(\xi) = \sum_{k=0}^\infty \frac{\xi^k}{k!} c_k$.
- `Asymptotics.borelLaplaceSum`, `Asymptotics.borelLaplaceSum_def`,
  `Asymptotics.borelLaplaceSum_apply`: Borel–Laplace integral
  $(\mathcal{L}B)(x) = x^{-1} \int_0^\infty e^{-\xi / x} B(\xi)\,d\xi$.
- `Asymptotics.summable_norm_borelTransform_of_bound`,
  `Asymptotics.summable_borelTransform_of_bound`, `Asymptotics.norm_borelTransform_le_of_bound`,
  `Asymptotics.integrableOn_exp_neg_div_smul_of_exp_bound`: disk convergence and exponential
  Laplace integrability bounds.
- `Asymptotics.hasGevreyExpansionOn_borelLaplaceSum`,
  `Asymptotics.hasAllOrdersPoincareExpansion_borelLaplaceSum`,
  `Asymptotics.borelTransform_eulerSeries`,
  `Asymptotics.hasGevreyExpansionOn_borelLaplaceSum_inv_one_add`: Borel–Laplace resummation
  theorem and Euler's alternating factorial series witness.

## References

* Inês Aniceto, Job Feldbrugge, Christopher J. Howls, *Which Saddles Contribute? The South-East
  Rule for Multidimensional Integrals*, arXiv:2606.28271 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Formal Borel Transform, Borel–Laplace Integral, and Resummation -/

section BorelDefsAndBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *formal Borel transform* $\mathcal{B}c(\xi) = \sum_{k=0}^\infty \frac{\xi^k}{k!} c_k$ of a
coefficient sequence $c : \mathbb{N} \to E$. -/
noncomputable def borelTransform (c : ℕ → E) (ξ : ℝ) : E :=
  ∑' k : ℕ, (ξ ^ k / (k.factorial : ℝ)) • c k

/-- Definitional unfolding of `borelTransform` as a function of $(c, \xi)$. -/
lemma borelTransform_def :
    borelTransform (E := E) = fun c ξ ↦ ∑' k : ℕ, (ξ ^ k / (k.factorial : ℝ)) • c k := rfl

/-- Evaluation formula for the formal Borel transform `borelTransform c ξ`. -/
@[simp, grind =]
lemma borelTransform_apply (c : ℕ → E) (ξ : ℝ) :
    borelTransform c ξ = ∑' k : ℕ, (ξ ^ k / (k.factorial : ℝ)) • c k := rfl

/-- At $\xi = 0$, the Borel transform evaluates to $c_0$. -/
lemma borelTransform_zero_right (c : ℕ → E) : borelTransform c 0 = c 0 := by
  rw [borelTransform_apply, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp

/-- The *Borel–Laplace integral* $(\mathcal{L}B)(x) = x^{-1} \int_0^\infty e^{-\xi / x} B(\xi)\,
d\xi$ on $(0, \infty)$. -/
noncomputable def borelLaplaceSum (B : ℝ → E) (x : ℝ) : E :=
  x⁻¹ • ∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ / x) • B ξ

/-- Definitional unfolding of `borelLaplaceSum` as a function of $(B, x)$. -/
lemma borelLaplaceSum_def :
    borelLaplaceSum (E := E) = fun B x ↦ x⁻¹ • ∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ / x) • B ξ := rfl

/-- Evaluation formula for the Borel–Laplace integral `borelLaplaceSum B x`. -/
@[simp, grind =]
lemma borelLaplaceSum_apply (B : ℝ → E) (x : ℝ) :
    borelLaplaceSum B x = x⁻¹ • ∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ / x) • B ξ := rfl

private lemma norm_borelTransform_term_le {c : ℕ → E} {C A : ℝ}
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (ξ : ℝ) (k : ℕ) :
    ‖(ξ ^ k / (k.factorial : ℝ)) • c k‖ ≤ C * (A * |ξ|) ^ k := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (hc k) (by positivity)).trans_eq
    (by rw [mul_pow]; field_simp [hfac])

/-- Absolute summability of the formal Borel series $\sum_{k=0}^\infty \|\frac{\xi^k}{k!} c_k\|$
on the disk $|\xi| < A^{-1}$ whenever $\|c_k\| \le C A^k k!$ ($A > 0$). -/
theorem summable_norm_borelTransform_of_bound {c : ℕ → E} {C A ξ : ℝ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hξ : |ξ| < A⁻¹) :
    Summable (fun k : ℕ ↦ ‖(ξ ^ k / (k.factorial : ℝ)) • c k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_borelTransform_term_le hc ξ)
    ((summable_geometric_of_lt_one (mul_nonneg hA.le (abs_nonneg ξ))
      ((mul_lt_mul_of_pos_left hξ hA).trans_eq (mul_inv_cancel₀ hA.ne'))).mul_left C)

/-- Norm bound $\|\mathcal{B}c(\xi)\| \le C / (1 - A |\xi|)$ on the disk $|\xi| < A^{-1}$ whenever
$\|c_k\| \le C A^k k!$ ($A > 0$). -/
theorem norm_borelTransform_le_of_bound {c : ℕ → E} {C A ξ : ℝ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hξ : |ξ| < A⁻¹) :
    ‖borelTransform c ξ‖ ≤ C / (1 - A * |ξ|) := by
  have hAξ0 : 0 ≤ A * |ξ| := mul_nonneg hA.le (abs_nonneg ξ)
  have hAξ1 : A * |ξ| < 1 := (mul_lt_mul_of_pos_left hξ hA).trans_eq (mul_inv_cancel₀ hA.ne')
  have hgeom : Summable (fun k : ℕ ↦ C * (A * |ξ|) ^ k) :=
    (summable_geometric_of_lt_one hAξ0 hAξ1).mul_left C
  have hns := summable_norm_borelTransform_of_bound hA hc hξ
  rw [borelTransform_apply]
  exact ((norm_tsum_le_tsum_norm hns).trans
    (hns.tsum_le_tsum (norm_borelTransform_term_le hc ξ) hgeom)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hAξ0 hAξ1, div_eq_mul_inv])

private lemma half_inv_le_inv_sub {σ x : ℝ} (hσ : 0 ≤ σ) (hx : x ∈ Ioo 0 (2 * σ + 1)⁻¹) :
    (2 * x)⁻¹ ≤ x⁻¹ - σ := by
  have hx0 : 0 < x := hx.1
  have h2σ1 : 0 < 2 * σ + 1 := by linarith
  have hx_mul : (2 * σ + 1) * x < 1 :=
    (mul_lt_mul_of_pos_left hx.2 h2σ1).trans_eq (mul_inv_cancel₀ h2σ1.ne')
  have h2x : 0 < 2 * x := by positivity
  rw [← mul_le_mul_iff_left₀ h2x]
  have h1 : (2 * x)⁻¹ * (2 * x) = 1 := inv_mul_cancel₀ h2x.ne'
  have h2 : (x⁻¹ - σ) * (2 * x) = 2 - 2 * σ * x := by
    rw [sub_mul, show x⁻¹ * (2 * x) = 2 by field_simp [hx0.ne']]; ring
  linarith

/-- Exponential Laplace integrability: if $B : \mathbb{R} \to E$ is strongly measurable on
$(0, \infty)$ with $\|B(\xi)\| \le M e^{\sigma \xi}$ ($\sigma \ge 0$), then $\xi \mapsto
e^{-\xi / x} B(\xi)$ is Bochner integrable on $(0, \infty)$ for all $x \in (0, (2\sigma + 1)^{-1})$.
-/
theorem integrableOn_exp_neg_div_smul_of_exp_bound {B : ℝ → E} {M σ x : ℝ} (hσ : 0 ≤ σ)
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Ioi 0)))
    (hB_exp : ∀ ξ > 0, ‖B ξ‖ ≤ M * Real.exp (σ * ξ)) (hx : x ∈ Ioo 0 (2 * σ + 1)⁻¹) :
    IntegrableOn (fun ξ ↦ Real.exp (-ξ / x) • B ξ) (Ioi 0) volume := by
  have hx0 : 0 < x := hx.1
  have hrate : -(x⁻¹ - σ) ≤ -(2 * x)⁻¹ := neg_le_neg (half_inv_le_inv_sub hσ hx)
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg (B 1)).trans (hB_exp 1 zero_lt_one)) (Real.exp_pos _)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (by positivity : 0 < (2 * x)⁻¹)) 0).const_mul
    M).mono' ((Measurable.aestronglyMeasurable (by fun_prop)).smul hB_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ((mul_le_mul_of_nonneg_left (hB_exp ξ hξ) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hξ.le)) hM0)

end BorelDefsAndBounds

section BorelLaplaceResummation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If $\|c_k\| \le C A^k k!$ with $A > 0$, then the formal Borel series $\sum_{k=0}^\infty
\frac{\xi^k}{k!} c_k$ in a Banach space $E$ is summable for every $|\xi| < A^{-1}$. -/
theorem summable_borelTransform_of_bound {c : ℕ → E} {C A ξ : ℝ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hξ : |ξ| < A⁻¹) :
    Summable (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • c k) :=
  (summable_norm_borelTransform_of_bound hA hc hξ).of_norm

private lemma exp_neg_div_le_factorial_mul_pow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (N : ℕ) :
    Real.exp (-a / x) ≤ (a⁻¹) ^ N * (N.factorial : ℝ) * x ^ N := by
  have hy : 0 < a / x := div_pos ha hx
  calc Real.exp (-a / x) = (Real.exp (a / x))⁻¹ := by rw [neg_div, Real.exp_neg]
    _ ≤ ((a / x) ^ N / (N.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (a / x) hy.le N)
    _ = (a⁻¹) ^ N * (N.factorial : ℝ) * x ^ N := by
        rw [inv_div, div_pow, div_eq_mul_inv, inv_div, div_eq_mul_inv, inv_pow]; ring

private lemma integrableOn_and_integral_exp_neg_div_pow_div_factorial {x : ℝ} (hx : 0 < x)
    (k : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) (Ioi 0) ∧
      (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) = x ^ (k + 1) := by
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < x⁻¹ := inv_pos.mpr hx
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hcongr : EqOn (fun ξ : ℝ ↦ (ξ ^ ((k : ℝ) + 1 - 1) * Real.exp (-(x⁻¹ * ξ))) /
        (k.factorial : ℝ))
      (fun ξ : ℝ ↦ Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) (Ioi 0) := fun ξ _ ↦ by
    dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, show -(x⁻¹ * ξ) = -ξ / x by ring]
    ring
  refine ⟨IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr).div_const (k.factorial : ℝ))
    hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, inv_inv, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, mul_div_cancel_right₀ _ hfac]

private lemma borelLaplace_low_bound {c : ℕ → E} {B : ℝ → E} {C A R x : ℝ} (hC0 : 0 ≤ C)
    (hA : 0 < A) (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hR0 : 0 < R)
    (hRA : R ≤ A⁻¹) (hB_eq : ∀ ξ ∈ Ioo 0 R, B ξ = borelTransform c ξ) (hx0 : 0 < x) (N : ℕ)
    (hintBS : IntegrableOn
      (fun ξ ↦ Real.exp (-ξ / x) • (B ξ - ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k))
      (Ioc 0 (R / 2))) :
    ‖x⁻¹ • ∫ ξ in Ioc 0 (R / 2),
        Real.exp (-ξ / x) • (B ξ - ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k)‖ ≤
      2 * C * (4 / (R / 2)) ^ N * (N.factorial : ℝ) * x ^ N := by
  let r := R / 2
  have hr : 0 < r := half_pos hR0
  have hAr : A * r ≤ 1 / 2 := by
    calc A * (R / 2) ≤ (A * A⁻¹) / 2 := by linarith [mul_le_mul_of_nonneg_left hRA hA.le]
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hA.ne']
  have hpt : ∀ ξ ∈ Ioc 0 r,
      ‖Real.exp (-ξ / x) • (B ξ - ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k)‖ ≤
        (2 * C * A ^ N * (N.factorial : ℝ)) *
          (Real.exp (-ξ / x) * (ξ ^ N / (N.factorial : ℝ))) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    have hAξ_le : A * |ξ| ≤ 1 / 2 := by
      rw [abs_of_pos hξ0]; exact (mul_le_mul_of_nonneg_left hξ.2 hA.le).trans hAr
    have hAξ_lt : |ξ| < A⁻¹ := by
      rw [← mul_lt_mul_iff_right₀ hA, mul_inv_cancel₀ hA.ne']; linarith
    have hsumm := summable_borelTransform_of_bound hA hc hAξ_lt
    have hrem_eq : B ξ - ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k =
        ∑' m : ℕ, (ξ ^ (m + N) / ((m + N).factorial : ℝ)) • c (m + N) := by
      rw [hB_eq ξ ⟨hξ0, hξ.2.trans_lt (half_lt_self hR0)⟩, borelTransform_apply,
        ← hsumm.sum_add_tsum_nat_add N]; abel
    have hgeom : Summable (fun m : ℕ ↦ C * (A * |ξ|) ^ (m + N)) :=
      ((summable_geometric_of_lt_one (r := A * |ξ|) (by positivity) (by linarith)).mul_left
        (C * (A * |ξ|) ^ N)).congr fun m ↦ by rw [pow_add]; ring
    have hns : Summable (fun m : ℕ ↦
        ‖(ξ ^ (m + N) / ((m + N).factorial : ℝ)) • c (m + N)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ norm_borelTransform_term_le hc ξ (m + N)) hgeom
    have hrem_norm : ‖B ξ - ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k‖ ≤
        2 * C * A ^ N * ξ ^ N := by
      rw [hrem_eq]
      calc ‖∑' m : ℕ, (ξ ^ (m + N) / ((m + N).factorial : ℝ)) • c (m + N)‖
          ≤ ∑' m : ℕ, C * (A * |ξ|) ^ (m + N) := (norm_tsum_le_tsum_norm hns).trans
            (hns.tsum_le_tsum (fun m ↦ norm_borelTransform_term_le hc ξ (m + N)) hgeom)
        _ = C * (A * ξ) ^ N * (1 - A * ξ)⁻¹ := by
            have hrew : (fun m : ℕ ↦ C * (A * |ξ|) ^ (m + N)) =
                fun m : ℕ ↦ (C * (A * ξ) ^ N) * (A * ξ) ^ m := by
              ext m; rw [abs_of_pos hξ0, pow_add]; ring
            rw [hrew, tsum_mul_left,
              tsum_geometric_of_lt_one (by positivity) (by rw [← abs_of_pos hξ0]; linarith)]
        _ ≤ C * (A * ξ) ^ N * 2 := by
            have hsub : 1 / 2 ≤ 1 - A * ξ := by rw [← abs_of_pos hξ0]; linarith
            gcongr; exact (inv_anti₀ (by norm_num) hsub).trans_eq (by norm_num)
        _ = 2 * C * A ^ N * ξ ^ N := by rw [mul_pow]; ring
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left hrem_norm (Real.exp_pos _).le).trans_eq ?_
    have hfacN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    field_simp [hfacN]
  have hint_dom : IntegrableOn
      (fun ξ : ℝ ↦ (2 * C * A ^ N * (N.factorial : ℝ)) *
        (Real.exp (-ξ / x) * (ξ ^ N / (N.factorial : ℝ)))) (Ioi 0) :=
    (integrableOn_and_integral_exp_neg_div_pow_div_factorial hx0 N).1.const_mul _
  have hA_le : A ≤ 4 / r := (le_div_iff₀ hr).mpr (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
  calc x⁻¹ * ‖∫ ξ in Ioc 0 r,
          Real.exp (-ξ / x) • (B ξ - ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k)‖
      ≤ x⁻¹ * ∫ ξ in Ioi (0 : ℝ), (2 * C * A ^ N * (N.factorial : ℝ)) *
          (Real.exp (-ξ / x) * (ξ ^ N / (N.factorial : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (((norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hintBS.norm
            (IntegrableOn.mono_set hint_dom Ioc_subset_Ioi_self) measurableSet_Ioc hpt)).trans
          (setIntegral_mono_set hint_dom ?_ (Eventually.of_forall Ioc_subset_Ioi_self)))
          (inv_nonneg.mpr hx0.le)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ) using by positivity
    _ = 2 * C * A ^ N * (N.factorial : ℝ) * x ^ N := by
        rw [integral_const_mul,
          (integrableOn_and_integral_exp_neg_div_pow_div_factorial hx0 N).2, pow_succ']
        field_simp [hx0.ne']
    _ ≤ 2 * C * (4 / r) ^ N * (N.factorial : ℝ) * x ^ N := by gcongr

private lemma borelLaplace_high_sum_bound {c : ℕ → E} {C A r x : ℝ} (hC0 : 0 ≤ C) (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hr : 0 < r) (hAr : A * r ≤ 1 / 2)
    (hx0 : 0 < x) (N : ℕ) :
    ‖x⁻¹ • ∫ ξ in Ioi r,
        Real.exp (-ξ / x) • ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k‖ ≤
      2 * C * (4 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
  have hint_term : ∀ k : ℕ,
      IntegrableOn (fun ξ : ℝ ↦ (Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k)
        (Ioi r) := fun k ↦
    IntegrableOn.mono_set
      ((integrableOn_and_integral_exp_neg_div_pow_div_factorial hx0 k).1.smul_const (c k))
      (Ioi_subset_Ioi hr.le)
  have hcongr : (∫ ξ in Ioi r,
        Real.exp (-ξ / x) • ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k) =
      ∑ k ∈ range N, (∫ ξ in Ioi r, Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k := by
    have h1 : (∫ ξ in Ioi r,
          Real.exp (-ξ / x) • ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k) =
        ∫ ξ in Ioi r,
          ∑ k ∈ range N, (Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
        (smul_sum).trans (sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm)
    rw [h1, integral_finsetSum _ (fun k _ ↦ hint_term k)]
    exact sum_congr rfl fun k _ ↦ integral_smul_const _ _
  have hterm_bound : ∀ k ∈ range N,
      x⁻¹ * ‖(∫ ξ in Ioi r, Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k‖ ≤
        2 * C * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    have hint_2x := integrableOn_and_integral_exp_neg_div_pow_div_factorial
      (mul_pos zero_lt_two hx0) k
    have hint_dom : IntegrableOn
        (fun ξ : ℝ ↦ Real.exp (-r / (2 * x)) *
          (Real.exp (-ξ / (2 * x)) * (ξ ^ k / (k.factorial : ℝ)))) (Ioi 0) :=
      hint_2x.1.const_mul _
    have hint_sub : IntegrableOn
        (fun ξ : ℝ ↦ Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) (Ioi r) :=
      IntegrableOn.mono_set (integrableOn_and_integral_exp_neg_div_pow_div_factorial hx0 k).1
        (Ioi_subset_Ioi hr.le)
    have hint_nonneg : 0 ≤ ∫ ξ in Ioi r, Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ)) :=
      setIntegral_nonneg measurableSet_Ioi fun ξ (hξ : r < ξ) ↦ by
        have := hr.trans hξ; positivity
    have hint_le : (∫ ξ in Ioi r, Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) ≤
        Real.exp (-r / (2 * x)) * (2 * x) ^ (k + 1) := by
      refine ((setIntegral_mono_on hint_sub
        (IntegrableOn.mono_set hint_dom (Ioi_subset_Ioi hr.le)) measurableSet_Ioi
        fun ξ (hξ : r < ξ) ↦ ?_).trans
        (setIntegral_mono_set hint_dom ?_ (Eventually.of_forall (Ioi_subset_Ioi hr.le)))).trans_eq
        (by rw [integral_const_mul, hint_2x.2])
      · have hξ0 : 0 < ξ := hr.trans hξ
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        have hdiv : -ξ / x = -ξ / (2 * x) + -ξ / (2 * x) := by ring
        have hrξ : -ξ / (2 * x) ≤ -r / (2 * x) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hξ.le (by positivity)
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ) using by positivity
    have hexp_Nk : Real.exp (-r / (2 * x)) ≤
        (2 / r) ^ (N - k) * ((N - k).factorial : ℝ) * x ^ (N - k) := by
      rw [show -r / (2 * x) = -(r / 2) / x by ring]
      simpa [show (r / 2)⁻¹ = 2 / r by ring] using
        exp_neg_div_le_factorial_mul_pow (half_pos hr) hx0 (N - k)
    have hfac_prod : (k.factorial : ℝ) * ((N - k).factorial : ℝ) ≤ (N.factorial : ℝ) := by
      have hnat : k.factorial * (N - k).factorial ≤ (k + (N - k)).factorial := by
        rw [← Nat.add_choose_mul_factorial_mul_factorial k (N - k), mul_assoc]
        exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left (N - k) k))
      rw [Nat.add_sub_of_le hklt.le] at hnat
      exact_mod_cast hnat
    have hAr_pow : (A * r) ^ k ≤ 1 := pow_le_one₀ (by positivity) (hAr.trans (by norm_num))
    have hpow_2r : (2 / r) ^ (N - k) * (2 : ℝ) ^ k * A ^ k = (A * r) ^ k * (2 / r) ^ N := by
      have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
      have hrNk : r ^ (N - k) ≠ 0 := pow_ne_zero (N - k) hr.ne'
      conv_rhs => rw [← Nat.sub_add_cancel hklt.le, pow_add]
      rw [div_pow, div_pow, mul_pow]; field_simp [hrk, hrNk]
    have hpow_x : x ^ (N - k) * x ^ k = x ^ N := by rw [← pow_add, Nat.sub_add_cancel hklt.le]
    rw [norm_smul, Real.norm_of_nonneg hint_nonneg]
    calc x⁻¹ * ((∫ ξ in Ioi r, Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) * ‖c k‖)
        ≤ 2 * C * Real.exp (-r / (2 * x)) * (2 : ℝ) ^ k * A ^ k *
            (k.factorial : ℝ) * x ^ k :=
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hint_le (hc k) (norm_nonneg _) (by positivity))
            (inv_nonneg.mpr hx0.le)).trans_eq (by rw [pow_succ', mul_pow]; field_simp [hx0.ne'])
      _ ≤ 2 * C * ((2 / r) ^ (N - k) * ((N - k).factorial : ℝ) * x ^ (N - k)) *
            (2 : ℝ) ^ k * A ^ k * (k.factorial : ℝ) * x ^ k := by gcongr
      _ = 2 * C * (A * r) ^ k * (2 / r) ^ N *
            ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) * x ^ N := by
          calc 2 * C * ((2 / r) ^ (N - k) * ((N - k).factorial : ℝ) * x ^ (N - k)) *
                  (2 : ℝ) ^ k * A ^ k * (k.factorial : ℝ) * x ^ k
              = 2 * C * ((2 / r) ^ (N - k) * (2 : ℝ) ^ k * A ^ k) *
                  ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) *
                  (x ^ (N - k) * x ^ k) := by ring
            _ = 2 * C * (A * r) ^ k * (2 / r) ^ N *
                  ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) * x ^ N := by
                rw [hpow_2r, hpow_x]; ring
      _ ≤ 2 * C * 1 * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N := by gcongr
      _ = 2 * C * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N := by ring
  rw [hcongr, smul_sum]
  have hN2 : (N + 1 : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N))
  calc ‖∑ k ∈ range N,
          x⁻¹ • ((∫ ξ in Ioi r, Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k)‖
      ≤ ∑ _k ∈ range N, 2 * C * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
        exact hterm_bound k hk
    _ = (N : ℝ) * (2 * C * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N) := by simp
    _ ≤ (2 : ℝ) ^ N * (2 * C * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N) :=
        mul_le_mul_of_nonneg_right
          ((by linarith : (N : ℝ) ≤ N + 1).trans hN2) (by positivity)
    _ = 2 * C * (4 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
        have h4 : (2 : ℝ) ^ N * (2 / r) ^ N = (4 / r) ^ N := by rw [← mul_pow]; congr 1; ring
        linear_combination 2 * C * (N.factorial : ℝ) * x ^ N * h4

/-- **Borel–Laplace resummation theorem**: let $E$ be a Banach space, let $\|c_k\| \le C A^k k!$
($A > 0$), and let $B : \mathbb{R} \to E$ be strongly measurable on $(0, \infty)$, agree with
`borelTransform c` on $(0, R)$ ($0 < R \le A^{-1}$), and satisfy $\|B(\xi)\| \le M e^{\sigma \xi}$
on $(0, \infty)$ ($\sigma \ge 0$). Then `borelLaplaceSum B` admits a Gevrey-$1$ asymptotic expansion
with coefficients $c$ on $(0, (2\sigma + 1)^{-1})$. -/
theorem hasGevreyExpansionOn_borelLaplaceSum {c : ℕ → E} {B : ℝ → E} {C A R M σ : ℝ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hR0 : 0 < R) (hRA : R ≤ A⁻¹)
    (hσ : 0 ≤ σ) (hB_meas : AEStronglyMeasurable B (volume.restrict (Ioi 0)))
    (hB_eq : ∀ ξ ∈ Ioo 0 R, B ξ = borelTransform c ξ)
    (hB_exp : ∀ ξ > 0, ‖B ξ‖ ≤ M * Real.exp (σ * ξ)) :
    HasGevreyExpansionOn 1 (Ioo 0 (2 * σ + 1)⁻¹) (borelLaplaceSum B) c := by
  have hC0 : 0 ≤ C := by have h0 := hc 0; norm_num at h0; exact (norm_nonneg _).trans h0
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg (B 1)).trans (hB_exp 1 zero_lt_one)) (Real.exp_pos _)
  let r := R / 2
  have hr : 0 < r := half_pos hR0
  have hAr : A * r ≤ 1 / 2 := by
    calc A * (R / 2) ≤ (A * A⁻¹) / 2 := by linarith [mul_le_mul_of_nonneg_left hRA hA.le]
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hA.ne']
  rw [hasGevreyExpansionOn_iff]
  refine ⟨4 * C + 2 * M + 1, by positivity, 4 / r, by positivity, fun N x hx ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  let S : ℝ → E := fun ξ ↦ ∑ k ∈ range N, (ξ ^ k / (k.factorial : ℝ)) • c k
  have hintB : IntegrableOn (fun ξ ↦ Real.exp (-ξ / x) • B ξ) (Ioi 0) :=
    integrableOn_exp_neg_div_smul_of_exp_bound hσ hB_meas hB_exp hx
  have hint_term : ∀ k : ℕ,
      IntegrableOn (fun ξ : ℝ ↦ (Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k)
        (Ioi 0) := fun k ↦
    (integrableOn_and_integral_exp_neg_div_pow_div_factorial hx0 k).1.smul_const (c k)
  have hintS : IntegrableOn (fun ξ ↦ Real.exp (-ξ / x) • S ξ) (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum (range N) fun k _ ↦ hint_term k)
      (fun ξ _ ↦ by dsimp [S]; rw [smul_sum]; exact sum_congr rfl fun _ _ ↦ mul_smul _ _ _)
      measurableSet_Ioi
  have hS_int : x⁻¹ • (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ / x) • S ξ) =
      ∑ k ∈ range N, x ^ k • c k := by
    have h1 : (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ / x) • S ξ) =
        ∫ ξ in Ioi (0 : ℝ),
          ∑ k ∈ range N, (Real.exp (-ξ / x) * (ξ ^ k / (k.factorial : ℝ))) • c k :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        dsimp [S]; rw [smul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
    rw [h1, integral_finsetSum _ (fun k _ ↦ hint_term k), smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_const,
      (integrableOn_and_integral_exp_neg_div_pow_div_factorial hx0 k).2, smul_smul, pow_succ',
      inv_mul_cancel_left₀ hx0.ne']
  have hintBS : IntegrableOn (fun ξ ↦ Real.exp (-ξ / x) • (B ξ - S ξ)) (Ioi 0) :=
    IntegrableOn.congr_fun (hintB.sub hintS) (fun _ _ ↦ (smul_sub _ _ _).symm) measurableSet_Ioi
  have hsplit_diff : borelLaplaceSum B x - ∑ k ∈ range N, x ^ k • c k =
      x⁻¹ • (∫ ξ in Ioc 0 r, Real.exp (-ξ / x) • (B ξ - S ξ)) +
        x⁻¹ • (∫ ξ in Ioi r, Real.exp (-ξ / x) • B ξ) -
        x⁻¹ • (∫ ξ in Ioi r, Real.exp (-ξ / x) • S ξ) := by
    have hsub_eq : (fun ξ ↦ Real.exp (-ξ / x) • B ξ - Real.exp (-ξ / x) • S ξ) =
        fun ξ ↦ Real.exp (-ξ / x) • (B ξ - S ξ) := funext fun _ ↦ (smul_sub _ _ _).symm
    rw [borelLaplaceSum_apply, ← hS_int, ← smul_sub, ← integral_sub hintB hintS, hsub_eq,
      ← Ioc_union_Ioi_eq_Ioi hr.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (IntegrableOn.mono_set hintBS Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set hintBS (Ioi_subset_Ioi hr.le)),
      ← hsub_eq, integral_sub (IntegrableOn.mono_set hintB (Ioi_subset_Ioi hr.le))
        (IntegrableOn.mono_set hintS (Ioi_subset_Ioi hr.le)),
      smul_add, smul_sub, add_sub_assoc]
  have hI₁ : ‖x⁻¹ • ∫ ξ in Ioc 0 r, Real.exp (-ξ / x) • (B ξ - S ξ)‖ ≤
      2 * C * (4 / r) ^ N * (N.factorial : ℝ) * x ^ N :=
    borelLaplace_low_bound hC0 hA hc hR0 hRA hB_eq hx0 N
      (IntegrableOn.mono_set hintBS Ioc_subset_Ioi_self)
  have hI₂ : ‖x⁻¹ • ∫ ξ in Ioi r, Real.exp (-ξ / x) • B ξ‖ ≤
      2 * M * (4 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
    have hrate : -(x⁻¹ - σ) ≤ -(2 * x)⁻¹ := neg_le_neg (half_inv_le_inv_sub hσ hx)
    have hint_dom : IntegrableOn (fun ξ : ℝ ↦ M * Real.exp (-(2 * x)⁻¹ * ξ)) (Ioi r) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (by positivity)) r).const_mul M
    have hpt : ∀ ξ ∈ Ioi r, ‖Real.exp (-ξ / x) • B ξ‖ ≤ M * Real.exp (-(2 * x)⁻¹ * ξ) := by
      intro ξ (hξr : r < ξ)
      have hξ0 : 0 < ξ := hr.trans hξr
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ((mul_le_mul_of_nonneg_left (hB_exp ξ hξ0) (Real.exp_pos _).le).trans_eq
        (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hξ0.le)) hM0)
    have hexp_bound : Real.exp (-(2 * x)⁻¹ * r) ≤
        (2 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
      rw [show -(2 * x)⁻¹ * r = -(r / 2) / x by ring]
      simpa [show (r / 2)⁻¹ = 2 / r by ring] using
        exp_neg_div_le_factorial_mul_pow (half_pos hr) hx0 N
    have h2_le_4 : (2 / r) ^ N ≤ (4 / r) ^ N := by gcongr; norm_num
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    calc x⁻¹ * ‖∫ ξ in Ioi r, Real.exp (-ξ / x) • B ξ‖
        ≤ x⁻¹ * ∫ ξ in Ioi r, M * Real.exp (-(2 * x)⁻¹ * ξ) :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on (IntegrableOn.mono_set hintB (Ioi_subset_Ioi hr.le)).norm
              hint_dom measurableSet_Ioi hpt)) (inv_nonneg.mpr hx0.le)
      _ = 2 * M * Real.exp (-(2 * x)⁻¹ * r) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (by positivity)) r]
          field_simp [hx0.ne']
      _ ≤ 2 * M * (2 / r) ^ N * (N.factorial : ℝ) * x ^ N := by
          linarith [mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ 2 * M)]
      _ ≤ 2 * M * (4 / r) ^ N * (N.factorial : ℝ) * x ^ N := by gcongr
  have hI₃ := borelLaplace_high_sum_bound hC0 hA hc hr hAr hx0 N
  rw [hsplit_diff, Real.rpow_one, abs_of_pos hx0]
  have htri := (norm_sub_le
    (x⁻¹ • (∫ ξ in Ioc 0 r, Real.exp (-ξ / x) • (B ξ - S ξ)) +
      x⁻¹ • (∫ ξ in Ioi r, Real.exp (-ξ / x) • B ξ))
    (x⁻¹ • (∫ ξ in Ioi r, Real.exp (-ξ / x) • S ξ))).trans
    ((add_le_add (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add hI₁ hI₂) hI₃))
  have hpos : 0 ≤ (4 / r) ^ N * (N.factorial : ℝ) * x ^ N := by positivity
  nlinarith

/-- Under the hypotheses of the Borel–Laplace resummation theorem, `borelLaplaceSum B` admits an
all-orders Poincaré asymptotic expansion with coefficients $c$ along $\mathcal{N}_{>0}(0)$. -/
theorem hasAllOrdersPoincareExpansion_borelLaplaceSum {c : ℕ → E} {B : ℝ → E} {C A R M σ : ℝ}
    (hA : 0 < A) (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ)) (hR0 : 0 < R)
    (hRA : R ≤ A⁻¹) (hσ : 0 ≤ σ) (hB_meas : AEStronglyMeasurable B (volume.restrict (Ioi 0)))
    (hB_eq : ∀ ξ ∈ Ioo 0 R, B ξ = borelTransform c ξ)
    (hB_exp : ∀ ξ > 0, ‖B ξ‖ ≤ M * Real.exp (σ * ξ)) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) (borelLaplaceSum B) c :=
  (hasGevreyExpansionOn_borelLaplaceSum hA hc hR0 hRA hσ hB_meas hB_eq
    hB_exp).hasAllOrdersPoincareExpansion_nhdsGT (inv_pos.mpr (by linarith))

/-- On the open unit interval $|\xi| < 1$, the Borel transform of Euler's alternating factorial
series $c_k = (-1)^k k!$ equals $(1 + \xi)^{-1}$. -/
theorem borelTransform_eulerSeries {ξ : ℝ} (hξ : |ξ| < 1) :
    borelTransform (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ)) ξ = (1 + ξ)⁻¹ := by
  rw [borelTransform_apply]
  have hterm : (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • ((-1 : ℝ) ^ k * (k.factorial : ℝ))) =
      fun k : ℕ ↦ (-ξ) ^ k := by
    ext k
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [smul_eq_mul]; field_simp [hfac]; rw [← mul_pow]; ring
  rw [hterm, tsum_geometric_of_norm_lt_one (by simpa using hξ)]
  ring_nf

/-- Concrete Borel–Laplace resummation of Euler's divergent alternating factorial series:
$\mathcal{L}(\xi \mapsto (1 + \xi)^{-1})$ admits a Gevrey-$1$ asymptotic expansion on $(0, 1)$ with
formal coefficients $c_k = (-1)^k k!$. -/
theorem hasGevreyExpansionOn_borelLaplaceSum_inv_one_add :
    HasGevreyExpansionOn 1 (Ioo 0 1) (borelLaplaceSum (fun ξ : ℝ ↦ (1 + ξ)⁻¹))
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ)) := by
  have hc : ∀ k : ℕ,
      ‖(-1 : ℝ) ^ k * (k.factorial : ℝ)‖ ≤ 1 * (1 : ℝ) ^ k * (k.factorial : ℝ) := fun _ ↦ by simp
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (1 + ξ)⁻¹) (volume.restrict (Ioi 0)) :=
    (measurable_const.add measurable_id).inv.aestronglyMeasurable
  have heq : ∀ ξ ∈ Ioo (0 : ℝ) 1,
      (1 + ξ)⁻¹ = borelTransform (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ)) ξ :=
    fun ξ hξ ↦ (borelTransform_eulerSeries (by rw [abs_of_pos hξ.1]; exact hξ.2)).symm
  have hexp : ∀ ξ > (0 : ℝ), ‖(1 + ξ)⁻¹‖ ≤ 1 * Real.exp (0 * ξ) := fun ξ hξ ↦ by
    rw [zero_mul, Real.exp_zero, mul_one, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  simpa using hasGevreyExpansionOn_borelLaplaceSum zero_lt_one hc zero_lt_one (by norm_num)
    le_rfl hmeas heq hexp

end BorelLaplaceResummation

end Asymptotics
