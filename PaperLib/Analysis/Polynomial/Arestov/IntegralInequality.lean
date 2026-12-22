module

public import PaperLib.Analysis.Polynomial.Arestov.CircleHardyNorm
public import PaperLib.Analysis.Polynomial.Arestov.DyadicApprox
public import PaperLib.Analysis.Polynomial.Arestov.MultiplierMahler
public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Arestov's Convex-Monotone Integral Inequality and $H^q(\mathbb{T})$ Contraction

This module proves Arestov's 1981 integral inequality for admissible degree-$n$ multiplier
operators $M_\gamma$ on $\mathbb{C}[X]$:

1. **Extended-real unit-circle integrals**: `MeasureTheory.erealCircleIntegral`.
2. **Arestov's general convex-monotone integral inequality**: for every convex nondecreasing
   function $\psi : \mathbb{R} \to \mathbb{R}$, admissible degree-$n$ multiplier $\gamma$, and
   polynomial $p$ of degree at most $n$:
   - `Polynomial.arestov_lintegral_sub_le` (`ℝ≥0∞` deficit form),
   - `Polynomial.arestov_erealCircleIntegral_le` (`EReal` unit-circle average form for all $p$),
   - `Polynomial.arestov_circleAverage_convex_log_le` (real Lebesgue interval integral form for
     $M_\gamma p \ne 0$).
3. **Arestov's $H^q(\mathbb{T})$ contraction for $0 \le q < \infty$**:
   `Polynomial.arestov_rpow_integral_le`, `Polynomial.circleLpNorm_multiplierOp_le`, and
   `Polynomial.circleHardyNorm_multiplierOp_le`.

## Main declarations

- `MeasureTheory.erealCircleIntegral`, `MeasureTheory.erealCircleIntegral_def`.
- `Polynomial.arestov_lintegral_sub_le`, `Polynomial.arestov_erealCircleIntegral_le`,
  `Polynomial.arestov_circleAverage_convex_log_le`, `Polynomial.arestov_rpow_integral_le`,
  `Polynomial.circleLpNorm_multiplierOp_le`, `Polynomial.circleHardyNorm_multiplierOp_le`.

## References

* Nisar. A. Rather, Suhail Gulzar, K. A. Thakur, *Zygmund-type inequalities for an operator
  preserving inequalities between polynomials*, arXiv:1304.0444 (2013) (source licensed under
  CC-PDDC).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real Topology ENNReal
open intervalIntegral

namespace MeasureTheory

/-- Extended-real unit-circle integral $\int_0^{2\pi} f(\theta)\,d\theta =
\int_0^{2\pi} f^+(\theta)\,d\theta - \int_0^{2\pi} f^-(\theta)\,d\theta$ for
$f : \mathbb{R} \to \mathrm{EReal}$. -/
def erealCircleIntegral (f : ℝ → EReal) : EReal :=
  (∫⁻ θ in Set.Ioc 0 (2 * π), (f θ).toENNReal : EReal) -
    (∫⁻ θ in Set.Ioc 0 (2 * π), (-f θ).toENNReal : EReal)

/-- Unfolding equation for `MeasureTheory.erealCircleIntegral`. -/
theorem erealCircleIntegral_def (f : ℝ → EReal) :
    erealCircleIntegral f =
      (∫⁻ θ in Set.Ioc 0 (2 * π), (f θ).toENNReal : EReal) -
        (∫⁻ θ in Set.Ioc 0 (2 * π), (-f θ).toENNReal : EReal) := rfl

end MeasureTheory

namespace Polynomial

open ConvexApprox
open MeasureTheory (erealLog erealLog_of_pos erealLog_of_nonpos erealLog_zero erealLog_mono
  erealCircleIntegral)

private lemma circleAverage_log_max_le {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    (hγ0 : ‖γ 0‖ = multiplierNormConst n γ) {p : ℂ[X]} (hdeg : p.natDegree ≤ n)
    {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z ↦ Real.log (max ‖(multiplierOp n γ p).eval z‖ r)) 0 1 ≤
      Real.circleAverage (fun z ↦ Real.log (max (multiplierNormConst n γ * ‖p.eval z‖) r)) 0 1 := by
  let M : ℝ := multiplierNormConst n γ
  by_cases hM : M = 0
  · have hγ_zero := eq_zero_of_isAdmissibleMultiplier_of_multiplierNormConst_eq_zero hadm hM
    have hmp0 : multiplierOp n γ p = 0 := by
      ext k
      by_cases hk : k ≤ n
      · simp [coeff_multiplierOp, hk, hγ_zero k hk]
      · simp [coeff_multiplierOp, hk]
    simp [M, hM, hmp0]
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hM_pos : 0 < M := lt_of_le_of_ne (multiplierNormConst_nonneg n γ) (Ne.symm hM)
  have hγ0_ne : γ 0 ≠ 0 := norm_ne_zero_iff.mp (hγ0 ▸ hM_pos.ne')
  let Q : ℂ[X] := multiplierOp n γ p
  have hQ_eq := intervalIntegrable_logMahlerMeasure_sub_C_mul_exp Q hr
  have hp_eq := intervalIntegrable_logMahlerMeasure_sub_C_mul_exp p (div_pos hr hM_pos)
  rw [hQ_eq.2]
  have h_logM_add :
      Real.circleAverage (fun z ↦ Real.log (max (M * ‖p.eval z‖) r)) 0 1 =
        Real.log M + Real.circleAverage (fun z ↦ Real.log (max ‖p.eval z‖ (r / M))) 0 1 := by
    have hcont2 : Continuous fun θ : ℝ ↦ Real.log (max ‖p.eval (circleMap 0 1 θ)‖ (r / M)) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ max ‖p.eval (circleMap 0 1 θ)‖ (r / M)).log fun θ ↦
        ne_of_gt (lt_of_lt_of_le (div_pos hr hM_pos) (le_max_right _ _))
    have heq_fn : (fun θ : ℝ ↦ Real.log (max (M * ‖p.eval (circleMap 0 1 θ)‖) r)) =
        fun θ : ℝ ↦ Real.log M + Real.log (max ‖p.eval (circleMap 0 1 θ)‖ (r / M)) := by
      ext θ
      have hpos_m : 0 < max ‖p.eval (circleMap 0 1 θ)‖ (r / M) :=
        lt_of_lt_of_le (div_pos hr hM_pos) (le_max_right _ _)
      rw [← Real.log_mul hM_pos.ne' hpos_m.ne', mul_max_of_nonneg _ _ hM_pos.le,
        mul_div_cancel₀ _ hM_pos.ne']
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul, heq_fn,
      intervalIntegral.integral_add intervalIntegrable_const
        (hcont2.intervalIntegrable 0 (2 * π))]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add]
    congr 1
    field_simp [hpi.ne']
  rw [h_logM_add, hp_eq.2]
  let g : ℝ → ℝ := fun β ↦
    (p - C (((r / M : ℝ) : ℂ) * Complex.exp (β * Complex.I))).logMahlerMeasure
  have hg_per : Function.Periodic g (2 * π) := by
    intro β
    dsimp only [g]
    congr 3
    have hexp2pi : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp2pi, mul_one]
  let θ₀ : ℝ := (γ 0).arg
  have hg_nat : ∀ (k : ℕ) (x : ℝ), g (x + (k : ℝ) * (2 * π)) = g x := fun k x ↦ by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have hshift : x + ((k : ℝ) + 1) * (2 * π) = (x + (k : ℝ) * (2 * π)) + 2 * π := by ring
      rw [hshift, hg_per, ih]
  have hg_per_z : ∀ (m : ℤ) (x : ℝ), g (x + (m : ℝ) * (2 * π)) = g x := fun m x ↦ by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · simpa using hg_nat k x
    · simpa [sub_eq_add_neg, neg_mul] using (hg_nat k (x - (k : ℝ) * (2 * π))).symm
  have h_rot : ∫ β in (0 : ℝ)..(2 * π), g β = ∫ α in (0 : ℝ)..(2 * π), g (α - θ₀) := by
    rw [intervalIntegral.integral_comp_sub_right g θ₀]
    simpa [zero_sub, ← neg_add_eq_sub] using (hg_per.intervalIntegral_add_eq (-θ₀) 0).symm
  rw [h_rot]
  have hg_sub_int : IntervalIntegrable (fun α ↦ g (α - θ₀)) MeasureTheory.volume 0 (2 * π) := by
    let k : ℤ := Int.floor (θ₀ / (2 * π))
    let φ : ℝ := θ₀ - (k : ℝ) * (2 * π)
    have hφ0 : 0 ≤ φ := by
      have hk := Int.floor_le (θ₀ / (2 * π))
      rw [le_div_iff₀ hpi] at hk
      linarith
    have hφ2pi : φ ≤ 2 * π := by
      have hk := (Int.lt_floor_add_one (θ₀ / (2 * π))).le
      rw [div_le_iff₀ hpi] at hk
      linarith
    have heq_g : (fun α : ℝ ↦ g (α - θ₀)) = fun α : ℝ ↦ g (α - φ) := by
      ext α
      have h1 := hg_per_z k (α - θ₀)
      rw [show α - θ₀ + (k : ℝ) * (2 * π) = α - φ by dsimp only [φ]; ring] at h1
      exact h1.symm
    rw [heq_g]
    have hg_neg : IntervalIntegrable g MeasureTheory.volume (-(2 * π)) 0 := by
      have hcomp : IntervalIntegrable (fun x : ℝ ↦ g (x - -(2 * π)))
          MeasureTheory.volume (-(2 * π)) 0 := by
        convert hp_eq.1.comp_sub_right (-(2 * π)) using 1 <;> ring
      have heq_shift : (fun x : ℝ ↦ g (x - -(2 * π))) = g := by
        ext x
        rw [sub_neg_eq_add, hg_per]
      rwa [heq_shift] at hcomp
    have hg_wide : IntervalIntegrable g MeasureTheory.volume (-(2 * π)) (2 * π) :=
      hg_neg.trans hp_eq.1
    have hsub_wide : IntervalIntegrable g MeasureTheory.volume (0 - φ) (2 * π - φ) :=
      hg_wide.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc_of_le (by linarith) (by linarith))
        (Set.mem_uIcc_of_le (by linarith) (by linarith)))
    simpa [sub_add_cancel] using hsub_wide.comp_sub_right φ
  have h_integrand : ∫ α in (0 : ℝ)..(2 * π),
      (Q - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure ≤
      ∫ α in (0 : ℝ)..(2 * π), (Real.log M + g (α - θ₀)) := by
    have hintR : IntervalIntegrable (fun α ↦ Real.log M + g (α - θ₀))
        MeasureTheory.volume 0 (2 * π) :=
      intervalIntegrable_const.add hg_sub_int
    rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
    refine MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp hQ_eq.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp hintR) ?_
    dsimp only [Filter.EventuallyLE]
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have h_null : MeasureTheory.volume {α : ℝ |
        ¬(α ∈ Set.Ioc 0 (2 * π) → Q - C ((r : ℂ) * Complex.exp (α * Complex.I)) ≠ 0)} = 0 := by
      refine Set.Finite.measure_zero ?_ _
      refine Set.Finite.of_finite_image (f := fun α : ℝ ↦ Complex.exp (α * Complex.I))
        ((Set.finite_singleton (Q.coeff 0 / (r : ℂ))).subset ?_) ?_
      · rintro z ⟨α, hα, rfl⟩
        rw [Set.mem_ofPred_eq, not_imp, not_not] at hα
        have hc0 := congrArg (fun f : ℂ[X] ↦ f.coeff 0) hα.2
        simp only [coeff_sub, coeff_C, ↓reduceIte, coeff_zero, sub_eq_zero] at hc0
        have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        rw [Set.mem_singleton_iff, eq_div_iff hr_c, mul_comm]
        exact hc0.symm
      · have hinj : Set.InjOn (circleMap 0 1) (Set.Ioc 0 (2 * π)) := by
          rw [← Set.uIoc_of_le hpi.le]
          exact injOn_circleMap_of_abs_sub_le one_ne_zero
            (by rw [zero_sub, abs_neg, abs_of_nonneg hpi.le])
        intro α₁ hα₁ α₂ hα₂ heq
        rw [Set.mem_ofPred_eq, not_imp] at hα₁ hα₂
        have hcm1 : circleMap 0 1 α₁ = Complex.exp (α₁ * Complex.I) := by
          dsimp only [circleMap]; rw [zero_add, Complex.ofReal_one, one_mul]
        have hcm2 : circleMap 0 1 α₂ = Complex.exp (α₂ * Complex.I) := by
          dsimp only [circleMap]; rw [zero_add, Complex.ofReal_one, one_mul]
        exact hinj hα₁.1 hα₂.1 (hcm1.trans (heq.trans hcm2.symm))
    filter_upwards [MeasureTheory.ae_iff.mpr h_null] with α hα hα_ioc
    have hQα_ne : Q - C ((r : ℂ) * Complex.exp (α * Complex.I)) ≠ 0 := hα hα_ioc
    have h_div_eq : ((r : ℂ) * Complex.exp (α * Complex.I)) / γ 0 =
        ((r / M : ℝ) : ℂ) * Complex.exp (((α - θ₀ : ℝ) : ℂ) * Complex.I) := by
      have hpolar : γ 0 = (M : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
        simpa [M, θ₀, hγ0] using (Complex.norm_mul_exp_arg_mul_I (γ 0)).symm
      conv_lhs => rw [hpolar]
      rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
      have hexp_ne : Complex.exp ((θ₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hMc, hexp_ne]
    let q_α : ℂ[X] := p - C (((r / M : ℝ) : ℂ) * Complex.exp (((α - θ₀ : ℝ) : ℂ) * Complex.I))
    have hmq : multiplierOp n γ q_α = Q - C ((r : ℂ) * Complex.exp (α * Complex.I)) := by
      dsimp only [q_α]
      rw [← h_div_eq]
      ext k
      rcases k with _ | k
      · simp [Q, coeff_multiplierOp, mul_div_cancel₀ _ hγ0_ne]
      · simp [Q, coeff_multiplierOp]
    have hdeg_C :
        (C (((r / M : ℝ) : ℂ) * Complex.exp (((α - θ₀ : ℝ) : ℂ) * Complex.I))).natDegree = 0 :=
      natDegree_C _
    have hqα_deg : q_α.natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (by rw [hdeg_C]; exact max_le hdeg (Nat.zero_le n))
    have hmm := mahlerMeasure_multiplierOp_le hadm hqα_deg
    rw [hmq] at hmm
    have hqα_ne : q_α ≠ 0 := fun h0 ↦ hQα_ne (by rw [← hmq, h0, map_zero])
    have hmm_pos1 : 0 < (Q - C ((r : ℂ) * Complex.exp (α * Complex.I))).mahlerMeasure :=
      mahlerMeasure_pos_of_ne_zero hQα_ne
    have hmm_pos2 : 0 < q_α.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hqα_ne
    have hlog1 : Real.log (Q - C ((r : ℂ) * Complex.exp (α * Complex.I))).mahlerMeasure =
        (Q - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure := by
      rw [mahlerMeasure_def_of_ne_zero hQα_ne, Real.log_exp, logMahlerMeasure_def,
        Real.circleAverage_def, smul_eq_mul]
    have hlog2 : Real.log q_α.mahlerMeasure = q_α.logMahlerMeasure := by
      rw [mahlerMeasure_def_of_ne_zero hqα_ne, Real.log_exp, logMahlerMeasure_def,
        Real.circleAverage_def, smul_eq_mul]
    have hlog_le := Real.log_le_log hmm_pos1 hmm
    rwa [Real.log_mul hM_pos.ne' hmm_pos2.ne', hlog1, hlog2] at hlog_le
  have h1 := mul_le_mul_of_nonneg_left h_integrand (inv_nonneg.mpr hpi.le)
  rw [intervalIntegral.integral_add intervalIntegrable_const hg_sub_int] at h1
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add] at h1
  rwa [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at h1

private lemma integral_realDyadicEval_eq (ψ : ℝ → ℝ) (N : ℕ) (q : ℂ[X]) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), realDyadicEval ψ N (c * ‖q.eval (circleMap 0 1 θ)‖) =
      2 * π * ψ (-(N : ℝ)) + ∑ j ∈ Finset.range (dyadicCount N), secantDelta ψ N j *
        ((∫ θ in (0 : ℝ)..(2 * π), Real.log (max (c * ‖q.eval (circleMap 0 1 θ)‖)
          (Real.exp (dyadicGrid N j)))) - 2 * π * dyadicGrid N j) := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let F : ℕ → ℝ → ℝ := fun j θ ↦
    secantDelta ψ N j * (Real.log (max (c * ‖q.eval (circleMap 0 1 θ)‖)
      (Real.exp (dyadicGrid N j))) - dyadicGrid N j)
  have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j ↦
    continuous_const.mul (((by fun_prop : Continuous fun θ : ℝ ↦
      max (c * ‖q.eval (circleMap 0 1 θ)‖) (Real.exp (dyadicGrid N j))).log fun θ ↦
      ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).sub continuous_const)
  have h_sum_cont : ∀ m : ℕ, Continuous fun θ : ℝ ↦ ∑ j ∈ Finset.range m, F j θ := fun m ↦ by
    induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hF_cont m)
  have h_sum_int : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * π), (∑ j ∈ Finset.range m, F j θ) =
        ∑ j ∈ Finset.range m, ∫ θ in (0 : ℝ)..(2 * π), F j θ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add
        ((h_sum_cont m).intervalIntegrable 0 (2 * π))
        ((hF_cont m).intervalIntegrable 0 (2 * π)), ih]
  have heq : (fun θ : ℝ ↦ realDyadicEval ψ N (c * ‖q.eval (circleMap 0 1 θ)‖)) =
      fun θ : ℝ ↦ ψ (-(N : ℝ)) + ∑ j ∈ Finset.range (dyadicCount N), F j θ := rfl
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const
    ((h_sum_cont (dyadicCount N)).intervalIntegrable 0 (2 * π)),
    h_sum_int (dyadicCount N)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (((by fun_prop : Continuous fun θ : ℝ ↦ max (c * ‖q.eval (circleMap 0 1 θ)‖)
      (Real.exp (dyadicGrid N j))).log fun θ ↦
      ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).intervalIntegrable 0 (2 * π))
    intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma arestov_lintegral_sub_nat_le {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    (hγ0 : ‖γ 0‖ = multiplierNormConst n γ) {p : ℂ[X]} (hdeg : p.natDegree ≤ n) {N₀ : ℕ}
    (hB1 : ∀ θ : ℝ, ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ≤ Real.exp N₀)
    (hB2 : ∀ θ : ℝ, multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖ ≤ Real.exp N₀) :
    ∫⁻ θ in Set.Ioc 0 (2 * π),
      ((ψ N₀ : EReal) - erealConvexExt ψ
        (erealLog (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖))).toENNReal ≤
    ∫⁻ θ in Set.Ioc 0 (2 * π),
      ((ψ N₀ : EReal) - erealConvexExt ψ
        (erealLog ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖)).toENNReal := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hM_nn : 0 ≤ multiplierNormConst n γ := multiplierNormConst_nonneg n γ
  let M : ℝ := multiplierNormConst n γ
  let Q : ℂ[X] := multiplierOp n γ p
  let f : ℝ → EReal := fun θ ↦ erealLog ‖Q.eval (circleMap 0 1 θ)‖
  let g : ℝ → EReal := fun θ ↦ erealLog (M * ‖p.eval (circleMap 0 1 θ)‖)
  have hf_le : ∀ θ : ℝ, f θ ≤ (N₀ : EReal) := fun θ ↦ by
    by_cases h0 : 0 < ‖Q.eval (circleMap 0 1 θ)‖
    · rw [show f θ = (Real.log ‖Q.eval (circleMap 0 1 θ)‖ : EReal) from erealLog_of_pos h0]
      exact EReal.coe_le_coe_iff.mpr ((Real.log_le_log h0 (hB1 θ)).trans (by rw [Real.log_exp]))
    · rw [show f θ = ⊥ from erealLog_of_nonpos (not_lt.mp h0)]
      exact bot_le
  have hg_le : ∀ θ : ℝ, g θ ≤ (N₀ : EReal) := fun θ ↦ by
    by_cases h0 : 0 < M * ‖p.eval (circleMap 0 1 θ)‖
    · rw [show g θ = (Real.log (M * ‖p.eval (circleMap 0 1 θ)‖) : EReal) from erealLog_of_pos h0]
      exact EReal.coe_le_coe_iff.mpr ((Real.log_le_log h0 (hB2 θ)).trans (by rw [Real.log_exp]))
    · rw [show g θ = ⊥ from erealLog_of_nonpos (not_lt.mp h0)]
      exact bot_le
  have h_real_cont : ∀ (q : ℂ[X]) (c : ℝ) (hc : 0 ≤ c) (N : ℕ),
      Continuous fun θ : ℝ ↦ realDyadicEval ψ N (c * ‖q.eval (circleMap 0 1 θ)‖) := by
    intro q c _ N
    let F : ℕ → ℝ → ℝ := fun j θ ↦
      secantDelta ψ N j * (Real.log (max (c * ‖q.eval (circleMap 0 1 θ)‖)
        (Real.exp (dyadicGrid N j))) - dyadicGrid N j)
    have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j ↦
      continuous_const.mul (((by fun_prop : Continuous fun θ : ℝ ↦
        max (c * ‖q.eval (circleMap 0 1 θ)‖) (Real.exp (dyadicGrid N j))).log fun θ ↦
        ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).sub continuous_const)
    have h_sum_cont : ∀ m : ℕ, Continuous fun θ : ℝ ↦ ∑ j ∈ Finset.range m, F j θ := fun m ↦ by
      induction m with
      | zero => simpa using continuous_const
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hF_cont m)
    exact continuous_const.add (h_sum_cont (dyadicCount N))
  have h_approx_int : ∀ N : ℕ,
      ∫ θ in (0 : ℝ)..(2 * π), realDyadicEval ψ N ‖Q.eval (circleMap 0 1 θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * π), realDyadicEval ψ N (M * ‖p.eval (circleMap 0 1 θ)‖) := by
    intro N
    have h1 := integral_realDyadicEval_eq ψ N Q 1
    have h2 := integral_realDyadicEval_eq ψ N p M
    simp_rw [one_mul] at h1
    rw [h1, h2]
    refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (secantDelta_nonneg hconv hmono N j)
    have hca := circleAverage_log_max_le hadm hγ0 hdeg (Real.exp_pos (dyadicGrid N j))
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul] at hca
    exact le_of_mul_le_mul_left hca (inv_pos.mpr hpi)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))
  let F_seq : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦
    ENNReal.ofReal (ψ N₀ - realDyadicEval ψ (N₀ + k) ‖Q.eval (circleMap 0 1 θ)‖)
  let G_seq : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦
    ENNReal.ofReal (ψ N₀ - realDyadicEval ψ (N₀ + k) (M * ‖p.eval (circleMap 0 1 θ)‖))
  have h_seq_le : ∀ k : ℕ, ∫⁻ θ, G_seq k θ ∂μ ≤ ∫⁻ θ, F_seq k θ ∂μ := by
    intro k
    have hcont1 := h_real_cont Q 1 zero_le_one (N₀ + k)
    have hcont2 := h_real_cont p M hM_nn (N₀ + k)
    simp_rw [one_mul] at hcont1
    have hnn1 : ∀ θ : ℝ, 0 ≤ ψ N₀ - realDyadicEval ψ (N₀ + k) ‖Q.eval (circleMap 0 1 θ)‖ := by
      intro θ
      have hcoe := erealDyadicApprox_le_coe hconv hmono (hf_le θ) k
      rw [← coe_realDyadicEval_eq ψ (N₀ + k) (norm_nonneg _), EReal.coe_le_coe_iff] at hcoe
      exact sub_nonneg.mpr hcoe
    have hnn2 : ∀ θ : ℝ,
        0 ≤ ψ N₀ - realDyadicEval ψ (N₀ + k) (M * ‖p.eval (circleMap 0 1 θ)‖) := by
      intro θ
      have hcoe := erealDyadicApprox_le_coe hconv hmono (hg_le θ) k
      rw [← coe_realDyadicEval_eq ψ (N₀ + k) (mul_nonneg hM_nn (norm_nonneg _)),
        EReal.coe_le_coe_iff] at hcoe
      exact sub_nonneg.mpr hcoe
    have hint1 : MeasureTheory.IntegrableOn
        (fun θ ↦ ψ N₀ - realDyadicEval ψ (N₀ + k) ‖Q.eval (circleMap 0 1 θ)‖)
        (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
      (continuous_const.sub hcont1).integrableOn_Ioc
    have hint2 : MeasureTheory.IntegrableOn
        (fun θ ↦ ψ N₀ - realDyadicEval ψ (N₀ + k) (M * ‖p.eval (circleMap 0 1 θ)‖))
        (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
      (continuous_const.sub hcont2).integrableOn_Ioc
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint2
        (Filter.Eventually.of_forall hnn2),
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall hnn1),
      ← intervalIntegral.integral_of_le hpi.le, ← intervalIntegral.integral_of_le hpi.le,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hcont2.intervalIntegrable 0 (2 * π)),
      intervalIntegral.integral_sub intervalIntegrable_const
        (hcont1.intervalIntegrable 0 (2 * π))]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h_approx_int (N₀ + k)) _)
  have hF_meas : ∀ k : ℕ, AEMeasurable (F_seq k) μ := fun k ↦ by
    have hcont1 := h_real_cont Q 1 zero_le_one (N₀ + k)
    simp_rw [one_mul] at hcont1
    exact (ENNReal.continuous_ofReal.comp (continuous_const.sub hcont1)).aemeasurable
  have hG_meas : ∀ k : ℕ, AEMeasurable (G_seq k) μ := fun k ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_const.sub (h_real_cont p M hM_nn (N₀ + k)))).aemeasurable
  have hF_eq : ∀ k θ, F_seq k θ = ((ψ N₀ : EReal) - erealDyadicApprox ψ (N₀ + k) (f θ)).toENNReal :=
    fun k θ ↦ by
      dsimp only [F_seq, f, Q]
      rw [← coe_realDyadicEval_eq ψ (N₀ + k) (norm_nonneg _), ← EReal.coe_sub]
      rfl
  have hG_eq : ∀ k θ, G_seq k θ = ((ψ N₀ : EReal) - erealDyadicApprox ψ (N₀ + k) (g θ)).toENNReal :=
    fun k θ ↦ by
      dsimp only [G_seq, g, M]
      rw [← coe_realDyadicEval_eq ψ (N₀ + k) (mul_nonneg hM_nn (norm_nonneg _)), ← EReal.coe_sub]
      rfl
  have hF_mono : ∀ᵐ θ ∂μ, Monotone fun k ↦ F_seq k θ :=
    Filter.Eventually.of_forall fun θ a b hab ↦ by
      change F_seq a θ ≤ F_seq b θ
      rw [hF_eq a θ, hF_eq b θ]
      have h_anti : erealDyadicApprox ψ (N₀ + b) (f θ) ≤ erealDyadicApprox ψ (N₀ + a) (f θ) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => simp
        | succ d ih =>
          have h_eq : N₀ + (a + (d + 1)) = N₀ + (a + d) + 1 := by omega
          rw [h_eq]
          exact (erealDyadicApprox_succ_le hconv hmono (hf_le θ) (N₀ + (a + d))
            (by omega)).trans ih
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl h_anti)
  have hG_mono : ∀ᵐ θ ∂μ, Monotone fun k ↦ G_seq k θ :=
    Filter.Eventually.of_forall fun θ a b hab ↦ by
      change G_seq a θ ≤ G_seq b θ
      rw [hG_eq a θ, hG_eq b θ]
      have h_anti : erealDyadicApprox ψ (N₀ + b) (g θ) ≤ erealDyadicApprox ψ (N₀ + a) (g θ) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => simp
        | succ d ih =>
          have h_eq : N₀ + (a + (d + 1)) = N₀ + (a + d) + 1 := by omega
          rw [h_eq]
          exact (erealDyadicApprox_succ_le hconv hmono (hg_le θ) (N₀ + (a + d))
            (by omega)).trans ih
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl h_anti)
  have hF_tendsto := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono
    (Filter.Eventually.of_forall fun θ ↦ by
      simp_rw [hF_eq]
      exact tendsto_ennreal_sub_erealDyadicApprox hconv hmono (hf_le θ))
  have hG_tendsto := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hG_meas hG_mono
    (Filter.Eventually.of_forall fun θ ↦ by
      simp_rw [hG_eq]
      exact tendsto_ennreal_sub_erealDyadicApprox hconv hmono (hg_le θ))
  exact le_of_tendsto_of_tendsto' hG_tendsto hF_tendsto h_seq_le

private lemma ennreal_sub_ereal_add_const {C B : ℝ} (hCB : C ≤ B) {z : EReal}
    (hz : z ≤ (C : EReal)) :
    ((B : EReal) - z).toENNReal = ENNReal.ofReal (B - C) + ((C : EReal) - z).toENNReal := by
  have hcoe_sub : ∀ a b : ℝ, ((a : EReal) - (b : EReal)).toENNReal = ENNReal.ofReal (a - b) := by
    intro a b
    rw [← EReal.coe_sub]
    rfl
  induction z with
  | bot => simp
  | coe u =>
    have huC : u ≤ C := EReal.coe_le_coe_iff.mp hz
    rw [hcoe_sub, hcoe_sub, ← ENNReal.ofReal_add (sub_nonneg.mpr hCB) (sub_nonneg.mpr huC)]
    congr 1
    ring
  | top => exact absurd hz (by simp)

/-- **Arestov's integral inequality (1981)**, deficit `ℝ≥0∞` form: for any convex monotone
function $\psi : \mathbb{R} \to \mathbb{R}$, admissible degree-$n$ multiplier $\gamma$, and
polynomial $p$ of degree at most $n$ with circle bound $e^B$, the integrated deficit below
$\psi(B)$ does not decrease under $M_\gamma$. -/
theorem arestov_lintegral_sub_le {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {p : ℂ[X]} (hdeg : p.natDegree ≤ n) {B : ℝ}
    (hB1 : ∀ θ : ℝ, ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ≤ Real.exp B)
    (hB2 : ∀ θ : ℝ, multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖ ≤ Real.exp B) :
    ∫⁻ θ in Set.Ioc 0 (2 * π),
      ((ψ B : EReal) - erealConvexExt ψ
        (erealLog (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖))).toENNReal ≤
    ∫⁻ θ in Set.Ioc 0 (2 * π),
      ((ψ B : EReal) - erealConvexExt ψ
        (erealLog ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖)).toENNReal := by
  wlog hγ0 : ‖γ 0‖ = multiplierNormConst n γ generalizing γ p
  · let γ' : ℕ → ℂ := fun k ↦ starRingEnd ℂ (γ (n - k))
    let p' : ℂ[X] := p.conjReverse n
    have hadm' : IsAdmissibleMultiplier n γ' :=
      (isAdmissibleMultiplier_conjReverse n γ).mpr hadm
    have hγ0' : ‖γ' 0‖ = multiplierNormConst n γ' := by
      have hne : ‖γ 0‖ ≠ multiplierNormConst n γ := hγ0
      have hmax : multiplierNormConst n γ = ‖γ n‖ := by
        rw [multiplierNormConst_def] at hne ⊢
        exact max_eq_right (le_of_not_ge fun hle ↦ hne (max_eq_left hle).symm)
      rw [multiplierNormConst_conjReverse, hmax]
      simp [γ']
    have hp'_deg : p'.natDegree ≤ n := natDegree_le_of_degree_le (degree_conjReverse_le n p)
    have hmp_eq := multiplierOp_conjReverse_self n γ p
    have hnorm_p : ∀ θ : ℝ, ‖p'.eval (circleMap 0 1 θ)‖ = ‖p.eval (circleMap 0 1 θ)‖ := fun θ ↦
      norm_eval_conjReverse_of_norm_eq_one
        (fun _ hj ↦ coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj))
        ((norm_circleMap_zero 1 θ).trans abs_one)
    have hnorm_mp : ∀ θ : ℝ, ‖(multiplierOp n γ' p').eval (circleMap 0 1 θ)‖ =
        ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ := fun θ ↦ by
      rw [← hmp_eq]
      exact (norm_eval_conjReverse_of_norm_eq_one
        (fun _ hj ↦ coeff_multiplierOp_eq_zero_of_gt hj)
        ((norm_circleMap_zero 1 θ).trans abs_one)).symm
    have hB1' : ∀ θ : ℝ, ‖(multiplierOp n γ' p').eval (circleMap 0 1 θ)‖ ≤ Real.exp B :=
      fun θ ↦ (hnorm_mp θ).le.trans (hB1 θ)
    have hB2' : ∀ θ : ℝ, multiplierNormConst n γ' * ‖p'.eval (circleMap 0 1 θ)‖ ≤ Real.exp B :=
      fun θ ↦ by
        rw [multiplierNormConst_conjReverse, hnorm_p θ]
        exact hB2 θ
    have hw := this hadm' hp'_deg hB1' hB2' hγ0'
    have hM' : multiplierNormConst n γ' = multiplierNormConst n γ :=
      multiplierNormConst_conjReverse n γ
    simpa only [hM', hnorm_p, hnorm_mp] using hw
  obtain ⟨N₀, hBN₀⟩ := exists_nat_ge B
  have hB1' : ∀ θ : ℝ, ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ≤ Real.exp N₀ := fun θ ↦
    (hB1 θ).trans (Real.exp_le_exp.mpr hBN₀)
  have hB2' : ∀ θ : ℝ, multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖ ≤ Real.exp N₀ := fun θ ↦
    (hB2 θ).trans (Real.exp_le_exp.mpr hBN₀)
  have hnat := arestov_lintegral_sub_nat_le hconv hmono hadm hγ0 hdeg hB1' hB2'
  have hψ_le : ψ B ≤ ψ N₀ := hmono hBN₀
  have h_ext_le : ∀ {x : ℝ}, x ≤ Real.exp B →
      erealConvexExt ψ (erealLog x) ≤ (ψ B : EReal) := by
    intro x hx
    by_cases hx0 : 0 < x
    · rw [erealLog_of_pos hx0, erealConvexExt_coe, EReal.coe_le_coe_iff]
      exact hmono ((Real.log_le_log hx0 hx).trans (by rw [Real.log_exp]))
    · rw [erealLog_of_nonpos (not_lt.mp hx0), erealConvexExt_bot]
      exact iInf_le (fun u : ℝ ↦ (ψ u : EReal)) B
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))
  have heq1 : (fun θ : ℝ ↦ ((ψ N₀ : EReal) - erealConvexExt ψ
      (erealLog (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖))).toENNReal) =
      fun θ : ℝ ↦ ENNReal.ofReal (ψ N₀ - ψ B) + ((ψ B : EReal) - erealConvexExt ψ
        (erealLog (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖))).toENNReal := by
    ext θ
    exact ennreal_sub_ereal_add_const hψ_le (h_ext_le (hB2 θ))
  have heq2 : (fun θ : ℝ ↦ ((ψ N₀ : EReal) - erealConvexExt ψ
      (erealLog ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖)).toENNReal) =
      fun θ : ℝ ↦ ENNReal.ofReal (ψ N₀ - ψ B) + ((ψ B : EReal) - erealConvexExt ψ
        (erealLog ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖)).toENNReal := by
    ext θ
    exact ennreal_sub_ereal_add_const hψ_le (h_ext_le (hB1 θ))
  change ∫⁻ θ, _ ∂μ ≤ ∫⁻ θ, _ ∂μ at hnat ⊢
  rw [heq1, heq2, MeasureTheory.lintegral_add_left measurable_const,
    MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const] at hnat
  have hμ_fin : ENNReal.ofReal (ψ N₀ - ψ B) * μ Set.univ ≠ ⊤ := by
    simp [μ, Real.volume_Ioc, ENNReal.mul_ne_top]
  exact (ENNReal.add_le_add_iff_left hμ_fin).mp hnat

private lemma measurable_erealConvexExt_erealLog_toENNReal {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (p : ℂ[X]) (c : ℝ) :
    Measurable (fun θ : ℝ ↦
      (erealConvexExt ψ (erealLog (c * ‖p.eval (circleMap 0 1 θ)‖))).toENNReal) := by
  have hm : Monotone fun u : ℝ ↦ (erealConvexExt ψ (erealLog u)).toENNReal :=
    fun u v huv ↦ EReal.toENNReal_le_toENNReal
      (erealConvexExt_monotone hmono (erealLog_mono huv))
  exact hm.measurable.comp (by fun_prop : Continuous fun θ : ℝ ↦
    c * ‖p.eval (circleMap 0 1 θ)‖).measurable

private lemma erealCircleIntegral_eq_sub_lintegral {f : ℝ → EReal} {C : ℝ}
    (hfC : ∀ θ : ℝ, f θ ≤ (C : EReal))
    (hf_pos_meas : AEMeasurable (fun θ ↦ (f θ).toENNReal)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)))) :
    erealCircleIntegral f =
      ((2 * π * C : ℝ) : EReal) -
        (∫⁻ θ in Set.Ioc 0 (2 * π), ((C : EReal) - f θ).toENNReal : EReal) := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))
  have hμ_univ : μ Set.univ = ENNReal.ofReal (2 * π) := by
    simp [μ, Real.volume_Ioc]
  have h_pt : ∀ θ : ℝ,
      (f θ).toENNReal + ENNReal.ofReal (max (-C) 0) + ((C : EReal) - f θ).toENNReal =
        ENNReal.ofReal (max C 0) + (-f θ).toENNReal := by
    intro θ
    have hθ := hfC θ
    rcases eq_or_ne (f θ) ⊥ with hbot | hnbot
    · simp [hbot]
    · have hntop : f θ ≠ ⊤ := fun htop ↦ by simp [htop] at hθ
      lift f θ to ℝ using ⟨hntop, hnbot⟩ with u
      have huC : u ≤ C := EReal.coe_le_coe_iff.mp hθ
      have h_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x ↦ by
        rcases le_total 0 x with h | h <;> simp [h]
      have h1 : (u : EReal).toENNReal = ENNReal.ofReal (max u 0) := h_max u
      have h2 : (-(u : EReal)).toENNReal = ENNReal.ofReal (max (-u) 0) := by
        rw [← EReal.coe_neg]; exact h_max (-u)
      have h3 : ((C : EReal) - (u : EReal)).toENNReal = ENNReal.ofReal (max (C - u) 0) := by
        rw [← EReal.coe_sub]; exact h_max (C - u)
      have hCu : max (C - u) 0 = C - u := max_eq_left (sub_nonneg.mpr huC)
      have h_id : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
        rcases le_total 0 x with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
      have h_real_eq : max u 0 + max (-C) 0 + max (C - u) 0 = max C 0 + max (-u) 0 := by
        linarith [h_id u, h_id C, hCu]
      rw [h1, h2, h3,
        ← ENNReal.ofReal_add (le_max_right u 0) (le_max_right (-C) 0),
        ← ENNReal.ofReal_add (add_nonneg (le_max_right u 0) (le_max_right (-C) 0))
          (le_max_right (C - u) 0),
        ← ENNReal.ofReal_add (le_max_right C 0) (le_max_right (-u) 0),
        h_real_eq]
  let Ipos : ℝ≥0∞ := ∫⁻ θ, (f θ).toENNReal ∂μ
  let Ineg : ℝ≥0∞ := ∫⁻ θ, (-f θ).toENNReal ∂μ
  let Isub : ℝ≥0∞ := ∫⁻ θ, ((C : EReal) - f θ).toENNReal ∂μ
  have hIpos_lt : Ipos < ⊤ := by
    have hC_eq : (C : EReal).toENNReal = ENNReal.ofReal (max C 0) := by
      rcases le_total 0 C with hC | hC
      · rw [max_eq_left hC]; rfl
      · rw [max_eq_right hC, EReal.toENNReal_of_nonpos (EReal.coe_nonpos.mpr hC)]
        exact ENNReal.ofReal_zero.symm
    have hle : Ipos ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂μ :=
      MeasureTheory.lintegral_mono fun θ ↦ (EReal.toENNReal_le_toENNReal (hfC θ)).trans_eq hC_eq
    rw [MeasureTheory.lintegral_const, hμ_univ] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have h_sum_eq :
      Ipos + ENNReal.ofReal (max (-C) 0) * μ Set.univ + Isub =
        ENNReal.ofReal (max C 0) * μ Set.univ + Ineg := by
    have hint := MeasureTheory.lintegral_congr (μ := μ) h_pt
    have hL1 : ∫⁻ a,
        (f a).toENNReal + ENNReal.ofReal (max (-C) 0) + ((C : EReal) - f a).toENNReal ∂μ =
        (∫⁻ a, (f a).toENNReal + ENNReal.ofReal (max (-C) 0) ∂μ) + Isub :=
      MeasureTheory.lintegral_add_left' (hf_pos_meas.add aemeasurable_const) _
    have hL2 : ∫⁻ a, (f a).toENNReal + ENNReal.ofReal (max (-C) 0) ∂μ =
        Ipos + ∫⁻ _, ENNReal.ofReal (max (-C) 0) ∂μ :=
      MeasureTheory.lintegral_add_left' hf_pos_meas _
    have hR1 : ∫⁻ a, ENNReal.ofReal (max C 0) + (-f a).toENNReal ∂μ =
        (∫⁻ _, ENNReal.ofReal (max C 0) ∂μ) + Ineg :=
      MeasureTheory.lintegral_add_left' aemeasurable_const _
    rw [hL1, hL2, hR1, MeasureTheory.lintegral_const, MeasureTheory.lintegral_const] at hint
    exact hint
  rw [hμ_univ, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h_sum_eq
  dsimp only [erealCircleIntegral]
  change (Ipos : EReal) - (Ineg : EReal) = ((2 * π * C : ℝ) : EReal) - (Isub : EReal)
  rcases eq_or_ne Ineg ⊤ with hIneg | hIneg
  · have hIsub : Isub = ⊤ := by
      rw [hIneg, add_top] at h_sum_eq
      by_contra hne
      have hlt : Ipos + ENNReal.ofReal (max (-C) 0 * (2 * π)) + Isub < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hIpos_lt, ENNReal.ofReal_lt_top⟩,
          lt_top_iff_ne_top.mpr hne⟩
      rw [h_sum_eq] at hlt
      exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt
    rw [hIneg, hIsub, EReal.coe_ennreal_top, EReal.sub_top (Ipos : EReal),
      EReal.sub_top ((2 * π * C : ℝ) : EReal)]
  · have hIneg_lt : Ineg < ⊤ := lt_top_iff_ne_top.mpr hIneg
    have hIsub_lt : Isub < ⊤ := by
      have hlt : Ipos + ENNReal.ofReal (max (-C) 0 * (2 * π)) + Isub < ⊤ := by
        rw [h_sum_eq]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hIneg_lt⟩
      exact (ENNReal.add_lt_top.mp hlt).2
    have h_real_sum := congrArg ENNReal.toReal h_sum_eq
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hIpos_lt.ne, ENNReal.ofReal_ne_top⟩)
        hIsub_lt.ne,
      ENNReal.toReal_add hIpos_lt.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hIneg_lt.ne,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h_real_sum
    have h_id : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
      rcases le_total 0 x with hx | hx <;> simp [hx]
    have h_diff : Ipos.toReal - Ineg.toReal = 2 * π * C - Isub.toReal := by
      have hC_id : max C 0 * (2 * π) - max (-C) 0 * (2 * π) = 2 * π * C := by
        calc
          max C 0 * (2 * π) - max (-C) 0 * (2 * π) = (max C 0 - max (-C) 0) * (2 * π) := by ring
          _ = C * (2 * π) := by rw [h_id C]
          _ = 2 * π * C := by ring
      linarith
    rw [← EReal.coe_ennreal_toReal hIpos_lt.ne, ← EReal.coe_ennreal_toReal hIneg_lt.ne,
      ← EReal.coe_ennreal_toReal hIsub_lt.ne, ← EReal.coe_sub, ← EReal.coe_sub, h_diff]

/-- **Arestov's integral inequality (1981)** in extended-real circle integral form: for any convex
monotone function $\psi : \mathbb{R} \to \mathbb{R}$, admissible degree-$n$ multiplier $\gamma$,
and polynomial $p$ of degree at most $n$,
$\int_0^{2\pi} \psi(\log |(M_\gamma p)(e^{i\theta})|)\,d\theta \le
\int_0^{2\pi} \psi(\log(C_\gamma |p(e^{i\theta})|))\,d\theta$ in $\mathrm{EReal}$. -/
theorem arestov_erealCircleIntegral_le {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {p : ℂ[X]} (hdeg : p.natDegree ≤ n) :
    erealCircleIntegral (fun θ ↦
      erealConvexExt ψ (erealLog ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖)) ≤
    erealCircleIntegral (fun θ ↦
      erealConvexExt ψ (erealLog (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖))) := by
  let Q : ℂ[X] := multiplierOp n γ p
  let M : ℝ := multiplierNormConst n γ
  let R : ℝ := Q.circleSupNorm + M * p.circleSupNorm + 1
  have hR_pos : 0 < R := by
    have h1 := Q.circleSupNorm_nonneg
    have h2 := mul_nonneg (multiplierNormConst_nonneg n γ) p.circleSupNorm_nonneg
    linarith
  let B : ℝ := Real.log R
  have hB1 : ∀ θ : ℝ, ‖Q.eval (circleMap 0 1 θ)‖ ≤ Real.exp B := fun θ ↦ by
    rw [Real.exp_log hR_pos]
    have h1 := norm_eval_le_circleSupNorm_of_norm_eq_one (p := Q)
      ((norm_circleMap_zero 1 θ).trans abs_one)
    have h2 := mul_nonneg (multiplierNormConst_nonneg n γ) p.circleSupNorm_nonneg
    linarith
  have hB2 : ∀ θ : ℝ, M * ‖p.eval (circleMap 0 1 θ)‖ ≤ Real.exp B := fun θ ↦ by
    rw [Real.exp_log hR_pos]
    have h1 := mul_le_mul_of_nonneg_left
      (norm_eval_le_circleSupNorm_of_norm_eq_one (p := p)
        ((norm_circleMap_zero 1 θ).trans abs_one))
      (multiplierNormConst_nonneg n γ)
    have h2 := Q.circleSupNorm_nonneg
    linarith
  have h_ext_le : ∀ {x : ℝ}, x ≤ Real.exp B →
      erealConvexExt ψ (erealLog x) ≤ (ψ B : EReal) := by
    intro x hx
    by_cases hx0 : 0 < x
    · rw [erealLog_of_pos hx0, erealConvexExt_coe, EReal.coe_le_coe_iff]
      exact hmono ((Real.log_le_log hx0 hx).trans (by rw [Real.log_exp]))
    · rw [erealLog_of_nonpos (not_lt.mp hx0), erealConvexExt_bot]
      exact iInf_le (fun u : ℝ ↦ (ψ u : EReal)) B
  have heq1 := erealCircleIntegral_eq_sub_lintegral
    (f := fun θ ↦ erealConvexExt ψ (erealLog ‖Q.eval (circleMap 0 1 θ)‖)) (C := ψ B)
    (fun θ ↦ h_ext_le (hB1 θ))
    (by simpa only [one_mul] using
      (measurable_erealConvexExt_erealLog_toENNReal hmono Q 1).aemeasurable)
  have heq2 := erealCircleIntegral_eq_sub_lintegral
    (f := fun θ ↦ erealConvexExt ψ (erealLog (M * ‖p.eval (circleMap 0 1 θ)‖))) (C := ψ B)
    (fun θ ↦ h_ext_le (hB2 θ))
    (measurable_erealConvexExt_erealLog_toENNReal hmono p M).aemeasurable
  rw [heq1, heq2]
  have hsub := arestov_lintegral_sub_le hconv hmono hadm hdeg hB1 hB2
  exact EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsub)

private lemma convexOn_monotone_lower_bound {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) (u : ℝ) :
    ψ 0 - (ψ 1 - ψ 0) * |u| ≤ ψ u := by
  have hm : 0 ≤ ψ 1 - ψ 0 := sub_nonneg.mpr (hmono zero_le_one)
  rcases le_total 0 u with hu | hu
  · have h1 : ψ 0 ≤ ψ u := hmono hu
    have h2 : 0 ≤ (ψ 1 - ψ 0) * |u| := mul_nonneg hm (abs_nonneg u)
    linarith
  · rcases eq_or_lt_of_le hu with rfl | hu_lt
    · simp
    · have hslope := hconv.slope_mono_adjacent (Set.mem_univ u) (Set.mem_univ (1 : ℝ))
        hu_lt zero_lt_one
      have h0u : (0 : ℝ) - u = -u := zero_sub u
      rw [sub_zero, div_one, h0u, div_le_iff₀ (neg_pos.mpr hu_lt)] at hslope
      rw [abs_of_neg hu_lt]
      linarith

private lemma intervalIntegrable_convex_log_mul {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {q : ℂ[X]} (hq : q ≠ 0) {c : ℝ} (hc : 0 < c) :
    IntervalIntegrable
      (fun θ : ℝ ↦ ψ (Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)))
      MeasureTheory.volume 0 (2 * π) := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hcq : C (c : ℂ) * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc.ne')) hq
  have heq : (fun θ : ℝ ↦ Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)) =
      fun θ : ℝ ↦ Real.log ‖(C (c : ℂ) * q).eval (circleMap 0 1 θ)‖ := by
    ext θ
    simp [abs_of_pos hc]
  have hlog_int : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log (c * ‖q.eval (circleMap 0 1 θ)‖))
      MeasureTheory.volume 0 (2 * π) := by
    rw [heq]
    exact (C (c : ℂ) * q).intervalIntegrable_mahlerMeasure
  let B : ℝ := Real.log (c * q.circleSupNorm + 1)
  have hB_pos : 0 < c * q.circleSupNorm + 1 := by
    linarith [mul_nonneg hc.le q.circleSupNorm_nonneg]
  let m : ℝ := ψ 1 - ψ 0
  have hm_nn : 0 ≤ m := sub_nonneg.mpr (hmono zero_le_one)
  let dom : ℝ → ℝ := fun θ ↦
    |ψ B| + (|ψ 0| + m * |Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)|)
  have hdom_int : IntervalIntegrable dom MeasureTheory.volume 0 (2 * π) :=
    intervalIntegrable_const.add (intervalIntegrable_const.add (hlog_int.abs.const_mul m))
  have hae_meas : MeasureTheory.AEStronglyMeasurable
      (fun θ : ℝ ↦ ψ (Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)))
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * π))) := by
    have hcont : Continuous ψ := by
      rw [← continuousOn_univ, ← interior_univ]
      exact hconv.continuousOn_interior
    rw [Set.uIoc_of_le hpi.le]
    exact (hcont.measurable.comp_aemeasurable
      hlog_int.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine hdom_int.mono_fun hae_meas ?_
  rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hpi.le]
  have hae_pos : ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)),
      0 < ‖(C (c : ℂ) * q).eval (circleMap 0 1 θ)‖ :=
    ae_norm_eval_circleMap_pos hcq
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae_pos
  filter_upwards [hae_pos] with θ hθ_pos hθ_ioc
  have hpos : 0 < c * ‖q.eval (circleMap 0 1 θ)‖ := by
    simpa [abs_of_pos hc] using hθ_pos hθ_ioc
  have hle_B : Real.log (c * ‖q.eval (circleMap 0 1 θ)‖) ≤ B := by
    refine Real.log_le_log hpos ?_
    have h1 := mul_le_mul_of_nonneg_left
      (norm_eval_le_circleSupNorm_of_norm_eq_one (p := q)
        ((norm_circleMap_zero 1 θ).trans abs_one)) hc.le
    linarith
  have hup : ψ (Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)) ≤ |ψ B| :=
    (hmono hle_B).trans (le_abs_self _)
  have hlow := convexOn_monotone_lower_bound hconv hmono
    (Real.log (c * ‖q.eval (circleMap 0 1 θ)‖))
  have habs : |ψ (Real.log (c * ‖q.eval (circleMap 0 1 θ)‖))| ≤ dom θ := by
    refine abs_le.mpr ⟨?_, hup.trans (le_add_of_nonneg_right (by positivity))⟩
    have h1 : -(|ψ 0| + m * |Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)|) ≤
        ψ 0 - m * |Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)| := by
      linarith [neg_abs_le (ψ 0)]
    have h2 : -dom θ ≤ -(|ψ 0| + m * |Real.log (c * ‖q.eval (circleMap 0 1 θ)‖)|) := by
      dsimp only [dom]
      linarith [abs_nonneg (ψ B)]
    exact h2.trans (h1.trans hlow)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact habs

private lemma erealCircleIntegral_coe_of_integrableOn {g : ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn g (Set.Ioc 0 (2 * π)) MeasureTheory.volume) :
    erealCircleIntegral (fun θ ↦ (g θ : EReal)) =
      ((∫ θ in (0 : ℝ)..(2 * π), g θ : ℝ) : EReal) := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hg_pos : MeasureTheory.IntegrableOn (fun θ ↦ max (g θ) 0)
      (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
    hg.pos_part
  have hg_neg : MeasureTheory.IntegrableOn (fun θ ↦ max (-g θ) 0)
      (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
    hg.neg_part
  have h_pos_eq : (∫⁻ θ in Set.Ioc 0 (2 * π), ((g θ : EReal)).toENNReal) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), max (g θ) 0) := by
    have heq : (fun θ : ℝ ↦ ((g θ : EReal)).toENNReal) =
        fun θ : ℝ ↦ ENNReal.ofReal (max (g θ) 0) := by
      ext θ
      have h1 : ((g θ : EReal)).toENNReal = ENNReal.ofReal (g θ) := rfl
      rw [h1]
      rcases le_total 0 (g θ) with h | h <;> simp [h]
    rw [heq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_pos
      (Filter.Eventually.of_forall fun θ ↦ le_max_right _ _),
      ← intervalIntegral.integral_of_le hpi.le]
  have h_neg_eq : (∫⁻ θ in Set.Ioc 0 (2 * π), (-(g θ : EReal)).toENNReal) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), max (-g θ) 0) := by
    have heq : (fun θ : ℝ ↦ (-(g θ : EReal)).toENNReal) =
        fun θ : ℝ ↦ ENNReal.ofReal (max (-g θ) 0) := by
      ext θ
      have h1 : (-(g θ : EReal)).toENNReal = ENNReal.ofReal (-g θ) := by
        rw [← EReal.coe_neg]; rfl
      rw [h1]
      rcases le_total 0 (g θ) with h | h <;> simp [h]
    rw [heq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_neg
      (Filter.Eventually.of_forall fun θ ↦ le_max_right _ _),
      ← intervalIntegral.integral_of_le hpi.le]
  have h_pos_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), max (g θ) 0 :=
    intervalIntegral.integral_nonneg hpi.le fun θ _ ↦ le_max_right _ _
  have h_neg_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), max (-g θ) 0 :=
    intervalIntegral.integral_nonneg hpi.le fun θ _ ↦ le_max_right _ _
  have h_coe1 : ((ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), max (g θ) 0) : ℝ≥0∞) : EReal) =
      ((∫ θ in (0 : ℝ)..(2 * π), max (g θ) 0 : ℝ) : EReal) := by
    simp [h_pos_nn]
  have h_coe2 : ((ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), max (-g θ) 0) : ℝ≥0∞) : EReal) =
      ((∫ θ in (0 : ℝ)..(2 * π), max (-g θ) 0 : ℝ) : EReal) := by
    simp [h_neg_nn]
  dsimp only [erealCircleIntegral]
  rw [h_pos_eq, h_neg_eq, h_coe1, h_coe2, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr hg_pos)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr hg_neg)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rcases le_total 0 (g θ) with h | h <;> simp [h]

/-- **Arestov's integral inequality (1981)** in real Lebesgue integral form: for every convex
nondecreasing function $\psi : \mathbb{R} \to \mathbb{R}$, admissible degree-$n$ multiplier
$\gamma$, and polynomial $p$ of degree at most $n$ such that $M_\gamma p \ne 0$,
\[
  \int_0^{2\pi} \psi\bigl(\log\bigl|(M_\gamma p)(e^{i\theta})\bigr|\bigr)\,d\theta \le
  \int_0^{2\pi} \psi\bigl(\log\bigl(C_\gamma \bigl|p(e^{i\theta})\bigr|\bigr)\bigr)\,d\theta.
\] -/
theorem arestov_circleAverage_convex_log_le {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {p : ℂ[X]} (hdeg : p.natDegree ≤ n) (hmp : multiplierOp n γ p ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), ψ (Real.log ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖) ≤
      ∫ θ in (0 : ℝ)..(2 * π),
        ψ (Real.log (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖)) := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let Q : ℂ[X] := multiplierOp n γ p
  let M : ℝ := multiplierNormConst n γ
  have hM_pos : 0 < M := by
    refine lt_of_le_of_ne (multiplierNormConst_nonneg n γ) fun h0 ↦ hmp ?_
    have hγ_zero := eq_zero_of_isAdmissibleMultiplier_of_multiplierNormConst_eq_zero hadm h0.symm
    ext k
    by_cases hk : k ≤ n
    · simp [coeff_multiplierOp, hk, hγ_zero k hk]
    · simp [coeff_multiplierOp, hk]
  have hp0 : p ≠ 0 := fun h0 ↦ hmp (by simp [h0])
  have hint1 := intervalIntegrable_convex_log_mul hconv hmono hmp zero_lt_one
  have hint2 := intervalIntegrable_convex_log_mul hconv hmono hp0 hM_pos
  simp_rw [one_mul] at hint1
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))
  have hae1 :
      (fun θ : ℝ ↦ erealConvexExt ψ (erealLog ‖Q.eval (circleMap 0 1 θ)‖)) =ᵐ[μ]
      fun θ : ℝ ↦ (ψ (Real.log ‖Q.eval (circleMap 0 1 θ)‖) : EReal) := by
    filter_upwards [ae_norm_eval_circleMap_pos hmp] with θ hθ
    rw [erealLog_of_pos hθ, erealConvexExt_coe]
  have hae2 :
      (fun θ : ℝ ↦ erealConvexExt ψ (erealLog (M * ‖p.eval (circleMap 0 1 θ)‖))) =ᵐ[μ]
      fun θ : ℝ ↦ (ψ (Real.log (M * ‖p.eval (circleMap 0 1 θ)‖)) : EReal) := by
    filter_upwards [ae_norm_eval_circleMap_pos hp0] with θ hθ
    rw [erealLog_of_pos (mul_pos hM_pos hθ), erealConvexExt_coe]
  have h_eci_congr : ∀ {f₁ f₂ : ℝ → EReal}, f₁ =ᵐ[μ] f₂ →
      erealCircleIntegral f₁ = erealCircleIntegral f₂ := fun {f₁ f₂} hae ↦ by
    dsimp only [erealCircleIntegral]
    have h1 : (fun θ ↦ (f₁ θ).toENNReal) =ᵐ[μ] fun θ ↦ (f₂ θ).toENNReal :=
      hae.mono fun θ hθ ↦ congrArg EReal.toENNReal hθ
    have h2 : (fun θ ↦ (-f₁ θ).toENNReal) =ᵐ[μ] fun θ ↦ (-f₂ θ).toENNReal :=
      hae.mono fun θ hθ ↦ congrArg (fun z : EReal ↦ (-z).toENNReal) hθ
    rw [MeasureTheory.lintegral_congr_ae h1, MeasureTheory.lintegral_congr_ae h2]
  have hineq := arestov_erealCircleIntegral_le hconv hmono hadm hdeg
  rw [h_eci_congr hae1, h_eci_congr hae2,
    erealCircleIntegral_coe_of_integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp hint1),
    erealCircleIntegral_coe_of_integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp hint2),
    EReal.coe_le_coe_iff] at hineq
  exact hineq

private lemma erealConvexExt_rpow_erealLog {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    erealConvexExt (fun u : ℝ ↦ Real.exp (q * u)) (erealLog x) = ((x ^ q : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [erealLog_zero, erealConvexExt_bot, Real.zero_rpow hq.ne']
    refine le_antisymm ?_ (le_iInf fun u ↦ EReal.coe_le_coe_iff.mpr (Real.exp_pos _).le)
    by_contra! hpos
    have hm_ntop : (⨅ u : ℝ, (Real.exp (q * u) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le (fun u : ℝ ↦ (Real.exp (q * u) : EReal)) 0)
    have hm_eq := EReal.coe_toReal hm_ntop hpos.ne_bot
    set m : ℝ := (⨅ u : ℝ, (Real.exp (q * u) : EReal)).toReal
    have hm_pos : 0 < m := by
      rw [← EReal.coe_lt_coe_iff, hm_eq]
      exact hpos
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log m / q)
    have hlt : Real.exp (q * -(N : ℝ)) < m := by
      rw [← Real.exp_log hm_pos]
      refine Real.exp_lt_exp.mpr ?_
      rw [div_lt_iff₀ hq] at hN
      linarith
    have hle := (iInf_le (fun u : ℝ ↦ (Real.exp (q * u) : EReal)) (-(N : ℝ))).trans_lt
      (EReal.coe_lt_coe_iff.mpr hlt)
    rw [hm_eq] at hle
    exact lt_irrefl _ hle
  · rw [erealLog_of_pos hx_pos, erealConvexExt_coe, Real.rpow_def_of_pos hx_pos, mul_comm]

/-- **Arestov's $L^q$ integral inequality (1981)** for $q > 0$: for any admissible degree-$n$
multiplier $\gamma$ and polynomial $p$ of degree at most $n$,
$\int_0^{2\pi} |(M_\gamma p)(e^{i\theta})|^q\,d\theta \le
\int_0^{2\pi} (C_\gamma |p(e^{i\theta})|)^q\,d\theta$. -/
theorem arestov_rpow_integral_le {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {p : ℂ[X]} (hdeg : p.natDegree ≤ n) {q : ℝ} (hq : 0 < q) :
    ∫ θ in (0 : ℝ)..(2 * π), ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ^ q ≤
      ∫ θ in (0 : ℝ)..(2 * π),
        (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖) ^ q := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (q * u)
  have hconv : ConvexOn ℝ Set.univ ψ := convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ q)
  have hmono : Monotone ψ := fun u v huv ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hq.le)
  have hineq := arestov_erealCircleIntegral_le hconv hmono hadm hdeg
  have heq1 : (fun θ : ℝ ↦
      erealConvexExt ψ (erealLog ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖)) =
      fun θ : ℝ ↦ ((‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ^ q : ℝ) : EReal) := by
    ext θ
    exact erealConvexExt_rpow_erealLog hq (norm_nonneg _)
  have heq2 : (fun θ : ℝ ↦
      erealConvexExt ψ (erealLog (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖))) =
      fun θ : ℝ ↦ (((multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖) ^ q : ℝ) : EReal) := by
    ext θ
    exact erealConvexExt_rpow_erealLog hq
      (mul_nonneg (multiplierNormConst_nonneg n γ) (norm_nonneg _))
  have hint1 : MeasureTheory.IntegrableOn
      (fun θ : ℝ ↦ ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ^ q)
      (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
    ((Real.continuous_rpow_const hq.le).comp
      ((multiplierOp n γ p).continuous.norm.comp (continuous_circleMap 0 1))).integrableOn_Ioc
  have hint2 : MeasureTheory.IntegrableOn
      (fun θ : ℝ ↦ (multiplierNormConst n γ * ‖p.eval (circleMap 0 1 θ)‖) ^ q)
      (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
    ((Real.continuous_rpow_const hq.le).comp (continuous_const.mul
      (p.continuous.norm.comp (continuous_circleMap 0 1)))).integrableOn_Ioc
  rw [heq1, heq2, erealCircleIntegral_coe_of_integrableOn hint1,
    erealCircleIntegral_coe_of_integrableOn hint2, EReal.coe_le_coe_iff] at hineq
  exact hineq

/-- **Arestov's $L^q$ circle norm contraction** for $q > 0$: if `IsAdmissibleMultiplier n γ`
and `p.natDegree ≤ n`, then `(multiplierOp n γ p).circleLpNorm q ≤
multiplierNormConst n γ * p.circleLpNorm q`. -/
theorem circleLpNorm_multiplierOp_le {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {p : ℂ[X]} (hdeg : p.natDegree ≤ n) {q : ℝ} (hq : 0 < q) :
    (multiplierOp n γ p).circleLpNorm q ≤ multiplierNormConst n γ * p.circleLpNorm q := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let M : ℝ := multiplierNormConst n γ
  have hM_nn : 0 ≤ M := multiplierNormConst_nonneg n γ
  have hint := arestov_rpow_integral_le hadm hdeg hq
  have hmul_int : ∫ θ in (0 : ℝ)..(2 * π), (M * ‖p.eval (circleMap 0 1 θ)‖) ^ q =
      M ^ q * ∫ θ in (0 : ℝ)..(2 * π), ‖p.eval (circleMap 0 1 θ)‖ ^ q := by
    have heq : (fun θ : ℝ ↦ (M * ‖p.eval (circleMap 0 1 θ)‖) ^ q) =
        fun θ : ℝ ↦ M ^ q * ‖p.eval (circleMap 0 1 θ)‖ ^ q := by
      ext θ
      exact Real.mul_rpow hM_nn (norm_nonneg _)
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hmul_int] at hint
  have havg : Real.circleAverage (fun z ↦ ‖(multiplierOp n γ p).eval z‖ ^ q) 0 1 ≤
      M ^ q * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    calc
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖(multiplierOp n γ p).eval (circleMap 0 1 θ)‖ ^ q
        ≤ (2 * π)⁻¹ * (M ^ q * ∫ θ in (0 : ℝ)..(2 * π), ‖p.eval (circleMap 0 1 θ)‖ ^ q) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpi.le)
      _ = M ^ q * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖p.eval (circleMap 0 1 θ)‖ ^ q) := by
          ring
  rw [circleLpNorm_def, circleLpNorm_def]
  have havg_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hpi.le)
      (intervalIntegral.integral_nonneg hpi.le fun θ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
  have havg_Q_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖(multiplierOp n γ p).eval z‖ ^ q) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hpi.le)
      (intervalIntegral.integral_nonneg hpi.le fun θ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
  calc
    (Real.circleAverage (fun z ↦ ‖(multiplierOp n γ p).eval z‖ ^ q) 0 1) ^ q⁻¹
      ≤ (M ^ q * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1) ^ q⁻¹ :=
        Real.rpow_le_rpow havg_Q_nn havg (inv_nonneg.mpr hq.le)
    _ = (M ^ q) ^ q⁻¹ * (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1) ^ q⁻¹ :=
        Real.mul_rpow (Real.rpow_nonneg hM_nn q) havg_nn
    _ = M * (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1) ^ q⁻¹ := by
        rw [Real.rpow_rpow_inv hM_nn hq.ne']

/-- **Arestov's $H^q(\mathbb{T})$ contraction inequality (1981)** across the entire Hardy–Lebesgue
scale $0 \le q < \infty$: if `IsAdmissibleMultiplier n γ` and `p.natDegree ≤ n`, then
`(multiplierOp n γ p).circleHardyNorm q ≤ multiplierNormConst n γ * p.circleHardyNorm q`. -/
theorem circleHardyNorm_multiplierOp_le {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {p : ℂ[X]} (hdeg : p.natDegree ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    (multiplierOp n γ p).circleHardyNorm q ≤ multiplierNormConst n γ * p.circleHardyNorm q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [circleHardyNorm_zero_exp, circleHardyNorm_zero_exp]
    exact mahlerMeasure_multiplierOp_le hadm hdeg
  · rw [circleHardyNorm_of_pos _ hq_pos, circleHardyNorm_of_pos p hq_pos]
    exact circleLpNorm_multiplierOp_le hadm hdeg hq_pos

end Polynomial

end
