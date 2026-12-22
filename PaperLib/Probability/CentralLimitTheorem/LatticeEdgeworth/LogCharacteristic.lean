module

public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Cumulants

import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Edgeworth
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Log-Characteristic Taylor Remainders and Inner Edgeworth Approximations

This module derives the order-`s` Taylor remainder bounds for derivatives of the principal
log-characteristic function `Complex.log (charFun μ t)` near `0`, together with the inner-region
`L¹` approximation comparing `(charFun μ (u / √n)) ^ n` and its iterated derivatives against the
truncated cumulant exponential on `[-ε₀ √n, ε₀ √n]`.

## Main declarations

* `ProbabilityTheory.exists_ball_clog_charFun_isLittleO`: uniform positivity of
  `(charFun μ t).re`, local `C^s` smoothness of `Complex.log (charFun μ t)`, and order-`(s - r)`
  little-`o` remainder bounds for all `r ≤ s` derivatives around `0`.
* `ProbabilityTheory.exists_radius_charFun_pow_sub_cumulantExp_le`: quantitative inner-region
  `n ^ ((s - 2) / 2)` weighted `L¹` approximation between
  `iteratedDeriv m (fun y ↦ (charFun μ (y / √n)) ^ n)` and `iteratedDeriv m` of the cumulant
  exponential on `[-ε₀ √n, ε₀ √n]`.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Nat Topology

namespace ProbabilityTheory

private lemma norm_cexp_sub_cexp_le (z₁ z₂ : ℂ) :
    ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ ‖z₁ - z₂‖ * Real.exp (max z₁.re z₂.re) := by
  let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * (z₁ - z₂)
  let F : ℝ → ℂ := fun t ↦ Complex.exp (γ t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((z₁ - z₂) * F t) t := by
    intro t _
    have hγ : HasDerivAt γ (z₁ - z₂) t := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
      simpa [γ, Complex.ofRealCLM_apply] using h1
    simpa [F, mul_comm] using hγ.cexp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (z₁ - z₂) * F t) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF1 : F 1 = Complex.exp z₁ := by simp [F, γ]
  have hF0 : F 0 = Complex.exp z₂ := by simp [F, γ]
  rw [hF1, hF0] at hftc
  calc ‖Complex.exp z₁ - Complex.exp z₂‖
      = ‖∫ y in (0 : ℝ)..1, (z₁ - z₂) * F y‖ := by rw [← hftc]
    _ ≤ (‖z₁ - z₂‖ * Real.exp (max z₁.re z₂.re)) * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hre : (γ t).re ≤ max z₁.re z₂.re := by
          have hγre : (γ t).re = (1 - t) * z₂.re + t * z₁.re := by
            simp [γ]; ring
          rw [hγre]
          calc (1 - t) * z₂.re + t * z₁.re
              ≤ (1 - t) * max z₁.re z₂.re + t * max z₁.re z₂.re :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht.2))
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1.le)
            _ = max z₁.re z₂.re := by ring
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
    _ = ‖z₁ - z₂‖ * Real.exp (max z₁.re z₂.re) := by simp

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) := by
  have hr := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hp : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) (Ici 0) :=
    hr.integrableOn.congr_fun (fun x (hx : 0 ≤ x) ↦ by
      dsimp only; rw [Real.rpow_natCast, abs_of_nonneg hx]) measurableSet_Ici
  have hn : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) (Iic 0) := by
    have hc := hp.comp_neg
    open scoped Pointwise in
    rw [show -(Ici (0 : ℝ)) = Iic (0 : ℝ) by ext y; simp] at hc
    exact hc.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iic
  have hu := hn.union hp
  rwa [Iic_union_Ici, integrableOn_univ] at hu

private lemma integrable_one_add_abs_pow_mul_exp_neg_mul_sq (N : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ N * Real.exp (-b * x ^ 2)) := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq 0 hb).congr (ae_of_all _ fun _ ↦ by simp)
  have hdom : Integrable (fun x : ℝ ↦
      (2 : ℝ) ^ N * Real.exp (-b * x ^ 2) + (2 : ℝ) ^ N * (|x| ^ N * Real.exp (-b * x ^ 2))) :=
    (h0.const_mul ((2 : ℝ) ^ N)).add
      ((integrable_abs_pow_mul_exp_neg_mul_sq N hb).const_mul ((2 : ℝ) ^ N))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (Real.exp_pos _).le)]
  have hpow : (1 + |x|) ^ N ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) := by
    rcases le_total |x| 1 with hx | hx
    · calc (1 + |x|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg x) N])
    · calc (1 + |x|) ^ N ≤ (2 * |x|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = (2 : ℝ) ^ N * |x| ^ N := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) := by
          gcongr; linarith [pow_nonneg (abs_nonneg x) N]
  calc (1 + |x|) ^ N * Real.exp (-b * x ^ 2)
      ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 : ℝ) ^ N * Real.exp (-b * x ^ 2) + (2 : ℝ) ^ N * (|x| ^ N * Real.exp (-b * x ^ 2)) := by
        ring

private lemma iteratedDeriv_iteratedDeriv (k r : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    iteratedDeriv k (iteratedDeriv r f) t = iteratedDeriv (k + r) f t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiffOn_iteratedDeriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℂ}
    {s r k : ℕ} (hf : ContDiffOn ℝ s f U) (hkr : k + r ≤ s) :
    ContDiffOn ℝ k (iteratedDeriv r f) U := by
  induction r generalizing k with
  | zero =>
    simpa only [iteratedDeriv_zero] using hf.of_le (by exact_mod_cast hkr)
  | succ r ih =>
    have hf_prev : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv r f) U :=
      ih (k := k + 1) (by omega)
    intro t ht
    have h_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv r f) t :=
      hf_prev.contDiffAt (hU.mem_nhds ht)
    have h_der : ContDiffAt ℝ k (deriv (iteratedDeriv r f)) t :=
      h_at.derivWithin (m := (k : WithTop ℕ∞)) (by exact_mod_cast le_rfl)
    refine h_der.contDiffWithinAt.congr (fun y _ ↦ ?_) ?_
    · rw [iteratedDeriv_succ]
    · rw [iteratedDeriv_succ]

private lemma iteratedDeriv_ofReal_pow_zero (j k : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ (t : ℂ) ^ k) 0 =
      if j = k then (k.factorial : ℂ) else 0 := by
  have hf_eq : iteratedDeriv j (fun t : ℝ ↦ (t : ℂ) ^ k) 0 =
      ((iteratedDeriv j (fun t : ℝ ↦ t ^ k) 0 : ℝ) : ℂ) := by
    induction j generalizing k with
    | zero => simp
    | succ j ih =>
      have hd_c : deriv (fun t : ℝ ↦ (t : ℂ) ^ k) =
          fun t : ℝ ↦ (k : ℂ) * (t : ℂ) ^ (k - 1) := by
        ext t
        cases k with
        | zero => simp
        | succ k' => simpa using ((hasDerivAt_pow (k' + 1) (t : ℂ)).comp_ofReal).deriv
      have hd_r : deriv (fun t : ℝ ↦ t ^ k) = fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) := by
        ext t
        cases k with
        | zero => simp
        | succ k' => simp
      rw [iteratedDeriv_succ', hd_c, iteratedDeriv_succ', hd_r]
      rw [iteratedDeriv_const_mul_field (k : ℂ), iteratedDeriv_const_mul_field (k : ℝ), ih (k - 1)]
      simp
  rw [hf_eq, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma iteratedDeriv_poly_I_mul_zero {c : ℕ → ℂ} {s j : ℕ} (hjs : j ≤ s) :
    iteratedDeriv j (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 s, c k * (Complex.I * (t : ℂ)) ^ k) 0 =
      (j.factorial : ℂ) * c j * Complex.I ^ j * (if j = 0 then 0 else 1) := by
  have hrew : (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 s, c k * (Complex.I * (t : ℂ)) ^ k) =
      fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 s, (c k * Complex.I ^ k) * (t : ℂ) ^ k := by
    ext t
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]; ring
  have hcd : ∀ k ∈ Finset.Icc 1 s,
      ContDiffAt ℝ j (fun t : ℝ ↦ (c k * Complex.I ^ k) * (t : ℂ) ^ k) 0 := fun k _ ↦
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)).contDiffAt.of_le le_top
  rw [hrew, iteratedDeriv_fun_sum hcd]
  have hterm : ∀ k ∈ Finset.Icc 1 s,
      iteratedDeriv j (fun t : ℝ ↦ (c k * Complex.I ^ k) * (t : ℂ) ^ k) 0 =
        if k = j then (j.factorial : ℂ) * c j * Complex.I ^ j else 0 := fun k _ ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow_zero]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      simp [show k ≠ 0 by omega]
  · simp only [hj0, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, hjs⟩) hnot

private lemma measureMomentCumulant_one_zero {μ : Measure ℝ} (hmean : ∫ x : ℝ, x ∂μ = 0) :
    measureMomentCumulant μ 1 = 0 := by
  simpa [measureMomentCumulant_one, moment_def] using hmean

private lemma measureMomentCumulant_two_one {μ : Measure ℝ} (hmean : ∫ x : ℝ, x ∂μ = 0)
    (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    measureMomentCumulant μ 2 = 1 := by
  rw [measureMomentCumulant_two]
  simp only [moment_def, Pi.pow_apply, id_eq, pow_one, hmean, hvar]
  norm_num

/-- For a centered unit-variance probability measure `μ` on `ℝ` with `|·|^s ∈ L¹(μ)` (`s ≥ 2`),
there exists `r₀ > 0` on whose open ball `0 < (charFun μ t).re`, `Complex.log (charFun μ ·)` is
`C^s`, and every `r`-th derivative (`r ≤ s`) of the cumulant-polynomial Taylor remainder is
`o(t ^ (s - r))` as `t → 0`. -/
theorem exists_ball_clog_charFun_isLittleO {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℕ} (hs : 2 ≤ s) (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t ∈ Metric.ball (0 : ℝ) r₀, 0 < (charFun μ t).re) ∧
      ContDiffOn ℝ s (fun t : ℝ ↦ Complex.log (charFun μ t)) (Metric.ball (0 : ℝ) r₀) ∧
      (∀ r ≤ s,
        (fun t : ℝ ↦ iteratedDeriv r (fun y : ℝ ↦ Complex.log (charFun μ y) -
          (-((y ^ 2 / 2 : ℝ) : ℂ) + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
            ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (Complex.I * (y : ℂ)) ^ (ℓ + 2))) t) =o[𝓝 0]
          (fun t : ℝ ↦ t ^ (s - r))) := by
  have hcont : Continuous (fun t : ℝ ↦ (charFun μ t).re) :=
    Complex.continuous_re.comp continuous_charFun
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (charFun μ t).re :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simp : 0 < (charFun μ 0).re))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hφ : ContDiff ℝ s (charFun μ) := contDiff_charFun_of_integrable_abs_pow hint
  have hclog_cd : ContDiffOn ℝ s (fun t : ℝ ↦ Complex.log (charFun μ t)) (Metric.ball 0 r₀) := by
    intro t ht
    have hslit : charFun μ t ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inl (hball ht))
    have hlog : ContDiffAt ℝ s Complex.log (charFun μ t) :=
      (analyticAt_clog hslit).contDiffAt.restrict_scalars ℝ
    exact (hlog.comp t hφ.contDiffAt).contDiffWithinAt
  let P : ℝ → ℂ := fun y ↦ -((y ^ 2 / 2 : ℝ) : ℂ) + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
    ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
      (Complex.I * (y : ℂ)) ^ (ℓ + 2)
  have hP_eq : P = fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 s,
      ((measureMomentCumulant μ j / (j.factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ j := by
    ext y
    dsimp only [P]
    have h12 : Finset.Icc 1 s = insert 1 (insert 2 (Finset.Icc 3 s)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshift : ∑ j ∈ Finset.Icc 3 s,
        ((measureMomentCumulant μ j / (j.factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ j =
        ∑ ℓ ∈ Finset.Icc 1 (s - 2),
          ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (Complex.I * (y : ℂ)) ^ (ℓ + 2) := by
      refine Finset.sum_bij (fun j _ ↦ j - 2) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        (fun ℓ hℓ ↦ ⟨ℓ + 2, ?_, by omega⟩) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · simp only [Finset.mem_Icc] at hℓ ⊢; omega
      · have hj3 := (Finset.mem_Icc.mp hj).1
        rw [show j - 2 + 2 = j by omega]
    rw [h12, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hshift,
      measureMomentCumulant_one_zero hmean, measureMomentCumulant_two_one hmean hvar]
    simp only [Complex.ofReal_zero, zero_div, zero_mul, zero_add, Nat.factorial_two,
      Nat.cast_ofNat]
    have h2 : ((1 / 2 : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ 2 = -((y ^ 2 / 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [h2]
  have hP_cd : ContDiff ℝ ⊤ P := by
    rw [hP_eq]
    refine ContDiff.sum fun k _ ↦ ?_
    exact contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow k)
  let R : ℝ → ℂ := fun y ↦ Complex.log (charFun μ y) - P y
  have hR_cd : ContDiffOn ℝ s R (Metric.ball 0 r₀) :=
    hclog_cd.sub (hP_cd.contDiffOn.of_le le_top)
  refine ⟨r₀, hr₀, fun t ht ↦ hball ht, hclog_cd, fun r hrs ↦ ?_⟩
  have hrR_cd : ContDiffOn ℝ (s - r : ℕ) (iteratedDeriv r R) (Metric.ball 0 r₀) :=
    contDiffOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hR_cd (by omega)
  have hmem : Metric.ball (0 : ℝ) r₀ ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) r₀) (Metric.mem_ball_self hr₀) hrR_cd
  rw [nhdsWithin_eq_nhds.mpr hmem] at htay
  have hpoly0 :
      ∀ t : ℝ, taylorWithinEval (iteratedDeriv r R) (s - r) (Metric.ball 0 r₀) 0 t = 0 := by
    intro t
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ s - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr₀),
      iteratedDeriv_iteratedDeriv]
    have hkr_le : k + r ≤ s := by omega
    have hclog_at : ContDiffAt ℝ (k + r : ℕ) (fun y : ℝ ↦ Complex.log (charFun μ y)) 0 :=
      (contDiffAt_clog_charFun_zero hint).of_le (by exact_mod_cast hkr_le)
    have hP_at : ContDiffAt ℝ (k + r : ℕ) P 0 := hP_cd.contDiffAt.of_le le_top
    have hsub := iteratedDeriv_sub hclog_at hP_at
    change iteratedDeriv (k + r) R 0 = _ at hsub
    have h0 : iteratedDeriv (k + r) R 0 = 0 := by
      rw [hsub, iteratedDeriv_clog_charFun_zero hkr_le hint, hP_eq,
        iteratedDeriv_poly_I_mul_zero hkr_le]
      by_cases hkr0 : k + r = 0
      · simp [hkr0]
      · simp only [hkr0, ↓reduceIte, mul_one, Complex.ofReal_div]
        have hfac : ((k + r).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        rw [mul_div_cancel₀ _ hfac, mul_comm (Complex.I ^ (k + r)), sub_self]
    change ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDeriv (k + r) R 0 = 0
    simp [h0]
  simpa only [hpoly0, sub_zero] using htay

/-- Inner-region `L¹` comparison between `iteratedDeriv m (fun y ↦ (charFun μ (y / √n)) ^ n)`
and `iteratedDeriv m` of the truncated cumulant exponential on `[-ε₀ √n, ε₀ √n]`. -/
theorem exists_radius_charFun_pow_sub_cumulantExp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s m : ℕ} (hs : 2 ≤ s) (hms : m ≤ s) (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ t ∈ Metric.ball (0 : ℝ) ε₀, 0 < (charFun μ t).re) ∧
      ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          ∫ u in Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
            ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u -
              iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
                ∑ ℓ ∈ Finset.Icc 1 (s - 2),
                  ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                    (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
                    (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) u‖ ≤ η := by
  obtain ⟨r₀, hr₀, hre_pos, hclog_cd, hR_o⟩ :=
    exists_ball_clog_charFun_isLittleO hs hint hmean hvar
  let γ : ℕ → ℝ := measureMomentCumulant μ
  let P : ℝ → ℂ := fun y ↦ -((y ^ 2 / 2 : ℝ) : ℂ) + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
    ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ (ℓ + 2)
  let R : ℝ → ℂ := fun y ↦ Complex.log (charFun μ y) - P y
  have hP_cd : ContDiff ℝ ⊤ P := by
    have hp1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
    refine hp1.add (ContDiff.sum fun ℓ _ ↦ ?_)
    exact contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))
  let sumC : ℝ := ∑ ℓ ∈ Finset.Icc 1 (s - 2), |γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)
  have hsumC : 0 ≤ sumC := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hP_der_bound : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ r ∈ Finset.Icc 1 s, ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ,
      |u| ≤ Real.sqrt n →
        ‖iteratedDeriv r (fun y : ℝ ↦ (n : ℂ) * P (y / Real.sqrt n)) u‖ ≤ B₀ * (1 + |u|) := by
    refine ⟨2 + ∑ ℓ ∈ Finset.Icc 1 (s - 2), |γ (ℓ + 2)|, by positivity,
      fun r hr n hn u hu ↦ ?_⟩
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hn_ge : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hscale : (fun y : ℝ ↦ (n : ℂ) * P (y / Real.sqrt n)) =
        fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ) + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
          ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ (ℓ + 2) := by
      ext y
      dsimp only [P]
      rw [mul_add, Finset.mul_sum]
      have hsq : (n : ℂ) * -(((y / Real.sqrt n) ^ 2 / 2 : ℝ) : ℂ) =
          -((y ^ 2 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast n, mul_neg, ← Complex.ofReal_mul]
        congr 2
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hnr]
      change (n : ℂ) * -(((y / Real.sqrt n) ^ 2 / 2 : ℝ) : ℂ) + _ = _
      rw [hsq]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
      have hpow : (Complex.I * ((y / Real.sqrt n : ℝ) : ℂ)) ^ (ℓ + 2) =
          (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ) := by
        push_cast
        rw [div_eq_mul_inv, ← mul_assoc, mul_pow]
      have hinv2 : (n : ℂ) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ) =
          (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_mul]
        congr 1
        calc (n : ℝ) * (Real.sqrt n)⁻¹ ^ (ℓ + 2)
            = ((n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹)) * (Real.sqrt n)⁻¹ ^ ℓ := by
              rw [pow_add, pow_two]; ring
          _ = 1 * (Real.sqrt n)⁻¹ ^ ℓ := by
              rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
          _ = (Real.sqrt n)⁻¹ ^ ℓ := one_mul _
      rw [hpow]
      calc (n : ℂ) * (((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              ((Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ)))
          = ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              ((n : ℂ) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ)) *
              (Complex.I * (y : ℂ)) ^ (ℓ + 2) := by ring
        _ = _ := by rw [hinv2]
    rw [hscale]
    have hcd1 : ContDiffAt ℝ r (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) u := by
      have hq : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2) := by fun_prop
      exact (Complex.ofRealCLM.contDiff.comp hq).neg.contDiffAt.of_le le_top
    have hcd2 : ∀ ℓ ∈ Finset.Icc 1 (s - 2), ContDiffAt ℝ r (fun y : ℝ ↦
        ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ (ℓ + 2)) u := fun ℓ _ ↦
      (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2)))
        |>.contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_add hcd1 (ContDiffAt.sum hcd2), iteratedDeriv_fun_sum hcd2]
    have hterm1 : ‖iteratedDeriv r (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) u‖ ≤ 2 * (1 + |u|) := by
      have hit1 : iteratedDeriv 1 (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) u = -(u : ℂ) := by
        have h : HasDerivAt (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) (-(u : ℂ)) u := by
          have hr : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-u) u := by
            convert (((hasDerivAt_pow 2 u).div_const 2).neg) using 1; ring
          simpa using hr.ofReal_comp
        rw [iteratedDeriv_one]; exact h.deriv
      have hit2 : iteratedDeriv 2 (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) u = -1 := by
        have h1 : iteratedDeriv 1 (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) = fun y : ℝ ↦ -(y : ℂ) :=
          funext fun y ↦ by
            have hd : HasDerivAt (fun z : ℝ ↦ -((z ^ 2 / 2 : ℝ) : ℂ)) (-(y : ℂ)) y := by
              have hr : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y := by
                convert (((hasDerivAt_pow 2 y).div_const 2).neg) using 1; ring
              simpa using hr.ofReal_comp
            rw [iteratedDeriv_one]; exact hd.deriv
        rw [iteratedDeriv_succ, h1]
        have hd : HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) u := by
          simpa using (hasDerivAt_neg' u).ofReal_comp
        exact hd.deriv
      have hit_ge : ∀ k, 3 ≤ k → iteratedDeriv k (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) u = 0 := by
        intro k hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hd1 : deriv (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) = fun y : ℝ ↦ -(y : ℂ) := by
          ext y
          have hr : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y := by
            convert (((hasDerivAt_pow 2 y).div_const 2).neg) using 1; ring
          simpa using hr.ofReal_comp.deriv
        have hd2 : deriv (fun y : ℝ ↦ -(y : ℂ)) = fun _ : ℝ ↦ (-1 : ℂ) := by
          ext y; simpa using (hasDerivAt_neg' y).ofReal_comp.deriv
        rw [show k' + 3 = (k' + 2) + 1 by omega, iteratedDeriv_succ', hd1,
          show k' + 2 = (k' + 1) + 1 by omega, iteratedDeriv_succ', hd2, iteratedDeriv_const]
        simp
      rcases le_or_gt r 2 with hr2 | hr3
      · interval_cases r
        · rw [hit1, norm_neg, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg u]
        · rw [hit2, norm_neg, norm_one]; linarith [abs_nonneg u]
      · rw [hit_ge r hr3, norm_zero]; positivity
    have hterm2 : ∀ ℓ ∈ Finset.Icc 1 (s - 2),
        ‖iteratedDeriv r (fun y : ℝ ↦ ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ (ℓ + 2)) u‖ ≤
          |γ (ℓ + 2)| * (1 + |u|) := fun ℓ hℓ ↦ by
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hpow_it : ∀ (r' k : ℕ), iteratedDeriv r' (fun y : ℝ ↦ (y : ℂ) ^ k) u =
          if r' ≤ k then ((k.descFactorial r' : ℕ) : ℂ) * (u : ℂ) ^ (k - r') else 0 := by
        intro r' k
        induction r' generalizing k with
        | zero => simp
        | succ r'' ih' =>
          have h1 : deriv (fun y : ℝ ↦ (y : ℂ) ^ k) = fun y : ℝ ↦ (k : ℂ) * (y : ℂ) ^ (k - 1) := by
            ext y
            cases k with
            | zero => simp
            | succ k' =>
              simpa using ((hasDerivAt_pow (k' + 1) (y : ℂ)).comp_ofReal).deriv
          rw [iteratedDeriv_succ', h1, iteratedDeriv_const_mul_field (k : ℂ), ih' (k - 1)]
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.add_sub_cancel]
            split_ifs with h1 h2
            · rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ]
              push_cast; ring
            · omega
            · omega
            · ring
      have hfac_eq : iteratedDeriv r (fun y : ℝ ↦
            ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ (ℓ + 2)) u =
          (((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * Complex.I ^ (ℓ + 2)) *
            iteratedDeriv r (fun y : ℝ ↦ (y : ℂ) ^ (ℓ + 2)) u := by
        have heq : (fun y : ℝ ↦ ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (y : ℂ)) ^ (ℓ + 2)) =
            fun y : ℝ ↦ (((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * Complex.I ^ (ℓ + 2)) * (y : ℂ) ^ (ℓ + 2) := by
          ext y; rw [mul_pow]; ring
        rw [heq, iteratedDeriv_const_mul_field]
      rw [hfac_eq, hpow_it r (ℓ + 2)]
      split_ifs with hrℓ
      · simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, one_pow, mul_one, Complex.norm_natCast,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((ℓ + 2).factorial : ℝ)),
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have hdesc : ((ℓ + 2).descFactorial r : ℝ) ≤ ((ℓ + 2).factorial : ℝ) := by
          exact_mod_cast (Nat.le_mul_of_pos_left ((ℓ + 2).descFactorial r)
            (Nat.factorial_pos (ℓ + 2 - r))).trans_eq (Nat.factorial_mul_descFactorial hrℓ)
        have hfac_div : ((ℓ + 2).descFactorial r : ℝ) / ((ℓ + 2).factorial : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr hdesc
        have hpow_le : (Real.sqrt n)⁻¹ ^ ℓ * |u| ^ (ℓ + 2 - r) ≤ 1 + |u| := by
          rcases eq_or_lt_of_le (show 1 ≤ r from hr1) with hr_eq | hr_gt
          · rw [← hr_eq]
            have hpow_sub : |u| ^ (ℓ + 2 - 1) = |u| * |u| ^ ℓ := by
              rw [show ℓ + 2 - 1 = ℓ + 1 by omega, pow_succ']
            rw [hpow_sub, show (Real.sqrt n)⁻¹ ^ ℓ * (|u| * |u| ^ ℓ) =
                |u| * ((Real.sqrt n)⁻¹ * |u|) ^ ℓ by rw [mul_pow]; ring]
            have hratio : (Real.sqrt n)⁻¹ * |u| ≤ 1 := by
              rw [inv_mul_eq_div, div_le_one hn_pos]; exact hu
            calc |u| * ((Real.sqrt n)⁻¹ * |u|) ^ ℓ
                ≤ |u| * 1 := by
                  gcongr; exact pow_le_one₀ (by positivity) hratio
              _ ≤ 1 + |u| := by linarith
          · have hle_l : ℓ + 2 - r ≤ ℓ := by omega
            have h1 : (Real.sqrt n)⁻¹ ^ ℓ ≤ (Real.sqrt n)⁻¹ ^ (ℓ + 2 - r) :=
              pow_le_pow_of_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _))
                (inv_le_one_of_one_le₀ hn_ge) hle_l
            have hratio : (Real.sqrt n)⁻¹ * |u| ≤ 1 := by
              rw [inv_mul_eq_div, div_le_one hn_pos]; exact hu
            calc (Real.sqrt n)⁻¹ ^ ℓ * |u| ^ (ℓ + 2 - r)
                ≤ (Real.sqrt n)⁻¹ ^ (ℓ + 2 - r) * |u| ^ (ℓ + 2 - r) := by gcongr
              _ = ((Real.sqrt n)⁻¹ * |u|) ^ (ℓ + 2 - r) := (mul_pow _ _ _).symm
              _ ≤ 1 := pow_le_one₀ (by positivity) hratio
              _ ≤ 1 + |u| := by linarith [abs_nonneg u]
        calc |γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ) * (Real.sqrt n)⁻¹ ^ ℓ *
              (((ℓ + 2).descFactorial r : ℝ) * |u| ^ (ℓ + 2 - r))
            = |γ (ℓ + 2)| * (((ℓ + 2).descFactorial r : ℝ) / ((ℓ + 2).factorial : ℝ)) *
                ((Real.sqrt n)⁻¹ ^ ℓ * |u| ^ (ℓ + 2 - r)) := by ring
          _ ≤ |γ (ℓ + 2)| * 1 * (1 + |u|) := by gcongr
          _ = |γ (ℓ + 2)| * (1 + |u|) := by ring
      · rw [mul_zero, norm_zero]; positivity
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ 2 * (1 + |u|) + ∑ ℓ ∈ Finset.Icc 1 (s - 2), |γ (ℓ + 2)| * (1 + |u|) :=
          add_le_add hterm1 ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm2))
      _ = (2 + ∑ ℓ ∈ Finset.Icc 1 (s - 2), |γ (ℓ + 2)|) * (1 + |u|) := by
          rw [← Finset.sum_mul, add_mul]
  obtain ⟨B₀, hB₀, hP_bd⟩ := hP_der_bound
  have hR_one8 : ∀ r : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (r ≤ s → ∀ t : ℝ, |t| ≤ δ → ‖iteratedDeriv r R t‖ ≤ (1 / 8 : ℝ) * |t| ^ (s - r)) := by
    intro r
    by_cases hr : r ≤ s
    · have hsr := hR_o r hr
      rw [Asymptotics.isLittleO_iff] at hsr
      have hev := hsr (by norm_num : (0 : ℝ) < 1 / 8)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨δ / 2, half_pos hδ, fun _ t ht ↦ ?_⟩
      have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
      have hb := hball ht_mem
      change ‖iteratedDeriv r R t‖ ≤ (1 / 8 : ℝ) * ‖t ^ (s - r)‖ at hb
      simpa only [Real.norm_eq_abs, abs_pow] using hb
    · exact ⟨1, one_pos, fun hrs ↦ absurd hrs hr⟩
  choose δ₁ hδ₁_pos hR_small using hR_one8
  let δmin : ℝ := min (min r₀ 1)
    ((Finset.range (s + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos s)⟩ δ₁)
  have hδmin_pos : 0 < δmin :=
    lt_min (lt_min hr₀ zero_lt_one) ((Finset.lt_inf'_iff _).mpr fun r _ ↦ hδ₁_pos r)
  have hδmin_le_r₀ : δmin ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδmin_le_one : δmin ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδmin_le_δ₁ : ∀ r ≤ s, δmin ≤ δ₁ r := fun r hr ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  let ε₁ : ℝ := min (δmin / 2) (1 / (8 * (sumC + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hδmin_pos) (by positivity)
  have hε₁_lt_r₀ : ε₁ < r₀ :=
    ((min_le_left _ _).trans_lt (half_lt_self hδmin_pos)).trans_le hδmin_le_r₀
  have hε₁_le_one : ε₁ ≤ 1 :=
    (min_le_left _ _).trans ((half_le_self hδmin_pos.le).trans hδmin_le_one)
  let Kdeg : ℕ := m + s
  have hint_A : Integrable (fun u : ℝ ↦ (1 + |u|) ^ Kdeg * Real.exp (-(u ^ 2 / 4))) :=
    (integrable_one_add_abs_pow_mul_exp_neg_mul_sq Kdeg (b := 1 / 4) (by norm_num)).congr
      (ae_of_all _ fun u ↦ by ring_nf)
  let I_A : ℝ := ∫ u : ℝ, (1 + |u|) ^ Kdeg * Real.exp (-(u ^ 2 / 4))
  have hI_A : 0 ≤ I_A := integral_nonneg fun u ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  let CA : ℝ := (m.factorial : ℝ) * (1 + (B₀ + 1)) ^ m +
    (m.factorial : ℝ) * (m : ℝ) * (1 + (B₀ + 1)) ^ m * (m : ℝ)
  have hCA_pos : 0 < CA := by positivity
  intro η hη
  let η' : ℝ := η / (CA * (I_A + 1))
  have hη'_pos : 0 < η' := div_pos hη (mul_pos hCA_pos (by linarith))
  have hR_eta : ∀ r : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (r ≤ s → ∀ t : ℝ, |t| ≤ δ → ‖iteratedDeriv r R t‖ ≤ η' * |t| ^ (s - r)) := by
    intro r
    by_cases hr : r ≤ s
    · have hsr := hR_o r hr
      rw [Asymptotics.isLittleO_iff] at hsr
      have hev := hsr hη'_pos
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨δ / 2, half_pos hδ, fun _ t ht ↦ ?_⟩
      have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
      have hb := hball ht_mem
      change ‖iteratedDeriv r R t‖ ≤ η' * ‖t ^ (s - r)‖ at hb
      simpa only [Real.norm_eq_abs, abs_pow] using hb
    · exact ⟨1, one_pos, fun hrs ↦ absurd hrs hr⟩
  choose δ₂ hδ₂_pos hR_eta_bd using hR_eta
  let ε₀ : ℝ := min ε₁
    ((Finset.range (s + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos s)⟩ δ₂)
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos ((Finset.lt_inf'_iff _).mpr fun r _ ↦ hδ₂_pos r)
  have hε₀_le_ε₁ : ε₀ ≤ ε₁ := min_le_left _ _
  have hε₀_lt_r₀ : ε₀ < r₀ := hε₀_le_ε₁.trans_lt hε₁_lt_r₀
  have hε₀_le_one : ε₀ ≤ 1 := hε₀_le_ε₁.trans hε₁_le_one
  have hε₀_le_δ₂ : ∀ r ≤ s, ε₀ ≤ δ₂ r := fun r hr ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  refine ⟨ε₀, hε₀_pos, fun t ht ↦ hre_pos t (Metric.ball_subset_ball hε₀_lt_r₀.le ht),
    fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let g₁ : ℝ → ℂ := fun y ↦ (n : ℂ) * Complex.log (charFun μ (y / Real.sqrt n))
  let g₂ : ℝ → ℂ := fun y ↦ (n : ℂ) * P (y / Real.sqrt n)
  have hball_u : ∀ u ∈ Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
      u / Real.sqrt n ∈ Metric.ball (0 : ℝ) r₀ ∧ |u / Real.sqrt n| ≤ ε₀ ∧ |u| ≤ Real.sqrt n := by
    intro u hu
    have hu_abs : |u| ≤ ε₀ * Real.sqrt n := abs_le.mpr hu
    have hdiv : |u / Real.sqrt n| ≤ ε₀ := by
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; exact hu_abs
    refine ⟨?_, hdiv, hu_abs.trans (mul_le_of_le_one_left hn_pos.le hε₀_le_one)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact hdiv.trans_lt hε₀_lt_r₀
  have hg₁_cd : ∀ u ∈ Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
      ContDiffAt ℝ m g₁ u := fun u hu ↦ by
    have ht_mem := (hball_u u hu).1
    have hlog_at : ContDiffAt ℝ m (fun t ↦ Complex.log (charFun μ t)) (u / Real.sqrt n) :=
      ((hclog_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht_mem)).of_le (by exact_mod_cast hms))
    have hlin : ContDiff ℝ ⊤ (fun y : ℝ ↦ y / Real.sqrt n) := by fun_prop
    exact (hlog_at.comp u (hlin.contDiffAt.of_le le_top)).const_smul (n : ℂ)
  have hg₂_cd : ∀ u ∈ Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
      ContDiffAt ℝ m g₂ u := fun u hu ↦ by
    have hlin : ContDiff ℝ ⊤ (fun y : ℝ ↦ y / Real.sqrt n) := by fun_prop
    exact (((hP_cd.comp hlin).contDiffAt).of_le le_top).const_smul (n : ℂ)
  have hpoint : ∀ u ∈ Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ‖iteratedDeriv m (Complex.exp ∘ g₁) u - iteratedDeriv m (Complex.exp ∘ g₂) u‖ ≤
      η / (I_A + 1) * ((1 + |u|) ^ Kdeg * Real.exp (-(u ^ 2 / 4))) := by
    intro u hu
    obtain ⟨_, hdiv, hu_rn⟩ := hball_u u hu
    have hdiff_r : ∀ r ≤ s,
        (∀ t : ℝ, |t| ≤ δ₁ r → ‖iteratedDeriv r R t‖ ≤ (1 / 8 : ℝ) * |t| ^ (s - r)) →
        (∀ t : ℝ, |t| ≤ δ₂ r → ‖iteratedDeriv r R t‖ ≤ η' * |t| ^ (s - r)) →
        ‖iteratedDeriv r (g₁ - g₂) u‖ ≤ (min (1 / 8 : ℝ) η') *
          (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) := by
      intro r hrs h1 h2
      have hscale : (g₁ - g₂) = fun y : ℝ ↦ (n : ℂ) * R ((Real.sqrt n)⁻¹ * y) := by
        ext y; simp [g₁, g₂, R, div_eq_inv_mul, mul_sub]
      rw [hscale, iteratedDeriv_const_mul_field (n : ℂ), TauCeti.iteratedDeriv_comp_mul_left]
      rw [norm_mul, norm_smul, norm_pow, Complex.norm_natCast,
        Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos]
      have hR_bd : ‖iteratedDeriv r R ((Real.sqrt n)⁻¹ * u)‖ ≤
          min (1 / 8 : ℝ) η' * |(Real.sqrt n)⁻¹ * u| ^ (s - r) := by
        rw [show (Real.sqrt n)⁻¹ * u = u / Real.sqrt n by ring,
          min_mul_of_nonneg _ _ (pow_nonneg (abs_nonneg _) _)]
        exact le_min (h1 _ (hdiv.trans (hε₀_le_ε₁.trans ((min_le_left _ _).trans
          ((half_le_self hδmin_pos.le).trans (hδmin_le_δ₁ r hrs))))))
          (h2 _ (hdiv.trans (hε₀_le_δ₂ r hrs)))
      have hn_pow : (n : ℝ) * (Real.sqrt n)⁻¹ ^ r * (Real.sqrt n)⁻¹ ^ (s - r) =
          (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) := by
        rw [mul_assoc, ← pow_add, show r + (s - r) = s by omega, inv_pow,
          ← Real.rpow_natCast (Real.sqrt n) s, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]
        congr 1; ring
      calc (n : ℝ) * ((Real.sqrt n)⁻¹ ^ r * ‖iteratedDeriv r R ((Real.sqrt n)⁻¹ * u)‖)
          ≤ (n : ℝ) * ((Real.sqrt n)⁻¹ ^ r *
              (min (1 / 8 : ℝ) η' * |(Real.sqrt n)⁻¹ * u| ^ (s - r))) := by gcongr
        _ = min (1 / 8 : ℝ) η' *
              ((n : ℝ) * (Real.sqrt n)⁻¹ ^ r * (Real.sqrt n)⁻¹ ^ (s - r)) * |u| ^ (s - r) := by
            rw [abs_mul, abs_inv, abs_of_pos hn_pos, mul_pow]; ring
        _ = min (1 / 8 : ℝ) η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) := by
            rw [hn_pow]
    have hdiff_bd : ∀ r ≤ s, ‖iteratedDeriv r (g₁ - g₂) u‖ ≤
        min (1 / 8 : ℝ) η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) :=
      fun r hrs ↦ hdiff_r r hrs (hR_small r hrs) (hR_eta_bd r hrs)
    have hg₂_re : (g₂ u).re ≤ -(3 / 8 : ℝ) * u ^ 2 := by
      have hscale : g₂ u = -((u ^ 2 / 2 : ℝ) : ℂ) + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
          ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (u : ℂ)) ^ (ℓ + 2) := by
        dsimp only [g₂, P]
        rw [mul_add, Finset.mul_sum]
        have hsq : (n : ℂ) * -(((u / Real.sqrt n) ^ 2 / 2 : ℝ) : ℂ) =
            -((u ^ 2 / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast n, mul_neg, ← Complex.ofReal_mul]
          congr 2
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hnr]
        rw [hsq]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
        have hpow : (Complex.I * ((u / Real.sqrt n : ℝ) : ℂ)) ^ (ℓ + 2) =
            (Complex.I * (u : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ) := by
          push_cast
          rw [div_eq_mul_inv, ← mul_assoc, mul_pow]
        have hinv2 : (n : ℂ) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ) =
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast n, ← Complex.ofReal_mul]
          congr 1
          calc (n : ℝ) * (Real.sqrt n)⁻¹ ^ (ℓ + 2)
              = ((n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹)) * (Real.sqrt n)⁻¹ ^ ℓ := by
                rw [pow_add, pow_two]; ring
            _ = 1 * (Real.sqrt n)⁻¹ ^ ℓ := by
                rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
                  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
            _ = (Real.sqrt n)⁻¹ ^ ℓ := one_mul _
        rw [hpow]
        calc (n : ℂ) * (((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                ((Complex.I * (u : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ)))
            = ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                ((n : ℂ) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ)) *
                (Complex.I * (u : ℂ)) ^ (ℓ + 2) := by ring
          _ = _ := by rw [hinv2]
      have hsum_bd : ‖∑ ℓ ∈ Finset.Icc 1 (s - 2),
          ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (u : ℂ)) ^ (ℓ + 2)‖ ≤
          (1 / 8 : ℝ) * u ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ ℓ ∈ Finset.Icc 1 (s - 2),
            ‖((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) * (Complex.I * (u : ℂ)) ^ (ℓ + 2)‖ ≤
              (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) * ε₁ * u ^ 2 := fun ℓ hℓ ↦ by
          have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hfac_pos : (0 : ℝ) < ((ℓ + 2).factorial : ℝ) := by positivity
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, one_mul, abs_div, abs_of_pos hfac_pos,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          rw [pow_add, sq_abs u]
          have hrat : (Real.sqrt n)⁻¹ ^ ℓ * |u| ^ ℓ ≤ ε₁ := by
            rw [← mul_pow]
            calc ((Real.sqrt n)⁻¹ * |u|) ^ ℓ ≤ ε₁ ^ ℓ :=
                  pow_le_pow_left₀ (by positivity)
                    (by
                      rw [← div_eq_inv_mul, ← abs_of_pos hn_pos, ← abs_div]
                      exact hdiv.trans hε₀_le_ε₁) ℓ
              _ ≤ ε₁ ^ 1 := pow_le_pow_of_le_one hε₁_pos.le hε₁_le_one hℓ1
              _ = ε₁ := pow_one _
          calc (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) * (Real.sqrt n)⁻¹ ^ ℓ * (|u| ^ ℓ * u ^ 2)
              = (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) * ((Real.sqrt n)⁻¹ ^ ℓ * |u| ^ ℓ) *
                  u ^ 2 := by ring
            _ ≤ (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) * ε₁ * u ^ 2 := by gcongr
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        change sumC * ε₁ * u ^ 2 ≤ (1 / 8 : ℝ) * u ^ 2
        have hε₁_bd : sumC * ε₁ ≤ 1 / 8 := by
          calc sumC * ε₁ ≤ sumC * (1 / (8 * (sumC + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hsumC
            _ ≤ 1 / 8 := by rw [div_eq_mul_inv]; field_simp; linarith [hsumC]
        exact mul_le_mul_of_nonneg_right hε₁_bd (sq_nonneg u)
      rw [hscale, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      linarith [(Complex.re_le_norm _).trans hsum_bd]
    have hg_diff0 : ‖(g₁ - g₂) u‖ ≤ (1 / 8 : ℝ) * u ^ 2 := by
      have h0 := hdiff_bd 0 (Nat.zero_le s)
      rw [iteratedDeriv_zero, Nat.sub_zero] at h0
      have hpow : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ s =
          u ^ 2 * (|u| / Real.sqrt n) ^ (s - 2) := by
        rw [← sq_abs u, div_pow]
        have h2s : (s : ℕ) = 2 + (s - 2) := by omega
        conv_lhs => rhs; rw [h2s, pow_add]
        rw [show (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (|u| ^ 2 * |u| ^ (s - 2)) =
            |u| ^ 2 * ((n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - 2)) by ring]
        congr 1
        have heq : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) = ((Real.sqrt n) ^ (s - 2))⁻¹ := by
          rw [← Real.rpow_natCast (Real.sqrt n) (s - 2), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
          congr 1; push_cast [Nat.cast_sub hs]; ring
        rw [heq, div_eq_inv_mul]
      have hdiv' : |u| / Real.sqrt n ≤ 1 := by
        have := hdiv.trans hε₀_le_one
        rwa [abs_div, abs_of_pos hn_pos] at this
      have hpow_le : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ s ≤ u ^ 2 := by
        rw [hpow]
        exact mul_le_of_le_one_right (sq_nonneg u) (pow_le_one₀ (by positivity) hdiv')
      calc ‖(g₁ - g₂) u‖
          ≤ min (1 / 8 : ℝ) η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ s := h0
        _ ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ s) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (1 / 8 : ℝ) * u ^ 2 := by gcongr
    have hg₁_re : (g₁ u).re ≤ -(1 / 4 : ℝ) * u ^ 2 := by
      have hre : (g₁ u).re - (g₂ u).re ≤ ‖g₁ u - g₂ u‖ := by
        simpa [Complex.sub_re] using Complex.re_le_norm (g₁ u - g₂ u)
      have hdiff0' : ‖g₁ u - g₂ u‖ ≤ (1 / 8 : ℝ) * u ^ 2 := hg_diff0
      linarith
    have hg₁_der : ∀ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r g₁ u‖ ≤ (B₀ + 1) * (1 + |u|) := by
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrs : r ≤ s := (Finset.mem_Icc.mp hr).2.trans hms
      have hsplit : g₁ = g₂ + (g₁ - g₂) := by ext y; simp
      have hsub_at : ContDiffAt ℝ r (g₁ - g₂) u :=
        ((hg₁_cd u hu).sub (hg₂_cd u hu)).of_le (by exact_mod_cast (Finset.mem_Icc.mp hr).2)
      have h2_at : ContDiffAt ℝ r g₂ u :=
        (hg₂_cd u hu).of_le (by exact_mod_cast (Finset.mem_Icc.mp hr).2)
      have hit_eq :
          iteratedDeriv r g₁ u = iteratedDeriv r g₂ u + iteratedDeriv r (g₁ - g₂) u := by
        conv_lhs => rw [hsplit]
        exact iteratedDeriv_add h2_at hsub_at
      have hd_le : ‖iteratedDeriv r (g₁ - g₂) u‖ ≤ 1 + |u| := by
        have hdb := hdiff_bd r hrs
        have hstep : min (1 / 8 : ℝ) η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) ≤
            1 + |u| := by
          have hle1 : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) ≤ 1 + |u| := by
            rcases eq_or_lt_of_le hr1 with rfl | hr2
            · have hpow_le : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - 1) ≤ |u| := by
                have hsr : s - 1 = (s - 2) + 1 := by omega
                rw [hsr, pow_succ, ← mul_assoc, mul_comm _ (|u| ^ (s - 2)), mul_assoc]
                have hdiv_le : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - 2) ≤ 1 := by
                  have heq : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) =
                      ((Real.sqrt n) ^ ((s - 2 : ℕ) : ℝ))⁻¹ := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n),
                      ← Real.rpow_neg (Nat.cast_nonneg n)]
                    congr 1; push_cast [Nat.cast_sub hs]; ring
                  rw [heq, ← Real.rpow_natCast |u| (s - 2), mul_comm, ← div_eq_mul_inv,
                    ← Real.div_rpow (abs_nonneg u) (Real.sqrt_nonneg n), Real.rpow_natCast]
                  have hdiv' : |u| / Real.sqrt n ≤ 1 := by
                    have := hdiv.trans hε₀_le_one
                    rwa [abs_div, abs_of_pos hn_pos] at this
                  exact pow_le_one₀ (by positivity) hdiv'
                calc |u| ^ (s - 2) * ((n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u|)
                    = ((n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - 2)) * |u| := by ring
                  _ ≤ 1 * |u| := by gcongr
                  _ = |u| := one_mul _
              exact hpow_le.trans (by linarith)
            · have hsr : s - r ≤ s - 2 := by omega
              have hdiv_le : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) ≤ 1 := by
                have hn_ge : (1 : ℝ) ≤ Real.sqrt n :=
                  Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
                have hpow_le : |u| ^ (s - r) ≤ (Real.sqrt n) ^ (s - r) :=
                  pow_le_pow_left₀ (abs_nonneg u) hu_rn (s - r)
                have hpow_le2 : (Real.sqrt n) ^ (s - r) ≤ (Real.sqrt n) ^ (s - 2) :=
                  pow_le_pow_right₀ hn_ge hsr
                have heq : (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) = ((Real.sqrt n) ^ (s - 2))⁻¹ := by
                  rw [← Real.rpow_natCast (Real.sqrt n) (s - 2), Real.sqrt_eq_rpow,
                    ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
                  congr 1; push_cast [Nat.cast_sub hs]; ring
                rw [heq]
                calc ((Real.sqrt n) ^ (s - 2))⁻¹ * |u| ^ (s - r)
                    ≤ ((Real.sqrt n) ^ (s - 2))⁻¹ * (Real.sqrt n) ^ (s - 2) :=
                      mul_le_mul_of_nonneg_left (hpow_le.trans hpow_le2) (by positivity)
                  _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ hn_pos.ne')
              exact hdiv_le.trans (by linarith [abs_nonneg u])
          calc min (1 / 8 : ℝ) η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r)
              ≤ 1 * ((n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by norm_num))
                  (by positivity)
            _ ≤ 1 + |u| := by linarith
        exact hdb.trans hstep
      rw [hit_eq]
      refine (norm_add_le _ _).trans ?_
      have h2_le := hP_bd r (Finset.mem_Icc.mpr ⟨hr1, hrs⟩) n hn u hu_rn
      linarith
    have hg₂_der : ∀ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r g₂ u‖ ≤ (B₀ + 1) * (1 + |u|) :=
      fun r hr ↦ (hP_bd r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        (Finset.mem_Icc.mp hr).2.trans hms⟩) n hn u hu_rn).trans
        (by nlinarith [abs_nonneg u])
    have hcomp := norm_iteratedDeriv_comp_exp_sub_le (hg₁_cd u hu) (hg₂_cd u hu)
      (mul_nonneg (by positivity) (by positivity)) hg₁_der hg₂_der
    have hexp_diff : ‖Complex.exp (g₁ u) - Complex.exp (g₂ u)‖ ≤
        η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ s * Real.exp (-(u ^ 2 / 4)) := by
      have hre_max : max (g₁ u).re (g₂ u).re ≤ -(u ^ 2 / 4) :=
        max_le (by linarith [sq_nonneg u]) (by linarith [sq_nonneg u])
      have h0 := hdiff_bd 0 (Nat.zero_le s)
      rw [iteratedDeriv_zero, Nat.sub_zero] at h0
      calc ‖Complex.exp (g₁ u) - Complex.exp (g₂ u)‖
          ≤ ‖g₁ u - g₂ u‖ * Real.exp (max (g₁ u).re (g₂ u).re) := norm_cexp_sub_cexp_le _ _
        _ ≤ (η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ s) * Real.exp (-(u ^ 2 / 4)) := by
            gcongr
            exact h0.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity))
    have hexp_g₂ : ‖Complex.exp (g₂ u)‖ ≤ Real.exp (-(u ^ 2 / 4)) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg u])
    have h1B_pow : (1 + (B₀ + 1) * (1 + |u|)) ^ m ≤ (1 + (B₀ + 1)) ^ m * (1 + |u|) ^ m := by
      have hlin : 1 + (B₀ + 1) * (1 + |u|) ≤ (1 + (B₀ + 1)) * (1 + |u|) := by
        nlinarith [abs_nonneg u]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin m
    have hsum_diffs : ∑ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r (g₁ - g₂) u‖ ≤
        (m : ℝ) * (η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s) := by
      have hterm : ∀ r ∈ Finset.Icc 1 m,
          ‖iteratedDeriv r (g₁ - g₂) u‖ ≤
            η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s := fun r hr ↦ by
        have hrs : r ≤ s := (Finset.mem_Icc.mp hr).2.trans hms
        refine (hdiff_bd r hrs).trans ?_
        calc min (1 / 8 : ℝ) η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r)
            ≤ η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * |u| ^ (s - r) := by
              gcongr; exact min_le_right _ _
          _ ≤ η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s := by
              gcongr
              exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) (s - r)).trans
                (pow_le_pow_right₀ (by linarith [abs_nonneg u]) (Nat.sub_le s r))
      calc ∑ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r (g₁ - g₂) u‖
          ≤ ∑ _ ∈ Finset.Icc 1 m, η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s :=
            Finset.sum_le_sum hterm
        _ = (m : ℝ) * (η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hcancel : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) = 1 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn), add_neg_cancel, Real.rpow_zero]
    have hpow_u : |u| ^ s ≤ (1 + |u|) ^ s := pow_le_pow_left₀ (abs_nonneg _) (by linarith) s
    have hpow_ms : (1 + |u|) ^ m * (1 + |u|) ^ s = (1 + |u|) ^ Kdeg := by
      rw [← pow_add]
    calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          ‖iteratedDeriv m (Complex.exp ∘ g₁) u - iteratedDeriv m (Complex.exp ∘ g₂) u‖
        ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            ((m.factorial : ℝ) * ((1 + (B₀ + 1)) ^ m * (1 + |u|) ^ m) *
              (η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s * Real.exp (-(u ^ 2 / 4))) +
              (m.factorial : ℝ) * (m : ℝ) * ((1 + (B₀ + 1)) ^ m * (1 + |u|) ^ m) *
                ((m : ℝ) * (η' * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2)) * (1 + |u|) ^ s)) *
                Real.exp (-(u ^ 2 / 4))) := by
          gcongr
          refine hcomp.trans ?_
          gcongr
          exact hexp_diff.trans (by gcongr)
      _ = CA * η' * ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 2) / 2))) *
            ((1 + |u|) ^ m * (1 + |u|) ^ s) * Real.exp (-(u ^ 2 / 4)) := by
          dsimp only [CA]; ring
      _ = (η / (I_A + 1)) * ((1 + |u|) ^ Kdeg * Real.exp (-(u ^ 2 / 4))) := by
          rw [hcancel, hpow_ms]
          dsimp only [η']
          have hI1 : I_A + 1 ≠ 0 := by linarith
          field_simp [hCA_pos.ne', hI1]
  have hcf_eq : ∀ u ∈ Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
      iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u =
        iteratedDeriv m (Complex.exp ∘ g₁) u := by
    intro u hu
    have hmem_open : u ∈ Metric.ball (0 : ℝ) (r₀ * Real.sqrt n) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.mpr hu).trans_lt (mul_lt_mul_of_pos_right hε₀_lt_r₀ hn_pos)
    have hev : (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) =ᶠ[𝓝 u] (Complex.exp ∘ g₁) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem_open] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have hy_ball : y / Real.sqrt n ∈ Metric.ball (0 : ℝ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos,
          div_lt_iff₀ hn_pos]
        exact hy
      have hne : charFun μ (y / Real.sqrt n) ≠ 0 := by
        intro h0
        have hpos := hre_pos _ hy_ball
        rw [h0, Complex.zero_re] at hpos
        exact lt_irrefl _ hpos
      dsimp only [Function.comp_apply, g₁]
      rw [Complex.exp_natCast_mul, Complex.exp_log hne]
    exact hev.iteratedDeriv_eq m
  have hg₂_eq : (Complex.exp ∘ g₂) = fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
      ∑ ℓ ∈ Finset.Icc 1 (s - 2),
        ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
          (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
          (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) := by
    ext y
    dsimp only [Function.comp_apply, g₂, P]
    congr 1
    rw [mul_add, Finset.mul_sum]
    have hsq : (n : ℂ) * -(((y / Real.sqrt n) ^ 2 / 2 : ℝ) : ℂ) =
        -((y ^ 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, mul_neg, ← Complex.ofReal_mul]
      congr 2
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnr]
    rw [hsq]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    have hpow : (Complex.I * ((y / Real.sqrt n : ℝ) : ℂ)) ^ (ℓ + 2) =
        (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ) := by
      push_cast
      rw [div_eq_mul_inv, ← mul_assoc, mul_pow]
    have hinv2 : (n : ℂ) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ) =
        (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_mul]
      congr 1
      calc (n : ℝ) * (Real.sqrt n)⁻¹ ^ (ℓ + 2)
          = ((n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹)) * (Real.sqrt n)⁻¹ ^ ℓ := by
            rw [pow_add, pow_two]; ring
        _ = 1 * (Real.sqrt n)⁻¹ ^ ℓ := by
            rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
        _ = (Real.sqrt n)⁻¹ ^ ℓ := one_mul _
    rw [hpow]
    calc (n : ℂ) * (((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            ((Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ)))
        = ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            ((n : ℂ) * (((Real.sqrt n)⁻¹ ^ (ℓ + 2) : ℝ) : ℂ)) *
            (Complex.I * (y : ℂ)) ^ (ℓ + 2) := by ring
      _ = ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) := by
          rw [hinv2]; ring
  have hint_lhs : Integrable (fun u : ℝ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      ‖iteratedDeriv m (Complex.exp ∘ g₁) u - iteratedDeriv m (Complex.exp ∘ g₂) u‖)
      (volume.restrict (Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n))) := by
    have hcont1 : ContinuousOn (iteratedDeriv m (Complex.exp ∘ g₁))
        (Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n)) := by
      intro u hu
      have hopen : IsOpen (Metric.ball (0 : ℝ) (r₀ * Real.sqrt n)) := Metric.isOpen_ball
      have hmem_open : u ∈ Metric.ball (0 : ℝ) (r₀ * Real.sqrt n) := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        have hu_abs : |u| ≤ ε₀ * Real.sqrt n := abs_le.mpr hu
        exact hu_abs.trans_lt (mul_lt_mul_of_pos_right hε₀_lt_r₀ hn_pos)
      have hcd_open : ContDiffOn ℝ m (Complex.exp ∘ g₁) (Metric.ball 0 (r₀ * Real.sqrt n)) := by
        intro y hy
        have hy_ball : y / Real.sqrt n ∈ Metric.ball (0 : ℝ) r₀ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy ⊢
          rwa [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
        have hlog_at : ContDiffAt ℝ m (fun t ↦ Complex.log (charFun μ t)) (y / Real.sqrt n) :=
          ((hclog_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)).of_le
            (by exact_mod_cast hms))
        have hlin : ContDiff ℝ ⊤ (fun z : ℝ ↦ z / Real.sqrt n) := by fun_prop
        have hg_at : ContDiffAt ℝ m g₁ y :=
          (hlog_at.comp y (hlin.contDiffAt.of_le le_top)).const_smul (n : ℂ)
        exact hg_at.cexp.contDiffWithinAt
      exact ((hcd_open.continuousOn_iteratedDerivWithin (by exact_mod_cast le_rfl)
        hopen.uniqueDiffOn).congr
        (fun y hy ↦ (iteratedDerivWithin_of_isOpen hopen hy).symm)).continuousAt
          (hopen.mem_nhds hmem_open) |>.continuousWithinAt
    have hcont2 : Continuous (iteratedDeriv m (Complex.exp ∘ g₂)) := by
      have hg₂_all : ContDiff ℝ ⊤ (Complex.exp ∘ g₂) := by
        have hlin : ContDiff ℝ ⊤ (fun y : ℝ ↦ y / Real.sqrt n) := by fun_prop
        exact Complex.contDiff_exp.comp (((hP_cd.comp hlin).const_smul (n : ℂ)))
      exact hg₂_all.continuous_iteratedDeriv m (by simp)
    exact (continuousOn_const.mul (hcont1.sub hcont2.continuousOn).norm).integrableOn_Icc
  have hbound_int := setIntegral_mono_on hint_lhs
    ((hint_A.const_mul (η / (I_A + 1))).integrableOn) measurableSet_Icc hpoint
  have hle_tot : ∫ u in Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n),
        (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          ‖iteratedDeriv m (Complex.exp ∘ g₁) u - iteratedDeriv m (Complex.exp ∘ g₂) u‖ ≤
      η := by
    refine hbound_int.trans ?_
    refine (setIntegral_le_integral (hint_A.const_mul _) (ae_of_all _ fun u ↦
      mul_nonneg (div_nonneg hη.le (by linarith))
        (mul_nonneg (by positivity) (Real.exp_pos _).le))).trans ?_
    rw [integral_const_mul]
    calc (η / (I_A + 1)) * I_A ≤ (η / (I_A + 1)) * (I_A + 1) := by
          gcongr; linarith
      _ = η := div_mul_cancel₀ η (by linarith)
  have hcongr : Set.EqOn
      (fun u ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u -
          iteratedDeriv m (Complex.exp ∘ g₂) u‖)
      (fun u ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ‖iteratedDeriv m (Complex.exp ∘ g₁) u - iteratedDeriv m (Complex.exp ∘ g₂) u‖)
      (Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n)) := by
    intro u hu
    dsimp only; rw [hcf_eq u hu]
  rw [← integral_const_mul, ← hg₂_eq]
  exact (setIntegral_congr_fun measurableSet_Icc hcongr).symm ▸ hle_tot

end ProbabilityTheory
