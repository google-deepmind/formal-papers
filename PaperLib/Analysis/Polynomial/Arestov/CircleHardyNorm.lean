module

public import PaperLib.Analysis.Polynomial.Flat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Integral

/-!
# Unit-Circle Hardy Mean Norms ($0 \le q < \infty$) and Mahler Measure Convergence

This module defines the unit-circle Hardy mean norm $H^q(\mathbb{T})$ for $0 \le q < \infty$
(`Polynomial.circleHardyNorm`), extending `Polynomial.circleLpNorm` continuously to $q = 0$ via
the Mahler measure (`Polynomial.mahlerMeasure`), establishes basic algebraic and positivity
properties, proves Jensen's lower bound `p.mahlerMeasure ≤ p.circleLpNorm q` and monotonicity
in $q \ge 0$, and proves right-continuity at $q = 0$.

## Main declarations

- `Polynomial.circleHardyNorm`, `Polynomial.circleHardyNorm_def`,
  `Polynomial.circleHardyNorm_zero_exp`, `Polynomial.circleHardyNorm_of_pos`,
  `Polynomial.circleHardyNorm_of_nonpos`, `Polynomial.circleHardyNorm_nonneg`,
  `Polynomial.circleHardyNorm_zero`, `Polynomial.circleHardyNorm_neg`,
  `Polynomial.circleHardyNorm_C`, `Polynomial.circleHardyNorm_monomial`,
  `Polynomial.circleHardyNorm_X_pow`, `Polynomial.circleHardyNorm_one`,
  `Polynomial.circleHardyNorm_X`, `Polynomial.circleHardyNorm_smul`,
  `Polynomial.circleHardyNorm_C_mul`, `Polynomial.ae_norm_eval_circleMap_pos`,
  `Polynomial.mahlerMeasure_le_circleLpNorm`, `Polynomial.circleHardyNorm_mono`,
  `Polynomial.circleHardyNorm_eq_zero_iff`, `Polynomial.circleHardyNorm_pos_iff`,
  `Polynomial.circleHardyNorm_one_add_X_pos`,
  `Polynomial.tendsto_circleLpNorm_nhdsWithin_zero`,
  `Polynomial.continuousWithinAt_circleHardyNorm_zero`.

## References

* Nisar. A. Rather, Suhail Gulzar, K. A. Thakur, *Zygmund-type inequalities for an operator
  preserving inequalities between polynomials*, arXiv:1304.0444 (2013) (source licensed under
  CC-PDDC).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real Topology

namespace Polynomial

/-- The unit-circle Hardy mean norm $\|p\|_{H^q(\mathbb{T})}$ for $0 \le q < \infty$, defined
as `p.circleLpNorm q` for $q > 0$ and `p.mahlerMeasure` for $q \le 0$. -/
def circleHardyNorm (p : ℂ[X]) (q : ℝ) : ℝ :=
  if 0 < q then p.circleLpNorm q else p.mahlerMeasure

/-- Unfolding equation for `Polynomial.circleHardyNorm`. -/
theorem circleHardyNorm_def (p : ℂ[X]) (q : ℝ) :
    p.circleHardyNorm q = if 0 < q then p.circleLpNorm q else p.mahlerMeasure := rfl

/-- At exponent $q = 0$, `p.circleHardyNorm 0` equals `p.mahlerMeasure`. -/
@[simp, grind =] theorem circleHardyNorm_zero_exp (p : ℂ[X]) :
    p.circleHardyNorm 0 = p.mahlerMeasure := by
  simp [circleHardyNorm_def]

/-- For $q > 0$, `p.circleHardyNorm q` coincides with `p.circleLpNorm q`. -/
theorem circleHardyNorm_of_pos (p : ℂ[X]) {q : ℝ} (hq : 0 < q) :
    p.circleHardyNorm q = p.circleLpNorm q :=
  ite_eq_left hq

/-- For $q \le 0$, `p.circleHardyNorm q` coincides with `p.mahlerMeasure`. -/
theorem circleHardyNorm_of_nonpos (p : ℂ[X]) {q : ℝ} (hq : q ≤ 0) :
    p.circleHardyNorm q = p.mahlerMeasure :=
  ite_eq_right (not_lt_of_ge hq)

/-- The unit-circle Hardy mean norm is nonnegative. -/
theorem circleHardyNorm_nonneg (p : ℂ[X]) (q : ℝ) : 0 ≤ p.circleHardyNorm q := by
  by_cases hq : 0 < q
  · rw [circleHardyNorm_of_pos p hq]
    exact p.circleLpNorm_nonneg q
  · rw [circleHardyNorm_of_nonpos p (not_lt.mp hq)]
    exact p.mahlerMeasure_nonneg

/-- The zero polynomial has unit-circle Hardy mean norm zero for every $q \in \mathbb{R}$. -/
@[simp, grind =] theorem circleHardyNorm_zero (q : ℝ) : (0 : ℂ[X]).circleHardyNorm q = 0 := by
  by_cases hq : 0 < q
  · simp [circleHardyNorm_of_pos _ hq, hq]
  · simp [circleHardyNorm_of_nonpos _ (not_lt.mp hq)]

private theorem mahlerMeasure_neg_eq (p : ℂ[X]) : (-p).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  · have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [mahlerMeasure_def_of_ne_zero hnp, mahlerMeasure_def_of_ne_zero hp]
    simp

/-- Negating a polynomial preserves its unit-circle Hardy mean norm. -/
@[simp, grind =] theorem circleHardyNorm_neg (p : ℂ[X]) (q : ℝ) :
    (-p).circleHardyNorm q = p.circleHardyNorm q := by
  by_cases hq : 0 < q
  · simp [circleHardyNorm_of_pos _ hq]
  · simp [circleHardyNorm_of_nonpos _ (not_lt.mp hq), mahlerMeasure_neg_eq]

/-- The unit-circle Hardy mean norm of a constant polynomial equals the modulus of its constant. -/
@[simp, grind =] theorem circleHardyNorm_C (c : ℂ) (q : ℝ) :
    (C c).circleHardyNorm q = ‖c‖ := by
  by_cases hq : 0 < q
  · simp [circleHardyNorm_of_pos _ hq, hq]
  · simp [circleHardyNorm_of_nonpos _ (not_lt.mp hq)]

private theorem mahlerMeasure_monomial_eq (n : ℕ) (c : ℂ) :
    (monomial n c).mahlerMeasure = ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hm : monomial n c ≠ 0 := fun h ↦
      hc (by simpa using congrArg (fun p : ℂ[X] ↦ p.coeff n) h)
    rw [mahlerMeasure_def_of_ne_zero hm]
    have hlog : (2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
        Real.log ‖(monomial n c).eval (circleMap 0 1 x)‖ = Real.log ‖c‖ := by
      simpa [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul] using
        logMahlerMeasure_monomial n c
    rw [hlog, Real.exp_log (norm_pos_iff.mpr hc)]

/-- The unit-circle Hardy mean norm of a monomial equals the modulus of its coefficient. -/
@[simp, grind =] theorem circleHardyNorm_monomial (n : ℕ) (c : ℂ) (q : ℝ) :
    (monomial n c).circleHardyNorm q = ‖c‖ := by
  by_cases hq : 0 < q
  · simp [circleHardyNorm_of_pos _ hq, hq]
  · simp [circleHardyNorm_of_nonpos _ (not_lt.mp hq), mahlerMeasure_monomial_eq]

/-- Every monomial power $X^n \in \mathbb{C}[X]$ has unit-circle Hardy mean norm $1$. -/
@[simp, grind =] theorem circleHardyNorm_X_pow (n : ℕ) (q : ℝ) :
    (X ^ n : ℂ[X]).circleHardyNorm q = 1 := by
  rw [← monomial_one_right_eq_X_pow, circleHardyNorm_monomial, norm_one]

/-- The constant polynomial $1 \in \mathbb{C}[X]$ has unit-circle Hardy mean norm $1$. -/
@[simp, grind =] theorem circleHardyNorm_one (q : ℝ) : (1 : ℂ[X]).circleHardyNorm q = 1 := by
  rw [← C_1, circleHardyNorm_C, norm_one]

/-- The indeterminate $X \in \mathbb{C}[X]$ has unit-circle Hardy mean norm $1$. -/
@[simp, grind =] theorem circleHardyNorm_X (q : ℝ) : (X : ℂ[X]).circleHardyNorm q = 1 := by
  rw [← monomial_one_one_eq_X, circleHardyNorm_monomial, norm_one]

/-- Scalar homogeneity of `Polynomial.circleHardyNorm` over any normed scalar field acting on
$\mathbb{C}$. -/
theorem circleHardyNorm_smul {K : Type*} [NormedField K] [NormedAlgebra K ℂ] (c : K) (p : ℂ[X])
    (q : ℝ) : (c • p).circleHardyNorm q = ‖c‖ * p.circleHardyNorm q := by
  by_cases hq : 0 < q
  · rw [circleHardyNorm_of_pos _ hq, circleHardyNorm_of_pos p hq, circleLpNorm_smul c p hq]
  · rw [circleHardyNorm_of_nonpos _ (not_lt.mp hq), circleHardyNorm_of_nonpos p (not_lt.mp hq),
      Algebra.smul_def, IsScalarTower.algebraMap_apply K ℂ ℂ[X], algebraMap_eq,
      mahlerMeasure_mul, mahlerMeasure_const, norm_algebraMap']

/-- Left multiplication by a constant polynomial scales `circleHardyNorm` by the modulus of the
constant. -/
@[simp, grind =] theorem circleHardyNorm_C_mul (c : ℂ) (p : ℂ[X]) (q : ℝ) :
    (C c * p).circleHardyNorm q = ‖c‖ * p.circleHardyNorm q := by
  rw [← smul_eq_C_mul, circleHardyNorm_smul]

/-- For a nonzero polynomial $p \in \mathbb{C}[X]$, $|p(e^{i\theta})| > 0$ almost everywhere on
$(0, 2\pi]$. -/
theorem ae_norm_eval_circleMap_pos {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π)),
      0 < ‖p.eval (circleMap 0 1 θ)‖ := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  refine Set.Finite.measure_zero ?_ _
  simp only [norm_pos_iff, ne_eq, Set.compl_ofPred, Classical.not_imp, Decidable.not_not]
  refine Set.Finite.of_finite_image (f := circleMap 0 1) (p.roots.finite_toSet.subset ?_) ?_
  · rintro z ⟨θ, ⟨_, hev⟩, rfl⟩
    exact (mem_roots hp).mpr hev
  · grw [Set.ofPred_and, Set.inter_subset_left]
    exact (injOn_circleMap_of_abs_sub_le (c := 0) (a := 0) (b := 2 * π) one_ne_zero
      (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])).mono
      (by rw [Set.uIoc_of_le Real.two_pi_pos.le]; exact fun _ h ↦ h)

/-- **Jensen lower bound**: for every $q > 0$, `p.mahlerMeasure ≤ p.circleLpNorm q`. -/
theorem mahlerMeasure_le_circleLpNorm (p : ℂ[X]) {q : ℝ} (hq : 0 < q) :
    p.mahlerMeasure ≤ p.circleLpNorm q := by
  by_cases hp : p = 0
  · simp [hp, circleLpNorm_zero hq]
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let μ : MeasureTheory.Measure ℝ :=
    (ENNReal.ofReal (2 * π)⁻¹) • MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))
  have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpi.le),
      inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one]⟩
  let f : ℝ → ℝ := fun θ ↦ q * Real.log ‖p.eval (circleMap 0 1 θ)‖
  have hf_int_ioc : MeasureTheory.IntegrableOn f (Set.Ioc 0 (2 * π)) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp
      (p.intervalIntegrable_mahlerMeasure.const_mul q)
  have hf_int : MeasureTheory.Integrable f μ :=
    hf_int_ioc.smul_measure ENNReal.ofReal_lt_top.ne
  have hae : ∀ᵐ θ : ℝ ∂μ, Real.exp (f θ) = ‖p.eval (circleMap 0 1 θ)‖ ^ q := by
    have hpos_mu : ∀ᵐ θ : ℝ ∂μ, 0 < ‖p.eval (circleMap 0 1 θ)‖ := by
      rw [MeasureTheory.ae_iff, smul_apply, smul_eq_mul,
        MeasureTheory.ae_iff.mp (ae_norm_eval_circleMap_pos hp), mul_zero]
    filter_upwards [hpos_mu] with θ hθ
    rw [Real.rpow_def_of_pos hθ, mul_comm]
  have hexp_cont : Continuous fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ q :=
    (Real.continuous_rpow_const hq.le).comp (p.continuous.norm.comp (continuous_circleMap 0 1))
  have hexp_int : MeasureTheory.Integrable (Real.exp ∘ f) μ :=
    (MeasureTheory.integrable_congr hae).mpr
      (hexp_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_lt_top.ne)
  have hjensen : Real.exp (∫ θ, f θ ∂μ) ≤ ∫ θ, Real.exp (f θ) ∂μ :=
    ConvexOn.map_integral_le convexOn_exp Real.continuousOn_exp isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_int
  have h_lhs : ∫ θ, f θ ∂μ = q * p.logMahlerMeasure := by
    rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpi.le),
      ← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_const_mul]
    simp only [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
    ring
  have h_rhs : ∫ θ, Real.exp (f θ) ∂μ = Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1 := by
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpi.le), ← intervalIntegral.integral_of_le hpi.le]
    simp [Real.circleAverage_def, smul_eq_mul]
  rw [h_lhs, h_rhs] at hjensen
  have hpow : p.mahlerMeasure ^ q ≤ Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1 := by
    rw [mahlerMeasure_def_of_ne_zero hp, ← Real.exp_mul, mul_comm _ q]
    exact hjensen
  calc
    p.mahlerMeasure = (p.mahlerMeasure ^ q) ^ q⁻¹ :=
      (Real.rpow_rpow_inv p.mahlerMeasure_nonneg hq.ne').symm
    _ ≤ (Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1) ^ q⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg p.mahlerMeasure_nonneg q) hpow (inv_nonneg.mpr hq.le)
    _ = p.circleLpNorm q := (p.circleLpNorm_def q).symm

/-- Monotonicity of unit-circle Hardy mean norms in the exponent: if $0 \le q_1 \le q_2$, then
`p.circleHardyNorm q₁ ≤ p.circleHardyNorm q₂`. -/
theorem circleHardyNorm_mono (p : ℂ[X]) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) :
    p.circleHardyNorm q₁ ≤ p.circleHardyNorm q₂ := by
  rcases eq_or_lt_of_le hq₁ with rfl | hq₁_pos
  · rcases eq_or_lt_of_le hq₁₂ with rfl | hq₂_pos
    · exact le_rfl
    · rw [circleHardyNorm_zero_exp, circleHardyNorm_of_pos p hq₂_pos]
      exact p.mahlerMeasure_le_circleLpNorm hq₂_pos
  · have hq₂_pos : 0 < q₂ := hq₁_pos.trans_le hq₁₂
    rw [circleHardyNorm_of_pos p hq₁_pos, circleHardyNorm_of_pos p hq₂_pos]
    exact p.circleLpNorm_mono hq₁_pos hq₁₂

/-- The unit-circle Hardy mean norm vanishes if and only if the polynomial is zero. -/
@[simp, grind =] theorem circleHardyNorm_eq_zero_iff {p : ℂ[X]} {q : ℝ} :
    p.circleHardyNorm q = 0 ↔ p = 0 := by
  refine ⟨fun hp0 ↦ ?_, fun hp ↦ hp ▸ circleHardyNorm_zero q⟩
  by_contra hp
  have hpos : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp
  by_cases hq : 0 < q
  · rw [circleHardyNorm_of_pos p hq] at hp0
    linarith [p.mahlerMeasure_le_circleLpNorm hq]
  · rw [circleHardyNorm_of_nonpos p (not_lt.mp hq)] at hp0
    linarith

/-- The unit-circle Hardy mean norm is strictly positive if and only if the polynomial is
nonzero. -/
theorem circleHardyNorm_pos_iff {p : ℂ[X]} {q : ℝ} : 0 < p.circleHardyNorm q ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, circleHardyNorm_eq_zero_iff]
  exact ⟨And.right, fun h ↦ ⟨p.circleHardyNorm_nonneg q, h⟩⟩

/-- Positive non-vacuity witness: `1 + X` has strictly positive Hardy mean norm for every
$q \in \mathbb{R}$. -/
theorem circleHardyNorm_one_add_X_pos (q : ℝ) :
    0 < (1 + X : ℂ[X]).circleHardyNorm q :=
  circleHardyNorm_pos_iff.mpr (by
    intro h0
    have hc : (1 + X : ℂ[X]).coeff 1 = 0 := by rw [h0, coeff_zero]
    rw [coeff_add, coeff_one, coeff_X] at hc
    norm_num at hc)

private lemma abs_log_max_le_abs_log {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |Real.log (max x ε)| ≤ |Real.log x| := by
  rcases le_or_gt ε x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h.le]
    have h1 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
    have h2 : Real.log x < Real.log ε := Real.log_lt_log hx h
    rw [abs_of_nonpos h1, abs_of_nonpos (h2.le.trans h1)]
    linarith

private lemma tendsto_circleAverage_log_max_inv_succ {p : ℂ[X]} (hp : p ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        Real.log (max ‖p.eval (circleMap 0 1 θ)‖ (k + 1 : ℝ)⁻¹))
      Filter.atTop (𝓝 p.logMahlerMeasure) := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
  refine Filter.Tendsto.const_mul (2 * π)⁻¹ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ ↦ |Real.log ‖p.eval (circleMap 0 1 θ)‖|) ?_ ?_
    p.intervalIntegrable_mahlerMeasure.abs ?_
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    have hpos : ∀ θ : ℝ, max ‖p.eval (circleMap 0 1 θ)‖ (k + 1 : ℝ)⁻¹ ≠ 0 := fun θ ↦
      ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))
    exact (Continuous.log (by fun_prop) hpos).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hpi.le]
    filter_upwards [ae_norm_eval_circleMap_pos hp] with θ hθ
    rw [Real.norm_eq_abs]
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
    have hk_le : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
    exact abs_log_max_le_abs_log hθ hk_pos hk_le
  · rw [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hpi.le]
    filter_upwards [ae_norm_eval_circleMap_pos hp] with θ hθ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hθ
    have hev :
        (fun k : ℕ ↦ Real.log (max ‖p.eval (circleMap 0 1 θ)‖ (k + 1 : ℝ)⁻¹)) =ᶠ[Filter.atTop]
        fun _ ↦ Real.log ‖p.eval (circleMap 0 1 θ)‖ := by
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hle : (k + 1 : ℝ)⁻¹ ≤ ‖p.eval (circleMap 0 1 θ)‖ := by
        have h1 : (k + 1 : ℝ)⁻¹ ≤ (K + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith [one_div (K + 1 : ℝ)]
      dsimp only
      rw [max_eq_left hle]
    exact tendsto_const_nhds.congr' hev.symm

private lemma hasDerivAt_circleAverage_max_rpow (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    HasDerivAt
      (fun q : ℝ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        (max ‖p.eval (circleMap 0 1 θ)‖ ε) ^ q)
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        Real.log (max ‖p.eval (circleMap 0 1 θ)‖ ε)) 0 := by
  let f : ℝ → ℝ := fun θ ↦ max ‖p.eval (circleMap 0 1 θ)‖ ε
  have hf_cont : Continuous f := by fun_prop
  have hf_ge : ∀ θ : ℝ, ε ≤ f θ := fun θ ↦ le_max_right _ _
  have hf_pos : ∀ θ : ℝ, 0 < f θ := fun θ ↦ hε.trans_le (hf_ge θ)
  let M : ℝ := max p.circleSupNorm 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hf_le : ∀ θ : ℝ, f θ ≤ M := fun θ ↦ max_le
    ((norm_eval_le_circleSupNorm_of_norm_eq_one
      ((norm_circleMap_zero 1 θ).trans abs_one)).trans (le_max_left _ _))
    (hε1.trans hM1)
  let F : ℝ → ℝ → ℝ := fun q θ ↦ (f θ) ^ q
  let F' : ℝ → ℝ → ℝ := fun q θ ↦ Real.log (f θ) * (f θ) ^ q
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (a := 0) (b := 2 * π) (x₀ := 0) (s := Metric.ball 0 1)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun q ↦
      (hf_cont.rpow_const fun θ ↦ Or.inl (hf_pos θ).ne').aestronglyMeasurable)
    ((hf_cont.rpow_const fun θ ↦ Or.inl (hf_pos θ).ne').intervalIntegrable 0 (2 * π))
    ((hf_cont.log fun θ ↦ (hf_pos θ).ne').mul
      (hf_cont.rpow_const fun θ ↦ Or.inl (hf_pos θ).ne')).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hq
      obtain ⟨hq_neg, hq_pos⟩ := abs_lt.mp hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hf_pos θ) q)]
      have hlog_le : |Real.log (f θ)| ≤ max |Real.log ε| |Real.log M| := by
        rcases le_or_gt (f θ) 1 with hf1 | hf1
        · have h1 : Real.log (f θ) ≤ 0 := Real.log_nonpos (hf_pos θ).le hf1
          have h2 : Real.log ε ≤ Real.log (f θ) := Real.log_le_log hε (hf_ge θ)
          rw [abs_of_nonpos h1, abs_of_nonpos (h2.trans h1)]
          exact (neg_le_neg h2).trans (le_max_left _ _)
        · have h1 : 0 ≤ Real.log (f θ) := Real.log_nonneg hf1.le
          have h2 : Real.log (f θ) ≤ Real.log M := Real.log_le_log (hf_pos θ) (hf_le θ)
          rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
          exact h2.trans (le_max_right _ _)
      have hrpow_le : (f θ) ^ q ≤ max ε⁻¹ M := by
        rcases le_or_gt 1 (f θ) with hf1 | hf1
        · calc
            (f θ) ^ q ≤ (f θ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf1 hq_pos.le
            _ = f θ := Real.rpow_one _
            _ ≤ M := hf_le θ
            _ ≤ max ε⁻¹ M := le_max_right _ _
        · calc
            (f θ) ^ q ≤ (f θ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (hf_pos θ) hf1.le hq_neg.le
            _ = (f θ)⁻¹ := Real.rpow_neg_one _
            _ ≤ ε⁻¹ := inv_anti₀ hε (hf_ge θ)
            _ ≤ max ε⁻¹ M := le_max_left _ _
      exact mul_le_mul hlog_le hrpow_le (Real.rpow_pos_of_pos (hf_pos θ) q).le (by positivity))
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall fun θ _ q _ ↦ by
      have hd := ((hasDerivAt_id q).const_mul (Real.log (f θ))).exp
      simp only [id_eq] at hd
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        |>.congr_deriv ?_
      · dsimp only [F]
        exact Real.rpow_def_of_pos (hf_pos θ) x
      · dsimp only [F']
        rw [Real.rpow_def_of_pos (hf_pos θ) q]
        simp [mul_comm])
  have hF'0 : (fun θ ↦ F' 0 θ) = fun θ ↦ Real.log (f θ) := by
    ext θ; simp [F']
  rw [hF'0] at hderiv
  exact hderiv.2.const_mul (2 * π)⁻¹

/-- **Right-continuity at $0$**: as $q \to 0^+$, `p.circleLpNorm q` converges to
`p.mahlerMeasure`. -/
theorem tendsto_circleLpNorm_nhdsWithin_zero (p : ℂ[X]) :
    Filter.Tendsto (fun q : ℝ ↦ p.circleLpNorm q) (𝓝[>] 0) (𝓝 p.mahlerMeasure) := by
  by_cases hp : p = 0
  · subst hp
    have hev : (fun q : ℝ ↦ (0 : ℂ[X]).circleLpNorm q) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact circleLpNorm_zero hq
    simpa using tendsto_const_nhds.congr' hev.symm
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hm_pos : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hexp_cont : ContinuousAt Real.exp p.logMahlerMeasure := Real.continuous_exp.continuousAt
  obtain ⟨α, hα, hα_exp⟩ := Metric.tendsto_nhds_nhds.mp hexp_cont.tendsto δ hδ
  have hlim_k := tendsto_circleAverage_log_max_inv_succ hp
  obtain ⟨k, hk_all⟩ := Metric.tendsto_atTop.mp hlim_k (α / 4) (by positivity)
  have hk := hk_all k le_rfl
  let ε : ℝ := (k + 1 : ℝ)⁻¹
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  let I : ℝ → ℝ := fun q ↦
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (max ‖p.eval (circleMap 0 1 θ)‖ ε) ^ q
  let I' : ℝ :=
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log (max ‖p.eval (circleMap 0 1 θ)‖ ε)
  have hI_deriv : HasDerivAt I I' 0 := hasDerivAt_circleAverage_max_rpow p hε hε1
  have hI0 : I 0 = 1 := by
    simp [I]
    field_simp [hpi.ne']
  have hg_deriv : HasDerivAt (fun q ↦ Real.log (I q)) I' 0 := by
    simpa [hI0] using hI_deriv.log (by rw [hI0]; exact one_ne_zero)
  have hslope : Filter.Tendsto (fun q : ℝ ↦ (Real.log (I q) - Real.log (I 0)) / (q - 0))
      (𝓝[>] 0) (𝓝 I') := by
    convert (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 fun _ (hq : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hq) using 1
    ext q
    simp [slope_def_field]
  obtain ⟨η, hη, hη_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (α / 4) (by positivity)
  refine ⟨η, hη, fun {q} hq hqη ↦ ?_⟩
  have hq_pos : 0 < q := hq
  have hlow : p.mahlerMeasure ≤ p.circleLpNorm q := p.mahlerMeasure_le_circleLpNorm hq_pos
  have hnorm_pos : 0 < p.circleLpNorm q := hm_pos.trans_le hlow
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  have havg_pos : 0 < Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1 := by
    rw [← p.circleLpNorm_rpow hq_pos]
    exact Real.rpow_pos_of_pos hnorm_pos q
  have havg_le : Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ q) 0 1 ≤ I q := by
    rw [Real.circleAverage_def, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi.le)
    refine intervalIntegral.integral_mono_on hpi.le ?_ ?_ fun θ _ ↦ ?_
    · exact ((Real.continuous_rpow_const hq_pos.le).comp
        (p.continuous.norm.comp (continuous_circleMap 0 1))).intervalIntegrable 0 (2 * π)
    · have hf_cont : Continuous fun θ : ℝ ↦ max ‖p.eval (circleMap 0 1 θ)‖ ε := by fun_prop
      exact (hf_cont.rpow_const fun θ ↦
        Or.inl (lt_of_lt_of_le hε (le_max_right _ _)).ne').intervalIntegrable 0 (2 * π)
    · exact Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hq_pos.le
  have hlog_le : Real.log (p.circleLpNorm q) ≤ (Real.log (I q) - Real.log (I 0)) / (q - 0) := by
    rw [circleLpNorm_def, Real.log_rpow havg_pos, hI0, Real.log_one, sub_zero, sub_zero,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log havg_pos havg_le) (inv_nonneg.mpr hq_pos.le)
  have hslope_bound : (Real.log (I q) - Real.log (I 0)) / (q - 0) < I' + α / 4 := by
    have hs := hη_lt hq hqη
    rw [Real.dist_eq] at hs
    linarith [(abs_lt.mp hs).2]
  have hI'_bound : I' < p.logMahlerMeasure + α / 4 := by
    rw [Real.dist_eq] at hk
    linarith [(abs_lt.mp hk).2]
  have hlog_lt : Real.log (p.circleLpNorm q) < p.logMahlerMeasure + α / 2 := by linarith
  have hexp_lt : p.circleLpNorm q < Real.exp (p.logMahlerMeasure + α / 2) := by
    rw [← Real.exp_log hnorm_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hexp_close : Real.exp (p.logMahlerMeasure + α / 2) < p.mahlerMeasure + δ := by
    have he := hα_exp (show dist (p.logMahlerMeasure + α / 2) p.logMahlerMeasure < α by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hα)]
      exact half_lt_self hα)
    rw [Real.dist_eq, show Real.exp p.logMahlerMeasure = p.mahlerMeasure from
      (mahlerMeasure_def_of_ne_zero hp).symm] at he
    linarith [(abs_lt.mp he).2]
  linarith

/-- Right-continuity of `Polynomial.circleHardyNorm` at $q = 0$ on $[0, \infty)$. -/
theorem continuousWithinAt_circleHardyNorm_zero (p : ℂ[X]) :
    ContinuousWithinAt p.circleHardyNorm (Set.Ici 0) 0 := by
  have hset : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [ContinuousWithinAt, ← hset, nhdsWithin_insert, Filter.tendsto_sup]
  refine ⟨?_, ?_⟩
  · simpa [circleHardyNorm_zero_exp] using tendsto_pure_nhds p.circleHardyNorm 0
  · have hev : p.circleHardyNorm =ᶠ[𝓝[>] 0] p.circleLpNorm := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact circleHardyNorm_of_pos p hq
    simpa [circleHardyNorm_zero_exp] using
      (tendsto_circleLpNorm_nhdsWithin_zero p).congr' hev.symm

end Polynomial

end
