module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin

/-!
# MacMahon Log-Generating Function Asymptotics for Plane Partitions

This module establishes the exact $t \to 0^+$ asymptotic expansion of the real MacMahon
log-generating function
$$g(t) := \sum_{k=0}^{\infty} -(k + 1)\log\!\left(1 - e^{-(k+1)t}\right)
  = \frac{\zeta(3)}{t^2} + \frac{1}{12}\log t + \zeta'(-1) + o(1)$$
unconditionally under standard Lean axioms.

## Main declarations

- `PlanePartition.macMahonLogReal`, `PlanePartition.macMahonLogReal_def`,
  `PlanePartition.summable_macMahonLogReal`: the real MacMahon log-generating series and its
  summability for $t > 0$.
- `PlanePartition.deriv_riemannZeta_neg_one_eq_eulerMaclaurin`: the Euler–Maclaurin integral
  representation of $\mathrm{Re}\,\zeta'(-1)$.
- `PlanePartition.tendsto_sum_mul_log_sub`: the asymptotic expansion of
  $\sum_{k=1}^N k \log k$ with Glaisher–Kinkelin constant $1/12 - \mathrm{Re}\,\zeta'(-1)$.
- `PlanePartition.tendsto_macMahonLogReal_sub`: the full $t \to 0^+$ asymptotic expansion of
  `macMahonLogReal t`.
-/

public section

namespace PlanePartition

open Filter MeasureTheory Set Topology
open scoped Nat

/-- The real MacMahon log-generating function for plane partitions,
`g(t) = ∑' k : ℕ, -(k + 1) * log (1 - exp (-(k + 1) * t))`. -/
noncomputable def macMahonLogReal (t : ℝ) : ℝ :=
  ∑' k : ℕ, -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t))

/-- Definitional unfolding lemma for `macMahonLogReal`. -/
theorem macMahonLogReal_def (t : ℝ) :
    macMahonLogReal t =
      ∑' k : ℕ, -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t)) := by
  rw [macMahonLogReal]

private lemma neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h3 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
  linarith

/-- The MacMahon log-generating series is summable for every `t > 0`. -/
theorem summable_macMahonLogReal {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t))) := by
  have h1et : 0 < 1 - Real.exp (-t) := by
    linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hgeom : Summable (fun k : ℕ ↦ (2 / (t * (1 - Real.exp (-t)))) *
      (Real.exp (-(t / 2))) ^ (k + 1)) := by
    have hlt : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ((summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).comp_injective
      Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · have hk : (0 : ℝ) < k + 1 := by positivity
    have hpos : 0 < 1 - Real.exp (-((k + 1 : ℝ)) * t) := by
      linarith [Real.exp_lt_one_iff.mpr (show -((k + 1 : ℝ)) * t < 0 by nlinarith)]
    have hlog := Real.log_nonpos hpos.le (by linarith [Real.exp_pos (-((k + 1 : ℝ)) * t)])
    nlinarith
  · have hk : (0 : ℝ) < k + 1 := by positivity
    have hexp_le : Real.exp (-((k + 1 : ℝ)) * t) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hexp_lt : Real.exp (-((k + 1 : ℝ)) * t) < 1 :=
      lt_of_le_of_lt hexp_le (Real.exp_lt_one_iff.mpr (by linarith))
    have hdiv : Real.exp (-((k + 1 : ℝ)) * t) / (1 - Real.exp (-((k + 1 : ℝ)) * t)) ≤
        Real.exp (-((k + 1 : ℝ)) * t) / (1 - Real.exp (-t)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) h1et (by linarith)
    have hlin : ((k + 1 : ℝ)) * (t / 2) ≤ Real.exp (((k + 1 : ℝ)) * (t / 2)) := by
      linarith [Real.add_one_le_exp (((k + 1 : ℝ)) * (t / 2))]
    have hmul_exp : ((k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ)) * t) ≤
        (2 / t) * (Real.exp (-(t / 2))) ^ (k + 1) := by
      rw [← Real.exp_natCast_mul]
      have hsplit : Real.exp (-((k + 1 : ℝ)) * t) =
          Real.exp (-(((k + 1 : ℝ)) * (t / 2))) * Real.exp (-(((k + 1 : ℝ)) * (t / 2))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcancel : Real.exp (((k + 1 : ℝ)) * (t / 2)) *
          Real.exp (-(((k + 1 : ℝ)) * (t / 2))) = 1 := by rw [← Real.exp_add]; simp
      have hstep : ((k + 1 : ℝ)) ≤ (2 / t) * Real.exp (((k + 1 : ℝ)) * (t / 2)) := by
        rw [show (2 / t : ℝ) = (t / 2)⁻¹ by field_simp]
        exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < t / 2)).mpr (by linarith)
      calc
        ((k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ)) * t)
            ≤ (2 / t) * Real.exp (((k + 1 : ℝ)) * (t / 2)) *
              (Real.exp (-(((k + 1 : ℝ)) * (t / 2))) *
                Real.exp (-(((k + 1 : ℝ)) * (t / 2)))) := by
              rw [← hsplit]; exact mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _)
        _ = (2 / t) * (Real.exp (((k + 1 : ℝ)) * (t / 2)) *
              Real.exp (-(((k + 1 : ℝ)) * (t / 2)))) *
              Real.exp (-(((k + 1 : ℝ)) * (t / 2))) := by ring
        _ = (2 / t) * Real.exp ((k + 1 : ℕ) * -(t / 2)) := by
              rw [hcancel, mul_one]; congr 2; push_cast; ring
    calc
      -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t))
          = ((k + 1 : ℝ)) * (-Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t))) := by ring
      _ ≤ ((k + 1 : ℝ)) * (Real.exp (-((k + 1 : ℝ)) * t) / (1 - Real.exp (-t))) :=
            mul_le_mul_of_nonneg_left ((neg_log_one_sub_le hexp_lt).trans hdiv) hk.le
      _ = (((k + 1 : ℝ)) * Real.exp (-((k + 1 : ℝ)) * t)) / (1 - Real.exp (-t)) := by ring
      _ ≤ ((2 / t) * (Real.exp (-(t / 2))) ^ (k + 1)) / (1 - Real.exp (-t)) :=
            div_le_div_of_nonneg_right hmul_exp h1et.le
      _ = (2 / (t * (1 - Real.exp (-t)))) * (Real.exp (-(t / 2))) ^ (k + 1) := by
            field_simp [ht.ne', h1et.ne']

/-! ### Shared Euler–Maclaurin helper (`k = 3`) and Bernoulli bounds -/

private lemma exists_bound_bernoulliFun_three :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |bernoulliFun 3 (Int.fract x)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_bernoulliFun (k := 3)).continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hC _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans
    (le_max_left _ _)

private lemma measurable_bernoulliFun_three_fract :
    Measurable (fun x : ℝ ↦ bernoulliFun 3 (Int.fract x)) :=
  (contDiff_bernoulliFun (k := 3)).continuous.measurable.comp measurable_fract

private lemma eulerMaclaurin_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℕ → ℝ → E} {a n : ℤ} (han : a ≤ n)
    (hcont : ∀ i < 3, ContinuousOn (g i) (Set.Icc (a : ℝ) n))
    (hderiv : ∀ i < 3, ∀ x ∈ Set.Ioo (a : ℝ) n, HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g 3) volume a n) :
    ∑ j ∈ Finset.Icc a n, g 0 j = (∫ x in (a : ℝ)..(n : ℝ), g 0 x) +
      (2 : ℝ)⁻¹ • (g 0 a + g 0 n) + (1 / 12 : ℝ) • (g 1 n - g 1 a) +
      (1 / 6 : ℝ) • ∫ x in (a : ℝ)..(n : ℝ), bernoulliFun 3 (Int.fract x) • g 3 x := by
  have h := TauCeti.sum_Icc_eq_eulerMaclaurin_of_hasDerivAt han (k := 3) (by omega)
    hcont hderiv hint
  have hbdry : ∑ r ∈ Finset.Icc 2 3, (bernoulli r / r ! : ℝ) • (g (r - 1) n - g (r - 1) a) =
      (1 / 12 : ℝ) • (g 1 n - g 1 a) := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]
    have hb2 : (bernoulli 2 : ℚ) = 1 / 6 := by simp [bernoulli_two]
    have hb3 : (bernoulli 3 : ℚ) = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
    simp only [Nat.factorial, hb2, hb3]
    norm_num
  have hrem : ((-1) ^ 3 / (3 : ℕ) ! : ℝ) = -(1 / 6 : ℝ) := by norm_num [Nat.factorial]
  rw [h, hbdry, hrem, neg_smul, sub_neg_eq_add]

/-! ### Part 1: Euler–Maclaurin representation of `deriv riemannZeta (-1)` -/

private lemma integrableOn_log_mul_rpow_Ioi {σ : ℝ} (hσ : -2 < σ) :
    IntegrableOn (fun x : ℝ ↦ Real.log x * x ^ (-σ - 3)) (Set.Ioi (1 : ℝ)) volume := by
  let ε : ℝ := (σ + 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexp : ε - σ - 3 < -1 := by dsimp [ε]; linarith
  refine ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul ε⁻¹).mono'
    (Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog_le : Real.log x ≤ ε⁻¹ * x ^ ε := by
    have h1 : Real.log (x ^ ε) ≤ x ^ ε := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)]
    rw [Real.log_rpow hx0] at h1
    exact (le_inv_mul_iff₀ hε).mpr h1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg hx1.le)
    (Real.rpow_nonneg hx0.le _))]
  calc Real.log x * x ^ (-σ - 3) ≤ (ε⁻¹ * x ^ ε) * x ^ (-σ - 3) :=
        mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hx0.le _)
    _ = ε⁻¹ * x ^ (ε - σ - 3) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring

private noncomputable def zetaEMIntegral (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)

private lemma integrableOn_zetaEM_integrand {s : ℂ} (hs : -2 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
      (Set.Ioi (1 : ℝ)) volume := by
  obtain ⟨C, _, hC⟩ := exists_bound_bernoulliFun_three
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re -
    3 < -1) zero_lt_one).const_mul C).mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_bernoulliFun_three_fract).mul
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
    show (-s - 3).re = -s.re - 3 by simp]
  exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)

private lemma differentiableAt_zetaEMIntegral {s₀ : ℂ} (hs₀ : -2 < s₀.re) :
    DifferentiableAt ℂ zetaEMIntegral s₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_bernoulliFun_three
  let δ : ℝ := (s₀.re + 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ : ℝ := s₀.re - δ
  have hσ : -2 < σ := by dsimp [σ, δ]; linarith
  let F : ℂ → ℝ → ℂ := fun s x ↦ (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    (bernoulliFun 3 (Int.fract x) : ℂ) * (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-s - 3))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Filter.Eventually.of_forall fun _ ↦
      ((Complex.continuous_ofReal.measurable.comp measurable_bernoulliFun_three_fract).mul
        (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_bernoulliFun_three_fract).mul
      (((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg).mul
        (Complex.continuous_ofReal.measurable.pow_const _))).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s x‖ ≤ C * (Real.log x * x ^ (-σ - 3)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hsre : σ < s.re := by
      have hdist : |s.re - s₀.re| < δ := by
        calc |s.re - s₀.re| = |(s - s₀).re| := by simp
          _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
          _ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      linarith [(abs_lt.mp hdist).1]
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hx1.le), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show (-s - 3).re = -s.re - 3 by simp]
    exact mul_le_mul (hC x) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (Real.log_nonneg hx1.le))
      (mul_nonneg (Real.log_nonneg hx1.le) (Real.rpow_nonneg hx0.le _)) hC0
  have hdiff : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun s ↦ F s x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have h1 : HasDerivAt (fun z : ℂ ↦ -z - 3) (-1) s := by
      simpa using (hasDerivAt_id s).fun_neg.sub_const (3 : ℂ)
    convert (h1.const_cpow (Or.inl hxne)).const_mul (bernoulliFun 3 (Int.fract x) : ℂ) using 1
    simp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas (integrableOn_zetaEM_integrand hs₀) hF'_meas hbound
    ((integrableOn_log_mul_rpow_Ioi hσ).const_mul C) hdiff).2.differentiableAt

private lemma hasDerivAt_ofReal_cpow_real {x : ℝ} (hx : 0 < x) (α : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ α) (α * (x : ℂ) ^ (α - 1)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hx])
  simpa using ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := α)).comp_ofReal

private lemma riemannZeta_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + s / 12 -
      (s * (s + 1) * (s + 2) / 6) * zetaEMIntegral s := by
  have hs1 : 1 - s ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  let g : ℕ → ℝ → ℂ := fun i x ↦
    match i with
    | 0 => (x : ℂ) ^ (-s)
    | 1 => -s * (x : ℂ) ^ (-s - 1)
    | 2 => s * (s + 1) * (x : ℂ) ^ (-s - 2)
    | _ => -s * (s + 1) * (s + 2) * (x : ℂ) ^ (-s - 3)
  have hEM : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) =
        (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) + (2 : ℝ)⁻¹ • ((1 : ℂ) + (N : ℂ) ^ (-s)) +
        (1 / 12 : ℝ) • (-s * (N : ℂ) ^ (-s - 1) + s) -
        (s * (s + 1) * (s + 2) / 6) *
          ∫ x in (1 : ℝ)..(N : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3) := by
    intro N hN
    have hcont : ∀ i < 3, ContinuousOn (g i) (Set.Icc ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ)) := by
      intro i hi x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      have hc : ∀ α : ℂ, ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ α) x := fun α ↦
        (hasDerivAt_ofReal_cpow_real hx0 α).continuousAt
      interval_cases i
      · exact (hc (-s)).continuousWithinAt
      · exact ((hc (-s - 1)).const_mul (-s)).continuousWithinAt
      · exact ((hc (-s - 2)).const_mul (s * (s + 1))).continuousWithinAt
    have hderiv : ∀ i < 3, ∀ x ∈ Set.Ioo ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ),
        HasDerivAt (g i) (g (i + 1) x) x := by
      intro i hi x hx
      have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx.1
      interval_cases i
      · simpa [g] using hasDerivAt_ofReal_cpow_real hx0 (-s)
      · convert (hasDerivAt_ofReal_cpow_real hx0 (-s - 1)).const_mul (-s) using 1
        simp only [g, show -s - 1 - 1 = -s - 2 by ring]; ring
      · convert (hasDerivAt_ofReal_cpow_real hx0 (-s - 2)).const_mul (s * (s + 1)) using 1
        simp only [g, show -s - 2 - 1 = -s - 3 by ring]; ring
    have hint : IntervalIntegrable (g 3) volume ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hN)]
      intro x hx
      exact ((hasDerivAt_ofReal_cpow_real (lt_of_lt_of_le (by norm_num) hx.1)
        (-s - 3)).continuousAt.const_mul _).continuousWithinAt
    have hformula := eulerMaclaurin_three (a := 1) (n := (N : ℤ)) (by exact_mod_cast hN)
      hcont hderiv hint
    have hsum_eq : ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), g 0 (j : ℝ) =
        ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s := by
      symm
      refine Finset.sum_bij (fun n _ ↦ (n : ℤ) + 1)
        (fun n hn ↦ by simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; exact ⟨(j -
          1).toNat, by simp; omega, by omega⟩)
        (fun n _ ↦ by simp [g, Complex.cpow_neg, one_div])
    have hint0 : ∫ x in ((1 : ℤ) : ℝ)..((N : ℤ) : ℝ), g 0 x =
        ((N : ℂ) ^ (1 - s) - 1) / (1 - s) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) (f' := g 0) (a := (1 : ℝ)) (b := (N : ℝ))
        (fun x hx ↦ by
          rw [Set.uIcc_of_le (by exact_mod_cast hN)] at hx
          convert (hasDerivAt_ofReal_cpow_real (lt_of_lt_of_le zero_lt_one hx.1)
            (1 - s)).div_const (1 - s) using 1
          simp only [g, show 1 - s - 1 = -s by ring, mul_div_cancel_left₀ _ hs1])
        (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le (by exact_mod_cast hN)]
                                             simpa using hcont 0 (by omega)))
      simp only [Int.cast_one, Int.cast_natCast]
      rw [hftc]; simp [Complex.one_cpow]; ring
    have hrem : (1 / 6 : ℝ) • ∫ x in ((1 : ℤ) : ℝ)..((N : ℤ) : ℝ),
        bernoulliFun 3 (Int.fract x) • g 3 x = -(s * (s + 1) * (s + 2) / 6) *
          ∫ x in (1 : ℝ)..(N : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3) := by
      have hfun : (fun x : ℝ ↦ bernoulliFun 3 (Int.fract x) • g 3 x) =
          fun x : ℝ ↦ (-s * (s + 1) * (s + 2)) *
            ((bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) := by
        ext x; simp only [g, Complex.real_smul]; ring
      simp only [Int.cast_one, Int.cast_natCast]
      rw [hfun, intervalIntegral.integral_const_mul, Complex.real_smul]; push_cast; ring
    rw [← hsum_eq, hformula, hint0, hrem]
    simp only [g, Int.cast_one, Int.cast_natCast, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.one_cpow, mul_one, sub_eq_add_neg]
    ring_nf
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
      refine Summable.of_norm ?_
      have hreal := ((Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective)
      refine hreal.congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [Function.comp_apply, Nat.cast_succ, norm_div, norm_one]
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hn]
    exact hsumm.hasSum.tendsto_sum_nat
  have hcpow_zero : ∀ α : ℂ, α.re < 0 → Tendsto (fun N : ℕ ↦ (N : ℂ) ^ α) atTop (𝓝 0) := by
    intro α hα
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α.re) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
        |>.congr fun N ↦ by simp
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    simpa using (Complex.norm_cpow_eq_rpow_re_of_pos hN0 α).symm
  have h1 : Tendsto (fun N : ℕ ↦ ((N : ℂ) ^ (1 - s) - 1) / (1 - s)) atTop (𝓝 (1 / (s - 1))) := by
    convert ((hcpow_zero (1 - s) (by simp; linarith)).sub_const 1).div_const (1 - s) using 2
    field_simp [hs1, sub_ne_zero.mpr (show s ≠ 1 by intro h; rw [h] at hs; simp at hs)]; ring
  have h2 : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ • ((1 : ℂ) + (N : ℂ) ^ (-s))) atTop (𝓝 (1 / 2 : ℂ)) := by
    convert ((tendsto_const_nhds (x := (1 : ℂ))).add
      (hcpow_zero (-s) (by simp; linarith))).const_smul (2 : ℝ)⁻¹ using 2
    simp [Complex.real_smul]
  have h3 : Tendsto (fun N : ℕ ↦ (1 / 12 : ℝ) • (-s * (N : ℂ) ^ (-s - 1) + s))
      atTop (𝓝 (s / 12)) := by
    convert (((hcpow_zero (-s - 1) (by simp; linarith)).const_mul (-s)).add_const s).const_smul
      (1 / 12 : ℝ) using 2
    simp [Complex.real_smul]; ring
  have h4 : Tendsto (fun N : ℕ ↦ (s * (s + 1) * (s + 2) / 6) *
      ∫ x in (1 : ℝ)..(N : ℝ), (bernoulliFun 3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
      atTop (𝓝 ((s * (s + 1) * (s + 2) / 6) * zetaEMIntegral s)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_zetaEM_integrand (by linarith)) tendsto_natCast_atTop_atTop).const_mul _
  exact tendsto_nhds_unique hsum_tendsto
    ((((h1.add h2).add h3).sub h4).congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hEM N hN).symm))

/-- Euler–Maclaurin integral representation of `(deriv riemannZeta (-1)).re`. -/
theorem deriv_riemannZeta_neg_one_eq_eulerMaclaurin :
    (deriv riemannZeta (-1 : ℂ)).re =
      -1 / 6 + (1 / 6) * ∫ x in Set.Ioi (1 : ℝ), bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ := by
  let A : Set ℂ := {s : ℂ | -2 < s.re ∧ s.re < 1}
  let C : Set ℂ := {s : ℂ | -2 < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | 1 < s.re}
  let V : Set ℂ := (A ∪ C) ∪ B
  have hA_open : IsOpen A := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hC_open : IsOpen C := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hB_open : IsOpen B := isOpen_lt continuous_const Complex.continuous_re
  have hV_open : IsOpen V := (hA_open.union hC_open).union hB_open
  have hA_conv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    simp only [A, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> constructor <;> nlinarith
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> constructor <;> nlinarith
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    simp only [B, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hV_preconn : IsPreconnected V :=
    (hA_conv.isPreconnected.union' ⟨Complex.I, by simp [A], by simp [C]⟩
      hC_conv.isPreconnected).union'
      ⟨2 + Complex.I, Or.inr (by simp [C]), by simp [B]⟩ hB_conv.isPreconnected
  have hV_sub : ∀ s ∈ V, -2 < s.re ∧ s ≠ 1 := by
    intro s hs
    rcases hs with (hs | hs) | hs
    · simp only [A, Set.mem_ofPred_eq] at hs; exact ⟨hs.1, fun h ↦ by rw [h] at hs; simp at hs⟩
    · simp only [C, Set.mem_ofPred_eq] at hs; exact ⟨hs.1, fun h ↦ by rw [h] at hs; simp at hs⟩
    · simp only [B, Set.mem_ofPred_eq] at hs
      exact ⟨by linarith, fun h ↦ by rw [h] at hs; simp at hs⟩
  let rhs : ℂ → ℂ := fun s ↦
    1 / (s - 1) + 1 / 2 + s / 12 - (s * (s + 1) * (s + 2) / 6) * zetaEMIntegral s
  have hzeta_diff : DifferentiableOn ℂ riemannZeta V := fun s hs ↦
    (differentiableAt_riemannZeta (hV_sub s hs).2).differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs V := by
    intro s hs
    obtain ⟨hre, hne⟩ := hV_sub s hs
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (z - 1)) s :=
      (differentiableAt_const (1 : ℂ)).fun_div
        ((differentiableAt_id).fun_sub (differentiableAt_const (1 : ℂ))) (sub_ne_zero.mpr hne)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) + z / 12) s :=
      (differentiableAt_const _).fun_add ((differentiableAt_id).div_const _)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1) * (z + 2) / 6) s :=
      (((differentiableAt_id.fun_mul (differentiableAt_id.add_const 1)).fun_mul
        (differentiableAt_id.add_const 2)).div_const 6)
    have hd : DifferentiableAt ℂ rhs s := by
      convert (hd1.fun_add hd2).fun_sub (hd3.fun_mul (differentiableAt_zetaEMIntegral hre)) using 1
      ext z; simp only [rhs]; ring
    exact hd.differentiableWithinAt
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] rhs := by
    filter_upwards [hB_open.mem_nhds (show (2 : ℂ) ∈ B by simp [B])] with s hs
    exact riemannZeta_eq_eulerMaclaurin_of_one_lt_re hs
  have heqOn : Set.EqOn riemannZeta rhs V :=
    (hzeta_diff.analyticOnNhd hV_open).eqOn_of_preconnected_of_eventuallyEq
      (hrhs_diff.analyticOnNhd hV_open) hV_preconn (Or.inr (by simp [B])) hev
  have hev_neg1 : riemannZeta =ᶠ[𝓝 (-1 : ℂ)] rhs := by
    filter_upwards [hV_open.mem_nhds (Or.inl (Or.inl (by simp [A])))] with s hs
    exact heqOn hs
  have hderiv_eq : deriv riemannZeta (-1 : ℂ) = deriv rhs (-1 : ℂ) := hev_neg1.deriv_eq
  have hrhs_hasDeriv : HasDerivAt rhs (-1 / 6 + (1 / 6) * zetaEMIntegral (-1 : ℂ)) (-1 : ℂ) := by
    have hd1 : HasDerivAt (fun s : ℂ ↦ 1 / (s - 1)) (-1 / 4) (-1 : ℂ) := by
      convert ((hasDerivAt_id (-1 : ℂ)).sub_const 1).inv (by norm_num : (-1 : ℂ) - 1 ≠ 0) using 1
      · ext s; simp [one_div]
      · norm_num
    have hd2 : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) + s / 12) (1 / 12) (-1 : ℂ) := by
      simpa using ((hasDerivAt_id (-1 : ℂ)).div_const (12 : ℂ)).const_add (1 / 2 : ℂ)
    have hd_poly : HasDerivAt (fun s : ℂ ↦ s * (s + 1) * (s + 2) / 6) (-1 / 6) (-1 : ℂ) := by
      have hp1 : HasDerivAt (fun s : ℂ ↦ s * (s + 1)) (-1) (-1 : ℂ) := by
        simpa using (hasDerivAt_id (-1 : ℂ)).fun_mul ((hasDerivAt_id (-1 : ℂ)).add_const 1)
      have hp2 : HasDerivAt (fun s : ℂ ↦ s * (s + 1) * (s + 2) / 6)
          ((-1 * ((-1 : ℂ) + 2) + -1 * (-1 + 1) * 1) / 6) (-1 : ℂ) := by
        simpa only [id_eq] using (hp1.fun_mul ((hasDerivAt_id (-1 : ℂ)).add_const 2)).div_const 6
      convert hp2 using 1; norm_num
    have hd_prod : HasDerivAt (fun s : ℂ ↦ (s * (s + 1) * (s + 2) / 6) * zetaEMIntegral s)
        ((-1 / 6) * zetaEMIntegral (-1 : ℂ)) (-1 : ℂ) := by
      convert hd_poly.fun_mul (differentiableAt_zetaEMIntegral (by norm_num)).hasDerivAt using 1
      norm_num
    convert (hd1.fun_add hd2).fun_sub hd_prod using 1
    · ext s; simp only [rhs]; ring
    · ring
  have hI_real : zetaEMIntegral (-1 : ℂ) =
      ((∫ x in Set.Ioi (1 : ℝ), bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hcast : (∫ x in Set.Ioi (1 : ℝ),
        ((bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ : ℝ) : ℂ)) =
        ((∫ x in Set.Ioi (1 : ℝ), bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [zetaEMIntegral, ← hcast]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hcpow : (x : ℂ) ^ (-(-1 : ℂ) - 3) = (((x ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [show -(-1 : ℂ) - 3 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_two]
      push_cast; rw [sq]
    rw [hcpow, ← Complex.ofReal_mul]
  rw [hderiv_eq, hrhs_hasDeriv.deriv, hI_real]
  simp

/-! ### Part 2: Asymptotic expansion of `∑ k ∈ Finset.Icc 1 N, k * log k` -/

private lemma integral_mul_log_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x * Real.log x =
      (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) - (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ x ^ 2 / 2 * Real.log x - x ^ 2 / 4) (fun x hx ↦ ?_)
    (Real.continuous_mul_log.intervalIntegrable a b)
  rw [Set.uIcc_of_le hab] at hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (x / 2) x := by
    convert (hasDerivAt_pow 2 x).div_const 4 using 1; ring
  convert (h1.fun_mul (Real.hasDerivAt_log hx0.ne')).fun_sub h3 using 1
  field_simp [hx0.ne']; ring

private lemma integrableOn_bernoulliFun_three_mul_inv_sq :
    IntegrableOn (fun x : ℝ ↦ bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹)
      (Set.Ioi (1 : ℝ)) volume := by
  obtain ⟨C, _, hC⟩ := exists_bound_bernoulliFun_three
  have hdom : IntegrableOn (fun x : ℝ ↦ C * x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C
  refine hdom.mono'
    (measurable_bernoulliFun_three_fract.mul ((measurable_id.pow_const 2).inv)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)),
    show (x ^ 2)⁻¹ = x ^ (-2 : ℝ) by
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)

/-- Asymptotic expansion of `∑ k ∈ Finset.Icc 1 N, k * log k` with Glaisher–Kinkelin limit
`1 / 12 - (deriv riemannZeta (-1)).re`. -/
theorem tendsto_sum_mul_log_sub :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log k) -
        (((N : ℝ) ^ 2 / 2 + (N : ℝ) / 2 + 1 / 12) * Real.log N - (N : ℝ) ^ 2 / 4))
      Filter.atTop (nhds (1 / 12 - (deriv riemannZeta (-1 : ℂ)).re)) := by
  let g : ℕ → ℝ → ℝ := fun i x ↦
    match i with
    | 0 => x * Real.log x
    | 1 => Real.log x + 1
    | 2 => x⁻¹
    | _ => -(x ^ 2)⁻¹
  have hEM : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log k) -
        (((N : ℝ) ^ 2 / 2 + (N : ℝ) / 2 + 1 / 12) * Real.log N - (N : ℝ) ^ 2 / 4) =
      1 / 4 - (1 / 6) *
        ∫ x in (1 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ := by
    intro N hN
    have hcont : ∀ i < 3, ContinuousOn (g i) (Set.Icc ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ)) := by
      intro i hi x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      interval_cases i
      · exact Real.continuous_mul_log.continuousWithinAt
      · exact ((Real.continuousAt_log hx0.ne').add continuousAt_const).continuousWithinAt
      · exact (continuousAt_inv₀ hx0.ne').continuousWithinAt
    have hderiv : ∀ i < 3, ∀ x ∈ Set.Ioo ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ),
        HasDerivAt (g i) (g (i + 1) x) x := by
      intro i hi x hx
      have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx.1
      interval_cases i
      · have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        convert hid.fun_mul (Real.hasDerivAt_log hx0.ne') using 1
        simp only [g, one_mul]; field_simp [hx0.ne']
      · simpa [g] using (Real.hasDerivAt_log hx0.ne').add_const 1
      · simpa [g] using hasDerivAt_inv hx0.ne'
    have hint : IntervalIntegrable (g 3) volume ((1 : ℤ) : ℝ) ((N : ℤ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hN)]
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx.1
      exact ((((continuous_pow 2).continuousAt (x := x)).inv₀
        (pow_ne_zero 2 hx0.ne')).neg).continuousWithinAt
    have hformula := eulerMaclaurin_three (a := 1) (n := (N : ℤ)) (by exact_mod_cast hN)
      hcont hderiv hint
    have hsum_eq : ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), g 0 (j : ℝ) =
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log k := by
      symm
      refine Finset.sum_bij (fun k _ ↦ (k : ℤ))
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; exact ⟨j.toNat, by simp; omega, by omega⟩)
        (fun k _ ↦ by simp [g])
    have hrem : ∫ x in ((1 : ℤ) : ℝ)..((N : ℤ) : ℝ), bernoulliFun 3 (Int.fract x) • g 3 x =
        -∫ x in (1 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ := by
      have hfun : (fun x : ℝ ↦ bernoulliFun 3 (Int.fract x) • g 3 x) =
          fun x : ℝ ↦ -(bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹) := by
        ext x; simp [g, smul_eq_mul]
      simp only [Int.cast_one, Int.cast_natCast]
      rw [hfun, intervalIntegral.integral_neg]
    rw [← hsum_eq, hformula, hrem]
    simp only [g, Int.cast_one, Int.cast_natCast, Real.log_one, mul_zero, zero_add, smul_eq_mul]
    rw [integral_mul_log_Icc zero_lt_one (by exact_mod_cast hN)]
    simp only [one_pow, Real.log_one, mul_zero, zero_sub]
    ring
  have hlim := tendsto_const_nhds (x := (1 / 4 : ℝ)) |>.sub
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      integrableOn_bernoulliFun_three_mul_inv_sq tendsto_natCast_atTop_atTop).const_mul (1 / 6))
  have htarget : 1 / 4 - (1 / 6) *
      ∫ x in Set.Ioi (1 : ℝ), bernoulliFun 3 (Int.fract x) * (x ^ 2)⁻¹ =
      1 / 12 - (deriv riemannZeta (-1 : ℂ)).re := by
    rw [deriv_riemannZeta_neg_one_eq_eulerMaclaurin]; ring
  rw [← htarget]
  exact hlim.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hEM N hN).symm)

/-! ### Part 3: Asymptotic expansion of `macMahonLogReal t` as `t → 0⁺` -/

private noncomputable def macF (x : ℝ) : ℝ := -x * Real.log (1 - Real.exp (-x))

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  linarith [Real.exp_lt_one_iff.mpr (show -x < 0 by linarith)]

private lemma tendsto_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (a * x) ^ 1 * Real.exp (-(a * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
  have h2 := h1.const_mul a⁻¹
  simp only [mul_zero] at h2
  refine h2.congr fun x ↦ ?_
  rw [pow_one, show -(a * x) = -a * x by ring]
  field_simp [ha.ne']

private lemma integral_Ioi_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-a * x) = 1 / a ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ -(x / a + 1 / a ^ 2) * Real.exp (-a * x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x * Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y / a + 1 / a ^ 2)) (-(1 / a)) x := by
      have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      convert ((hid.div_const a).add_const (1 / a ^ 2)).fun_neg using 1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (Real.exp (-a * x) * (-a)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -a * y) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      simpa using hlin.exp
    convert h1.fun_mul h2 using 1
    field_simp [ha.ne']; ring
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-a * x) :=
    fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_nonneg _)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hA : Tendsto (fun x : ℝ ↦ -(1 / a) * (x * Real.exp (-a * x))) atTop (𝓝 0) := by
      simpa using (tendsto_mul_exp_neg_mul ha).const_mul (-(1 / a))
    have hB : Tendsto (fun x : ℝ ↦ -(1 / a ^ 2) * Real.exp (-a * x)) atTop (𝓝 0) := by
      have he : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
          fun x ↦ by simp [neg_mul]
      have h := he.const_mul (-(1 / a ^ 2))
      simpa only [mul_zero] using h
    have hAB := hA.add hB
    simp only [add_zero] at hAB
    exact hAB.congr fun x ↦ by simp only [g]; ring
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simp only [g, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact hval

private lemma integral_Ioi_macF :
    ∫ x in Set.Ioi (0 : ℝ), macF x = (riemannZeta 3).re := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ (n + 1 : ℝ)⁻¹ * (x * Real.exp (-((n + 1 : ℝ)) * x))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦
    (integral_Ioi_mul_exp_neg (by positivity : (0 : ℝ) < (n : ℝ) + 1)).1.const_mul _
  have hF_val : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), F n x = 1 / ((n : ℝ) + 1) ^ 3 := by
    intro n
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [integral_const_mul, (integral_Ioi_mul_exp_neg ha).2]; field_simp [ha.ne']
  have hF_norm : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖ = 1 / ((n : ℝ) + 1) ^ 3 := by
    intro n
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (inv_nonneg.mpr ha.le) (mul_nonneg (le_of_lt hx) (Real.exp_nonneg _)))]]
    exact hF_val n
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) := by
    simp_rw [hF_norm]
    exact ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
      Nat.succ_injective).congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_succ]
  have htsum_eq : ∀ x ∈ Set.Ioi (0 : ℝ), (∑' n : ℕ, F n x) = macF x := by
    intro x hx
    have hexp : |Real.exp (-x)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx])
    have hhas := (Real.hasSum_pow_div_log_of_abs_lt_one hexp).mul_left x
    have hcongr : (fun n : ℕ ↦ x * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ F n x := by
      ext n; simp only [F, ← Real.exp_natCast_mul]
      rw [show ((n + 1 : ℕ) : ℝ) * -x = -((n : ℝ) + 1) * x by push_cast; ring]; ring
    rw [hcongr] at hhas
    simpa [macF] using hhas.tsum_eq
  have hinterchange := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hleft : ∫ x in Set.Ioi (0 : ℝ), macF x = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (htsum_eq x hx).symm, ← hinterchange]
    exact tsum_congr hF_val
  rw [hleft, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
  have hsummC : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (3 : ℂ)) := by
    refine Summable.of_norm ?_
    refine ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
      Nat.succ_injective).congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, Nat.cast_succ, norm_div, norm_one]
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn]
    norm_num
  rw [Complex.re_tsum hsummC]
  refine tsum_congr fun n ↦ ?_
  have hpow : ((n : ℂ) + 1) ^ (3 : ℂ) = ((((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  rw [hpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

private noncomputable def macPsiD (k : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (-u) ^ k * Real.exp (-x * u)

private lemma macPsiD_zero_zero : macPsiD 0 0 = 1 := by simp [macPsiD]

private lemma macPsiD_zero_pos (x : ℝ) : 0 < macPsiD 0 x :=
  intervalIntegral.integral_pos zero_lt_one
    (Continuous.mul continuous_const
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    (fun _ _ ↦ by simp [Real.exp_nonneg]) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma macPsiD_zero_eq {x : ℝ} (hx : x ≠ 0) :
    macPsiD 0 x = (1 - Real.exp (-x)) / x := by
  simp only [macPsiD, pow_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ -Real.exp (-x * u) / x) (f' := fun u : ℝ ↦ Real.exp (-x * u))
    (fun u _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ -x * v) (-x) u := by
        simpa using (hasDerivAt_id u).const_mul (-x)
      convert (hlin.exp.fun_neg).div_const x using 1; field_simp [hx])
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]; ring

private lemma hasDerivAt_macPsiD (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (macPsiD k) (macPsiD (k + 1) x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x u ↦ (-u) ^ k * Real.exp (-x * u)
  let F' : ℝ → ℝ → ℝ := fun x u ↦ (-u) ^ (k + 1) * Real.exp (-x * u)
  have heq : macPsiD k = fun x ↦ ∫ u in Set.Ioc (0 : ℝ) 1, F x u := by
    ext x; exact intervalIntegral.integral_of_le zero_le_one
  have heq' : macPsiD (k + 1) x₀ = ∫ u in Set.Ioc (0 : ℝ) 1, F' x₀ u :=
    intervalIntegral.integral_of_le zero_le_one
  rw [heq, heq']
  have hmeas : ∀ x : ℝ, Continuous (F x) := fun x ↦
    (continuous_neg.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hmeas' : Continuous (F' x₀) :=
    (continuous_neg.pow (k + 1)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∀ x ∈ Metric.ball x₀ 1, ‖F' x u‖ ≤ Real.exp (|x₀| + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu x hx
    have hxle : |x| ≤ |x₀| + 1 := by
      have hd : |x - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hu.1.le,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-x * u) ≤ Real.exp (|x₀| + 1) := Real.exp_le_exp.mpr (by
      have h1 : -x * u ≤ |x| * u := by nlinarith [neg_le_abs x, hu.1.le]
      have h2 : |x| * u ≤ |x| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg x)
      linarith)
    calc u ^ (k + 1) * Real.exp (-x * u) ≤ 1 * Real.exp (|x₀| + 1) :=
          mul_le_mul (pow_le_one₀ hu.1.le hu.2) hexp (Real.exp_nonneg _) zero_le_one
      _ = Real.exp (|x₀| + 1) := one_mul _
  have hdiff : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun y ↦ F y u) (F' x u) x := by
    filter_upwards with u x _
    have hlin : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
      simpa using (hasDerivAt_id x).fun_neg.mul_const u
    convert (hlin.exp).const_mul ((-u) ^ k) using 1
    simp only [F', pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦ (hmeas x).aestronglyMeasurable)
    ((hmeas x₀).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hmeas'.aestronglyMeasurable hbound (integrableOn_const (by simp)) hdiff).2

private lemma continuous_macPsiD (k : ℕ) : Continuous (macPsiD k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_macPsiD k x).continuousAt

private noncomputable def macPhi (x : ℝ) : ℝ := -x * Real.log (macPsiD 0 x)

private noncomputable def macQ (x : ℝ) : ℝ := macPsiD 1 x / macPsiD 0 x

private noncomputable def macPhiNum (x : ℝ) : ℝ :=
  macPsiD 2 x * macPsiD 0 x - (macPsiD 1 x) ^ 2

private noncomputable def macPhiNum1 (x : ℝ) : ℝ :=
  macPsiD 3 x * macPsiD 0 x - macPsiD 1 x * macPsiD 2 x

private noncomputable def macQ1 (x : ℝ) : ℝ := macPhiNum x / (macPsiD 0 x) ^ 2

private noncomputable def macQ2 (x : ℝ) : ℝ :=
  (macPhiNum1 x * (macPsiD 0 x) ^ 2 - macPhiNum x * (2 * macPsiD 0 x * macPsiD 1 x)) /
    ((macPsiD 0 x) ^ 2) ^ 2

private noncomputable def macPhi1 (x : ℝ) : ℝ := -Real.log (macPsiD 0 x) - x * macQ x

private noncomputable def macPhi2 (x : ℝ) : ℝ := -2 * macQ x - x * macQ1 x

private noncomputable def macPhi3 (x : ℝ) : ℝ := -3 * macQ1 x - x * macQ2 x

private lemma hasDerivAt_macQ (x : ℝ) : HasDerivAt macQ (macQ1 x) x := by
  have h := (hasDerivAt_macPsiD 1 x).fun_div (hasDerivAt_macPsiD 0 x) (macPsiD_zero_pos x).ne'
  refine h.congr_deriv ?_; simp only [macQ1, macPhiNum]; ring

private lemma hasDerivAt_macQ1 (x : ℝ) : HasDerivAt macQ1 (macQ2 x) x := by
  have hnum : HasDerivAt macPhiNum (macPhiNum1 x) x :=
    ((hasDerivAt_macPsiD 2 x).fun_mul (hasDerivAt_macPsiD 0 x)).fun_sub
      ((hasDerivAt_macPsiD 1 x).pow 2) |>.congr_deriv (by simp only [macPhiNum1]; ring)
  have hden : HasDerivAt (fun y ↦ (macPsiD 0 y) ^ 2) (2 * macPsiD 0 x * macPsiD 1 x) x :=
    ((hasDerivAt_macPsiD 0 x).pow 2).congr_deriv (by ring)
  exact hnum.fun_div hden (pow_ne_zero 2 (macPsiD_zero_pos x).ne')

private lemma hasDerivAt_macPhi (x : ℝ) : HasDerivAt macPhi (macPhi1 x) x := by
  have hid : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).fun_neg
  have h := hid.fun_mul ((hasDerivAt_macPsiD 0 x).log (macPsiD_zero_pos x).ne')
  refine h.congr_deriv ?_; simp only [macPhi1, macQ]; ring

private lemma hasDerivAt_macPhi1 (x : ℝ) : HasDerivAt macPhi1 (macPhi2 x) x := by
  have hlog : HasDerivAt (fun y ↦ -Real.log (macPsiD 0 y)) (-macQ x) x :=
    ((hasDerivAt_macPsiD 0 x).log (macPsiD_zero_pos x).ne').fun_neg
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  exact (hlog.fun_sub (hid.fun_mul (hasDerivAt_macQ x))).congr_deriv (by simp only [macPhi2]; ring)

private lemma hasDerivAt_macPhi2 (x : ℝ) : HasDerivAt macPhi2 (macPhi3 x) x := by
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  exact (((hasDerivAt_macQ x).const_mul (-2)).fun_sub
    (hid.fun_mul (hasDerivAt_macQ1 x))).congr_deriv (by simp only [macPhi3]; ring)

private lemma continuous_macPhi3 : Continuous macPhi3 := by
  have h0 := continuous_macPsiD 0
  have h1 := continuous_macPsiD 1
  have h2 := continuous_macPsiD 2
  have h3 := continuous_macPsiD 3
  have hne : ∀ x : ℝ, (macPsiD 0 x) ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (macPsiD_zero_pos x).ne'
  have hnum : Continuous macPhiNum := (h2.mul h0).sub (h1.pow 2)
  have hnum1 : Continuous macPhiNum1 := (h3.mul h0).sub (h1.mul h2)
  have hq1 : Continuous macQ1 := hnum.div (h0.pow 2) hne
  have hq2 : Continuous macQ2 :=
    ((hnum1.mul (h0.pow 2)).sub (hnum.mul ((continuous_const.mul h0).mul h1))).div
      ((h0.pow 2).pow 2) fun x ↦ pow_ne_zero 2 (hne x)
  exact (continuous_const.mul hq1).sub (continuous_id.mul hq2)

private lemma macPhi_eq_macF_add_mul_log {x : ℝ} (hx : 0 < x) :
    macPhi x = macF x + x * Real.log x := by
  rw [macPhi, macPsiD_zero_eq hx.ne', Real.log_div (one_sub_exp_neg_pos hx).ne' hx.ne']
  simp only [macF]; ring

private noncomputable def macR (x : ℝ) : ℝ := Real.exp (-x) / (1 - Real.exp (-x))

private noncomputable def macR1 (x : ℝ) : ℝ := -Real.exp (-x) / (1 - Real.exp (-x)) ^ 2

private noncomputable def macR2 (x : ℝ) : ℝ :=
  Real.exp (-x) * (1 + Real.exp (-x)) / (1 - Real.exp (-x)) ^ 3

private noncomputable def macF1 (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x)) - x * macR x

private noncomputable def macF2 (x : ℝ) : ℝ := -2 * macR x - x * macR1 x

private noncomputable def macF3 (x : ℝ) : ℝ := -3 * macR1 x - x * macR2 x

private lemma hasDerivAt_one_sub_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id x).fun_neg.exp).congr_deriv (by simp only [id_eq]; ring)
  exact ((hasDerivAt_const x (1 : ℝ)).fun_sub he).congr_deriv (by ring)

private lemma hasDerivAt_macR {x : ℝ} (hx : 0 < x) : HasDerivAt macR (macR1 x) x := by
  have hd : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id x).fun_neg.exp).congr_deriv (by simp only [id_eq]; ring)
  refine (he.fun_div (hasDerivAt_one_sub_exp_neg x) hd).congr_deriv ?_
  simp only [macR1]; field_simp [hd]; ring

private lemma hasDerivAt_macR1 {x : ℝ} (hx : 0 < x) : HasDerivAt macR1 (macR2 x) x := by
  have hd : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  have he : HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) (Real.exp (-x)) x :=
    (((hasDerivAt_id x).fun_neg.exp).fun_neg).congr_deriv (by simp only [id_eq]; ring)
  have hden : HasDerivAt (fun y : ℝ ↦ (1 - Real.exp (-y)) ^ 2)
      (2 * (1 - Real.exp (-x)) * Real.exp (-x)) x :=
    ((hasDerivAt_one_sub_exp_neg x).pow 2).congr_deriv (by ring)
  refine (he.fun_div hden (pow_ne_zero 2 hd)).congr_deriv ?_
  simp only [macR2]; field_simp [hd]; ring

private lemma hasDerivAt_macF {x : ℝ} (hx : 0 < x) : HasDerivAt macF (macF1 x) x := by
  have hd : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  have hid : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).fun_neg
  refine (hid.fun_mul ((hasDerivAt_one_sub_exp_neg x).log hd)).congr_deriv ?_
  simp only [macF1, macR]; ring

private lemma hasDerivAt_macF1 {x : ℝ} (hx : 0 < x) : HasDerivAt macF1 (macF2 x) x := by
  have hd : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have hlog := ((hasDerivAt_one_sub_exp_neg x).log hd).fun_neg
  refine (hlog.fun_sub (hid.fun_mul (hasDerivAt_macR hx))).congr_deriv ?_
  simp only [macF2, macR]; ring

private lemma hasDerivAt_macF2 {x : ℝ} (hx : 0 < x) : HasDerivAt macF2 (macF3 x) x := by
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  refine (((hasDerivAt_macR hx).const_mul (-2)).fun_sub
    (hid.fun_mul (hasDerivAt_macR1 hx))).congr_deriv ?_
  simp only [macF3]; ring

private lemma macPhi1_eq_macF1_add {x : ℝ} (hx : 0 < x) :
    macPhi1 x = macF1 x + Real.log x + 1 := by
  have hev : macPhi =ᶠ[𝓝 x] (fun y ↦ macF y + y * Real.log y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact macPhi_eq_macF_add_mul_log hy
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    exact (hid.fun_mul (Real.hasDerivAt_log hx.ne')).congr_deriv (by field_simp [hx.ne'])
  have hd_phi := ((hasDerivAt_macF hx).fun_add hmul).congr_of_eventuallyEq hev
  linarith [(hasDerivAt_macPhi x).unique hd_phi]

private lemma integrableOn_macF_Ioi_zero : IntegrableOn macF (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn macF (Set.Ioc (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ macPhi x - x * Real.log x) (Set.Icc 0 1) :=
      ((continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_macPhi x).continuousAt).sub
        Real.continuous_mul_log).continuousOn
    refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro x hx; linarith [macPhi_eq_macF_add_mul_log hx.1]
  have h2 : IntegrableOn macF (Set.Ioi (1 : ℝ)) volume := by
    let c₀ : ℝ := 1 - Real.exp (-1)
    have hc₀ : 0 < c₀ := one_sub_exp_neg_pos zero_lt_one
    have hdom := ((integral_Ioi_mul_exp_neg zero_lt_one).1.mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).const_mul c₀⁻¹
    refine hdom.mono' ?_ ?_
    · exact (measurable_id.neg.mul (Real.measurable_log.comp
        (measurable_const.sub
          (Real.continuous_exp.measurable.comp measurable_neg)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog : Real.log (1 - Real.exp (-x)) ≤ 0 :=
        Real.log_nonpos (one_sub_exp_neg_pos hx0).le (by linarith [Real.exp_pos (-x)])
      have hnonneg : 0 ≤ macF x := by simp only [macF]; nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, macF,
        show -x * Real.log (1 - Real.exp (-x)) = x * (-Real.log (1 - Real.exp (-x))) by ring]
      have hle := neg_log_one_sub_le (Real.exp_lt_one_iff.mpr (show -x < 0 by linarith))
      have hden : c₀ ≤ 1 - Real.exp (-x) := by
        dsimp [c₀]; linarith [Real.exp_le_exp.mpr (show -x ≤ -1 by linarith [Set.mem_Ioi.mp hx])]
      have hdiv := div_le_div_of_nonneg_left (Real.exp_nonneg (-x)) hc₀ hden
      calc x * (-Real.log (1 - Real.exp (-x))) ≤ x * (Real.exp (-x) / c₀) :=
            mul_le_mul_of_nonneg_left (hle.trans hdiv) hx0.le
        _ = c₀⁻¹ * (x * Real.exp (-1 * x)) := by rw [neg_one_mul]; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private lemma continuousOn_macF3_Ioi : ContinuousOn macF3 (Set.Ioi (0 : ℝ)) := by
  intro x hx
  have hd : 1 - Real.exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  have he : ContinuousAt (fun y : ℝ ↦ Real.exp (-y)) x :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  have h1e : ContinuousAt (fun y : ℝ ↦ 1 - Real.exp (-y)) x := continuousAt_const.sub he
  have hr1 : ContinuousAt macR1 x := he.neg.div (h1e.pow 2) (pow_ne_zero 2 hd)
  have hr2 : ContinuousAt macR2 x :=
    (he.mul (continuousAt_const.add he)).div (h1e.pow 3) (pow_ne_zero 3 hd)
  exact ((continuousAt_const.mul hr1).sub (continuousAt_id.mul hr2)).continuousWithinAt

private lemma abs_macF3_le {x : ℝ} (hx : (1 / 2 : ℝ) < x) :
    |macF3 x| ≤ 3 / (1 - Real.exp (-(1 / 2))) ^ 2 * Real.exp (-x) +
      2 / (1 - Real.exp (-(1 / 2))) ^ 3 * (x * Real.exp (-x)) := by
  let c₀ : ℝ := 1 - Real.exp (-(1 / 2))
  have hc₀ : 0 < c₀ := one_sub_exp_neg_pos (by norm_num)
  have hx0 : 0 < x := lt_trans (by norm_num) hx
  have hden : c₀ ≤ 1 - Real.exp (-x) := by
    dsimp [c₀]; linarith [Real.exp_le_exp.mpr (show -x ≤ -(1 / 2) by linarith)]
  have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr1 : |macR1 x| ≤ Real.exp (-x) / c₀ ^ 2 := by
    simp only [macR1, abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_pow,
      abs_of_pos (one_sub_exp_neg_pos hx0)]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hc₀ 2)
      (pow_le_pow_left₀ hc₀.le hden 2)
  have hr2 : |macR2 x| ≤ 2 * Real.exp (-x) / c₀ ^ 3 := by
    simp only [macR2, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (show 0 < 1 + Real.exp (-x) by positivity), abs_pow,
      abs_of_pos (one_sub_exp_neg_pos hx0)]
    have hnum : Real.exp (-x) * (1 + Real.exp (-x)) ≤ 2 * Real.exp (-x) := by
      nlinarith [Real.exp_pos (-x)]
    exact (div_le_div_of_nonneg_right hnum (pow_nonneg (one_sub_exp_neg_pos hx0).le 3)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hc₀ 3) (pow_le_pow_left₀ hc₀.le hden 3))
  rw [macF3]
  calc |-3 * macR1 x - x * macR2 x| ≤ |-3 * macR1 x| + |x * macR2 x| := abs_sub _ _
    _ = 3 * |macR1 x| + x * |macR2 x| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hx0]
    _ ≤ 3 * (Real.exp (-x) / c₀ ^ 2) + x * (2 * Real.exp (-x) / c₀ ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hr1 (by norm_num))
            (mul_le_mul_of_nonneg_left hr2 hx0.le)
    _ = 3 / c₀ ^ 2 * Real.exp (-x) + 2 / c₀ ^ 3 * (x * Real.exp (-x)) := by ring

private lemma integrableOn_macF3_Ioi_half :
    IntegrableOn macF3 (Set.Ioi (1 / 2 : ℝ)) volume := by
  let c₀ : ℝ := 1 - Real.exp (-(1 / 2))
  have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi (1 / 2 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (1 / 2 : ℝ)).congr_fun
      (fun x _ ↦ by dsimp; rw [neg_one_mul]) measurableSet_Ioi
  have hmul_int : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ioi (1 / 2 : ℝ)) volume :=
    ((integral_Ioi_mul_exp_neg zero_lt_one).1.mono_set
      (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2))).congr_fun
      (fun x _ ↦ by dsimp; rw [neg_one_mul]) measurableSet_Ioi
  refine ((hexp_int.const_mul (3 / c₀ ^ 2)).add (hmul_int.const_mul (2 / c₀ ^ 3))).mono'
    ((continuousOn_macF3_Ioi.mono (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]; exact abs_macF3_le hx

private lemma integrableOn_macF3_comp_mul {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hNt : (1 / 2 : ℝ) ≤ (N : ℝ) * t) :
    IntegrableOn (fun u : ℝ ↦ macF3 (u * t)) (Set.Ioi (N : ℝ)) volume := by
  let c₀ : ℝ := 1 - Real.exp (-(1 / 2))
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u * t))) (Set.Ioi (N : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (show -t < 0 by linarith) (N : ℝ)).congr_fun
      (fun u _ ↦ by dsimp; congr 1; ring) measurableSet_Ioi
  have hmul_base : IntegrableOn (fun u : ℝ ↦ t * (u * Real.exp (-t * u)))
      (Set.Ioi (N : ℝ)) volume :=
    ((integral_Ioi_mul_exp_neg ht).1.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg N))).const_mul t
  have hmul_int : IntegrableOn (fun u : ℝ ↦ (u * t) * Real.exp (-(u * t)))
      (Set.Ioi (N : ℝ)) volume :=
    hmul_base.congr_fun (fun u _ ↦ by dsimp; rw [show -t * u = -(u * t) by ring]; ring)
      measurableSet_Ioi
  refine ((hexp_int.const_mul (3 / c₀ ^ 2)).add (hmul_int.const_mul (2 / c₀ ^ 3))).mono' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ macF3 (u * t)) (Set.Ioi (N : ℝ)) :=
      continuousOn_macF3_Ioi.comp (continuous_id.mul continuous_const).continuousOn
        fun u hu ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2)
          (lt_of_le_of_lt hNt (mul_lt_mul_of_pos_right hu ht))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact abs_macF3_le (lt_of_le_of_lt hNt (mul_lt_mul_of_pos_right hu ht))

private lemma tendsto_macF_atTop : Tendsto macF atTop (𝓝 0) := by
  let c₀ : ℝ := 1 - Real.exp (-1)
  have hc₀ : 0 < c₀ := one_sub_exp_neg_pos zero_lt_one
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ ↦ c₀⁻¹ * (x * Real.exp (-1 * x))) atTop (𝓝 0)
    by simpa using (tendsto_mul_exp_neg_mul zero_lt_one).const_mul c₀⁻¹)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog := Real.log_nonpos (one_sub_exp_neg_pos hx0).le (by linarith [Real.exp_pos (-x)])
    simp only [macF]; nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hle := neg_log_one_sub_le (Real.exp_lt_one_iff.mpr (show -x < 0 by linarith))
    have hden : c₀ ≤ 1 - Real.exp (-x) := by
      dsimp [c₀]; linarith [Real.exp_le_exp.mpr (show -x ≤ -1 by linarith)]
    have hdiv := div_le_div_of_nonneg_left (Real.exp_nonneg (-x)) hc₀ hden
    rw [macF, show -x * Real.log (1 - Real.exp (-x)) = x * (-Real.log (1 - Real.exp (-x))) by ring]
    calc x * (-Real.log (1 - Real.exp (-x))) ≤ x * (Real.exp (-x) / c₀) :=
          mul_le_mul_of_nonneg_left (hle.trans hdiv) hx0.le
      _ = c₀⁻¹ * (x * Real.exp (-1 * x)) := by rw [neg_one_mul]; ring

private lemma tendsto_macF1_atTop : Tendsto macF1 atTop (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x))) atTop (𝓝 0) := by
    simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hden).neg
  have h2 : Tendsto (fun x : ℝ ↦ x * macR x) atTop (𝓝 0) := by
    have hnum : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using tendsto_mul_exp_neg_mul zero_lt_one
    have hdiv := hnum.div hden one_ne_zero
    simp only [zero_div] at hdiv
    exact hdiv.congr fun x ↦ by dsimp [macR]; ring
  have hsub := h1.sub h2
  simp only [sub_zero] at hsub
  exact hsub

private lemma integral_mul_log_zero {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x * Real.log x = a ^ 2 / 2 * Real.log a - a ^ 2 / 4 := by
  have hcont : Continuous (fun ε : ℝ ↦ ∫ x in ε..a, x * Real.log x) := by
    have h := intervalIntegral.continuous_primitive (μ := volume)
      (fun b₁ b₂ ↦ Real.continuous_mul_log.intervalIntegrable b₁ b₂) a
    exact h.neg.congr fun ε ↦ (intervalIntegral.integral_symm a ε).symm
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..a, x * Real.log x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..a, x * Real.log x)) :=
    (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun ε : ℝ ↦ (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) -
      (ε ^ 2 / 2 * Real.log ε - ε ^ 2 / 4))
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2 * Real.log a - a ^ 2 / 4)) := by
    have hA : Tendsto (fun ε : ℝ ↦ (ε / 2) * (ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id (X := ℝ)).div_const 2).continuousAt
          (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h1.mul h2
    have hB : Tendsto (fun ε : ℝ ↦ ε ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow (M := ℝ) 2).div_const 4).continuousAt
        (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    have hε : Tendsto (fun ε : ℝ ↦ ε ^ 2 / 2 * Real.log ε - ε ^ 2 / 4) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hA.sub hB).congr fun ε ↦ by ring
    simpa using (tendsto_const_nhds (x := a ^ 2 / 2 * Real.log a - a ^ 2 / 4)).sub hε
  exact tendsto_nhds_unique hlim1 (hlim2.congr' (by
    filter_upwards [Ioo_mem_nhdsGT ha] with ε hε; exact (integral_mul_log_Icc hε.1 hε.2.le).symm))

private lemma em_macPhi {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (1 / t) * (∑ k ∈ Finset.Icc 0 N, macPhi ((k : ℝ) * t)) =
      (1 / t ^ 2) * (∫ x in (0 : ℝ)..((N : ℝ) * t), macPhi x) +
      (1 / (2 * t)) * macPhi ((N : ℝ) * t) +
      (1 / 12) * macPhi1 ((N : ℝ) * t) +
      (t ^ 2 / 6) * ∫ u in (0 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract u) * macPhi3 (u * t) := by
  let g : ℕ → ℝ → ℝ := fun i u ↦
    match i with
    | 0 => macPhi (u * t)
    | 1 => t * macPhi1 (u * t)
    | 2 => t ^ 2 * macPhi2 (u * t)
    | _ => t ^ 3 * macPhi3 (u * t)
  have hcont : ∀ i < 3, ContinuousOn (g i) (Set.Icc ((0 : ℤ) : ℝ) ((N : ℤ) : ℝ)) := by
    intro i hi
    have hmul : Continuous (fun u : ℝ ↦ u * t) := continuous_id.mul continuous_const
    interval_cases i
    · exact ((continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_macPhi x).continuousAt).comp hmul).continuousOn
    · exact (continuous_const.mul ((continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_macPhi1 x).continuousAt).comp hmul)).continuousOn
    · exact (continuous_const.mul ((continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_macPhi2 x).continuousAt).comp hmul)).continuousOn
  have hderiv : ∀ i < 3, ∀ u ∈ Set.Ioo ((0 : ℤ) : ℝ) ((N : ℤ) : ℝ),
      HasDerivAt (g i) (g (i + 1) u) u := by
    intro i hi u _
    have hlin : HasDerivAt (fun v : ℝ ↦ v * t) t u := by
      simpa using (hasDerivAt_id u).mul_const t
    interval_cases i
    · refine ((hasDerivAt_macPhi (u * t)).comp u hlin).congr_deriv ?_; simp only [g]; ring
    · refine (((hasDerivAt_macPhi1 (u * t)).comp u hlin).const_mul t).congr_deriv ?_
      simp only [g]; ring
    · refine (((hasDerivAt_macPhi2 (u * t)).comp u hlin).const_mul (t ^ 2)).congr_deriv ?_
      simp only [g]; ring
  have hint : IntervalIntegrable (g 3) volume ((0 : ℤ) : ℝ) ((N : ℤ) : ℝ) :=
    (continuous_const.mul
      (continuous_macPhi3.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hformula := eulerMaclaurin_three (a := 0) (n := (N : ℤ)) (Int.natCast_nonneg N)
    hcont hderiv hint
  have hsum_eq : ∑ j ∈ Finset.Icc (0 : ℤ) (N : ℤ), g 0 (j : ℝ) =
      ∑ k ∈ Finset.Icc 0 N, macPhi ((k : ℝ) * t) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ))
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; exact ⟨j.toNat, by simp; omega, by omega⟩)
      (fun k _ ↦ by simp [g])
  have hint0 : ∫ u in ((0 : ℤ) : ℝ)..((N : ℤ) : ℝ), g 0 u =
      t⁻¹ * ∫ x in (0 : ℝ)..((N : ℝ) * t), macPhi x := by
    simp only [g, Int.cast_zero, Int.cast_natCast]
    simpa [zero_mul, smul_eq_mul] using intervalIntegral.integral_comp_mul_right macPhi ht.ne'
      (a := (0 : ℝ)) (b := (N : ℝ))
  have hrem : ∫ u in ((0 : ℤ) : ℝ)..((N : ℤ) : ℝ), bernoulliFun 3 (Int.fract u) • g 3 u =
      t ^ 3 * ∫ u in (0 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract u) * macPhi3 (u * t) := by
    have hfun : (fun u : ℝ ↦ bernoulliFun 3 (Int.fract u) • g 3 u) =
        fun u : ℝ ↦ t ^ 3 * (bernoulliFun 3 (Int.fract u) * macPhi3 (u * t)) := by
      ext u; simp only [g, smul_eq_mul]; ring
    simp only [Int.cast_zero, Int.cast_natCast]
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [← hsum_eq, hformula, hint0, hrem]
  have hphi0 : macPhi 0 = 0 := by simp [macPhi]
  have hphi1_0 : macPhi1 0 = 0 := by simp [macPhi1, macPsiD_zero_zero, Real.log_one]
  simp only [g, Int.cast_zero, Int.cast_natCast, zero_mul, hphi0, hphi1_0, mul_zero,
    zero_add, sub_zero, smul_eq_mul]
  field_simp [ht.ne']

private lemma integrableOn_bernoulli_macF3_comp_mul {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hNt : (1 / 2 : ℝ) ≤ (N : ℝ) * t) :
    IntegrableOn (fun u : ℝ ↦ bernoulliFun 3 (Int.fract u) * macF3 (u * t))
      (Set.Ioi (N : ℝ)) volume := by
  obtain ⟨C, _, hC⟩ := exists_bound_bernoulliFun_three
  have hbase := integrableOn_macF3_comp_mul ht hNt
  refine (hbase.norm.const_mul C).mono'
    (measurable_bernoulliFun_three_fract.aestronglyMeasurable.mul hbase.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC u) (abs_nonneg _)

private lemma em_macF_tail {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N)
    (hNt : (1 / 2 : ℝ) ≤ (N : ℝ) * t) :
    (1 / t) * (∑' j : ℕ, macF (((N + 1 + j : ℕ) : ℝ) * t)) =
      (1 / t ^ 2) * (∫ x in Set.Ioi ((N : ℝ) * t), macF x) -
      (1 / (2 * t)) * macF ((N : ℝ) * t) -
      (1 / 12) * macF1 ((N : ℝ) * t) +
      (t ^ 2 / 6) * ∫ u in Set.Ioi (N : ℝ), bernoulliFun 3 (Int.fract u) * macF3 (u * t) := by
  let g : ℕ → ℝ → ℝ := fun i u ↦
    match i with
    | 0 => macF (u * t)
    | 1 => t * macF1 (u * t)
    | 2 => t ^ 2 * macF2 (u * t)
    | _ => t ^ 3 * macF3 (u * t)
  have hEM : ∀ m : ℕ,
      macF ((N : ℝ) * t) + ∑ j ∈ Finset.range m, macF (((N + 1 + j : ℕ) : ℝ) * t) =
        t⁻¹ * (∫ x in ((N : ℝ) * t)..(((N + m : ℕ) : ℝ) * t), macF x) +
        (1 / 2) * (macF ((N : ℝ) * t) + macF (((N + m : ℕ) : ℝ) * t)) +
        (t / 12) * (macF1 (((N + m : ℕ) : ℝ) * t) - macF1 ((N : ℝ) * t)) +
        (t ^ 3 / 6) * ∫ u in (N : ℝ)..((N + m : ℕ) : ℝ),
          bernoulliFun 3 (Int.fract u) * macF3 (u * t) := by
    intro m
    have hle : (N : ℤ) ≤ ((N + m : ℕ) : ℤ) := by omega
    have hcont : ∀ i < 3, ContinuousOn (g i) (Set.Icc ((N : ℤ) : ℝ) (((N + m : ℕ) : ℤ) : ℝ)) := by
      intro i hi u hu
      have hu0 : 0 < u * t := mul_pos (lt_of_lt_of_le (by exact_mod_cast hN) hu.1) ht
      have hlin : ContinuousAt (fun v : ℝ ↦ v * t) u := continuousAt_id.mul continuousAt_const
      interval_cases i
      · exact ((hasDerivAt_macF hu0).continuousAt.comp (f := fun v ↦ v * t) hlin).continuousWithinAt
      · exact (((hasDerivAt_macF1 hu0).continuousAt.comp (f := fun v ↦ v * t) hlin).const_mul
          t).continuousWithinAt
      · exact (((hasDerivAt_macF2 hu0).continuousAt.comp (f := fun v ↦ v * t) hlin).const_mul
          (t ^ 2)).continuousWithinAt
    have hderiv : ∀ i < 3, ∀ u ∈ Set.Ioo ((N : ℤ) : ℝ) (((N + m : ℕ) : ℤ) : ℝ),
        HasDerivAt (g i) (g (i + 1) u) u := by
      intro i hi u hu
      have hu0 : 0 < u * t := mul_pos (lt_trans (by exact_mod_cast hN) hu.1) ht
      have hlin : HasDerivAt (fun v : ℝ ↦ v * t) t u := by
        simpa using (hasDerivAt_id u).mul_const t
      interval_cases i
      · refine ((hasDerivAt_macF hu0).comp u hlin).congr_deriv ?_; simp only [g]; ring
      · refine (((hasDerivAt_macF1 hu0).comp u hlin).const_mul t).congr_deriv ?_
        simp only [g]; ring
      · refine (((hasDerivAt_macF2 hu0).comp u hlin).const_mul (t ^ 2)).congr_deriv ?_
        simp only [g]; ring
    have hint : IntervalIntegrable (g 3) volume ((N : ℤ) : ℝ) (((N + m : ℕ) : ℤ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by exact_mod_cast hle)]
      intro u hu
      have hu0 : 0 < u * t := mul_pos (lt_of_lt_of_le (by exact_mod_cast hN) hu.1) ht
      have hlin : ContinuousAt (fun v : ℝ ↦ v * t) u := continuousAt_id.mul continuousAt_const
      exact (((continuousOn_macF3_Ioi.continuousAt (isOpen_Ioi.mem_nhds hu0)).comp
        (f := fun v ↦ v * t) hlin).const_mul (t ^ 3)).continuousWithinAt
    have hformula := eulerMaclaurin_three hle hcont hderiv hint
    have hsum_eq : ∑ j ∈ Finset.Icc (N : ℤ) ((N + m : ℕ) : ℤ), g 0 (j : ℝ) =
        macF ((N : ℝ) * t) + ∑ j ∈ Finset.range m, macF (((N + 1 + j : ℕ) : ℝ) * t) := by
      have hsplit : Finset.Icc (N : ℤ) ((N + m : ℕ) : ℤ) =
          insert (N : ℤ) (Finset.Icc ((N : ℤ) + 1) ((N + m : ℕ) : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [g, Int.cast_natCast]
      congr 1; symm
      refine Finset.sum_bij (fun j _ ↦ ((N + 1 + j : ℕ) : ℤ))
        (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj
                       exact ⟨(j - (N : ℤ) - 1).toNat, by simp; omega, by omega⟩)
        (fun j _ ↦ by simp)
    have hint0 : ∫ u in ((N : ℤ) : ℝ)..(((N + m : ℕ) : ℤ) : ℝ), g 0 u =
        t⁻¹ * ∫ x in ((N : ℝ) * t)..(((N + m : ℕ) : ℝ) * t), macF x := by
      simp only [g, Int.cast_natCast]
      simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_right macF ht.ne'
        (a := (N : ℝ)) (b := ((N + m : ℕ) : ℝ))
    have hrem : ∫ u in ((N : ℤ) : ℝ)..(((N + m : ℕ) : ℤ) : ℝ),
        bernoulliFun 3 (Int.fract u) • g 3 u =
        t ^ 3 * ∫ u in (N : ℝ)..((N + m : ℕ) : ℝ),
          bernoulliFun 3 (Int.fract u) * macF3 (u * t) := by
      have hfun : (fun u : ℝ ↦ bernoulliFun 3 (Int.fract u) • g 3 u) =
          fun u : ℝ ↦ t ^ 3 * (bernoulliFun 3 (Int.fract u) * macF3 (u * t)) := by
        ext u; simp only [g, smul_eq_mul]; ring
      simp only [Int.cast_natCast]
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [← hsum_eq, hformula, hint0, hrem]
    simp only [g, Int.cast_natCast, smul_eq_mul]; ring
  have hsumm_tail : Summable (fun j : ℕ ↦ macF (((N + 1 + j : ℕ) : ℝ) * t)) :=
    ((summable_macMahonLogReal ht).comp_injective
      (add_left_injective N) |>.mul_left t).congr fun j ↦ by
      simp only [Function.comp_apply, macF, Nat.cast_add, Nat.cast_one]; ring
  have hNm_top : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m ↦ add_comm m N)
  have hNmt_top : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) * t) atTop atTop :=
    hNm_top.atTop_mul_const ht
  have hlim1 := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi ((N : ℝ) * t)
    (integrableOn_macF_Ioi_zero.mono_set (Set.Ioi_subset_Ioi (by positivity)))
    hNmt_top).const_mul t⁻¹
  have hlim2 : Tendsto (fun m : ℕ ↦ (1 / 2) * (macF ((N : ℝ) * t) +
      macF (((N + m : ℕ) : ℝ) * t))) atTop (𝓝 ((1 / 2) * macF ((N : ℝ) * t))) := by
    have h := ((tendsto_const_nhds (x := macF ((N : ℝ) * t))).add
      (tendsto_macF_atTop.comp hNmt_top)).const_mul (1 / 2)
    simpa only [add_zero, Function.comp_apply] using h
  have hlim3 : Tendsto (fun m : ℕ ↦ (t / 12) * (macF1 (((N + m : ℕ) : ℝ) * t) -
      macF1 ((N : ℝ) * t))) atTop (𝓝 (-(t / 12) * macF1 ((N : ℝ) * t))) := by
    rw [show -(t / 12) * macF1 ((N : ℝ) * t) = (t / 12) * (0 - macF1 ((N : ℝ) * t)) by ring]
    exact ((tendsto_macF1_atTop.comp hNmt_top).sub
      (tendsto_const_nhds (x := macF1 ((N : ℝ) * t)))).const_mul (t / 12)
  have hlim4 := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ)
    (integrableOn_bernoulli_macF3_comp_mul ht hNt) hNm_top).const_mul (t ^ 3 / 6)
  have heq_lim := tendsto_nhds_unique
    (tendsto_const_nhds.add hsumm_tail.hasSum.tendsto_sum_nat)
    ((((hlim1.add hlim2).add hlim3).add hlim4).congr fun m ↦ (hEM m).symm)
  have hsub : ∑' j : ℕ, macF (((N + 1 + j : ℕ) : ℝ) * t) =
      t⁻¹ * (∫ x in Set.Ioi ((N : ℝ) * t), macF x) - (1 / 2) * macF ((N : ℝ) * t) -
      (t / 12) * macF1 ((N : ℝ) * t) +
      (t ^ 3 / 6) * ∫ u in Set.Ioi (N : ℝ), bernoulliFun 3 (Int.fract u) * macF3 (u * t) := by
    linarith
  rw [hsub]; field_simp [ht.ne']

private lemma integral_Ioi_abs_macF3_comp_mul {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hNt : (1 / 2 : ℝ) ≤ (N : ℝ) * t) :
    ∫ u in Set.Ioi (N : ℝ), |macF3 (u * t)| = t⁻¹ * ∫ x in Set.Ioi ((N : ℝ) * t), |macF3 x| := by
  have hNm_top : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m ↦ add_comm m N)
  have hNmt_top : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) * t) atTop atTop :=
    hNm_top.atTop_mul_const ht
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ)
    (integrableOn_macF3_comp_mul ht hNt).norm hNm_top
  have h2 := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi ((N : ℝ) * t)
    (integrableOn_macF3_Ioi_half.mono_set (Set.Ioi_subset_Ioi hNt)).norm hNmt_top).const_mul t⁻¹
  refine tendsto_nhds_unique h1 (h2.congr fun m ↦ ?_)
  simpa [smul_eq_mul] using (intervalIntegral.integral_comp_mul_right (fun x ↦ |macF3 x|) ht.ne'
    (a := (N : ℝ)) (b := ((N + m : ℕ) : ℝ))).symm

private lemma sum_Icc_nat_id (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast; ring

/-- Exact $t \to 0^+$ asymptotic expansion of the real MacMahon log-generating function:
`macMahonLogReal t =
  (riemannZeta 3).re / t ^ 2 + (1 / 12) * log t + (deriv riemannZeta (-1)).re + o(1)`. -/
theorem tendsto_macMahonLogReal_sub :
    Filter.Tendsto
      (fun t : ℝ ↦ macMahonLogReal t -
        ((riemannZeta 3).re / t ^ 2 + (1 / 12 : ℝ) * Real.log t +
          (deriv riemannZeta (-1 : ℂ)).re))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨CB, hCB0, hCB⟩ := exists_bound_bernoulliFun_three
  obtain ⟨Cphi, hCphi⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_macPhi3.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let Cphi' : ℝ := max Cphi 0
  let If3 : ℝ := ∫ x in Set.Ioi (1 / 2 : ℝ), |macF3 x|
  let K : ℝ := CB * Cphi' / 6 + CB * If3 / 6
  let gkErr : ℕ → ℝ := fun N ↦
    (1 / 12 - (deriv riemannZeta (-1 : ℂ)).re) -
      ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log k) -
        (((N : ℝ) ^ 2 / 2 + (N : ℝ) / 2 + 1 / 12) * Real.log N - (N : ℝ) ^ 2 / 4))
  have hgk_zero : Tendsto (fun t : ℝ ↦ gkErr ⌊1 / t⌋₊) (𝓝[>] 0) (𝓝 0) := by
    have hgk_nat : Tendsto gkErr atTop (𝓝 0) := by
      simpa [gkErr] using (tendsto_const_nhds (x := 1 / 12 - (deriv riemannZeta (-1 : ℂ)).re)).sub
        tendsto_sum_mul_log_sub
    have hinv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact hgk_nat.comp (tendsto_nat_floor_atTop.comp hinv)
  have hrem_bound : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      |macMahonLogReal t - ((riemannZeta 3).re / t ^ 2 + (1 / 12 : ℝ) * Real.log t +
        (deriv riemannZeta (-1 : ℂ)).re) - gkErr ⌊1 / t⌋₊| ≤ K * t := by
    intro t ht ht2
    let N : ℕ := ⌊1 / t⌋₊
    have h2le : (2 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have hN2 : 2 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast h2le)
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNt_le : (N : ℝ) * t ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
    have hNt_ge : (1 / 2 : ℝ) ≤ (N : ℝ) * t := by
      have h1 : 1 / t - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one (1 / t)]
      have h2 := mul_lt_mul_of_pos_right h1 ht
      rw [sub_mul, div_mul_cancel₀ _ ht.ne', one_mul] at h2; linarith
    have ha_pos : 0 < (N : ℝ) * t := lt_of_lt_of_le (by norm_num) hNt_ge
    have hsplit := (summable_macMahonLogReal ht).sum_add_tsum_nat_add N
    rw [← macMahonLogReal_def] at hsplit
    have hS1 : ∑ k ∈ Finset.range N, -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t)) =
        (1 / t) * (∑ k ∈ Finset.Icc 0 N, macPhi ((k : ℝ) * t)) -
        (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log k) -
        ((N : ℝ) * ((N : ℝ) + 1) / 2) * Real.log t := by
      have hsum_shift : ∑ k ∈ Finset.range N,
          -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t)) =
          ∑ k ∈ Finset.Icc 1 N, (1 / t) * macF ((k : ℝ) * t) :=
        Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, by simp; omega, by omega⟩)
          (fun k _ ↦ by simp only [macF, Nat.cast_add, Nat.cast_one]; field_simp [ht.ne'])
      have hphi_split : ∑ k ∈ Finset.Icc 0 N, macPhi ((k : ℝ) * t) =
          ∑ k ∈ Finset.Icc 1 N, macPhi ((k : ℝ) * t) := by
        rw [show Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        simp [macPhi]
      have hphi_term : ∑ k ∈ Finset.Icc 1 N, macPhi ((k : ℝ) * t) =
          (∑ k ∈ Finset.Icc 1 N, macF ((k : ℝ) * t)) +
          t * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.log k) +
          t * Real.log t * (∑ k ∈ Finset.Icc 1 N, (k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : (0 : ℝ) < (k : ℝ) := by
          simp only [Finset.mem_Icc] at hk; exact_mod_cast (by omega : 0 < k)
        rw [macPhi_eq_macF_add_mul_log (mul_pos hk0 ht), Real.log_mul hk0.ne' ht.ne']; ring
      rw [hsum_shift, hphi_split, hphi_term, sum_Icc_nat_id, ← Finset.mul_sum]
      field_simp [ht.ne']; ring
    have hS2 : (∑' j : ℕ, -(((j + N : ℕ) + 1 : ℝ)) *
        Real.log (1 - Real.exp (-(((j + N : ℕ) + 1 : ℝ)) * t))) =
        (1 / t) * (∑' j : ℕ, macF (((N + 1 + j : ℕ) : ℝ) * t)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [macF, show (((N + 1 + j : ℕ) : ℝ)) = ((j + N : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [ht.ne']
    have hint_comb : (∫ x in (0 : ℝ)..((N : ℝ) * t), macPhi x) +
        (∫ x in Set.Ioi ((N : ℝ) * t), macF x) =
        (riemannZeta 3).re +
        (((N : ℝ) * t) ^ 2 / 2 * Real.log ((N : ℝ) * t) - ((N : ℝ) * t) ^ 2 / 4) := by
      have hphi_int : ∫ x in (0 : ℝ)..((N : ℝ) * t), macPhi x =
          (∫ x in Set.Ioc (0 : ℝ) ((N : ℝ) * t), macF x) +
          (∫ x in (0 : ℝ)..((N : ℝ) * t), x * Real.log x) := by
        have hmul_int : IntegrableOn (fun x : ℝ ↦ x * Real.log x)
            (Set.Ioc (0 : ℝ) ((N : ℝ) * t)) volume :=
          Real.continuous_mul_log.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_of_le ha_pos.le,
          ← integral_add (integrableOn_macF_Ioi_zero.mono_set Set.Ioc_subset_Ioi_self) hmul_int]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ macPhi_eq_macF_add_mul_log hx.1
      have hunion : (∫ x in Set.Ioc (0 : ℝ) ((N : ℝ) * t), macF x) +
          (∫ x in Set.Ioi ((N : ℝ) * t), macF x) = ∫ x in Set.Ioi (0 : ℝ), macF x := by
        rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrableOn_macF_Ioi_zero.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_macF_Ioi_zero.mono_set (Set.Ioi_subset_Ioi ha_pos.le)),
          Set.Ioc_union_Ioi_eq_Ioi ha_pos.le]
      rw [hphi_int, add_right_comm, hunion, integral_Ioi_macF, integral_mul_log_zero ha_pos]
    let R1 : ℝ := (t ^ 2 / 6) *
      ∫ u in (0 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract u) * macPhi3 (u * t)
    let R2 : ℝ := (t ^ 2 / 6) *
      ∫ u in Set.Ioi (N : ℝ), bernoulliFun 3 (Int.fract u) * macF3 (u * t)
    have hdiff_eq : macMahonLogReal t - ((riemannZeta 3).re / t ^ 2 + (1 / 12 : ℝ) * Real.log t +
        (deriv riemannZeta (-1 : ℂ)).re) - gkErr N = R1 + R2 := by
      rw [← hsplit, hS1, hS2, em_macPhi ht N, em_macF_tail ht hN1 hNt_ge]
      have hlog_mul : Real.log ((N : ℝ) * t) = Real.log N + Real.log t :=
        Real.log_mul hNpos.ne' ht.ne'
      have hcomb_scaled :
          (1 / t ^ 2) * (∫ x in (0 : ℝ)..((N : ℝ) * t), macPhi x) +
          (1 / t ^ 2) * (∫ x in Set.Ioi ((N : ℝ) * t), macF x) =
          (riemannZeta 3).re / t ^ 2 +
          ((N : ℝ) ^ 2 / 2 * (Real.log N + Real.log t) - (N : ℝ) ^ 2 / 4) := by
        rw [← mul_add, hint_comb, hlog_mul]; field_simp [ht.ne']
      have hbdry1 : (1 / (2 * t)) * macPhi ((N : ℝ) * t) - (1 / (2 * t)) * macF ((N : ℝ) * t) =
          (N : ℝ) / 2 * (Real.log N + Real.log t) := by
        rw [← mul_sub, show macPhi ((N : ℝ) * t) - macF ((N : ℝ) * t) =
          ((N : ℝ) * t) * Real.log ((N : ℝ) * t) by linarith [macPhi_eq_macF_add_mul_log ha_pos],
          hlog_mul]
        field_simp [ht.ne']
      have hbdry2 : (1 / 12) * macPhi1 ((N : ℝ) * t) - (1 / 12) * macF1 ((N : ℝ) * t) =
          (1 / 12) * (Real.log N + Real.log t) + 1 / 12 := by
        rw [← mul_sub, show macPhi1 ((N : ℝ) * t) - macF1 ((N : ℝ) * t) =
          Real.log ((N : ℝ) * t) + 1 by linarith [macPhi1_eq_macF1_add ha_pos], hlog_mul]
        ring
      dsimp only [gkErr, R1, R2]
      linarith [hcomb_scaled, hbdry1, hbdry2]
    have hR1 : |R1| ≤ CB * Cphi' / 6 * t := by
      dsimp only [R1]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 / 6)]
      have hint_le : |∫ u in (0 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract u) * macPhi3 (u * t)| ≤
          CB * Cphi' * (N : ℝ) := by
        rw [← Real.norm_eq_abs]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := CB * Cphi')
          (a := (0 : ℝ)) (b := (N : ℝ))
          (f := fun u ↦ bernoulliFun 3 (Int.fract u) * macPhi3 (u * t))
          fun u hu ↦ by
            rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at hu
            have hut : u * t ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hu.1.le ht.le, (mul_le_mul_of_nonneg_right hu.2 ht.le).trans hNt_le⟩
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hCB u) ((Real.norm_eq_abs _ ▸ hCphi _ hut).trans (le_max_left _ _))
              (abs_nonneg _) hCB0
        simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
      calc (t ^ 2 / 6) * |∫ u in (0 : ℝ)..(N : ℝ), bernoulliFun 3 (Int.fract u) * macPhi3 (u * t)|
          ≤ (t ^ 2 / 6) * (CB * Cphi' * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (CB * Cphi' / 6) * t * ((N : ℝ) * t) := by ring
        _ ≤ (CB * Cphi' / 6) * t * 1 := mul_le_mul_of_nonneg_left hNt_le (by positivity)
        _ = CB * Cphi' / 6 * t := mul_one _
    have hR2 : |R2| ≤ CB * If3 / 6 * t := by
      dsimp only [R2]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 / 6)]
      have hint_le : |∫ u in Set.Ioi (N : ℝ), bernoulliFun 3 (Int.fract u) * macF3 (u * t)| ≤
          CB * (t⁻¹ * If3) := by
        calc |∫ u in Set.Ioi (N : ℝ), bernoulliFun 3 (Int.fract u) * macF3 (u * t)|
            ≤ ∫ u in Set.Ioi (N : ℝ), ‖bernoulliFun 3 (Int.fract u) * macF3 (u * t)‖ := by
              rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioi (N : ℝ), CB * |macF3 (u * t)| := by
              refine setIntegral_mono_on (integrableOn_bernoulli_macF3_comp_mul ht hNt_ge).norm
                ((integrableOn_macF3_comp_mul ht hNt_ge).norm.const_mul CB) measurableSet_Ioi
                fun u _ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hCB u) (abs_nonneg _)
          _ = CB * (t⁻¹ * ∫ x in Set.Ioi ((N : ℝ) * t), |macF3 x|) := by
              rw [integral_const_mul, integral_Ioi_abs_macF3_comp_mul ht hNt_ge]
          _ ≤ CB * (t⁻¹ * If3) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le))
                hCB0
              exact setIntegral_mono_set integrableOn_macF3_Ioi_half.norm
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hNt_ge))
      calc (t ^ 2 / 6) * |∫ u in Set.Ioi (N : ℝ), bernoulliFun 3 (Int.fract u) * macF3 (u * t)|
          ≤ (t ^ 2 / 6) * (CB * (t⁻¹ * If3)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = CB * If3 / 6 * t := by field_simp [ht.ne']
    rw [hdiff_eq]
    calc |R1 + R2| ≤ |R1| + |R2| := abs_add_le R1 R2
      _ ≤ CB * Cphi' / 6 * t + CB * If3 / 6 * t := add_le_add hR1 hR2
      _ = K * t := by dsimp only [K]; ring
  have hrem_zero : Tendsto (fun t : ℝ ↦ macMahonLogReal t - ((riemannZeta 3).re / t ^ 2 +
      (1 / 12 : ℝ) * Real.log t + (deriv riemannZeta (-1 : ℂ)).re) - gkErr ⌊1 / t⌋₊)
      (𝓝[>] 0) (𝓝 0) := by
    have hKt : Tendsto (fun t : ℝ ↦ K * t) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using h.const_mul K
    refine squeeze_zero_norm' ?_ hKt
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Real.norm_eq_abs]; exact hrem_bound t ht.1 ht.2.le
  have hsum := hrem_zero.add hgk_zero
  simp only [add_zero] at hsum
  exact hsum.congr fun t ↦ by ring

end PlanePartition
