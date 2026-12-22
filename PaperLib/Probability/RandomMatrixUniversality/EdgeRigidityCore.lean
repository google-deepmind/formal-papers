module

public import PaperLib.Probability.RandomMatrixUniversality.DiscreteDysonStep
public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolventBounds
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Strong Local Law to Eigenvalue Rigidity, Dyson Coupling Bounds, and Outside-Spectrum Control

Under standard Lean axioms, bridge from Strong Local Law bounds to 1D counting rigidity,
semicircle CDF/quantile
inversion, index-weighted rigidity, `dysonRigidityEvent` / `dysonMomentPow 1 64`, and outside-edge
`edgeImTrace` / no-outliers / moment transfer. -/

public section
noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Strong Local Law predicate and 1D Poisson–Cauchy eigenvalue counting -/

/-- Deterministic Strong Local Law event for an `N × N` Hermitian matrix `A` on
`{E + i η : |E| ≤ E₀, η_min ≤ η ≤ 2}` with `‖A‖ ≤ E₀ - 1`. -/
def IsStrongLocalLawMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (E₀ η_min M_avg : ℝ) : Prop :=
  A.IsHermitian ∧ ‖A‖ ≤ E₀ - 1 ∧
  ∀ E η : ℝ, |E| ≤ E₀ → η_min ≤ η → η ≤ 2 →
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i) -
      resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)‖ ≤ M_avg / ((N : ℝ) * η)

/-- Definitional expansion of `ProbabilityTheory.IsStrongLocalLawMatrix`. -/
theorem isStrongLocalLawMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (E₀ η_min M_avg : ℝ) :
    IsStrongLocalLawMatrix A E₀ η_min M_avg ↔
      A.IsHermitian ∧ ‖A‖ ≤ E₀ - 1 ∧
      ∀ E η : ℝ, |E| ≤ E₀ → η_min ≤ η → η ≤ 2 →
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)‖ ≤
          M_avg / ((N : ℝ) * η) := Iff.rfl

/-- Extract Hermiticity from `ProbabilityTheory.IsStrongLocalLawMatrix`. -/
theorem IsStrongLocalLawMatrix.isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {E₀ η_min M_avg : ℝ} (h : IsStrongLocalLawMatrix A E₀ η_min M_avg) : A.IsHermitian :=
  ((isStrongLocalLawMatrix_def A E₀ η_min M_avg).mp h).1

section PoissonCountingHelpers

private def poissonInd (a b η x : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arctan ((b - x) / η) - Real.arctan ((a - x) / η))
private lemma sq_add_sq_ne_zero_of_pos (u : ℝ) {v : ℝ} (hv : 0 < v) : u ^ 2 + v ^ 2 ≠ 0 :=
  ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hv))
private lemma re_inv_real_sub_complex (x E y : ℝ) :
    (((x : ℂ) - (⟨E, y⟩ : ℂ))⁻¹).re = (x - E) / ((x - E) ^ 2 + y ^ 2) := by
  rw [show (x : ℂ) - (⟨E, y⟩ : ℂ) = ⟨x - E, -y⟩ by apply Complex.ext <;> simp,
    Complex.inv_re, Complex.normSq_apply]; dsimp only; ring
private lemma im_inv_real_sub_complex_eq (x E y : ℝ) :
    (((x : ℂ) - (⟨E, y⟩ : ℂ))⁻¹).im = y / ((x - E) ^ 2 + y ^ 2) := by
  rw [show (x : ℂ) - (⟨E, y⟩ : ℂ) = ⟨x - E, -y⟩ by apply Complex.ext <;> simp,
    Complex.inv_im, Complex.normSq_apply]; dsimp only; ring
private lemma abs_eigenvalues₀_le_norm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin N))) : |hA.eigenvalues₀ k| ≤ ‖A‖ := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [show hA.eigenvalues₀ k = hA.eigenvalues (e k) by simp [Matrix.IsHermitian.eigenvalues, e],
    hA.l2_opNorm_eq_norm_eigenvalues]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues (e k)

private lemma avg_trace_resolvent_eq_sum_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E y : ℝ} (hy : 0 < y) :
    ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i) =
      (N : ℂ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
        (((hA.eigenvalues₀ k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ := by
  rw [show ∑ i : Fin N, (A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i =
      ∑ j : Fin N, (((hA.eigenvalues j : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ by
    simpa [Matrix.trace] using hA.trace_inv_sub_smul_one
      (hA.notMem_spectrum_of_im_ne_zero (by change y ≠ 0; exact hy.ne'))]
  exact congrArg _ (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    fun k ↦ (((hA.eigenvalues₀ k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹)

private lemma re_avg_trace_resolvent {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E y : ℝ} (hy : 0 < y) :
    (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i)).re =
      (N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
        (hA.eigenvalues₀ k - E) / ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2) := by
  rw [avg_trace_resolvent_eq_sum_eigenvalues₀ hA hy, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ re_inv_real_sub_complex _ E y)

private lemma im_avg_trace_resolvent {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E y : ℝ} (hy : 0 < y) :
    (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i)).im =
      (N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
        y / ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2) := by
  rw [avg_trace_resolvent_eq_sum_eigenvalues₀ hA hy, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ im_inv_real_sub_complex_eq _ E y)

private lemma re_resolventTransform_semicircleReal {E y : ℝ} (hy : 0 < y) :
    (resolventTransform (semicircleReal 0 1) (⟨E, y⟩ : ℂ)).re =
      ∫ x, (x - E) / ((x - E) ^ 2 + y ^ 2) ∂semicircleReal 0 1 := by
  rw [resolventTransform_apply]
  refine (integral_re (integrable_resolvent_of_im_ne_zero (μ := semicircleReal 0 1)
    (z := (⟨E, y⟩ : ℂ)) (by simpa using hy.ne'))).symm.trans (integral_congr_ae (.of_forall
      fun x ↦ by simpa [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap] using
        re_inv_real_sub_complex x E y))

private lemma poissonInd_eq_horiz_integral (a b : ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    poissonInd a b η x = (1 / Real.pi) * ∫ E in a..b, η / ((x - E) ^ 2 + η ^ 2) := by
  rw [poissonInd]; congr 1
  have hint : IntervalIntegrable (fun E : ℝ ↦ η / ((x - E) ^ 2 + η ^ 2)) volume a b :=
    (Continuous.div continuous_const (((continuous_const.sub continuous_id).pow 2).add
      continuous_const) fun E ↦ sq_add_sq_ne_zero_of_pos _ hη).intervalIntegrable a b
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ Real.arctan ((u - x) / η)) (fun E _ ↦ ?_) hint).symm
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - x) / η) (1 / η) E :=
    ((hasDerivAt_id' E).sub_const x).div_const η
  refine ((Real.hasDerivAt_arctan ((E - x) / η)).comp E h1).congr_deriv ?_
  have hden : (0 : ℝ) < 1 + ((E - x) / η) ^ 2 := by positivity
  field_simp [hη.ne', hden.ne', sq_add_sq_ne_zero_of_pos (x - E) hη]; ring

private lemma poissonInd_sub_eq_vert_integral (a b : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (x : ℝ) :
    poissonInd a b 1 x - poissonInd a b η x =
      (1 / Real.pi) * ∫ y in η..1,
        ((x - b) / ((x - b) ^ 2 + y ^ 2) - (x - a) / ((x - a) ^ 2 + y ^ 2)) := by
  have hint (E : ℝ) :
      IntervalIntegrable (fun y : ℝ ↦ (x - E) / ((x - E) ^ 2 + y ^ 2)) volume η 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hη1]
    exact continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) fun y hy ↦
      sq_add_sq_ne_zero_of_pos (x - E) (hη.trans_le hy.1)
  have hftc (E : ℝ) : Real.arctan ((E - x) / 1) - Real.arctan ((E - x) / η) =
      ∫ y in η..1, (x - E) / ((x - E) ^ 2 + y ^ 2) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Real.arctan ((E - x) / u)) (fun y hy ↦ ?_) (hint E)).symm
    have hy' : 0 < y := hη.trans_le (Set.uIcc_of_le hη1 ▸ hy).1
    have h1 : HasDerivAt (fun u : ℝ ↦ (E - x) / u) (-(E - x) / y ^ 2) y := by
      simpa only [div_eq_mul_inv] using
        ((hasDerivAt_inv hy'.ne').const_mul (E - x)).congr_deriv (by ring)
    refine ((Real.hasDerivAt_arctan ((E - x) / y)).comp y h1).congr_deriv ?_
    field_simp [hy'.ne', sq_add_sq_ne_zero_of_pos (x - E) hy']; ring
  rw [intervalIntegral.integral_sub (hint b) (hint a), ← hftc b, ← hftc a,
    poissonInd, poissonInd]; ring

private lemma integrable_poissonInd (a b η : ℝ) :
    Integrable (fun x : ℝ ↦ poissonInd a b η x) (semicircleReal 0 1) := by
  have hcont : Continuous fun x : ℝ ↦ poissonInd a b η x := by unfold poissonInd; fun_prop
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, poissonInd, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by
    linarith [(Real.neg_pi_div_two_lt_arctan ((b - x) / η)).le,
      (Real.arctan_lt_pi_div_two ((a - x) / η)).le], by
    linarith [(Real.arctan_lt_pi_div_two ((b - x) / η)).le,
      (Real.neg_pi_div_two_lt_arctan ((a - x) / η)).le]⟩) (by positivity)).trans_eq
    (one_div_mul_cancel Real.pi_pos.ne')

private lemma integrable_tail_semicircle (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ η / (η + |x - E|)) (semicircleReal 0 1) :=
  (integrable_const (1 : ℝ)).mono'
    (continuous_const.div (continuous_const.add (continuous_id.sub continuous_const).abs)
      fun x ↦ ne_of_gt (by dsimp; linarith [abs_nonneg (x - E)])).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_one (by linarith [abs_nonneg (x - E)])).mpr (by linarith [abs_nonneg (x - E)]))

private lemma integral_intervalIntegral_swap_semicircle {c d C : ℝ} (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ Set.Ioc c d))
    (hbd : ∀ x : ℝ, ∀ y ∈ Set.Ioc c d, |f x y| ≤ C) :
    Integrable (fun x ↦ ∫ y in c..d, f x y) (semicircleReal 0 1) ∧
    IntervalIntegrable (fun y ↦ ∫ x, f x y ∂semicircleReal 0 1) volume c d ∧
    ∫ x, (∫ y in c..d, f x y) ∂semicircleReal 0 1 =
      ∫ y in c..d, (∫ x, f x y ∂semicircleReal 0 1) := by
  simp_rw [intervalIntegral.integral_of_le hcd]
  have hms : MeasurableSet (Set.univ ×ˢ Set.Ioc c d : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have hrest : (semicircleReal 0 1).prod (volume.restrict (Set.Ioc c d)) =
      ((semicircleReal 0 1).prod volume).restrict (Set.univ ×ˢ Set.Ioc c d) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hprod : Integrable (Function.uncurry f)
      ((semicircleReal 0 1).prod (volume.restrict (Set.Ioc c d))) :=
    (integrable_const C).mono' (hrest ▸ hcont.aestronglyMeasurable hms)
      ((hrest ▸ ae_restrict_mem hms).mono fun p hp ↦ by
        simpa only [Real.norm_eq_abs, Function.uncurry] using hbd p.1 p.2 hp.2)
  exact ⟨hprod.integral_prod_left,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr hprod.integral_prod_right,
    integral_integral_swap hprod⟩

private lemma half_sub_arctan_div_pi_le {u : ℝ} (hu : 0 ≤ u) :
    1 / 2 - (1 / Real.pi) * Real.arctan u ≤ 1 / (1 + u) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi) (Real.arctan_nonneg.mpr hu),
      one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 1 + u) (by linarith : 1 + u ≤ 2)]
  · have hu0 : 0 < u := zero_lt_one.trans hu1
    have htan : Real.arctan u⁻¹ ≤ u⁻¹ := by
      simpa only [Real.tan_arctan] using Real.le_tan (Real.arctan_nonneg.mpr (by positivity))
        (Real.arctan_lt_pi_div_two _)
    rw [show 1 / 2 - (1 / Real.pi) * Real.arctan u = (1 / Real.pi) * Real.arctan u⁻¹ by
      rw [Real.arctan_inv_of_pos hu0]; field_simp [Real.pi_pos.ne']]
    exact ((mul_le_mul_of_nonneg_left htan (by positivity)).trans_eq
      (by rw [one_div, ← mul_inv])).trans
      (by rw [one_div]; exact inv_anti₀ (by linarith) (by nlinarith [Real.pi_gt_three]))

private lemma abs_poissonInd_sub_indicator_le {a b η : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (x : ℝ) :
    |poissonInd a b η x - (if a ≤ x ∧ x ≤ b then (1 : ℝ) else 0)| ≤
      η / (η + |x - a|) + η / (η + |x - b|) := by
  have hhalf_ge (t : ℝ) : (1 / Real.pi) * Real.arctan t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two t).le (by positivity)).trans_eq
      (by field_simp [Real.pi_pos.ne'])
  have hbound (d : ℝ) (hd : 0 ≤ d) :
      1 / 2 - (1 / Real.pi) * Real.arctan (d / η) ≤ η / (η + d) :=
    (half_sub_arctan_div_pi_le (div_nonneg hd hη.le)).trans_eq
      (by field_simp [hη.ne', ne_of_gt (by linarith : 0 < η + d)])
  have hnn_a : 0 ≤ η / (η + |x - a|) := by positivity
  have hnn_b : 0 ≤ η / (η + |x - b|) := by positivity
  by_cases hmem : a ≤ x ∧ x ≤ b
  · simp only [hmem, and_self, ↓reduceIte]
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hmem.1; have hba : 0 ≤ b - x := sub_nonneg.mpr hmem.2
    have hle1 : poissonInd a b η x ≤ 1 := by
      rw [poissonInd, show (a - x) / η = -((x - a) / η) by ring, Real.arctan_neg, sub_neg_eq_add,
        mul_add]; linarith [hhalf_ge ((b - x) / η), hhalf_ge ((x - a) / η)]
    rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub, poissonInd,
      show (a - x) / η = -((x - a) / η) by ring, Real.arctan_neg, sub_neg_eq_add, mul_add,
      abs_of_nonneg hxa, abs_sub_comm x b, abs_of_nonneg hba]
    linarith [hbound (x - a) hxa, hbound (b - x) hba]
  · simp only [hmem, ↓reduceIte, sub_zero]
    rw [poissonInd, abs_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))))]
    rcases (not_and_or.mp hmem) with hxa | hbx
    · have hax : 0 ≤ a - x := by linarith [not_le.mp hxa]
      rw [show |x - a| = a - x by rw [abs_sub_comm, abs_of_nonneg hax]] at hnn_a ⊢
      rw [mul_sub]; linarith [hbound (a - x) hax, hhalf_ge ((b - x) / η)]
    · have hxb : 0 ≤ x - b := by linarith [not_le.mp hbx]
      rw [show |x - b| = x - b from abs_of_nonneg hxb] at hnn_b ⊢
      rw [show (b - x) / η = -((x - b) / η) by ring, show (a - x) / η = -((x - a) / η) by ring,
        Real.arctan_neg, Real.arctan_neg, mul_sub]
      linarith [hbound (x - b) hxb, hhalf_ge ((x - a) / η)]

private lemma cauchy_tail_le_integral {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (x E : ℝ) :
    η / (η + |x - E|) ≤ η + 5 * η * ∫ y in η..2, ((x - E) ^ 2 + y ^ 2)⁻¹ := by
  set d := |x - E|
  have hf_int (a b : ℝ) (ha : η ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun y : ℝ ↦ ((x - E) ^ 2 + y ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
    exact (continuousOn_const.add (continuousOn_id.pow 2)).inv₀ fun y hy ↦
      sq_add_sq_ne_zero_of_pos _ (hη.trans_le (ha.trans hy.1))
  by_cases hd1 : 1 ≤ d
  · have hnn : 0 ≤ ∫ y in η..2, ((x - E) ^ 2 + y ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ by positivity
    linarith [(div_le_iff₀ (by linarith : 0 < η + d)).mpr (by nlinarith : η ≤ η * (η + d)),
      mul_nonneg (by positivity : 0 ≤ 5 * η) hnn]
  push Not at hd1; set y₀ := max η d
  have hy₀_lo : η ≤ y₀ := le_max_left _ _; have hy₀_hi : y₀ ≤ 1 := max_le hη1 hd1.le
  have hy₀_pos : 0 < y₀ := hη.trans_le hy₀_lo
  have hsub : ∫ y in y₀..(2 * y₀), ((x - E) ^ 2 + y ^ 2)⁻¹ ≤
      ∫ y in η..2, ((x - E) ^ 2 + y ^ 2)⁻¹ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int η y₀ le_rfl hy₀_lo) (hf_int y₀ (2 * y₀) hy₀_lo (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int η (2 * y₀) le_rfl (by linarith)) (hf_int (2 * y₀) 2 (by linarith) (by linarith))
    linarith [intervalIntegral.integral_nonneg (μ := volume)
        (f := fun y : ℝ ↦ ((x - E) ^ 2 + y ^ 2)⁻¹) hy₀_lo fun y _ ↦ by positivity,
      intervalIntegral.integral_nonneg (μ := volume)
        (f := fun y : ℝ ↦ ((x - E) ^ 2 + y ^ 2)⁻¹) (by linarith : 2 * y₀ ≤ 2)
        fun y _ ↦ by positivity]
  have hmid : (5 * y₀)⁻¹ ≤ ∫ y in y₀..(2 * y₀), ((x - E) ^ 2 + y ^ 2)⁻¹ := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : y₀ ≤ 2 * y₀)
      (f := fun _ : ℝ ↦ (5 * y₀ ^ 2)⁻¹) intervalIntegrable_const
      (hf_int y₀ (2 * y₀) hy₀_lo (by linarith)) fun y hy ↦ by
      refine inv_anti₀ (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (hy₀_pos.trans_le hy.1))) ?_
      rw [← sq_abs (x - E)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg (x - E)) (le_max_right η d) 2, hy.1, hy.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact (le_of_eq (by field_simp [hy₀_pos.ne']; ring)).trans hmono
  have h5 : η / y₀ ≤ 5 * η * ∫ y in η..2, ((x - E) ^ 2 + y ^ 2)⁻¹ :=
    (show η / y₀ = 5 * η * (5 * y₀)⁻¹ by field_simp [hy₀_pos.ne']).le.trans
      (mul_le_mul_of_nonneg_left (hmid.trans hsub) (by positivity))
  have hle : η / (η + d) ≤ η / y₀ := div_le_div_of_nonneg_left hη.le hy₀_pos
    (max_le (by linarith [abs_nonneg (x - E)]) (by linarith))
  linarith

private lemma integral_indicator_Icc_semicircleReal {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (if a ≤ x ∧ x ≤ b then (1 : ℝ) else 0) ∂semicircleReal 0 1 =
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a := by
  rw [show (fun x : ℝ ↦ if a ≤ x ∧ x ≤ b then (1 : ℝ) else 0) =
      (Set.Icc a b).indicator (1 : ℝ → ℝ) by
    funext x; simp only [Set.indicator, Set.mem_Icc, Pi.one_apply],
    integral_indicator_one measurableSet_Icc]
  have hatom : semicircleReal 0 1 {a} = 0 :=
    (semicircleReal_zero_one_eq_withDensity.symm ▸ withDensity_absolutelyContinuous _ _)
      Real.volume_singleton
  have hIcc_eq : (semicircleReal 0 1) (Set.Icc a b) = (semicircleReal 0 1) (Set.Ioc a b) := by
    rw [← Set.Ioc_union_left hab]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hatom, add_zero]))
      (measure_mono Set.subset_union_left)
  have hsplit : (semicircleReal 0 1) (Set.Iic b) =
      (semicircleReal 0 1) (Set.Iic a) + (semicircleReal 0 1) (Set.Ioc a b) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab]
    exact measure_union
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2.1) measurableSet_Ioc
  rw [measureReal_def, hIcc_eq, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  have htoR := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoR; linarith

private lemma integral_inv_two_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume η 2 ∧
    ∫ y in η..2, y⁻¹ ≤ Real.log (1 / η) + 1 := by
  refine ⟨intervalIntegral.intervalIntegrable_inv (fun y hy ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hy; exact (hη.trans_le hy.1).ne') continuousOn_id, ?_⟩
  rw [integral_inv_of_pos hη zero_lt_two, show 2 / η = 2 * (1 / η) by ring,
    Real.log_mul two_ne_zero (by positivity)]; linarith [Real.log_two_lt_d9]

private lemma tail_error_avg_semicircle_le {E η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ x, η / (η + |x - E|) ∂semicircleReal 0 1 ≤ η * (5 * Real.log (1 / η) + 6) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.1 - E) ^ 2 + p.2 ^ 2)⁻¹)
      (Set.univ ×ˢ Set.Ioc η 2) :=
    ContinuousOn.congr (s := Set.univ ×ˢ Set.Ioc η 2)
      ((((continuousOn_fst.sub continuousOn_const).pow 2).add (continuousOn_snd.pow 2)).inv₀
        fun p hp ↦ sq_add_sq_ne_zero_of_pos _ (hη.trans hp.2.1)) fun _ _ ↦ rfl
  have hsw := integral_intervalIntegral_swap_semicircle (by linarith : η ≤ 2) (C := η⁻¹ ^ 2)
    (f := fun x y : ℝ ↦ ((x - E) ^ 2 + y ^ 2)⁻¹) hcont fun x y hy ↦ by
      rw [abs_of_nonneg (by positivity), inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hη) (by nlinarith [sq_nonneg (x - E), hy.1])
  have hmono := integral_mono (integrable_tail_semicircle E hη)
    ((integrable_const η).add (hsw.1.const_mul (5 * η)))
    (fun x ↦ cauchy_tail_le_integral hη hη1 x E)
  rw [integral_add' (integrable_const η) (hsw.1.const_mul (5 * η)), integral_const, probReal_univ,
    one_smul, integral_const_mul, hsw.2.2] at hmono
  have ⟨hinv_int, hinv_le⟩ := integral_inv_two_le hη hη1
  have hbd := intervalIntegral.integral_mono_on (by linarith : η ≤ 2) hsw.2.1 hinv_int
    fun y hy ↦ by
    have hy' : 0 < y := hη.trans_le hy.1
    rw [show ∫ x, ((x - E) ^ 2 + y ^ 2)⁻¹ ∂semicircleReal 0 1 =
        y⁻¹ * (resolventTransform (semicircleReal 0 1) (⟨E, y⟩ : ℂ)).im by
      rw [im_resolventTransform (μ := semicircleReal 0 1) (z := (⟨E, y⟩ : ℂ)),
        ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by field_simp [hy'.ne'])]
    exact (mul_le_mul_of_nonneg_left (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      (tw_norm_resTrans_sc_lt_one₁ (z := (⟨E, y⟩ : ℂ)) hy').le)
      (by positivity)).trans_eq (mul_one _)
  linarith [mul_le_mul_of_nonneg_left (hbd.trans hinv_le) (by positivity : 0 ≤ 5 * η)]

private lemma tail_error_avg_emp_le {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    {E₀ η_min M_avg E : ℝ} (hη_pos : 0 < η_min) (hη_le : η_min ≤ 1) (hM : 0 ≤ M_avg)
    (hSLL : IsStrongLocalLawMatrix A E₀ η_min M_avg) (hE : |E| ≤ E₀) :
    (N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
        η_min / (η_min + |hSLL.isHermitian.eigenvalues₀ k - E|) ≤
      η_min * (5 * Real.log (1 / η_min) + 6) + 5 * (M_avg / (N : ℝ)) := by
  obtain ⟨hA, _, hloc⟩ := (isStrongLocalLawMatrix_def A E₀ η_min M_avg).mp hSLL
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη2 : η_min ≤ 2 := by linarith
  have hcont_k (k : Fin (Fintype.card (Fin N))) : ContinuousOn
      (fun y : ℝ ↦ ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2)⁻¹) (Set.Icc η_min 2) :=
    (continuousOn_const.add (continuousOn_id.pow 2)).inv₀ fun y hy ↦
      sq_add_sq_ne_zero_of_pos _ (hη_pos.trans_le hy.1)
  have hsum_int : IntervalIntegrable
      (fun y : ℝ ↦ (N : ℝ)⁻¹ * ∑ k, ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2)⁻¹)
      volume η_min 2 :=
    ((Set.uIcc_of_le hη2).symm ▸ (continuousOn_const.mul
      (continuousOn_finsetSum Finset.univ fun k _ ↦ hcont_k k))).intervalIntegrable
  have hpt : (N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
        η_min / (η_min + |hA.eigenvalues₀ k - E|) ≤
      η_min + 5 * η_min * ∫ y in η_min..2,
        (N : ℝ)⁻¹ * ∑ k, ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      cauchy_tail_le_integral hη_pos hη_le (hA.eigenvalues₀ k) E)
      (inv_nonneg.mpr hNpos.le)).trans_eq ?_
    have hcardN : (Finset.univ : Finset (Fin (Fintype.card (Fin N)))).card = N := by
      simp [Fintype.card_fin]
    rw [Finset.sum_add_distrib, Finset.sum_const η_min, hcardN, nsmul_eq_mul, ← Finset.mul_sum,
      mul_add, inv_mul_cancel_left₀ hNpos.ne', ← intervalIntegral.integral_finsetSum fun k _ ↦
        ((Set.uIcc_of_le hη2).symm ▸ hcont_k k).intervalIntegrable,
      mul_left_comm, ← intervalIntegral.integral_const_mul]
  have ⟨hinv_int, hinv_le⟩ := integral_inv_two_le hη_pos hη_le
  have hinv2_int : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2)⁻¹) volume η_min 2 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hη2]
    exact (continuousOn_id.pow 2).inv₀ fun y hy ↦ (sq_pos_of_pos (hη_pos.trans_le hy.1)).ne'
  have hint_inv2 : ∫ y in η_min..2, (y ^ 2)⁻¹ = η_min⁻¹ - (2 : ℝ)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -u⁻¹)
      (fun y hy ↦ by
        rw [Set.uIcc_of_le hη2] at hy
        convert (hasDerivAt_inv (hη_pos.trans_le hy.1).ne').neg using 1; ring) hinv2_int]; ring
  have hint_le : ∫ y in η_min..2,
      (N : ℝ)⁻¹ * ∑ k, ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2)⁻¹ ≤
      Real.log (1 / η_min) + 1 + (M_avg / (N : ℝ)) * η_min⁻¹ := by
    have hbd := intervalIntegral.integral_mono_on hη2 hsum_int
      (hinv_int.add (hinv2_int.const_mul (M_avg / (N : ℝ)))) fun y hy ↦ by
      have hy' : 0 < y := hη_pos.trans_le hy.1
      rw [show (N : ℝ)⁻¹ * ∑ k, ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2)⁻¹ = y⁻¹ *
          (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i)).im by
        rw [im_avg_trace_resolvent hA hy', mul_left_comm]; congr 1
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hy'.ne']]
      have hdiff := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (hloc E y hE hy.1 hy.2)
      rw [Complex.sub_im] at hdiff
      have hmsc := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (tw_norm_resTrans_sc_lt_one₁ (z := (⟨E, y⟩ : ℂ)) hy').le
      exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 1 + M_avg / ((N : ℝ) * y))
        (by positivity)).trans_eq (by field_simp [hNpos.ne', hy'.ne'])
    rw [intervalIntegral.integral_add hinv_int (hinv2_int.const_mul _),
      intervalIntegral.integral_const_mul (M_avg / (N : ℝ)), hint_inv2] at hbd
    nlinarith [div_nonneg hM hNpos.le]
  have h5 : 5 * η_min * ∫ y in η_min..2,
        (N : ℝ)⁻¹ * ∑ k, ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2)⁻¹ ≤
      5 * η_min * (Real.log (1 / η_min) + 1) + 5 * (M_avg / (N : ℝ)) :=
    (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by field_simp [hη_pos.ne'])
  linarith

private lemma poissonInd_diff_le_of_strongLocalLaw {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} {E₀ η_min M_avg a b : ℝ}
    (hE₀ : 2 ≤ E₀) (hη_pos : 0 < η_min) (hη_le : η_min ≤ 1) (hM : 0 ≤ M_avg)
    (hSLL : IsStrongLocalLawMatrix A E₀ η_min M_avg)
    (ha : -E₀ ≤ a) (hab : a ≤ b) (hb : b ≤ E₀) :
    |((N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
          poissonInd a b η_min (hSLL.isHermitian.eigenvalues₀ k) -
        ∫ x, poissonInd a b η_min x ∂semicircleReal 0 1)| ≤
      (M_avg / (N : ℝ)) * (Real.log (1 / η_min) + E₀) := by
  obtain ⟨hA, _, hloc⟩ := (isStrongLocalLawMatrix_def A E₀ η_min M_avg).mp hSLL
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2pi_le1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  let I : ℝ → ℝ := fun η ↦ (N : ℝ)⁻¹ * ∑ k : Fin (Fintype.card (Fin N)),
    poissonInd a b η (hA.eigenvalues₀ k) - ∫ x, poissonInd a b η x ∂semicircleReal 0 1
  let mN : ℝ → ℝ → ℂ :=
    fun E y ↦ (N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i
  let msc : ℝ → ℝ → ℂ :=
    fun E y ↦ resolventTransform (semicircleReal 0 1) (⟨E, y⟩ : ℂ)
  have hI1_eq : I 1 = (1 / Real.pi) * ∫ E in a..b, (mN E 1 - msc E 1).im := by
    have hint_k (k : Fin (Fintype.card (Fin N))) : IntervalIntegrable
        (fun E : ℝ ↦ (1 : ℝ) / ((hA.eigenvalues₀ k - E) ^ 2 + 1 ^ 2)) volume a b :=
      (Continuous.div continuous_const (((continuous_const.sub continuous_id).pow 2).add
        continuous_const) fun E ↦ sq_add_sq_ne_zero_of_pos _ zero_lt_one).intervalIntegrable a b
    have hemp : (N : ℝ)⁻¹ * ∑ k, poissonInd a b 1 (hA.eigenvalues₀ k) =
        (1 / Real.pi) * ∫ E in a..b, (mN E 1).im := by
      simp_rw [poissonInd_eq_horiz_integral a b zero_lt_one, mN,
        im_avg_trace_resolvent hA zero_lt_one]
      rw [← Finset.mul_sum, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k]; ring
    have hsw1 := integral_intervalIntegral_swap_semicircle hab (C := 1)
      (f := fun x E : ℝ ↦ (1 : ℝ) / ((x - E) ^ 2 + 1 ^ 2))
      (((continuous_const.div (((continuous_fst.sub continuous_snd).pow 2).add continuous_const)
        fun p ↦ sq_add_sq_ne_zero_of_pos (p.1 - p.2) zero_lt_one).continuousOn).congr
        fun _ _ ↦ rfl) fun x E _ ↦ by
          rw [abs_of_nonneg (by positivity)]
          exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg (x - E)])
    have hmsc_eq (E : ℝ) : (∫ x, (1 : ℝ) / ((x - E) ^ 2 + 1 ^ 2) ∂semicircleReal 0 1) =
        (msc E 1).im := by
      simpa [msc] using
        (im_resolventTransform (μ := semicircleReal 0 1) (z := (⟨E, 1⟩ : ℂ))).symm
    have hmsc : ∫ x, poissonInd a b 1 x ∂semicircleReal 0 1 =
        (1 / Real.pi) * ∫ E in a..b, (msc E 1).im := by
      simp_rw [poissonInd_eq_horiz_integral a b zero_lt_one, integral_const_mul]
      rw [hsw1.2.2]; congr 1; exact intervalIntegral.integral_congr fun E _ ↦ hmsc_eq E
    have hint1 : IntervalIntegrable (fun E : ℝ ↦ (mN E 1).im) volume a b := by
      simp_rw [mN, im_avg_trace_resolvent hA zero_lt_one]
      exact (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
        (continuousOn_const.div (((continuousOn_const.sub continuousOn_id).pow 2).add
          continuousOn_const) fun E _ ↦ sq_add_sq_ne_zero_of_pos _ zero_lt_one)))
        |>.intervalIntegrable
    dsimp only [I]
    rw [hemp, hmsc, ← mul_sub, ← intervalIntegral.integral_sub hint1
      (hsw1.2.1.congr fun E _ ↦ hmsc_eq E)]; congr 1
  have hI1_bd : |I 1| ≤ (M_avg / (N : ℝ)) * E₀ := by
    rw [hI1_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M_avg / (N : ℝ)) (f := fun E : ℝ ↦ (mN E 1 - msc E 1).im) fun E hE ↦ by
      rw [Set.uIoc_of_le hab] at hE; rw [Real.norm_eq_abs]; dsimp only [mN, msc]
      exact (Complex.abs_im_le_norm _).trans (by
        simpa [mul_one] using hloc E 1
          (abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩) hη_le one_le_two)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    exact ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      (by linarith : b - a ≤ 2 * E₀) (by positivity))) (by positivity)).trans_eq
      (by ring)).trans ((mul_le_mul_of_nonneg_right h2pi_le1 (by positivity)).trans_eq (one_mul _))
  have hI_diff_eq : I 1 - I η_min = (1 / Real.pi) * ∫ y in η_min..1,
      ((mN b y - msc b y).re - (mN a y - msc a y).re) := by
    have hcont_re_k (E : ℝ) (k : Fin (Fintype.card (Fin N))) : ContinuousOn
        (fun y : ℝ ↦ (hA.eigenvalues₀ k - E) / ((hA.eigenvalues₀ k - E) ^ 2 + y ^ 2))
        (Set.Icc η_min 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) fun y hy ↦
        sq_add_sq_ne_zero_of_pos _ (hη_pos.trans_le hy.1)
    have hemp_diff : (N : ℝ)⁻¹ * ∑ k,
          (poissonInd a b 1 (hA.eigenvalues₀ k) - poissonInd a b η_min (hA.eigenvalues₀ k)) =
        (1 / Real.pi) * ∫ y in η_min..1, ((mN b y).re - (mN a y).re) := by
      simp_rw [poissonInd_sub_eq_vert_integral a b hη_pos hη_le]
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ ↦
        ((Set.uIcc_of_le hη_le).symm ▸
          ((hcont_re_k b k).sub (hcont_re_k a k))).intervalIntegrable,
        ← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy' : 0 < y := hη_pos.trans_le (Set.uIcc_of_le hη_le ▸ hy).1; dsimp only [mN]
      rw [re_avg_trace_resolvent hA hy', re_avg_trace_resolvent hA hy',
        Finset.sum_sub_distrib, mul_sub]
    have hre_bd (x E y : ℝ) (hy : 0 < y) : |(x - E) / ((x - E) ^ 2 + y ^ 2)| ≤ y⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (x - E) ^ 2 + y ^ 2), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) hy]; nlinarith [sq_nonneg (|x - E| - y), sq_abs (x - E)]
    have hcont_one (E : ℝ) : ContinuousOn
        (fun p : ℝ × ℝ ↦ (p.1 - E) / ((p.1 - E) ^ 2 + p.2 ^ 2))
        (Set.univ ×ˢ Set.Ioc η_min 1) :=
      (continuousOn_fst.sub continuousOn_const).div
        (((continuousOn_fst.sub continuousOn_const).pow 2).add (continuousOn_snd.pow 2))
        fun p hp ↦ sq_add_sq_ne_zero_of_pos _ (hη_pos.trans hp.2.1)
    have hsw2 := integral_intervalIntegral_swap_semicircle hη_le (C := 2 * η_min⁻¹)
      (f := fun x y : ℝ ↦ (x - b) / ((x - b) ^ 2 + y ^ 2) - (x - a) / ((x - a) ^ 2 + y ^ 2))
      (((hcont_one b).sub (hcont_one a)).congr fun _ _ ↦ rfl) fun x y hy ↦ (abs_sub _ _).trans
        (by
          have hy' : 0 < y := hη_pos.trans hy.1
          linarith [hre_bd x b y hy', hre_bd x a y hy', inv_anti₀ hη_pos hy.1.le])
    have hmsc_re_eq (y : ℝ) (hy' : 0 < y) :
        (∫ x, ((x - b) / ((x - b) ^ 2 + y ^ 2) - (x - a) / ((x - a) ^ 2 + y ^ 2))
          ∂semicircleReal 0 1) = (msc b y).re - (msc a y).re := by
      have hint_one (E : ℝ) :
          Integrable (fun x : ℝ ↦ (x - E) / ((x - E) ^ 2 + y ^ 2)) (semicircleReal 0 1) :=
        (integrable_const y⁻¹).mono' (((continuous_id.sub continuous_const).div
          (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          fun x ↦ sq_add_sq_ne_zero_of_pos _ hy')).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hre_bd x E y hy')
      dsimp only [msc]; rw [integral_sub (hint_one b) (hint_one a),
        re_resolventTransform_semicircleReal hy', re_resolventTransform_semicircleReal hy']
    have hmsc_diff : (∫ x, poissonInd a b 1 x ∂semicircleReal 0 1) -
          (∫ x, poissonInd a b η_min x ∂semicircleReal 0 1) =
        (1 / Real.pi) * ∫ y in η_min..1, ((msc b y).re - (msc a y).re) := by
      rw [← integral_sub (integrable_poissonInd a b 1) (integrable_poissonInd a b η_min)]
      simp_rw [poissonInd_sub_eq_vert_integral a b hη_pos hη_le, integral_const_mul]; congr 1
      rw [hsw2.2.2]
      exact intervalIntegral.integral_congr fun y hy ↦
        hmsc_re_eq y (hη_pos.trans_le (Set.uIcc_of_le hη_le ▸ hy).1)
    have hint_emp_re (E : ℝ) : IntervalIntegrable (fun y : ℝ ↦ (mN E y).re) volume η_min 1 :=
      (((Set.uIcc_of_le hη_le).symm ▸ (continuousOn_const.mul
        (continuousOn_finsetSum Finset.univ fun k _ ↦ hcont_re_k E k))).intervalIntegrable).congr
        fun y hy ↦ (re_avg_trace_resolvent hA
          (hη_pos.trans (Set.uIoc_of_le hη_le ▸ hy).1)).symm
    rw [show I 1 - I η_min = ((N : ℝ)⁻¹ * ∑ k, (poissonInd a b 1 (hA.eigenvalues₀ k) -
          poissonInd a b η_min (hA.eigenvalues₀ k))) -
        ((∫ x, poissonInd a b 1 x ∂semicircleReal 0 1) -
          ∫ x, poissonInd a b η_min x ∂semicircleReal 0 1) by
        dsimp only [I]; rw [Finset.sum_sub_distrib, mul_sub]; ring,
      hemp_diff, hmsc_diff, ← mul_sub, ← intervalIntegral.integral_sub
        ((hint_emp_re b).sub (hint_emp_re a))
        (hsw2.2.1.congr fun y hy ↦ hmsc_re_eq y (hη_pos.trans (Set.uIoc_of_le hη_le ▸ hy).1))]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by simp only [Complex.sub_re]; ring
  have hI_diff_bd : |I 1 - I η_min| ≤ (M_avg / (N : ℝ)) * Real.log (1 / η_min) := by
    rw [hI_diff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    have hba : |a| ≤ E₀ ∧ |b| ≤ E₀ :=
      ⟨abs_le.mpr ⟨ha, hab.trans hb⟩, abs_le.mpr ⟨ha.trans hab, hb⟩⟩
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun y : ℝ ↦ (mN b y - msc b y).re - (mN a y - msc a y).re)
      (g := fun y : ℝ ↦ (2 * M_avg / (N : ℝ)) * y⁻¹) hη_le
      (.of_forall fun y hy ↦ by
        have hy' : 0 < y := hη_pos.trans hy.1
        have h3 := (Complex.abs_re_le_norm _).trans (hloc b y hba.2 hy.1.le (hy.2.trans one_le_two))
        have h4 := (Complex.abs_re_le_norm _).trans (hloc a y hba.1 hy.1.le (hy.2.trans one_le_two))
        have heq : M_avg / ((N : ℝ) * y) + M_avg / ((N : ℝ) * y) =
            (2 * M_avg / (N : ℝ)) * y⁻¹ := by field_simp [hNpos.ne', hy'.ne']; ring
        rw [Real.norm_eq_abs]; dsimp only [mN, msc]; exact (abs_sub _ _).trans (by linarith))
      ((intervalIntegral.intervalIntegrable_inv (fun y hy ↦ by
        rw [Set.uIcc_of_le hη_le] at hy; exact (hη_pos.trans_le hy.1).ne')
        continuousOn_id).const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hη_pos zero_lt_one] at hnorm_le
    have hlog_nn : 0 ≤ Real.log (1 / η_min) := Real.log_nonneg ((one_le_div hη_pos).mpr hη_le)
    exact ((mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right h2pi_le1 (by positivity)).trans_eq (one_mul _))
  exact (show |I η_min| ≤ |I 1| + |I 1 - I η_min| by
    conv_lhs => rw [show I η_min = I 1 - (I 1 - I η_min) by ring]
    exact abs_sub _ _).trans (by linarith)

end PoissonCountingHelpers

/-- **1D Poisson–Cauchy eigenvalue counting rigidity**: under `IsStrongLocalLawMatrix`, the
eigenvalue count in `[a, b] ⊆ [-E₀, E₀]` tracks `N (F_sc(b) - F_sc(a))` up to
`25 (M_avg + N η_min) (log(1 / η_min) + E₀ + 2)`. -/
theorem abs_card_eig_Icc_sub_semicircle_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} {E₀ η_min M_avg a b : ℝ}
    (hE₀ : 2 ≤ E₀) (hη_pos : 0 < η_min) (hη_le : η_min ≤ 1) (hM : 0 ≤ M_avg)
    (hSLL : IsStrongLocalLawMatrix A E₀ η_min M_avg)
    (ha : -E₀ ≤ a) (hab : a ≤ b) (hb : b ≤ E₀) :
    |((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        a ≤ hSLL.isHermitian.eigenvalues₀ k ∧
          hSLL.isHermitian.eigenvalues₀ k ≤ b).card : ℝ) -
      (N : ℝ) * (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a)| ≤
      25 * (M_avg + (N : ℝ) * η_min) * (Real.log (1 / η_min) + E₀ + 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_nn : 0 ≤ Real.log (1 / η_min) := Real.log_nonneg ((one_le_div hη_pos).mpr hη_le)
  have hba : |a| ≤ E₀ ∧ |b| ≤ E₀ :=
    ⟨abs_le.mpr ⟨ha, hab.trans hb⟩, abs_le.mpr ⟨ha.trans hab, hb⟩⟩
  let ind : ℝ → ℝ := fun x ↦ if a ≤ x ∧ x ≤ b then 1 else 0
  set lam : Fin (Fintype.card (Fin N)) → ℝ := hSLL.isHermitian.eigenvalues₀
  set cN : ℝ := ((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
      a ≤ lam k ∧ lam k ≤ b).card : ℝ)
  have hmain := poissonInd_diff_le_of_strongLocalLaw hN hE₀ hη_pos hη_le hM hSLL ha hab hb
  have hemp_err : |(N : ℝ)⁻¹ * ∑ k, (poissonInd a b η_min (lam k) - ind (lam k))| ≤
      2 * (η_min * (5 * Real.log (1 / η_min) + 6) + 5 * (M_avg / (N : ℝ))) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hsum1 : |∑ k : Fin (Fintype.card (Fin N)),
          (poissonInd a b η_min (lam k) - ind (lam k))| ≤
        (∑ k, η_min / (η_min + |lam k - a|)) + ∑ k, η_min / (η_min + |lam k - b|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        abs_poissonInd_sub_indicator_le hab hη_pos (lam k)).trans_eq Finset.sum_add_distrib)
    exact ((mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hNpos.le)).trans_eq
      (mul_add _ _ _)).trans (by
        linarith [tail_error_avg_emp_le hN hη_pos hη_le hM hSLL hba.1,
          tail_error_avg_emp_le hN hη_pos hη_le hM hSLL hba.2])
  have hmsc_err : |∫ x, poissonInd a b η_min x ∂semicircleReal 0 1 -
        (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a)| ≤
      2 * (η_min * (5 * Real.log (1 / η_min) + 6)) := by
    have hsc_int2 : Integrable ind (semicircleReal 0 1) := by
      rw [show ind = (Set.Icc a b).indicator (1 : ℝ → ℝ) by
        funext x; simp only [ind, Set.indicator, Set.mem_Icc, Pi.one_apply]]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    rw [← integral_indicator_Icc_semicircleReal hab,
      ← integral_sub (integrable_poissonInd a b η_min) hsc_int2]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := (integral_mono ((integrable_poissonInd a b η_min).sub hsc_int2).abs
        ((integrable_tail_semicircle a hη_pos).add (integrable_tail_semicircle b hη_pos))
        (fun x ↦ abs_poissonInd_sub_indicator_le hab hη_pos x)).trans_eq
      (integral_add (integrable_tail_semicircle a hη_pos) (integrable_tail_semicircle b hη_pos))
    dsimp only [Pi.sub_apply] at hmono
    linarith [tail_error_avg_semicircle_le (E := a) hη_pos hη_le,
      tail_error_avg_semicircle_le (E := b) hη_pos hη_le]
  have havg_diff :
      |(N : ℝ)⁻¹ * cN - (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a)| ≤
      20 * η_min * Real.log (1 / η_min) + 24 * η_min +
        (M_avg / (N : ℝ)) * (Real.log (1 / η_min) + E₀ + 10) := by
    set t1 := (N : ℝ)⁻¹ * ∑ k, (poissonInd a b η_min (lam k) - ind (lam k))
    set t2 := (N : ℝ)⁻¹ * ∑ k, poissonInd a b η_min (lam k) -
      ∫ x, poissonInd a b η_min x ∂semicircleReal 0 1
    set t3 := ∫ x, poissonInd a b η_min x ∂semicircleReal 0 1 -
      (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a)
    rw [show cN = ∑ k, ind (lam k) by simp [cN, ind, Finset.sum_boole],
      show (N : ℝ)⁻¹ * ∑ k, ind (lam k) - (cdf (semicircleReal 0 1) b -
        cdf (semicircleReal 0 1) a) = (-t1 + t2) + t3 by
        dsimp only [t1, t2, t3]; rw [Finset.sum_sub_distrib, mul_sub]; ring]
    have h2 := abs_add_le (-t1) t2; rw [abs_neg] at h2
    linarith [abs_add_le (-t1 + t2) t3, hη_pos]
  rw [show cN - (N : ℝ) * (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a) =
      (N : ℝ) * ((N : ℝ)⁻¹ * cN -
        (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a)) by
    field_simp [hNpos.ne'], abs_mul, abs_of_pos hNpos]
  refine (mul_le_mul_of_nonneg_left havg_diff hNpos.le).trans ?_
  rw [show (N : ℝ) * (20 * η_min * Real.log (1 / η_min) + 24 * η_min +
        (M_avg / (N : ℝ)) * (Real.log (1 / η_min) + E₀ + 10)) =
      20 * ((N : ℝ) * η_min) * Real.log (1 / η_min) + 24 * ((N : ℝ) * η_min) +
        M_avg * Real.log (1 / η_min) + M_avg * E₀ + 10 * M_avg by
    field_simp [hNpos.ne']; ring]
  have hNη : 0 ≤ (N : ℝ) * η_min := by positivity
  nlinarith [hlog_nn, hM, hE₀, hNη]

/-- **Upper-tail counting rigidity**: for `-E₀ ≤ E ≤ E₀`, eigenvalues `≥ E` track
`N (1 - F_sc(E))` up to `25 (M_avg + N η_min) (log(1 / η_min) + E₀ + 2)`. -/
theorem abs_card_eig_ge_sub_semicircle_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} {E₀ η_min M_avg E : ℝ}
    (hE₀ : 2 ≤ E₀) (hη_pos : 0 < η_min) (hη_le : η_min ≤ 1) (hM : 0 ≤ M_avg)
    (hSLL : IsStrongLocalLawMatrix A E₀ η_min M_avg) (hE_lo : -E₀ ≤ E) (hE_hi : E ≤ E₀) :
    |((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        E ≤ hSLL.isHermitian.eigenvalues₀ k).card : ℝ) -
      (N : ℝ) * (1 - cdf (semicircleReal 0 1) E)| ≤
      25 * (M_avg + (N : ℝ) * η_min) * (Real.log (1 / η_min) + E₀ + 2) := by
  obtain ⟨hA, hnorm, _⟩ := (isStrongLocalLawMatrix_def A E₀ η_min M_avg).mp hSLL
  rw [Finset.filter_congr (s := Finset.univ)
    (p := fun k : Fin (Fintype.card (Fin N)) ↦ E ≤ hSLL.isHermitian.eigenvalues₀ k)
    (q := fun k ↦
      E ≤ hSLL.isHermitian.eigenvalues₀ k ∧ hSLL.isHermitian.eigenvalues₀ k ≤ E₀)
    fun k _ ↦ ⟨fun h ↦ ⟨h, ((le_abs_self _).trans (abs_eigenvalues₀_le_norm hA k)).trans
      (by linarith)⟩, And.left⟩]
  conv_lhs => rw [← cdf_semicircleReal_zero_one_of_two_le hE₀]
  exact abs_card_eig_Icc_sub_semicircle_le hN hE₀ hη_pos hη_le hM hSLL hE_lo hE_hi le_rfl

/-! ### Part 2: Semicircle CDF/Quantile Bounds and Index-Weighted Eigenvalue Rigidity -/

section SemicircleQuantileHelpers

private lemma integral_stdSemicircleDensity_eq_sub (a b : ℝ) :
    ∫ s in a..b, stdSemicircleDensity s =
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
    (continuous_stdSemicircleDensity.intervalIntegrable a b)

private lemma integral_sqrt_zero_to {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, Real.sqrt t = (2 / 3 : ℝ) * L ^ ((3 : ℝ) / 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
    ((continuous_const.mul (continuous_id.rpow_const (p := (3 : ℝ) / 2)
      fun _ ↦ Or.inr (by norm_num))).continuousOn)
    (fun t _ ↦ (((hasDerivAt_id' t).rpow_const (p := (3 : ℝ) / 2)
      (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)).congr_deriv (by
        rw [Real.sqrt_eq_rpow]; norm_num; ring))
    (Real.continuous_sqrt.intervalIntegrable 0 L)]
  dsimp only [Pi.mul_apply, id_eq]; rw [Real.zero_rpow (by norm_num), mul_zero, sub_zero]

private lemma min_cdf_le_two_div_three_pi_rpow {u : ℝ} (hu : u ∈ Set.Icc (-2 : ℝ) 2) :
    min (cdf (semicircleReal 0 1) u) (1 - cdf (semicircleReal 0 1) u) ≤
      (2 / (3 * Real.pi)) * (2 - |u|) ^ ((3 : ℝ) / 2) := by
  have hleft (w : ℝ) (hw1 : -2 ≤ w) (hw2 : w ≤ 0) :
      cdf (semicircleReal 0 1) w ≤ (2 / (3 * Real.pi)) * (w + 2) ^ ((3 : ℝ) / 2) := by
    rw [show cdf (semicircleReal 0 1) w = ∫ s in (-2 : ℝ)..w, stdSemicircleDensity s by
      rw [integral_stdSemicircleDensity_eq_sub, cdf_semicircleReal_zero_one_of_le_neg_two le_rfl,
        sub_zero]]
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (g := fun s : ℝ ↦ (1 / Real.pi) * Real.sqrt (s - (-2))) hw1
      (continuous_stdSemicircleDensity.intervalIntegrable (-2) w)
      ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_id.sub continuous_const))).intervalIntegrable (-2) w) fun s hs ↦ by
      rw [stdSemicircleDensity_def, sub_neg_eq_add]
      have hsq : Real.sqrt (4 - s ^ 2) ≤ 2 * Real.sqrt (s + 2) :=
        (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2, hw2] : 4 - s ^ 2 ≤ 4 * (s + 2))).trans_eq
          (by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two])
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
        (by field_simp [Real.pi_pos.ne'])
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t ↦ Real.sqrt t) (-2), sub_self,
      integral_sqrt_zero_to (by linarith), sub_neg_eq_add] at hmono
    exact hmono.trans_eq (by ring)
  rcases le_total u 0 with hu0 | hu0
  · exact (min_le_left _ _).trans
      (by rw [abs_of_nonpos hu0, sub_neg_eq_add, add_comm]; exact hleft u hu.1 hu0)
  · exact (min_le_right _ _).trans (by
      rw [← cdf_semicircleReal_zero_one_neg, abs_of_nonneg hu0]
      simpa [sub_eq_add_neg, add_comm] using hleft (-u) (by linarith [hu.2]) (by linarith))

private lemma quarter_min_cdf_rpow_le_stdSemicircleDensity {u : ℝ}
    (hu : u ∈ Set.Icc (-2 : ℝ) 2) :
    (1 / 4 : ℝ) * (min (cdf (semicircleReal 0 1) u) (1 - cdf (semicircleReal 0 1) u)) ^
        ((1 : ℝ) / 3) ≤ stdSemicircleDensity u := by
  set m := min (cdf (semicircleReal 0 1) u) (1 - cdf (semicircleReal 0 1) u)
  have hm_nn : 0 ≤ m := le_min (cdf_nonneg _ u) (sub_nonneg.mpr (cdf_le_one _ u))
  have h2u_nn : 0 ≤ 2 - |u| := by linarith [abs_le.mpr hu]
  have hmul : (3 * Real.pi / 2) * m ≤ (2 - |u|) ^ ((3 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (min_cdf_le_two_div_three_pi_rpow hu)
      (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne'])
  have hrpow := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul h2u_nn, show ((3 : ℝ) / 2) * ((1 : ℝ) / 3) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hm_nn] at hrpow
  have hconst : (1 / 4 : ℝ) ≤
      (Real.sqrt 2 / (2 * Real.pi)) * (3 * Real.pi / 2) ^ ((1 : ℝ) / 3) := by
    have hcube : ((1 / 4 : ℝ)) ^ 3 ≤
        ((Real.sqrt 2 / (2 * Real.pi)) * (3 * Real.pi / 2) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, show ((3 * Real.pi / 2) ^ ((1 : ℝ) / 3)) ^ 3 = 3 * Real.pi / 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
      have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two
      rw [show (Real.sqrt 2 / (2 * Real.pi)) ^ 3 * (3 * Real.pi / 2) =
          3 * Real.sqrt 2 / (8 * Real.pi ^ 2) by
        rw [div_pow, pow_succ, Real.sq_sqrt zero_le_two]; field_simp [Real.pi_pos.ne']; ring,
        show ((1 / 4 : ℝ)) ^ 3 = 1 / 64 by norm_num,
        div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_le_four, Real.pi_pos]
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]
  calc (1 / 4 : ℝ) * m ^ ((1 : ℝ) / 3)
      ≤ (Real.sqrt 2 / (2 * Real.pi)) *
          ((3 * Real.pi / 2) ^ ((1 : ℝ) / 3) * m ^ ((1 : ℝ) / 3)) :=
        (mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq (by ring)
    _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt (2 * (2 - |u|)) :=
        (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
          (by rw [Real.sqrt_mul zero_le_two]; ring)
    _ ≤ stdSemicircleDensity u := by
        rw [stdSemicircleDensity_def]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by nlinarith [sq_abs u, abs_nonneg u])) (by positivity)

end SemicircleQuantileHelpers

/-- **Uniform 3/2-power lower bound on semicircle CDF increments**: for `-2 ≤ x ≤ y ≤ 2`,
`(3 π)⁻¹ (y - x)^(3/2) ≤ F_sc(y) - F_sc(x)`. -/
theorem cdf_semicircleReal_sub_ge_rpow {x y : ℝ} (hx : -2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    (1 / (3 * Real.pi)) * (y - x) ^ ((3 : ℝ) / 2) ≤
      cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x := by
  have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hhalf (a b : ℝ) (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      (1 / (6 * Real.pi)) * (b - a) ^ ((3 : ℝ) / 2) ≤
        cdf (semicircleReal 0 1) ((a + b) / 2) - cdf (semicircleReal 0 1) a := by
    rw [← integral_stdSemicircleDensity_eq_sub]
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun u : ℝ ↦ (Real.sqrt 2 / (2 * Real.pi)) * Real.sqrt (u - a)) (by linarith)
      ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_id.sub continuous_const))).intervalIntegrable a ((a + b) / 2))
      (continuous_stdSemicircleDensity.intervalIntegrable a ((a + b) / 2)) fun u hu ↦ by
      rw [stdSemicircleDensity_def, ← div_eq_inv_mul, div_mul_eq_mul_div,
        ← Real.sqrt_mul zero_le_two]
      refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
      have habs_u : |u| ≤ 2 - (u - a) := abs_le.mpr
        ⟨by linarith [hu.1, hu.2, ha, hb], by linarith [hu.1, hu.2, ha, hb]⟩
      nlinarith [sq_abs u, abs_nonneg u, show |u| ≤ 2 from by linarith [hu.1]]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t ↦ Real.sqrt t) a, sub_self,
      integral_sqrt_zero_to (by linarith), show (a + b) / 2 - a = (b - a) / 2 by ring,
      Real.div_rpow (sub_nonneg.mpr hab) zero_le_two, h232] at hmono
    exact (le_of_eq (by field_simp [Real.pi_pos.ne', hs2]; ring)).trans hmono
  have h1 := hhalf x y hx hxy hy
  have h2 := hhalf (-y) (-x) (by linarith) (by linarith) (by linarith)
  rw [show (-y + -x) / 2 = -((x + y) / 2) by ring, show -x - -y = y - x by ring,
    cdf_semicircleReal_zero_one_neg, cdf_semicircleReal_zero_one_neg] at h2
  linarith [show (1 / (6 * Real.pi)) * (y - x) ^ ((3 : ℝ) / 2) * 2 =
    (1 / (3 * Real.pi)) * (y - x) ^ ((3 : ℝ) / 2) by ring]

/-- **Uniform `2/3`-Hölder inversion of the semicircle CDF on `[-2, 2]`**:
`|x - y| ≤ (3 π)^(2/3) |F_sc(x) - F_sc(y)|^(2/3)`. -/
theorem abs_sub_le_cdf_semicircleReal_rpow {x y : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    |x - y| ≤ (3 * Real.pi) ^ ((2 : ℝ) / 3) *
      |cdf (semicircleReal 0 1) x - cdf (semicircleReal 0 1) y| ^ ((2 : ℝ) / 3) := by
  have hord (a b : ℝ) (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      b - a ≤ (3 * Real.pi) ^ ((2 : ℝ) / 3) *
        (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a) ^ ((2 : ℝ) / 3) := by
    have hmul : (b - a) ^ ((3 : ℝ) / 2) ≤
        (3 * Real.pi) * (cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a) :=
      (le_of_eq (by field_simp [Real.pi_pos.ne'])).trans
        (mul_le_mul_of_nonneg_left (cdf_semicircleReal_sub_ge_rpow ha hab hb) (by positivity))
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hmul
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (sub_nonneg.mpr hab),
      show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity) (sub_nonneg.mpr (monotone_cdf _ hab))] at hrp
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (cdf _ x),
      abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ hxy))]; exact hord x y hx.1 hxy hy.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ hyx))]
    exact hord y x hy.1 hyx hx.2

/-- **Unconditional edge-weighted inversion of the semicircle CDF**: for `x ∈ (-2, 2)` and
`y ∈ [-2, 2]`, `|x - y| ≤ 20 * |F_sc(x) - F_sc(y)| / (min (F_sc x) (1 - F_sc x))^(1/3)`. -/
theorem abs_sub_le_cdf_semicircleReal_weighted {x y : ℝ}
    (hx : x ∈ Set.Ioo (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    |x - y| ≤ 20 * |cdf (semicircleReal 0 1) x - cdf (semicircleReal 0 1) y| /
      (min (cdf (semicircleReal 0 1) x) (1 - cdf (semicircleReal 0 1) x)) ^ ((1 : ℝ) / 3) := by
  set t₁ := cdf (semicircleReal 0 1) x; set t₂ := cdf (semicircleReal 0 1) y
  set m₁ := min t₁ (1 - t₁)
  have hm₁_pos : 0 < m₁ := lt_min
    (by
      have h0 := strictMonoOn_cdf_semicircleReal_zero_one
        ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      rwa [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl] at h0)
    (sub_pos.mpr (by
      have h1 := strictMonoOn_cdf_semicircleReal_zero_one
        ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
      rwa [cdf_semicircleReal_zero_one_of_two_le le_rfl] at h1))
  by_cases hbig : m₁ / 2 ≤ |t₁ - t₂|
  · have hdt_pos : 0 < |t₁ - t₂| := (half_pos hm₁_pos).trans_le hbig
    have hsplit : |t₁ - t₂| ^ ((2 : ℝ) / 3) =
        |t₁ - t₂| / |t₁ - t₂| ^ ((1 : ℝ) / 3) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hdt_pos _).ne', ← Real.rpow_add hdt_pos]; norm_num
    have hdiv : |t₁ - t₂| / |t₁ - t₂| ^ ((1 : ℝ) / 3) ≤
        2 ^ ((1 : ℝ) / 3) * |t₁ - t₂| / m₁ ^ ((1 : ℝ) / 3) :=
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (Real.rpow_le_rpow (by positivity) hbig (by norm_num))).trans_eq
        (by rw [Real.div_rpow hm₁_pos.le zero_le_two, div_div_eq_mul_div, mul_comm])
    have hconst : (3 * Real.pi) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 20 := by
      have hcube :
          ((3 * Real.pi) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ 20 ^ 3 := by
        rw [mul_pow, show ((3 * Real.pi) ^ ((2 : ℝ) / 3)) ^ 3 = (3 * Real.pi) ^ 2 by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num,
          show ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num]
        nlinarith [Real.pi_le_four, Real.pi_pos]
      by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 3 ≠ 0)]
    exact ((abs_sub_le_cdf_semicircleReal_rpow ⟨hx.1.le, hx.2.le⟩ hy).trans (by
      rw [hsplit]; exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring))).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (abs_nonneg _)) (by positivity))
  · push Not at hbig
    have hm₂_ge : m₁ / 2 ≤ min t₂ (1 - t₂) :=
      le_min (by linarith [abs_le.mp hbig.le, min_le_left t₁ (1 - t₁)])
        (by linarith [abs_le.mp hbig.le, min_le_right t₁ (1 - t₁)])
    set a := min x y; set b := max x y; have hab : a ≤ b := min_le_max
    have hab_eq : cdf (semicircleReal 0 1) a = min t₁ t₂ ∧
        cdf (semicircleReal 0 1) b = max t₁ t₂ ∧ b - a = |x - y| ∧
        cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a = |t₁ - t₂| := by
      rcases le_total x y with hxy | hyx
      · have hle := monotone_cdf (semicircleReal 0 1) hxy
        rw [show a = x from min_eq_left hxy, show b = y from max_eq_right hxy, min_eq_left hle,
          max_eq_right hle, abs_sub_comm x y, abs_sub_comm t₁ t₂,
          abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have hle := monotone_cdf (semicircleReal 0 1) hyx
        rw [show a = y from min_eq_right hyx, show b = x from max_eq_left hyx, min_eq_right hle,
          max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨rfl, rfl, rfl, rfl⟩
    have hint := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
      (continuous_stdSemicircleDensity.intervalIntegrable a b) fun u hu ↦ by
      have hm_u : m₁ / 2 ≤
          min (cdf (semicircleReal 0 1) u) (1 - cdf (semicircleReal 0 1) u) := by
        refine le_min ((le_min (by linarith [min_le_left t₁ (1 - t₁)])
          (hm₂_ge.trans (min_le_left _ _))).trans (hab_eq.1 ▸ monotone_cdf _ hu.1)) ?_
        linarith [max_le (by linarith [min_le_right t₁ (1 - t₁)] : t₁ ≤ 1 - m₁ / 2)
          (by linarith [hm₂_ge.trans (min_le_right t₂ (1 - t₂))] : t₂ ≤ 1 - m₁ / 2),
          hab_eq.2.1 ▸ monotone_cdf (semicircleReal 0 1) hu.2]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm_u (by norm_num))
        (by norm_num)).trans (quarter_min_cdf_rpow_le_stdSemicircleDensity
          ⟨(le_min hx.1.le hy.1).trans hu.1, hu.2.trans (max_le hx.2.le hy.2)⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, integral_stdSemicircleDensity_eq_sub,
      hab_eq.2.2.2, hab_eq.2.2.1, Real.div_rpow hm₁_pos.le zero_le_two] at hint
    set r2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    have h2r : r2 ≤ 2 := by
      simpa [r2] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : ((1 : ℝ) / 3) ≤ 1)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hm₁_pos _)]
    have h2pos : 0 < r2 := by positivity
    exact ((le_of_eq (by field_simp [h2pos.ne'])).trans
      (mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 4 * r2))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- **Uniform `2/3`-Hölder continuity of `semicircleQuantile` on `(0, 1)`**:
`|γ(t₁) - γ(t₂)| ≤ (3 π)^(2/3) |t₁ - t₂|^(2/3)`. -/
theorem abs_semicircleQuantile_sub_le_rpow {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) :
    |semicircleQuantile t₁ - semicircleQuantile t₂| ≤
      (3 * Real.pi) ^ ((2 : ℝ) / 3) * |t₁ - t₂| ^ ((2 : ℝ) / 3) := by
  have h1 := semicircleQuantile_mem_Ioo ht₁; have h2 := semicircleQuantile_mem_Ioo ht₂
  simpa only [cdf_semicircleQuantile ht₁, cdf_semicircleQuantile ht₂] using
    abs_sub_le_cdf_semicircleReal_rpow ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩

/-- **Unconditional edge-weighted Lipschitz bound for `semicircleQuantile` on `(0, 1)`**:
`|γ(t₁) - γ(t₂)| ≤ 20 * |t₁ - t₂| / (min t₁ (1 - t₁))^(1/3)`. -/
theorem abs_semicircleQuantile_sub_le_weighted {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) :
    |semicircleQuantile t₁ - semicircleQuantile t₂| ≤
      20 * |t₁ - t₂| / (min t₁ (1 - t₁)) ^ ((1 : ℝ) / 3) := by
  have h1 := semicircleQuantile_mem_Ioo ht₁; have h2 := semicircleQuantile_mem_Ioo ht₂
  simpa only [cdf_semicircleQuantile ht₁, cdf_semicircleQuantile ht₂] using
    abs_sub_le_cdf_semicircleReal_weighted h1 ⟨h2.1.le, h2.2.le⟩

/-- **Deterministic index-weighted and uniform eigenvalue rigidity from Strong Local Law and
no-outliers**: yields the weighted bound with `+ δ_edge`, the single-term weighted bound
(exploiting `λ_i ∈ (-2, 2)` whenever `k_i > K + 1`), and the uniform `2/3`-Hölder bound. -/
theorem eigenvalue_rigidity_of_strongLocalLaw {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} {E₀ η_min M_avg δ_edge : ℝ}
    (hE₀ : 2 ≤ E₀) (hη_pos : 0 < η_min) (hη_le : η_min ≤ 1)
    (hM : 0 ≤ M_avg) (hδ : 0 ≤ δ_edge) (hSLL : IsStrongLocalLawMatrix A E₀ η_min M_avg)
    (hno : ∀ k : Fin (Fintype.card (Fin N)),
      |hSLL.isHermitian.eigenvalues₀ k| ≤ 2 + δ_edge) :
    let K : ℝ := 25 * (M_avg + (N : ℝ) * η_min) * (Real.log (1 / η_min) + E₀ + 2) + 2
    ∀ i : Fin N,
      |hSLL.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N i| ≤
          40 * K / ((N : ℝ) ^ ((2 : ℝ) / 3) *
            (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)) + δ_edge ∧
      |hSLL.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N i| ≤
          (40 * K / (N : ℝ) ^ ((2 : ℝ) / 3) + δ_edge * (K + 1) ^ ((1 : ℝ) / 3)) /
            (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3) ∧
      |hSLL.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N i| ≤
          (3 * Real.pi) ^ ((2 : ℝ) / 3) * (K / (N : ℝ)) ^ ((2 : ℝ) / 3) + δ_edge := by
  intro K i; obtain ⟨hA, hnorm, _⟩ := (isStrongLocalLawMatrix_def A E₀ η_min M_avg).mp hSLL
  set B_cnt : ℝ := 25 * (M_avg + (N : ℝ) * η_min) * (Real.log (1 / η_min) + E₀ + 2)
  have hlog_nn : 0 ≤ Real.log (1 / η_min) := Real.log_nonneg ((one_le_div hη_pos).mpr hη_le)
  have hB_nn : 0 ≤ B_cnt := by dsimp only [B_cnt]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set idx : Fin (Fintype.card (Fin N)) := i.cast (Fintype.card_fin N).symm
  set lam : ℝ := hA.eigenvalues₀ idx; set γ : ℝ := semicircleClassicalLocation N i
  set k_i : ℕ := semicircleSymmetricRank N i
  have hk_pos : (0 : ℝ) < k_i := Nat.cast_pos.mpr (one_le_semicircleSymmetricRank i)
  have hki1 : (k_i : ℝ) ≤ (i.val : ℝ) + 1 := by
    exact_mod_cast (semicircleSymmetricRank_def N i ▸ min_le_left (i.val + 1) (N - i.val))
  have hki2 : (k_i : ℝ) ≤ (N : ℝ) - (i.val : ℝ) := by
    have hcast : (k_i : ℝ) ≤ ((N - i.val : ℕ) : ℝ) := by
      exact_mod_cast (semicircleSymmetricRank_def N i ▸ min_le_right (i.val + 1) (N - i.val))
    rwa [Nat.cast_sub i.isLt.le] at hcast
  have hlam_norm := (abs_eigenvalues₀_le_norm hA idx).trans hnorm
  have hlam_lo : -E₀ ≤ lam := by linarith [(abs_le.mp hlam_norm).1]
  have hlam_hi : lam ≤ E₀ - 1 := (abs_le.mp hlam_norm).2
  have hcnt_lower : (i.val : ℝ) + 1 - B_cnt ≤ (N : ℝ) * (1 - cdf (semicircleReal 0 1) lam) := by
    have hcard_ge : i.val + 1 ≤ (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        lam ≤ hA.eigenvalues₀ k).card := by
      simpa [idx] using Finset.card_le_card (fun k hk ↦ by
        simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hA.eigenvalues₀_antitone hk : Finset.Iic idx ⊆ _)
    have hbd := abs_card_eig_ge_sub_semicircle_le hN hE₀ hη_pos hη_le hM hSLL
      hlam_lo (by linarith)
    have hcast : (i.val : ℝ) + 1 ≤ ((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        lam ≤ hA.eigenvalues₀ k).card : ℝ) := by exact_mod_cast hcard_ge
    linarith [(abs_le.mp hbd).2]
  have hcnt_upper : (N : ℝ) * (1 - cdf (semicircleReal 0 1) lam) ≤ (i.val : ℝ) + B_cnt := by
    let y : ℕ → ℝ := fun n ↦ lam + ((n : ℝ) + 1)⁻¹
    have hy_bd (n : ℕ) : (N : ℝ) * (1 - cdf (semicircleReal 0 1) (y n)) ≤
        (i.val : ℝ) + B_cnt := by
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hcard_le : (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
          y n ≤ hA.eigenvalues₀ k).card ≤ i.val := by
        simpa [idx] using Finset.card_le_card (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hk ⊢
          by_contra hge; push Not at hge
          have := hA.eigenvalues₀_antitone hge; dsimp only [y] at hk
          linarith : _ ⊆ Finset.Iio idx)
      have hbd := abs_card_eig_ge_sub_semicircle_le (E := y n) hN hE₀ hη_pos hη_le hM hSLL
        (by dsimp only [y]; linarith) (by dsimp only [y]; linarith)
      have hcast : ((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
          y n ≤ hA.eigenvalues₀ k).card : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hcard_le
      linarith [(abs_le.mp hbd).1]
    have hy_tend : Tendsto y atTop (𝓝 lam) := by
      simpa only [y, add_zero, Function.comp_def] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    exact le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((hasDerivAt_cdf_semicircleReal_zero_one lam).continuousAt.tendsto.comp hy_tend)))
      (Eventually.of_forall hy_bd)
  have hcdf_γ : cdf (semicircleReal 0 1) γ = 1 - ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by
    have hi_le : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    rw [show γ = semicircleQuantile (((N : ℝ) - (i.val : ℝ) - 1 / 2) / (N : ℝ)) from
        semicircleClassicalLocation_def N i, cdf_semicircleQuantile ⟨div_pos (by linarith) hNpos,
        (div_lt_one hNpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.val])⟩]
    field_simp [hNpos.ne']; ring
  have hcdf_diff : |cdf (semicircleReal 0 1) γ - cdf (semicircleReal 0 1) lam| ≤
      K / (N : ℝ) := by
    rw [show cdf (semicircleReal 0 1) γ - cdf (semicircleReal 0 1) lam =
        ((N : ℝ) * (1 - cdf (semicircleReal 0 1) lam) - ((i.val : ℝ) + 1 / 2)) / (N : ℝ) by
      rw [hcdf_γ]; field_simp [hNpos.ne']; ring, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hNpos.le
  let lam' : ℝ := max (-2) (min 2 lam)
  have hlam'_mem : lam' ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclip : cdf (semicircleReal 0 1) lam' = cdf (semicircleReal 0 1) lam ∧
      |lam - lam'| ≤ δ_edge := by
    have habs := abs_le.mp (hno idx); dsimp only [lam']
    rcases le_total lam (-2) with hlo | hlo
    · rw [min_eq_right (by linarith), max_eq_left hlo,
        cdf_semicircleReal_zero_one_of_le_neg_two le_rfl,
        cdf_semicircleReal_zero_one_of_le_neg_two hlo, abs_le]
      exact ⟨rfl, by linarith, by linarith⟩
    · rcases le_total lam 2 with hhi | hhi
      · rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero]; exact ⟨rfl, hδ⟩
      · rw [min_eq_left hhi, max_eq_right (by norm_num),
          cdf_semicircleReal_zero_one_of_two_le le_rfl,
          cdf_semicircleReal_zero_one_of_two_le hhi, abs_le]
        exact ⟨rfl, by linarith, by linarith⟩
  have hγ_mem := semicircleClassicalLocation_mem_Ioo N i
  have hm_ge : (k_i : ℝ) / (2 * (N : ℝ)) ≤
      min (cdf (semicircleReal 0 1) γ) (1 - cdf (semicircleReal 0 1) γ) := by
    rw [hcdf_γ, show 1 - (1 - ((i.val : ℝ) + 1 / 2) / (N : ℝ)) =
        ((i.val : ℝ) + 1 / 2) / (N : ℝ) by ring,
      show 1 - ((i.val : ℝ) + 1 / 2) / (N : ℝ) = ((N : ℝ) - (i.val : ℝ) - 1 / 2) / (N : ℝ) by
        field_simp [hNpos.ne']; ring]
    have hi_le : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    exact le_min ((div_le_div_iff₀ (by positivity) hNpos).mpr (by nlinarith))
      ((div_le_div_iff₀ (by positivity) hNpos).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) i.val]))
  have hweighted_clip : |lam' - γ| ≤
      40 * K / ((N : ℝ) ^ ((2 : ℝ) / 3) * (k_i : ℝ) ^ ((1 : ℝ) / 3)) := by
    have h1 := abs_sub_le_cdf_semicircleReal_weighted hγ_mem hlam'_mem
    rw [abs_sub_comm γ lam', hclip.1] at h1
    have hden_pos : 0 < (k_i : ℝ) / (2 * (N : ℝ)) := by positivity
    have h2r : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : ((1 : ℝ) / 3) ≤ 1)
    have hstep2 : 20 * (K / (N : ℝ)) / ((k_i : ℝ) / (2 * (N : ℝ))) ^ ((1 : ℝ) / 3) =
        20 * (2 : ℝ) ^ ((1 : ℝ) / 3) * K /
          ((N : ℝ) ^ ((2 : ℝ) / 3) * (k_i : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.div_rpow hk_pos.le (by positivity), Real.mul_rpow zero_le_two hNpos.le]
      field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos _).ne',
        (Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos zero_lt_two _).ne']
      rw [mul_comm, ← Real.rpow_add hNpos]; norm_num
    exact ((h1.trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hcdf_diff (by norm_num)) (Real.rpow_pos_of_pos hden_pos _)
      (Real.rpow_le_rpow hden_pos.le hm_ge (by norm_num)))).trans_eq hstep2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK_pos.le)
        (by positivity))
  have hunif_clip : |lam' - γ| ≤
      (3 * Real.pi) ^ ((2 : ℝ) / 3) * (K / (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    have h1 := abs_sub_le_cdf_semicircleReal_rpow ⟨hγ_mem.1.le, hγ_mem.2.le⟩ hlam'_mem
    rw [abs_sub_comm γ lam', hclip.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hcdf_diff (by norm_num)) (by positivity))
  have htri : |lam - γ| ≤ |lam' - γ| + |lam - lam'| := by
    rw [show lam - γ = (lam' - γ) + (lam - lam') by ring]; exact abs_add_le _ _
  have hclip_weighted :
      |lam - lam'| ≤ δ_edge * (K + 1) ^ ((1 : ℝ) / 3) / (k_i : ℝ) ^ ((1 : ℝ) / 3) := by
    by_cases hk_big : K + 1 < (k_i : ℝ)
    · have hcdf_lt1 : cdf (semicircleReal 0 1) lam < 1 := by
        linarith [pos_of_mul_pos_right (by linarith :
          0 < (N : ℝ) * (1 - cdf (semicircleReal 0 1) lam)) hNpos.le]
      have hcdf_pos : 0 < cdf (semicircleReal 0 1) lam := by
        by_contra hle; push Not at hle; nlinarith
      have hlam_gt : -2 < lam := by
        by_contra hle; push Not at hle
        rw [cdf_semicircleReal_zero_one_of_le_neg_two hle] at hcdf_pos; exact lt_irrefl 0 hcdf_pos
      have hlam_lt : lam < 2 := by
        by_contra hge; push Not at hge
        rw [cdf_semicircleReal_zero_one_of_two_le hge] at hcdf_lt1; exact lt_irrefl 1 hcdf_lt1
      rw [show lam' = lam by dsimp only [lam']; rw [min_eq_right hlam_lt.le,
        max_eq_right hlam_gt.le], sub_self, abs_zero]; positivity
    · push Not at hk_big
      exact (hclip.2.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          ((one_le_div (Real.rpow_pos_of_pos hk_pos _)).mpr
            (Real.rpow_le_rpow hk_pos.le hk_big (by norm_num : (0 : ℝ) ≤ 1 / 3))) hδ)).trans_eq
        (by ring)
  exact ⟨by linarith [hclip.2], (show |lam - γ| ≤
      40 * K / ((N : ℝ) ^ ((2 : ℝ) / 3) * (k_i : ℝ) ^ ((1 : ℝ) / 3)) +
      δ_edge * (K + 1) ^ ((1 : ℝ) / 3) / (k_i : ℝ) ^ ((1 : ℝ) / 3) by linarith).trans_eq
    (by rw [div_mul_eq_div_div, ← add_div]), by linarith [hclip.2]⟩

/-! ### Part 3: Dyson Rigidity Event and `dysonMomentPow 1 64` Bounds -/

/-- **Uniform rigidity implies `dysonRigidityEvent`**: any real matrix whose sorted eigenvalues lie
within `ρ` of `semicircleClassicalLocation` belongs to `dysonRigidityEvent N ((3π)^(2/3)) ρ`. -/
theorem mem_dysonRigidityEvent_of_rigidity {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {ρ : ℝ}
    (hrig : ∀ i : Fin N, |realSortedEigenvalues A i - semicircleClassicalLocation N i| ≤ ρ) :
    A ∈ dysonRigidityEvent N ((3 * Real.pi) ^ ((2 : ℝ) / 3)) ρ := by
  rw [mem_dysonRigidityEvent]; intro i j; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  let t : Fin N → ℝ := fun k ↦ ((N : ℝ) - (k.val : ℝ) - 1 / 2) / (N : ℝ)
  have ht_mem (k : Fin N) : t k ∈ Set.Ioo (0 : ℝ) 1 := by
    have hk_le : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    exact ⟨div_pos (by linarith) hNpos,
      (div_lt_one hNpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val])⟩
  have hdiff : |t i - t j| = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (N : ℝ) := by
    rw [show t i - t j = ((j.val : ℝ) - (i.val : ℝ)) / (N : ℝ) by dsimp only [t]; ring,
      abs_div, abs_of_pos hNpos]; congr 1
    rcases le_total i.val j.val with hij | hji
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)),
        show ((i : ℤ) - (j : ℤ)).natAbs = j.val - i.val by omega, Nat.cast_sub hij]
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hji)), neg_sub,
        show ((i : ℤ) - (j : ℤ)).natAbs = i.val - j.val by omega, Nat.cast_sub hji]
  have hγ_gap : |semicircleClassicalLocation N i - semicircleClassicalLocation N j| ≤
      (3 * Real.pi) ^ ((2 : ℝ) / 3) *
        ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    rw [semicircleClassicalLocation_def, semicircleClassicalLocation_def, ← hdiff]
    exact abs_semicircleQuantile_sub_le_rpow (ht_mem i) (ht_mem j)
  have h1 := abs_sub ((realSortedEigenvalues A i - semicircleClassicalLocation N i) +
      (semicircleClassicalLocation N i - semicircleClassicalLocation N j))
    (realSortedEigenvalues A j - semicircleClassicalLocation N j)
  have h2 := abs_add_le (realSortedEigenvalues A i - semicircleClassicalLocation N i)
    (semicircleClassicalLocation N i - semicircleClassicalLocation N j)
  conv_lhs at h1 => rw [sub_add_sub_cancel, sub_sub_sub_cancel_right]
  linarith [hrig i, hrig j]

/-- **Real-symmetric Strong Local Law to weighted rigidity and `dysonRigidityEvent`**: transfers
`IsStrongLocalLawMatrix (A.map Complex.ofReal)` directly to `realSortedEigenvalues A` and
`dysonRigidityEvent`. -/
theorem real_rigidity_and_dysonRigidityEvent_of_strongLocalLaw {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {E₀ η_min M_avg δ_edge : ℝ} (hE₀ : 2 ≤ E₀) (hη_pos : 0 < η_min)
    (hη_le : η_min ≤ 1) (hM : 0 ≤ M_avg) (hδ : 0 ≤ δ_edge)
    (hSLL : IsStrongLocalLawMatrix (A.map Complex.ofReal) E₀ η_min M_avg)
    (hno : ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 2 + δ_edge) :
    let K : ℝ := 25 * (M_avg + (N : ℝ) * η_min) * (Real.log (1 / η_min) + E₀ + 2) + 2
    (∀ i : Fin N, |realSortedEigenvalues A i - semicircleClassicalLocation N i| ≤
        (40 * K / (N : ℝ) ^ ((2 : ℝ) / 3) + δ_edge * (K + 1) ^ ((1 : ℝ) / 3)) /
          (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)) ∧
    A ∈ dysonRigidityEvent N ((3 * Real.pi) ^ ((2 : ℝ) / 3))
      ((3 * Real.pi) ^ ((2 : ℝ) / 3) * (K / (N : ℝ)) ^ ((2 : ℝ) / 3) + δ_edge) := by
  intro K; have heig_eq := isHermitian_map_ofReal_eigenvalues₀_eq hA
  have hrig := eigenvalue_rigidity_of_strongLocalLaw hN hE₀ hη_pos hη_le hM hδ hSLL
    (fun k ↦ heig_eq ▸ hno k)
  refine ⟨fun i ↦ ?_, mem_dysonRigidityEvent_of_rigidity fun i ↦ ?_⟩
  · rw [realSortedEigenvalues_eq_eigenvalues₀ hA, ← heig_eq]; exact (hrig i).2.1
  · rw [realSortedEigenvalues_eq_eigenvalues₀ hA, ← heig_eq]; exact (hrig i).2.2

private lemma sum_inv_rpow_two_thirds_range_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (((m : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ ≤
      3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set a : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3); set b : ℝ := ((n : ℝ) + 1) ^ ((1 : ℝ) / 3)
    have ha_nn : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have hab : a ≤ b := Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by norm_num)
    have ha3 : a ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have hb3 : b ^ 3 = (n : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hb2 : b ^ 2 = ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hstep : (((n : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ ≤ 3 * (b - a) := by
      rw [← hb2, inv_eq_one_div, div_le_iff₀ (sq_pos_of_pos hb_pos)]
      have hfac : (b - a) * (b ^ 2 + a * b + a ^ 2) = 1 := by linarith
      nlinarith [show b ^ 2 + a * b + a ^ 2 ≤ 3 * b ^ 2 by nlinarith]
    rw [show ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = b by push_cast; rfl]; linarith

/-- **Deterministic `L^2` initial moment bound (`dysonMomentPow 1 64`) from weighted rigidity**:
if both `A` and `B` satisfy `|λ_i - γ_i| ≤ R_w / k_i^(1/3)`, then
`dysonMomentPow 1 64 (λ(A) - λ(B)) ≤ (6 * R_w * N^(1/6)) ^ 128`. -/
theorem dysonMomentPow_one_64_le_of_rigidity {N : ℕ} (hN : 0 < N)
    {A B : Matrix (Fin N) (Fin N) ℝ} {R_w : ℝ}
    (hA : ∀ i : Fin N, |realSortedEigenvalues A i - semicircleClassicalLocation N i| ≤
      R_w / (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3))
    (hB : ∀ i : Fin N, |realSortedEigenvalues B i - semicircleClassicalLocation N i| ≤
      R_w / (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)) :
    dysonMomentPow 1 64 (fun i ↦ realSortedEigenvalues A i - realSortedEigenvalues B i) ≤
      (6 * R_w * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 128 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_rank : ∑ i : Fin N, ((semicircleSymmetricRank N i : ℝ) ^ ((2 : ℝ) / 3))⁻¹ ≤
      6 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpt (i : Fin N) : ((semicircleSymmetricRank N i : ℝ) ^ ((2 : ℝ) / 3))⁻¹ ≤
        (((i.val : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ +
          (((i.rev.val : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ := by
      have hrev : (i.rev.val : ℝ) + 1 = (N : ℝ) - (i.val : ℝ) := by
        rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]; ring
      rw [semicircleSymmetricRank_def]
      rcases min_cases (i.val + 1) (N - i.val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin, Nat.cast_add, Nat.cast_one]
        linarith [show 0 ≤ (((i.rev.val : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ by positivity]
      · rw [hmin, Nat.cast_sub i.isLt.le, ← hrev]
        linarith [show 0 ≤ (((i.val : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ by positivity]
    have hsym : ∑ i : Fin N, (((i.rev.val : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ =
        ∑ i : Fin N, (((i.val : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹ :=
      Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [Fin.revPerm]
    refine ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by
      rw [Finset.sum_add_distrib, hsym, ← two_mul]; congr 1
      exact Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
        (((m : ℝ) + 1) ^ ((2 : ℝ) / 3))⁻¹) N)).trans
      ((mul_le_mul_of_nonneg_left (sum_inv_rpow_two_thirds_range_le N) zero_le_two).trans_eq
        (by ring))
  have hsum_sq : ∑ i : Fin N, (realSortedEigenvalues A i - realSortedEigenvalues B i) ^ 2 ≤
      (6 * R_w * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by
    have hpt (i : Fin N) : (realSortedEigenvalues A i - realSortedEigenvalues B i) ^ 2 ≤
        4 * R_w ^ 2 * ((semicircleSymmetricRank N i : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by
      have hk_pos : (0 : ℝ) < semicircleSymmetricRank N i :=
        Nat.cast_pos.mpr (one_le_semicircleSymmetricRank i)
      have habs : |realSortedEigenvalues A i - realSortedEigenvalues B i| ≤
          2 * R_w / (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3) := by
        have htri := abs_sub (realSortedEigenvalues A i - semicircleClassicalLocation N i)
          (realSortedEigenvalues B i - semicircleClassicalLocation N i)
        rw [sub_sub_sub_cancel_right] at htri; rw [two_mul, add_div]; linarith [hA i, hB i]
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq ?_
      rw [div_pow, mul_pow, show ((semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 =
          (semicircleSymmetricRank N i : ℝ) ^ ((2 : ℝ) / 3) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num]; ring
    refine ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (Finset.mul_sum ..).symm).trans
      ((mul_le_mul_of_nonneg_left hsum_rank (by positivity)).trans ?_)
    rw [mul_pow, mul_pow, show ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 3) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num]
    linarith [show 0 ≤ R_w ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) by positivity]
  rw [dysonMomentPow_def]; simp only [mul_one]
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sq 64).trans_eq
    (by rw [← pow_mul])

/-- **Probabilistic `L^2` initial moment bound on a product space** for
`discrete_dyson_edge_relaxation`: combines weighted rigidity on high-probability good events
`G₁, G₂` with `256`th norm moments via Cauchy–Schwarz on `(G₁ ×ˢ G₂)ᶜ`. -/
theorem integral_dysonMomentPow_one_64_le_of_good_event
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {N : ℕ} (hN : 0 < N)
    {A : Ω₁ → Matrix (Fin N) (Fin N) ℝ} {B : Ω₂ → Matrix (Fin N) (Fin N) ℝ}
    (hAm : Measurable A) (hBm : Measurable B)
    (hAh : ∀ ω₁, (A ω₁).IsHermitian) (hBh : ∀ ω₂, (B ω₂).IsHermitian)
    {G₁ : Set Ω₁} {G₂ : Set Ω₂}
    (hG₁m : MeasurableSet G₁) (hG₂m : MeasurableSet G₂)
    {R_w M_256 p_bad : ℝ} (hM256 : 0 ≤ M_256)
    (hG₁ : ∀ ω₁ ∈ G₁, ∀ i : Fin N,
      |realSortedEigenvalues (A ω₁) i - semicircleClassicalLocation N i| ≤
        R_w / (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3))
    (hG₂ : ∀ ω₂ ∈ G₂, ∀ i : Fin N,
      |realSortedEigenvalues (B ω₂) i - semicircleClassicalLocation N i| ≤
        R_w / (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3))
    (hp₁ : P₁.real G₁ᶜ ≤ p_bad) (hp₂ : P₂.real G₂ᶜ ≤ p_bad)
    (hiA : Integrable (fun ω₁ ↦ ‖A ω₁‖ ^ 256) P₁)
    (hiB : Integrable (fun ω₂ ↦ ‖B ω₂‖ ^ 256) P₂)
    (hmA : ∫ ω₁, ‖A ω₁‖ ^ 256 ∂P₁ ≤ M_256)
    (hmB : ∫ ω₂, ‖B ω₂‖ ^ 256 ∂P₂ ≤ M_256) :
    ∫ p : Ω₁ × Ω₂, dysonMomentPow 1 64
        (fun i ↦ realSortedEigenvalues (A p.1) i - realSortedEigenvalues (B p.2) i)
      ∂(P₁.prod P₂) ≤
      (6 * R_w * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 128 +
        2 * (4 * (N : ℝ)) ^ 64 * Real.sqrt (M_256 * p_bad) := by
  let μ := P₁.prod P₂
  let Φ : Ω₁ × Ω₂ → ℝ := fun p ↦ dysonMomentPow 1 64
    (fun i ↦ realSortedEigenvalues (A p.1) i - realSortedEigenvalues (B p.2) i)
  have hΦm : Measurable Φ := by
    simp only [Φ, dysonMomentPow_def]
    exact (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp ((measurable_realSortedEigenvalues N).comp
          (hAm.comp measurable_fst))).sub
        ((measurable_pi_apply i).comp ((measurable_realSortedEigenvalues N).comp
          (hBm.comp measurable_snd)))).pow_const 2).pow_const 64
  have hiA_prod : Integrable (fun p : Ω₁ × Ω₂ ↦ ‖A p.1‖ ^ 256) μ := hiA.comp_fst P₂
  have hiB_prod : Integrable (fun p : Ω₁ × Ω₂ ↦ ‖B p.2‖ ^ 256) μ := hiB.comp_snd P₁
  have hΦ_int : Integrable Φ μ :=
    (((integrable_const (2 : ℝ)).add (hiA_prod.add hiB_prod)).const_mul
      ((N : ℝ) ^ 64 * (2 : ℝ) ^ 128)).mono' hΦm.aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (dysonMomentPow_nonneg _ _ _)]
        exact (dysonMomentPow_le_norm_pow (q := 1) (s := 64) rfl (hAh p.1) (hBh p.2)).1.trans
          (mul_le_mul_of_nonneg_left (by
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (‖A p.1‖ ^ 128 - 1), sq_nonneg (‖B p.2‖ ^ 128 - 1),
              show (‖A p.1‖ ^ 128) ^ 2 = ‖A p.1‖ ^ 256 by rw [← pow_mul],
              show (‖B p.2‖ ^ 128) ^ 2 = ‖B p.2‖ ^ 256 by rw [← pow_mul]])
            (by positivity)))
  have hΦ2_int : Integrable (fun p ↦ Φ p ^ 2) μ :=
    ((hiA_prod.add hiB_prod).const_mul ((N : ℝ) ^ 128 * (2 : ℝ) ^ 256)).mono'
      (hΦm.pow_const 2).aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (dysonMomentPow_le_norm_pow (q := 1) (s := 64) rfl (hAh p.1) (hBh p.2)).2)
  let G : Set (Ω₁ × Ω₂) := G₁ ×ˢ G₂; have hGm : MeasurableSet G := hG₁m.prod hG₂m
  rw [← integral_add_compl hGm hΦ_int]
  have hgood := setIntegral_mono_on hΦ_int.integrableOn integrableOn_const hGm fun p hp ↦
    dysonMomentPow_one_64_le_of_rigidity hN (hG₁ p.1 hp.1) (hG₂ p.2 hp.2)
  rw [setIntegral_const, smul_eq_mul] at hgood
  have hgood' := hgood.trans (mul_le_of_le_one_left (by positivity)
    (by simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ G)))
  have hprob_bad : μ.real Gᶜ ≤ 2 * p_bad := by
    have hsub : Gᶜ ⊆ (G₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ G₂ᶜ) := fun p hp ↦ by
      simp only [G, Set.mem_compl_iff, Set.mem_prod, not_and_or, Set.mem_union, Set.mem_univ,
        and_true, true_and] at hp ⊢; exact hp
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    dsimp only [μ]; simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one, one_mul]
    rw [← measureReal_def, ← measureReal_def]; linarith
  have hsq_bd : ∫ p, Φ p ^ 2 ∂μ ≤ 2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256 := by
    refine (integral_mono hΦ2_int ((hiA_prod.add hiB_prod).const_mul _) fun p ↦
      (dysonMomentPow_le_norm_pow (q := 1) (s := 64) rfl (hAh p.1) (hBh p.2)).2).trans ?_
    rw [integral_const_mul, integral_add' hiA_prod hiB_prod, integral_prod _ hiA_prod,
      integral_prod _ hiB_prod]; simp only [integral_const, probReal_univ, one_smul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hmA hmB) (by positivity)).trans_eq (by ring)
  have hbad := (setIntegral_le_sqrt_mul_sqrt_real (μ := μ) hGm.compl hΦ_int hΦ2_int).trans
    ((mul_le_mul (Real.sqrt_le_sqrt hsq_bd) (Real.sqrt_le_sqrt hprob_bad)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by
        rw [← Real.sqrt_mul (by positivity),
          show 2 * (N : ℝ) ^ 128 * (2 : ℝ) ^ 256 * M_256 * (2 * p_bad) =
            (2 * (4 * (N : ℝ)) ^ 64) ^ 2 * (M_256 * p_bad) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]))
  linarith

/-! ### Part 4: Outside-Spectrum `edgeImTrace`, No-Outliers, and Moment Transfer -/

/-- **Outside-spectrum `edgeImTrace` control and no-outliers** from an outside-spectrum Strong
Local Law: for `2 + N^(-2/3 + 10 δ) ≤ |E| ≤ E₀` and `η_E = (|E|-2)^(1/4) N^(-1/2-δ)`, gives
`edgeImTrace A E η_E ≤ 4 N^(-δ)`, and when `4 N^(-δ) < 1 / 2`, rules out outliers. -/
theorem edgeImTrace_le_and_no_outliers_of_outside_law {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E₀ δ ζ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hζ : ζ ≤ δ)
    (hB0 : 0 ≤ B) (hB : B ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + δ)) (hnorm : ‖A‖ ≤ E₀ - 1)
    (hout : ∀ E : ℝ, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| → |E| ≤ E₀ →
      let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η_E⟩ : ℂ) • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) (⟨E, η_E⟩ : ℂ)‖ ≤
        (N : ℝ) ^ ζ * ((((N : ℝ) * (|E| - 2))⁻¹) +
          (((N : ℝ) * η_E) ^ 2 * Real.sqrt (|E| - 2))⁻¹ + B ^ 2 / Real.sqrt (|E| - 2))) :
    (∀ E : ℝ, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| → |E| ≤ E₀ →
      let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
      edgeImTrace A E η_E ≤ 4 * (N : ℝ) ^ (-δ)) ∧
    (4 * (N : ℝ) ^ (-δ) < 1 / 2 → ∀ k : Fin (Fintype.card (Fin N)),
      |hA.eigenvalues₀ k| < 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hpart_a : ∀ E : ℝ,
      2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| → |E| ≤ E₀ →
      let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
      edgeImTrace A E η_E ≤ 4 * (N : ℝ) ^ (-δ) := by
    intro E hE_lo hE_hi η_E; set κ : ℝ := |E| - 2
    have hκ_ge : (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ κ := by dsimp only [κ]; linarith
    have hκ_pos : 0 < κ := (Real.rpow_pos_of_pos hNpos _).trans_le hκ_ge
    have hE2 : 2 < |E| := by dsimp only [κ] at hκ_pos; linarith
    have hη_pos : 0 < η_E :=
      mul_pos (Real.rpow_pos_of_pos hκ_pos _) (Real.rpow_pos_of_pos hNpos _)
    have hbound (p q : ℝ) (hp : p ≤ 0) (hexp : p * (-(2 : ℝ) / 3 + 10 * δ) + q ≤ -δ) :
        κ ^ p * (N : ℝ) ^ q ≤ (N : ℝ) ^ (-δ) :=
      ((mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _)
        hκ_ge hp).trans_eq (by rw [← Real.rpow_mul hNpos.le]; congr 1; ring))
        (by positivity)).trans_eq (Real.rpow_add hNpos _ _).symm).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 hexp)
    have htrace_eq : edgeImTrace A E η_E = (N : ℝ) * η_E *
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η_E⟩ : ℂ) • 1)⁻¹ i i)).im := by
      rw [edgeImTrace_def]; simp only [Matrix.trace, Matrix.diag_apply]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
      field_simp [hNpos.ne']
    have him_le :
        (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η_E⟩ : ℂ) • 1)⁻¹ i i)).im ≤
        (resolventTransform (semicircleReal 0 1) (⟨E, η_E⟩ : ℂ)).im +
          (N : ℝ) ^ ζ * ((((N : ℝ) * κ)⁻¹) +
            (((N : ℝ) * η_E) ^ 2 * Real.sqrt κ)⁻¹ + B ^ 2 / Real.sqrt κ) := by
      have hdiff := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hout E hE_lo hE_hi)
      rw [Complex.sub_im] at hdiff; dsimp only [κ, η_E] at hdiff ⊢; linarith
    have h0 : (N : ℝ) * η_E *
        (resolventTransform (semicircleReal 0 1) (⟨E, η_E⟩ : ℂ)).im ≤
        (N : ℝ) ^ (-δ) := by
      refine (mul_le_mul_of_nonneg_left
        (im_resolventTransform_semicircleReal_le_div_sqrt_abs hE2 hη_pos) (by positivity)).trans ?_
      rw [show (N : ℝ) * η_E * (η_E / (2 * Real.sqrt κ)) =
          (1 / 2 : ℝ) * (N : ℝ) ^ (-2 * δ) by
        dsimp only [η_E]; rw [Real.sqrt_eq_rpow]
        have h1 : κ ^ ((1 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4) = κ ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hκ_pos]; norm_num
        have h2 : (N : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2 - δ) *
            (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)) = (N : ℝ) ^ (-2 * δ) := by
          rw [← Real.rpow_add hNpos]; nth_rw 1 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [show (N : ℝ) * (κ ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)) *
            (κ ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) /
              (2 * κ ^ ((1 : ℝ) / 2))) =
          (1 / 2 : ℝ) * ((κ ^ ((1 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4)) / κ ^ ((1 : ℝ) / 2)) *
            ((N : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2 - δ) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ))) by
          dsimp only [κ]; ring, h1, div_self (Real.rpow_pos_of_pos hκ_pos _).ne', mul_one, h2]]
      exact (mul_le_mul (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity) zero_le_one).trans_eq
        (one_mul _)
    have h1 : (N : ℝ) * η_E * ((N : ℝ) ^ ζ * ((N : ℝ) * κ)⁻¹) ≤
        (N : ℝ) ^ (-δ) := by
      refine (le_of_eq ?_).trans (hbound (-(3 : ℝ) / 4) (-(1 : ℝ) / 2 - δ + ζ)
        (by norm_num) (by linarith))
      dsimp only [η_E]; rw [mul_inv, show (N : ℝ) * (κ ^ ((1 : ℝ) / 4) *
          (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)) * ((N : ℝ) ^ ζ * ((N : ℝ)⁻¹ * κ⁻¹)) =
        ((N : ℝ) * (N : ℝ)⁻¹) * (κ ^ ((1 : ℝ) / 4) * κ⁻¹) *
          ((N : ℝ) ^ (-(1 : ℝ) / 2 - δ) * (N : ℝ) ^ ζ) by ring,
        mul_inv_cancel₀ hNpos.ne', one_mul, ← Real.rpow_neg_one κ,
        ← Real.rpow_add hκ_pos, ← Real.rpow_add hNpos]; congr 2; norm_num
    have h2 : (N : ℝ) * η_E * ((N : ℝ) ^ ζ * (((N : ℝ) * η_E) ^ 2 * Real.sqrt κ)⁻¹) ≤
        (N : ℝ) ^ (-δ) := by
      refine (le_of_eq ?_).trans (hbound (-(3 : ℝ) / 4) (ζ - (1 : ℝ) / 2 + δ)
        (by norm_num) (by linarith))
      rw [show (N : ℝ) * η_E * ((N : ℝ) ^ ζ * (((N : ℝ) * η_E) ^ 2 * Real.sqrt κ)⁻¹) =
          (N : ℝ) ^ ζ * (((N : ℝ) * η_E) * Real.sqrt κ)⁻¹ by
        rw [mul_inv, sq, mul_inv]; field_simp [(mul_pos hNpos hη_pos).ne'],
        show (N : ℝ) * η_E * Real.sqrt κ =
            (N : ℝ) ^ ((1 : ℝ) / 2 - δ) * κ ^ ((3 : ℝ) / 4) by
          rw [show (N : ℝ) * η_E * Real.sqrt κ =
            ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)) *
              (κ ^ ((1 : ℝ) / 4) * κ ^ ((1 : ℝ) / 2)) by
            dsimp only [η_E]; rw [Real.rpow_one, Real.sqrt_eq_rpow]; ring,
            ← Real.rpow_add hNpos, ← Real.rpow_add hκ_pos]
          congr 1 <;> [congr 1; congr 1] <;> ring,
        mul_inv, ← Real.rpow_neg hκ_pos.le, ← Real.rpow_neg hNpos.le,
        show (N : ℝ) ^ ζ * ((N : ℝ) ^ (-((1 : ℝ) / 2 - δ)) * κ ^ (-((3 : ℝ) / 4))) =
          κ ^ (-(3 : ℝ) / 4) * ((N : ℝ) ^ ζ * (N : ℝ) ^ (-((1 : ℝ) / 2 - δ))) by
          rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring]; ring, ← Real.rpow_add hNpos]
      congr 2; ring
    have h3 : (N : ℝ) * η_E * ((N : ℝ) ^ ζ * (B ^ 2 / Real.sqrt κ)) ≤
        (N : ℝ) ^ (-δ) := by
      have hB2 : B ^ 2 ≤ (N : ℝ) ^ (-1 + 2 * δ) := (pow_le_pow_left₀ hB0 hB 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring)
      refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hB2 (Real.sqrt_nonneg _)) (by positivity))
        (by positivity)).trans_eq ?_).trans
        (hbound (-(1 : ℝ) / 4) (-(1 : ℝ) / 2 + δ + ζ) (by norm_num) (by linarith))
      dsimp only [η_E]; rw [Real.sqrt_eq_rpow,
        show (N : ℝ) * (κ ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)) *
          ((N : ℝ) ^ ζ * ((N : ℝ) ^ (-1 + 2 * δ) / κ ^ ((1 : ℝ) / 2))) =
        (κ ^ ((1 : ℝ) / 4) / κ ^ ((1 : ℝ) / 2)) * ((N : ℝ) ^ (1 : ℝ) *
          (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) * (N : ℝ) ^ ζ * (N : ℝ) ^ (-1 + 2 * δ)) by
          rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hκ_pos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [htrace_eq]
    refine (mul_le_mul_of_nonneg_left him_le (by positivity : 0 ≤ (N : ℝ) * η_E)).trans ?_
    rw [mul_add, mul_add, mul_add, mul_add]; linarith
  refine ⟨hpart_a, fun hsmall k ↦ ?_⟩
  by_contra hge; push Not at hge; set E : ℝ := hA.eigenvalues₀ k
  have hE_hi : |E| ≤ E₀ := (abs_eigenvalues₀_le_norm hA k).trans (by linarith)
  set η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
  have hη_pos : 0 < η_E := mul_pos (Real.rpow_pos_of_pos
    (by linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + 10 * δ)]) _)
    (Real.rpow_pos_of_pos hNpos _)
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hhalf := half_le_edgeImTrace_of_exists_eig hA hη_pos ⟨e k, by
    rw [show hA.eigenvalues (e k) = E by simp [Matrix.IsHermitian.eigenvalues, e, E],
      sub_self, abs_zero]; exact hη_pos.le⟩
  have hupp : edgeImTrace A E η_E ≤ 4 * (N : ℝ) ^ (-δ) := hpart_a E hge hE_hi; linarith

/-- **Probabilistic `edgeImTrace` moment wrapper**: if `edgeImTrace (H ω) E η ≤ R` on a
measurable `Good` with `P.real Goodᶜ ≤ p_bad`, then `E[(edgeImTrace)^p] ≤ R^p + N^p p_bad`. -/
theorem edgeImTrace_moment_le_of_good_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N p : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) {E η R p_bad : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (hmeas : AEStronglyMeasurable (fun ω ↦ edgeImTrace (H ω) E η) P) {Good : Set Ω}
    (hGood_meas : MeasurableSet Good) (hGood : ∀ ω ∈ Good, edgeImTrace (H ω) E η ≤ R)
    (hbad : P.real Goodᶜ ≤ p_bad) :
    ∫ ω, (edgeImTrace (H ω) E η) ^ p ∂P ≤ R ^ p + (N : ℝ) ^ p * p_bad := by
  have hf_int : Integrable (fun ω ↦ (edgeImTrace (H ω) E η) ^ p) P :=
    (integrable_const ((N : ℝ) ^ p)).mono' (hmeas.pow p) (.of_forall fun ω ↦ by
      have hnn := edgeImTrace_nonneg (hH ω) E hη; rw [Real.norm_of_nonneg (pow_nonneg hnn p)]
      exact pow_le_pow_left₀ hnn (edgeImTrace_le_card (hH ω) E hη) p)
  rw [← integral_add_compl hGood_meas hf_int]
  have h1 := setIntegral_mono_on hf_int.integrableOn integrableOn_const hGood_meas
    fun ω hω ↦ pow_le_pow_left₀ (edgeImTrace_nonneg (hH ω) E hη) (hGood ω hω) p
  have h2 := setIntegral_mono_on hf_int.integrableOn integrableOn_const hGood_meas.compl
    fun ω _ ↦ pow_le_pow_left₀ (edgeImTrace_nonneg (hH ω) E hη)
      (edgeImTrace_le_card (hH ω) E hη) p
  rw [setIntegral_const, smul_eq_mul] at h1 h2
  linarith [h1.trans (mul_le_of_le_one_left (pow_nonneg hR p)
    (by simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ Good))),
    h2.trans ((mul_le_mul_of_nonneg_right hbad (by positivity)).trans_eq (mul_comm _ _))]

end ProbabilityTheory
