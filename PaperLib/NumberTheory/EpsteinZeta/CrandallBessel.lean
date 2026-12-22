module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds

/-!
# Complex Euclidean Cones, Crandall Functions, and Incomplete Bessel Functions

Real and complex analytic theory of the Euclidean quadratic cone, upper and lower Crandall
functions, Riemann–Crandall incomplete Gamma splitting, and incomplete Bessel functions.

## Main declarations

* `Complex.euclidSq`, `Complex.inComplexCone`, `Complex.inComplexCone_iff_re_euclidSq_pos`,
  `Complex.isOpen_inComplexCone`, `Complex.inComplexCone_ofReal`,
  `Complex.inComplexCone_div_ofReal`: complex quadratic form and open complex Euclidean cone.
* `Complex.upperCrandall`, `Real.upperCrandall`, `Real.ofReal_upperCrandall`,
  `Real.upperCrandall_zero`, `Real.two_mul_integral_Ioo_rpow_neg_sub_one`,
  `Complex.two_mul_integral_Ioo_cpow_neg_sub_one`, `Real.upperCrandall_eq_upperIncompleteGamma`,
  `Complex.differentiableOn_upperCrandall`, `Complex.norm_upperCrandall_le_upperIncompleteGamma`,
  `Complex.norm_upperCrandall_le_gamma_mul_exp`: upper Crandall functions, Gamma link, holomorphy,
  and superexponential decay.
* `Complex.lowerCrandall`, `Real.lowerCrandall`, `Real.ofReal_lowerCrandall`,
  `Complex.lowerCrandall_zero`, `Real.lowerCrandall_zero`, `Complex.differentiable_lowerCrandall`,
  `Complex.lowerCrandall_eq_integral`, `Real.lowerCrandall_eq_integral`,
  `Real.lowerCrandall_eq_lowerIncompleteGamma`: lower Crandall functions, entireness, integral
  representations, and lower incomplete Gamma link.
* `Real.upperCrandall_add_lowerCrandall`, `Complex.upperCrandall_add_lowerCrandall`: real and
  complex Riemann–Crandall Gamma splitting identities.
* `Complex.incompleteBessel`, `Real.incompleteBessel`, `Real.ofReal_incompleteBessel`,
  `Complex.incompleteBessel_eq_integral`, `Real.incompleteBessel_eq_integral`,
  `Complex.differentiable_incompleteBessel`,
  `Complex.norm_incompleteBessel_le_exp_mul_upperCrandall`,
  `Complex.norm_incompleteBessel_le_gamma_mul_exp`, `Real.incompleteBessel_zero_zero`,
  `Real.incompleteBessel_zero_right`, `Real.incompleteBessel_zero_left`,
  `Real.not_integrableOn_incompleteBessel_two_of_ne_zero`, `Real.incompleteBessel_reflection`,
  `Real.incompleteBessel_le_exp_bound`, `Real.hasSum_incompleteBessel_series`,
  `Real.incompleteBessel_eq_tsum`: incomplete Bessel functions, boundary values, reflection,
  Gaussian–Macdonald upper bound, and Harris series.

## References

* Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, Filipp N. Rybakov, *Zeta expansion for
  long-range interactions under periodic boundary conditions with applications to
  micromagnetics*, arXiv:2509.26274 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Complex Euclidean quadratic form and open complex cone -/

namespace Complex

/-- The holomorphic Euclidean quadratic form `∑ i, u i ^ 2` on `Fin d → ℂ`. -/
def euclidSq {d : ℕ} (u : Fin d → ℂ) : ℂ := ∑ i, u i ^ 2

/-- Unfolding lemma for `Complex.euclidSq`. -/
theorem euclidSq_def {d : ℕ} (u : Fin d → ℂ) : euclidSq u = ∑ i, u i ^ 2 := by rfl

@[simp, grind =]
theorem euclidSq_zero {d : ℕ} : euclidSq (0 : Fin d → ℂ) = 0 := by simp [euclidSq]

@[simp, grind =]
theorem euclidSq_neg {d : ℕ} (u : Fin d → ℂ) : euclidSq (-u) = euclidSq u := by simp [euclidSq]

/-- Homogeneous scaling of `Complex.euclidSq` under division by a complex scalar. -/
theorem euclidSq_div_const {d : ℕ} (u : Fin d → ℂ) (c : ℂ) :
    euclidSq (fun i ↦ u i / c) = euclidSq u / c ^ 2 := by
  simp_rw [euclidSq, div_pow, ← Finset.sum_div]

@[simp]
theorem euclidSq_ofReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclidSq (fun i ↦ (x.ofLp i : ℂ)) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [euclidSq, PiLp.norm_sq_eq_of_L2, ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, ofReal_pow]

/-- Real part formula `(euclidSq u).re = ∑ i, (u i).re ^ 2 - ∑ i, (u i).im ^ 2`. -/
theorem re_euclidSq {d : ℕ} (u : Fin d → ℂ) :
    (euclidSq u).re = ∑ i, (u i).re ^ 2 - ∑ i, (u i).im ^ 2 := by
  rw [euclidSq, re_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- `Complex.euclidSq` is holomorphic on `Fin d → ℂ`. -/
@[fun_prop]
theorem differentiable_euclidSq {d : ℕ} : Differentiable ℂ (euclidSq (d := d)) :=
  fun u ↦ DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i u).pow 2

/-- Membership in the open complex Euclidean cone `∑ i, (u i).im ^ 2 < ∑ i, (u i).re ^ 2`. -/
def inComplexCone {d : ℕ} (u : Fin d → ℂ) : Prop := ∑ i, (u i).im ^ 2 < ∑ i, (u i).re ^ 2

/-- Unfolding lemma for `Complex.inComplexCone`. -/
theorem inComplexCone_def {d : ℕ} (u : Fin d → ℂ) :
    inComplexCone u ↔ ∑ i, (u i).im ^ 2 < ∑ i, (u i).re ^ 2 := Iff.rfl

/-- Characterization `inComplexCone u ↔ 0 < (euclidSq u).re`. -/
theorem inComplexCone_iff_re_euclidSq_pos {d : ℕ} {u : Fin d → ℂ} :
    inComplexCone u ↔ 0 < (euclidSq u).re := by rw [inComplexCone_def, re_euclidSq, sub_pos]

@[simp]
theorem not_inComplexCone_zero {d : ℕ} : ¬ inComplexCone (0 : Fin d → ℂ) := by simp [inComplexCone]

/-- Every vector in `Complex.inComplexCone` is nonzero. -/
theorem ne_zero_of_inComplexCone {d : ℕ} {u : Fin d → ℂ} (hu : inComplexCone u) : u ≠ 0 := by
  rintro rfl; exact not_inComplexCone_zero hu

/-- The complex Euclidean cone `{u : Fin d → ℂ | inComplexCone u}` is open. -/
theorem isOpen_inComplexCone {d : ℕ} : IsOpen {u : Fin d → ℂ | inComplexCone u} := by
  have heq : {u : Fin d → ℂ | inComplexCone u} = (fun u ↦ (euclidSq u).re) ⁻¹' Ioi 0 :=
    Set.ext fun _ ↦ inComplexCone_iff_re_euclidSq_pos
  exact heq ▸ isOpen_Ioi.preimage (continuous_re.comp differentiable_euclidSq.continuous)

/-- Every nonzero real Euclidean vector embeds into `Complex.inComplexCone`. -/
theorem inComplexCone_ofReal {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    inComplexCone (fun i ↦ (x.ofLp i : ℂ)) := by
  rw [inComplexCone_iff_re_euclidSq_pos, euclidSq_ofReal]
  exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- Invariance of `Complex.inComplexCone` under division by a positive real scalar. -/
theorem inComplexCone_div_ofReal {d : ℕ} {u : Fin d → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hu : inComplexCone u) : inComplexCone (fun i ↦ u i / (lam : ℂ)) := by
  rw [inComplexCone_iff_re_euclidSq_pos, euclidSq_div_const,
    show (lam : ℂ) ^ 2 = ((lam ^ 2 : ℝ) : ℂ) by norm_cast, div_ofReal_re]
  exact div_pos (inComplexCone_iff_re_euclidSq_pos.mp hu) (sq_pos_of_pos hlam)

end Complex

/-! ### Private change-of-variables and integrability helpers -/

private lemma ofReal_vec_eq_zero_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (fun i ↦ (x.ofLp i : ℂ)) = 0 ↔ x = 0 :=
  ⟨fun h ↦ by ext i; exact Complex.ofReal_eq_zero.mp (congr_fun h i), by rintro rfl; ext i; simp⟩

private lemma mul_rpow_sub_one {a : ℝ} (ha : 0 < a) (s : ℝ) : a * a ^ (s - 1) = a ^ s := by
  calc a * a ^ (s - 1) = a ^ (1 : ℝ) * a ^ (s - 1) := by rw [Real.rpow_one]
    _ = a ^ s := by rw [← Real.rpow_add ha]; congr 1; ring

private lemma image_div_sq_Ioo {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a / t ^ 2) '' Ioo 0 1 = Ioi a := by
  ext s; simp only [mem_image, mem_Ioo, mem_Ioi]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have htsq : t ^ 2 < 1 := (sq_lt_one_iff₀ ht0.le).mpr ht1
    exact (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr (by nlinarith)
  · intro hs
    refine ⟨Real.sqrt (a / s), ⟨Real.sqrt_pos.mpr (div_pos ha (ha.trans hs)), ?_⟩,
      by rw [Real.sq_sqrt (div_nonneg ha.le (ha.trans hs).le), div_div_cancel₀ ha.ne']⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact (div_lt_one (ha.trans hs)).mpr hs

private lemma injOn_div_sq_Ioi {a : ℝ} (ha : 0 < a) : InjOn (fun t : ℝ ↦ a / t ^ 2) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h
  rw [div_eq_div_iff (sq_pos_of_pos ht₁).ne' (sq_pos_of_pos ht₂).ne'] at h
  have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ ha.ne' h.symm
  nlinarith [mem_Ioi.mp ht₁, mem_Ioi.mp ht₂]

private lemma hasDerivAt_div_sq (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ a / u ^ 2) (-2 * a / t ^ 3) t := by
  refine (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul a).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ div_eq_mul_inv a (u ^ 2)) |>.congr_deriv ?_
  field_simp [ht]; ring

private lemma div_sq_jacobian_rpow (ν : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |-2 * a / t ^ 3| • ((a / t ^ 2) ^ (ν / 2 - 1) * Real.exp (-(a / t ^ 2))) =
      a ^ (ν / 2) * (2 * (t ^ (-ν - 1) * Real.exp (-a / t ^ 2))) := by
  have hpos : 0 < 2 * a / t ^ 3 := by positivity
  have hpow : (2 * a / t ^ 3) * (a / t ^ 2) ^ (ν / 2 - 1) = a ^ (ν / 2) * (2 * t ^ (-ν - 1)) := by
    rw [Real.div_rpow ha.le (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
      show (2 : ℕ) * (ν / 2 - 1) = ν - 2 by push_cast; ring,
      show (t : ℝ) ^ 3 = t ^ (3 : ℝ) by norm_cast, div_eq_mul_inv (2 * a), ← Real.rpow_neg ht.le,
      div_eq_mul_inv (a ^ (ν / 2 - 1)), ← Real.rpow_neg ht.le]
    calc 2 * a * t ^ (-3 : ℝ) * (a ^ (ν / 2 - 1) * t ^ (-(ν - 2)))
        = (a * a ^ (ν / 2 - 1)) * (2 * (t ^ (-3 : ℝ) * t ^ (-(ν - 2)))) := by ring
      _ = a ^ (ν / 2) * (2 * t ^ (-ν - 1)) := by
            rw [mul_rpow_sub_one ha, ← Real.rpow_add ht]; congr 3; ring
  rw [smul_eq_mul, show -2 * a / t ^ 3 = -(2 * a / t ^ 3) by ring, abs_neg, abs_of_pos hpos,
    ← mul_assoc, hpow, neg_div]; ring

private lemma integrableOn_Ioo_rpow_mul_exp_neg_div_sq (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-ν - 1) * Real.exp (-a / t ^ 2)) (Ioo 0 1) := by
  have himg := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := ν / 2) ha
  rw [← image_div_sq_Ioo ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_div_sq a ht.1.ne').hasDerivWithinAt)
    ((injOn_div_sq_Ioi ha).mono Ioo_subset_Ioi_self)] at himg
  have hmul := himg.congr_fun (fun t ht ↦ div_sq_jacobian_rpow ν ha ht.1) measurableSet_Ioo
  have hne : 2 * a ^ (ν / 2) ≠ 0 := mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos ha _).ne'
  exact IntegrableOn.congr_fun (hmul.const_mul (2 * a ^ (ν / 2))⁻¹)
    (fun t _ ↦ by field_simp [hne]) measurableSet_Ioo

private lemma two_mul_integral_Ioo_rpow_mul_exp_neg_div_sq (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-ν - 1) * Real.exp (-a / t ^ 2) =
      Real.upperIncompleteGamma (ν / 2) a / a ^ (ν / 2) := by
  have heq := Real.upperIncompleteGamma_eq_integral (s := ν / 2) ha.le
  rw [← image_div_sq_Ioo ha, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_div_sq a ht.1.ne').hasDerivWithinAt)
    ((injOn_div_sq_Ioi ha).mono Ioo_subset_Ioi_self),
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ div_sq_jacobian_rpow ν ha ht.1),
    integral_const_mul, integral_const_mul] at heq
  rw [heq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ha _).ne']

private lemma image_mul_sq_Ioo {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a * t ^ 2) '' Ioo 0 1 = Ioo 0 a := by
  ext s; simp only [mem_image, mem_Ioo]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have htsq : t ^ 2 < 1 := (sq_lt_one_iff₀ ht0.le).mpr ht1
    exact ⟨mul_pos ha (sq_pos_of_pos ht0), by nlinarith⟩
  · rintro ⟨hs0, hsa⟩
    refine ⟨Real.sqrt (s / a), ⟨Real.sqrt_pos.mpr (div_pos hs0 ha), ?_⟩,
      by rw [Real.sq_sqrt (div_nonneg hs0.le ha.le), mul_div_cancel₀ _ ha.ne']⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact (div_lt_one ha).mpr hsa

private lemma injOn_mul_sq_Ioo {a : ℝ} (ha : 0 < a) : InjOn (fun t : ℝ ↦ a * t ^ 2) (Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ ha.ne' h
  nlinarith [ht₁.1, ht₂.1]

private lemma hasDerivAt_mul_sq (a t : ℝ) : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (2 * a * t) t := by
  simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 t).const_mul a

private lemma aestronglyMeasurable_cpow_exp_kernel (p z w c : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ c * ((t : ℂ) ^ p * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * w * (t : ℂ) ^ 2)))
      (volume.restrict (Ioo 0 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  exact ContinuousAt.continuousWithinAt (continuousAt_const.mul
    (((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).mul
      (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.div (Complex.continuous_ofReal.continuousAt.pow 2)
          (pow_ne_zero 2 ht0)))).mul (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2)))))

private lemma exp_re_neg_pi_mul_sq_le {z : ℂ} {R t : ℝ} (hz : ‖z‖ ≤ R) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.exp ((-Real.pi * z * (t : ℂ) ^ 2).re) ≤ Real.exp (Real.pi * R) := by
  apply Real.exp_le_exp.mpr
  calc (-Real.pi * z * (t : ℂ) ^ 2).re ≤ ‖-Real.pi * z * (t : ℂ) ^ 2‖ := Complex.re_le_norm _
    _ = Real.pi * ‖z‖ * t ^ 2 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    _ ≤ Real.pi * R * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hz Real.pi_pos.le)
        (by nlinarith [ht.1, ht.2]) (sq_nonneg t)
        (mul_nonneg Real.pi_pos.le ((norm_nonneg z).trans hz))
    _ = Real.pi * R := mul_one _

private lemma upperIncompleteGamma_div_rpow_le_gamma_mul_exp (s : ℝ) {a : ℝ} (ha : 0 < a) :
    Real.upperIncompleteGamma s a / a ^ s ≤
      Real.Gamma (max s 1) * (2 / a) ^ max s 1 * Real.exp (-(a / 2)) := by
  let m : ℝ := max s 1
  have hm0 : 0 < m := zero_lt_one.trans_le (le_max_right s 1)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [Real.upperIncompleteGamma_eq_integral ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le]
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ a ^ (s - m) * Real.exp (-(a / 2)) * (t ^ (m - 1) * Real.exp (-(1 / 2 * t))))
      (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm0 hhalf le_rfl).const_mul _
  have hbound : ∫ t in Ioi a, t ^ (s - 1) * Real.exp (-t) ≤
      a ^ (s - m) * Real.exp (-(a / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-(1 / 2 * t)) := by
    calc ∫ t in Ioi a, t ^ (s - 1) * Real.exp (-t)
        ≤ ∫ t in Ioi a,
            a ^ (s - m) * Real.exp (-(a / 2)) * (t ^ (m - 1) * Real.exp (-(1 / 2 * t))) := by
          refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi ha)
            (hrhs_int.mono_set (Ioi_subset_Ioi ha.le)) measurableSet_Ioi fun t (ht : a < t) ↦ ?_
          have ht0 : 0 < t := ha.trans ht
          have hle : (t / a) ^ (s - m) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div ha).mpr ht.le)
              (sub_nonpos.mpr (le_max_left s 1))
          rw [Real.div_rpow ht0.le ha.le, div_le_one (Real.rpow_pos_of_pos ha _)] at hle
          have hpow : t ^ (s - 1) ≤ a ^ (s - m) * t ^ (m - 1) := by
            rw [show s - 1 = (s - m) + (m - 1) by ring, Real.rpow_add ht0]
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
          have hexp : Real.exp (-t) ≤ Real.exp (-(a / 2)) * Real.exp (-(1 / 2 * t)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_mul hpow hexp (Real.exp_nonneg _)
            (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg ht0.le _))).trans_eq (by ring)
      _ ≤ ∫ t in Ioi (0 : ℝ),
            a ^ (s - m) * Real.exp (-(a / 2)) * (t ^ (m - 1) * Real.exp (-(1 / 2 * t))) :=
          setIntegral_mono_set hrhs_int
            (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t (ht : 0 < t) ↦ by
              positivity) (Ioi_subset_Ioi ha.le).eventuallySubset
      _ = _ := integral_const_mul _ _
  rw [Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hm0 hhalf] at hbound
  refine (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg ha.le (-s))).trans_eq ?_
  have h1 : (1 / 2 : ℝ) ^ (-m) = 2 ^ m := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  have h2 : a ^ (s - m) * a ^ (-s) = a ^ (-m) := by rw [← Real.rpow_add ha]; congr 1; ring
  have h3 : 2 ^ m * a ^ (-m) = (2 / a) ^ m := by
    rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le,
      Real.rpow_neg ha.le]
  calc a ^ (s - m) * Real.exp (-(a / 2)) * ((1 / 2) ^ (-m) * Real.Gamma m) * a ^ (-s)
      = Real.Gamma m * ((1 / 2) ^ (-m) * (a ^ (s - m) * a ^ (-s))) * Real.exp (-(a / 2)) := by ring
    _ = Real.Gamma m * (2 / a) ^ m * Real.exp (-(a / 2)) := by rw [h1, h2, h3]

/-! ### Upper Crandall functions -/

namespace Complex

/-- The complex upper Crandall function `G_ν(u)` (`-2 / ν` at `0`, integral on `(0, 1)` off `0`). -/
@[pp_nodot]
def upperCrandall (ν : ℂ) {d : ℕ} (u : Fin d → ℂ) : ℂ :=
  if u = 0 then -2 / ν
  else 2 * ∫ t in Ioo (0 : ℝ) 1,
    (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)

/-- Unfolding lemma for `Complex.upperCrandall`. -/
theorem upperCrandall_def (ν : ℂ) {d : ℕ} (u : Fin d → ℂ) :
    upperCrandall ν u = if u = 0 then -2 / ν else 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2) := by rfl

@[simp, grind =]
theorem upperCrandall_zero (ν : ℂ) {d : ℕ} : upperCrandall ν (0 : Fin d → ℂ) = -2 / ν := by
  simp [upperCrandall]

/-- Integral formula for `Complex.upperCrandall` away from the origin. -/
theorem upperCrandall_of_ne_zero (ν : ℂ) {d : ℕ} {u : Fin d → ℂ} (hu : u ≠ 0) :
    upperCrandall ν u = 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2) :=
  ite_eq_right hu

@[simp, grind =]
theorem upperCrandall_neg (ν : ℂ) {d : ℕ} (u : Fin d → ℂ) :
    upperCrandall ν (-u) = upperCrandall ν u := by simp [upperCrandall, neg_eq_zero]

/-- For `ν.re < 0`, `2 * ∫ t in Ioo 0 1, (t : ℂ) ^ (-ν - 1) = -2 / ν`. -/
theorem two_mul_integral_Ioo_cpow_neg_sub_one {ν : ℂ} (hν : ν.re < 0) :
    2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) = -2 / ν := by
  have hne : -ν ≠ 0 := fun h ↦ by have := congr_arg re h; simp at this; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp; linarith)), show -ν - 1 + 1 = -ν by ring,
    ofReal_one, one_cpow, ofReal_zero, zero_cpow hne]; ring

private lemma norm_cpow_mul_exp_div_sq (ν z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)‖ =
      t ^ (-ν.re - 1) * Real.exp (-Real.pi * z.re / t ^ 2) := by
  have hre : (-Real.pi * z / (t : ℂ) ^ 2).re = -Real.pi * z.re / t ^ 2 := by
    rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp, hre]; simp

private lemma integrableOn_upperCrandallAux (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)) (Ioo 0 1) := by
  refine (integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos hz)).mono'
    (by simpa using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) z 0 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_cpow_mul_exp_div_sq ν z ht.1, neg_mul]

private def upperCrandallAux (ν z : ℂ) : ℂ :=
  2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)

private lemma differentiableOn_upperCrandallAux (ν : ℂ) :
    DifferentiableOn ℂ (upperCrandallAux ν) {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -Real.pi * ((t : ℂ) ^ (-(ν + 2) - 1) *
    Complex.exp (-Real.pi * z / (t : ℂ) ^ 2))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := {z : ℂ | δ < z.re}) (x₀ := z₀) (F := F)
    (F' := F') (bound := fun t ↦ Real.pi * (t ^ (-(ν.re + 2) - 1) *
      Real.exp (-(Real.pi * δ) / t ^ 2)))
    ((isOpen_Ioi.preimage continuous_re).mem_nhds (half_lt_self hz₀))
    (Eventually.of_forall fun z ↦ by
      simpa [F] using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) z 0 1)
    (integrableOn_upperCrandallAux ν hz₀)
    (by simpa [F'] using aestronglyMeasurable_cpow_exp_kernel (-(ν + 2) - 1) z₀ 0 (-Real.pi))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z (hz : δ < z.re)
      dsimp only [F']
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        norm_cpow_mul_exp_div_sq (ν + 2) z ht.1]
      simp only [add_re, re_ofNat]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos])
          (sq_nonneg t))) (Real.rpow_nonneg ht.1.le _)) Real.pi_pos.le)
    ((integrableOn_Ioo_rpow_mul_exp_neg_div_sq (ν.re + 2) (mul_pos Real.pi_pos hδ)).const_mul
      Real.pi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z _
      dsimp only [F, F']
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      have hlin : HasDerivAt (fun w : ℂ ↦ -Real.pi * w / (t : ℂ) ^ 2)
          (-Real.pi / (t : ℂ) ^ 2) z := by
        simpa [mul_div_assoc] using
          ((hasDerivAt_id z).const_mul (-Real.pi : ℂ)).div_const ((t : ℂ) ^ 2)
      have hpow : (t : ℂ) ^ (-ν - 1) / (t : ℂ) ^ 2 = (t : ℂ) ^ (-(ν + 2) - 1) := by
        rw [div_eq_mul_inv, ← cpow_natCast, ← cpow_neg, ← cpow_add _ _ ht0]
        congr 1; push_cast; ring
      refine (hlin.cexp.const_mul ((t : ℂ) ^ (-ν - 1))).congr_deriv ?_
      rw [← hpow]; ring)).2
  exact (hd.const_mul 2).differentiableAt.differentiableWithinAt

/-- `Complex.upperCrandall ν` is holomorphic on the open complex cone `{u | inComplexCone u}`. -/
theorem differentiableOn_upperCrandall (ν : ℂ) {d : ℕ} :
    DifferentiableOn ℂ (upperCrandall ν) {u : Fin d → ℂ | inComplexCone u} :=
  ((differentiableOn_upperCrandallAux ν).comp differentiable_euclidSq.differentiableOn
    fun _ hu ↦ inComplexCone_iff_re_euclidSq_pos.mp hu).congr
    fun _ hu ↦ upperCrandall_of_ne_zero ν (ne_zero_of_inComplexCone hu)

/-- Sharp modulus comparison on `D_0` in terms of `Real.upperIncompleteGamma`. -/
theorem norm_upperCrandall_le_upperIncompleteGamma (ν : ℂ) {d : ℕ} {u : Fin d → ℂ}
    (hu : inComplexCone u) :
    ‖upperCrandall ν u‖ ≤
      Real.upperIncompleteGamma (ν.re / 2) (Real.pi * (euclidSq u).re) /
        (Real.pi * (euclidSq u).re) ^ (ν.re / 2) := by
  have hz : 0 < (euclidSq u).re := inComplexCone_iff_re_euclidSq_pos.mp hu
  have ha : 0 < Real.pi * (euclidSq u).re := mul_pos Real.pi_pos hz
  rw [upperCrandall_of_ne_zero ν (ne_zero_of_inComplexCone hu), norm_mul, norm_ofNat,
    ← two_mul_integral_Ioo_rpow_mul_exp_neg_div_sq ν.re ha]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) zero_le_two
  refine setIntegral_mono_on (integrableOn_upperCrandallAux ν hz).norm
    (integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re ha) measurableSet_Ioo fun t ht ↦ ?_
  rw [norm_cpow_mul_exp_div_sq ν (euclidSq u) ht.1, neg_mul]

/-- Superexponential decay bound on `Complex.upperCrandall` valid for all `ν : ℂ` and `u ∈ D_0`. -/
theorem norm_upperCrandall_le_gamma_mul_exp (ν : ℂ) {d : ℕ} {u : Fin d → ℂ}
    (hu : inComplexCone u) :
    ‖upperCrandall ν u‖ ≤
      Real.Gamma (max (ν.re / 2) 1) * (2 / (Real.pi * (euclidSq u).re)) ^ max (ν.re / 2) 1 *
        Real.exp (-(Real.pi * (euclidSq u).re / 2)) :=
  (norm_upperCrandall_le_upperIncompleteGamma ν hu).trans
    (upperIncompleteGamma_div_rpow_le_gamma_mul_exp (ν.re / 2)
      (mul_pos Real.pi_pos (inComplexCone_iff_re_euclidSq_pos.mp hu)))

end Complex

namespace Real

/-- The real upper Crandall function `G_ν(x)` (`-2 / ν` at `0`, integral on `(0, 1)` off `0`). -/
@[pp_nodot]
def upperCrandall (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = 0 then -2 / ν
  else 2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-ν - 1) * exp (-Real.pi * ‖x‖ ^ 2 / t ^ 2)

/-- Unfolding lemma for `Real.upperCrandall`. -/
theorem upperCrandall_def (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    upperCrandall ν x = if x = 0 then -2 / ν else
      2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-ν - 1) * exp (-Real.pi * ‖x‖ ^ 2 / t ^ 2) := by rfl

@[simp, grind =]
theorem upperCrandall_zero (ν : ℝ) {d : ℕ} :
    upperCrandall ν (0 : EuclideanSpace ℝ (Fin d)) = -2 / ν := by simp [upperCrandall]

/-- Integral formula for `Real.upperCrandall` away from the origin. -/
theorem upperCrandall_of_ne_zero (ν : ℝ) {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    upperCrandall ν x =
      2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-ν - 1) * exp (-Real.pi * ‖x‖ ^ 2 / t ^ 2) :=
  ite_eq_right hx

@[simp, grind =]
theorem upperCrandall_neg (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    upperCrandall ν (-x) = upperCrandall ν x := by simp [upperCrandall, neg_eq_zero]

/-- For `ν < 0`, `2 * ∫ t in Ioo 0 1, t ^ (-ν - 1) = -2 / ν`. -/
theorem two_mul_integral_Ioo_rpow_neg_sub_one {ν : ℝ} (hν : ν < 0) :
    2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-ν - 1) = -2 / ν := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), show -ν - 1 + 1 = -ν by ring,
    one_rpow, zero_rpow (by linarith)]; ring

/-- Compatibility between `Real.upperCrandall` and `Complex.upperCrandall`. -/
@[simp, grind =]
theorem ofReal_upperCrandall (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (upperCrandall ν x : ℂ) = Complex.upperCrandall (ν : ℂ) (fun i ↦ (x.ofLp i : ℂ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : (fun i : Fin d ↦ ((0 : EuclideanSpace ℝ (Fin d)).ofLp i : ℂ)) = 0 := by ext i; simp
    rw [upperCrandall_zero, hz, Complex.upperCrandall_zero]; push_cast; rfl
  · rw [upperCrandall_of_ne_zero ν hx,
      Complex.upperCrandall_of_ne_zero (ν : ℂ) (mt (ofReal_vec_eq_zero_iff x).mp hx),
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [RCLike.ofReal_eq_complex_ofReal, Complex.euclidSq_ofReal, Complex.ofReal_mul,
      Complex.ofReal_cpow ht.1.le, Complex.ofReal_exp]
    congr 1; · push_cast; rfl
    · congr 1; push_cast; rfl

/-- Identification of `Real.upperCrandall` with `Real.upperIncompleteGamma` for `x ≠ 0`. -/
theorem upperCrandall_eq_upperIncompleteGamma (ν : ℝ) {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    upperCrandall ν x =
      upperIncompleteGamma (ν / 2) (Real.pi * ‖x‖ ^ 2) / (Real.pi * ‖x‖ ^ 2) ^ (ν / 2) := by
  rw [upperCrandall_of_ne_zero ν hx, ← two_mul_integral_Ioo_rpow_mul_exp_neg_div_sq ν
    (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))]
  simp_rw [neg_mul]

end Real

/-! ### Lower Crandall functions -/

namespace Complex

/-- The complex lower Crandall function
`g_ν(u) = ∑' j, 2 * (-π * euclidSq u) ^ j / (j! * (ν + 2j))`. -/
@[pp_nodot]
def lowerCrandall (ν : ℂ) {d : ℕ} (u : Fin d → ℂ) : ℂ :=
  ∑' j : ℕ, 2 * (-Real.pi * euclidSq u) ^ j / ((j.factorial : ℂ) * (ν + 2 * (j : ℂ)))

/-- Unfolding lemma for `Complex.lowerCrandall`. -/
theorem lowerCrandall_def (ν : ℂ) {d : ℕ} (u : Fin d → ℂ) :
    lowerCrandall ν u =
      ∑' j : ℕ, 2 * (-Real.pi * euclidSq u) ^ j / ((j.factorial : ℂ) * (ν + 2 * (j : ℂ))) := by rfl

@[simp, grind =]
theorem lowerCrandall_zero (ν : ℂ) {d : ℕ} : lowerCrandall ν (0 : Fin d → ℂ) = 2 / ν := by
  rw [lowerCrandall, euclidSq_zero, mul_zero, tsum_eq_single 0]
  · simp
  · intro j hj; simp [zero_pow hj]

@[simp, grind =]
theorem lowerCrandall_neg (ν : ℂ) {d : ℕ} (u : Fin d → ℂ) :
    lowerCrandall ν (-u) = lowerCrandall ν u := by simp [lowerCrandall]

private def lowerCrandallAux (ν z : ℂ) : ℂ :=
  ∑' j : ℕ, 2 * (-Real.pi * z) ^ j / ((j.factorial : ℂ) * (ν + 2 * (j : ℂ)))

private lemma differentiable_lowerCrandallAux {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0) :
    Differentiable ℂ (lowerCrandallAux ν) := by
  let N : ℕ := Nat.ceil ‖ν‖ + 1
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  let δ : ℝ := min 1 ((Finset.range N).inf' hne fun j ↦ ‖ν + 2 * (j : ℂ)‖)
  have hδ : 0 < δ :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ norm_pos_iff.mpr (hν j))
  have hle : ∀ j : ℕ, δ ≤ ‖ν + 2 * (j : ℂ)‖ := fun j ↦ by
    by_cases hj : j < N
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hj))
    · have hj_ge : ‖ν‖ + 1 ≤ (j : ℝ) := by
        have hcast : ((Nat.ceil ‖ν‖ : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast not_lt.mp hj
        linarith [Nat.le_ceil ‖ν‖]
      have hrev := norm_sub_norm_le (2 * (j : ℂ)) (-ν)
      rw [norm_mul, norm_ofNat, norm_natCast, norm_neg] at hrev
      have hsub : 2 * (j : ℝ) - ‖ν‖ ≤ ‖ν + 2 * (j : ℂ)‖ := by
        simpa [sub_eq_add_neg, add_comm] using hrev
      exact (min_le_left _ _).trans (by linarith [norm_nonneg ν])
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hdiff : DifferentiableOn ℂ (lowerCrandallAux ν) (Metric.ball z₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial (Real.pi * R)).mul_left (2 / δ))
      (fun j _ _ ↦ (((((differentiableAt_id.const_mul (-Real.pi : ℂ)).pow j).const_mul 2).div_const
        ((j.factorial : ℂ) * (ν + 2 * (j : ℂ))))).differentiableWithinAt)
      Metric.isOpen_ball fun j w hw ↦ ?_
    have hwR : ‖w‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hw; linarith [norm_sub_norm_le w z₀]
    rw [norm_div, norm_mul, norm_ofNat, norm_pow, norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_mul, norm_natCast]
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    calc 2 * (Real.pi * ‖w‖) ^ j / ((j.factorial : ℝ) * ‖ν + 2 * (j : ℂ)‖)
        ≤ 2 * (Real.pi * R) ^ j / ((j.factorial : ℝ) * δ) :=
          div_le_div₀ (by positivity) (by gcongr) (mul_pos hfac hδ)
            (mul_le_mul_of_nonneg_left (hle j) hfac.le)
      _ = (2 / δ) * ((Real.pi * R) ^ j / (j.factorial : ℝ)) := by ring
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- `Complex.lowerCrandall ν` is entire on `Fin d → ℂ` whenever `∀ j : ℕ, ν + 2 * j ≠ 0`. -/
theorem differentiable_lowerCrandall {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0) {d : ℕ} :
    Differentiable ℂ (lowerCrandall ν (d := d)) :=
  (differentiable_lowerCrandallAux hν).comp differentiable_euclidSq

private lemma lowerCrandallAux_eq_integral {ν : ℂ} (hν : 0 < ν.re) (z : ℂ) :
    lowerCrandallAux ν z =
      2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (ν - 1) * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2) := by
  let F : ℕ → ℝ → ℂ := fun j t ↦
    (2 * (-Real.pi * z) ^ j / (j.factorial : ℂ)) * (t : ℂ) ^ (ν + 2 * (j : ℂ) - 1)
  let bound : ℕ → ℝ → ℝ := fun j t ↦ 2 * ((Real.pi * ‖z‖) ^ j / (j.factorial : ℝ)) * t ^ (ν.re - 1)
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := F) (f := fun t : ℝ ↦ 2 * ((t : ℂ) ^ (ν - 1) * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)))
    bound
    (fun j ↦ by
      simpa [F] using aestronglyMeasurable_cpow_exp_kernel (ν + 2 * (j : ℂ) - 1) 0 0
        (2 * (-Real.pi * z) ^ j / (j.factorial : ℂ)))
    (fun j ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [F, bound]
      rw [norm_mul, norm_div, norm_mul, norm_ofNat, norm_pow, norm_mul, norm_neg, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_natCast, norm_cpow_eq_rpow_re_of_pos ht.1,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by simp)) (by positivity))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      exact ((Real.summable_pow_div_factorial (Real.pi * ‖z‖)).mul_left 2).mul_right _)
    (by
      have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (ν.re - 1)) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
      refine IntegrableOn.congr_fun (hrpow.const_mul (2 * Real.exp (Real.pi * ‖z‖)))
        (fun t _ ↦ ?_) measurableSet_Ioo
      dsimp only [bound]
      rw [tsum_mul_right, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div])
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hexp : HasSum (fun j : ℕ ↦ (-Real.pi * z * (t : ℂ) ^ 2) ^ j / (j.factorial : ℂ))
          (Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
        exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) _).hasSum
      rw [← mul_assoc]
      refine (hexp.mul_left (2 * (t : ℂ) ^ (ν - 1))).congr_fun fun j ↦ ?_
      dsimp only [F]
      have hcpow : (t : ℂ) ^ (ν - 1) * ((t : ℂ) ^ 2) ^ j = (t : ℂ) ^ (ν + 2 * (j : ℂ) - 1) := by
        rw [← pow_mul, ← cpow_natCast, Nat.cast_mul, Nat.cast_ofNat,
          ← cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne')]; congr 1; ring
      rw [mul_pow, ← hcpow]; ring)
  have hterm : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1, F j t =
      2 * (-Real.pi * z) ^ j / ((j.factorial : ℂ) * (ν + 2 * (j : ℂ))) := fun j ↦ by
    dsimp only [F]
    have hne : ν + 2 * (j : ℂ) ≠ 0 := fun h ↦ by have := congr_arg re h; simp at this; linarith
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by simp; linarith)),
      show ν + 2 * (j : ℂ) - 1 + 1 = ν + 2 * (j : ℂ) by ring,
      ofReal_one, one_cpow, ofReal_zero, zero_cpow hne, sub_zero, mul_one_div, div_div]
  simp_rw [hterm] at hsum
  rw [lowerCrandallAux, hsum.tsum_eq, integral_const_mul]

/-- Integral representation of `Complex.lowerCrandall` for `0 < ν.re`. -/
theorem lowerCrandall_eq_integral {ν : ℂ} (hν : 0 < ν.re) {d : ℕ} (u : Fin d → ℂ) :
    lowerCrandall ν u = 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (ν - 1) * Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2) :=
  lowerCrandallAux_eq_integral hν (euclidSq u)

end Complex

namespace Real

/-- The real lower Crandall function `g_ν(x) = ∑' j, 2 * (-π * ‖x‖ ^ 2) ^ j / (j! * (ν + 2j))`. -/
@[pp_nodot]
def lowerCrandall (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' j : ℕ, 2 * (-Real.pi * ‖x‖ ^ 2) ^ j / ((j.factorial : ℝ) * (ν + 2 * (j : ℝ)))

/-- Unfolding lemma for `Real.lowerCrandall`. -/
theorem lowerCrandall_def (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lowerCrandall ν x =
      ∑' j : ℕ, 2 * (-Real.pi * ‖x‖ ^ 2) ^ j / ((j.factorial : ℝ) * (ν + 2 * (j : ℝ))) := by rfl

@[simp, grind =]
theorem lowerCrandall_zero (ν : ℝ) {d : ℕ} :
    lowerCrandall ν (0 : EuclideanSpace ℝ (Fin d)) = 2 / ν := by
  rw [lowerCrandall, norm_zero, sq, mul_zero, mul_zero, tsum_eq_single 0]
  · simp
  · intro j hj; simp [zero_pow hj]

@[simp, grind =]
theorem lowerCrandall_neg (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lowerCrandall ν (-x) = lowerCrandall ν x := by simp [lowerCrandall]

/-- Compatibility between `Real.lowerCrandall` and `Complex.lowerCrandall`. -/
@[simp, grind =]
theorem ofReal_lowerCrandall (ν : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (lowerCrandall ν x : ℂ) = Complex.lowerCrandall (ν : ℂ) (fun i ↦ (x.ofLp i : ℂ)) := by
  rw [lowerCrandall, Complex.lowerCrandall, Complex.euclidSq_ofReal, Complex.ofReal_tsum]
  congr 1; ext j; push_cast; rfl

/-- Integral representation of `Real.lowerCrandall` for `0 < ν`. -/
theorem lowerCrandall_eq_integral {ν : ℝ} (hν : 0 < ν) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lowerCrandall ν x =
      2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (ν - 1) * exp (-Real.pi * ‖x‖ ^ 2 * t ^ 2) := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_lowerCrandall, Complex.lowerCrandall_eq_integral (by simpa using hν),
    Complex.euclidSq_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_exp]
  congr 1; · push_cast; rfl
  · congr 1; push_cast; rfl

/-- Identification of `Real.lowerCrandall` with `TauCeti.lowerIncompleteGamma` for `0 < ν` and
`x ≠ 0`. -/
theorem lowerCrandall_eq_lowerIncompleteGamma {ν : ℝ} (hν : 0 < ν) {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    lowerCrandall ν x =
      TauCeti.lowerIncompleteGamma (ν / 2) (Real.pi * ‖x‖ ^ 2) /
        (Real.pi * ‖x‖ ^ 2) ^ (ν / 2) := by
  set a : ℝ := Real.pi * ‖x‖ ^ 2
  have ha : 0 < a := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [TauCeti.lowerIncompleteGamma_eq_integral ha.le, intervalIntegral.integral_of_le ha.le,
    integral_Ioc_eq_integral_Ioo, ← image_mul_sq_Ioo ha,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (hasDerivAt_mul_sq a t).hasDerivWithinAt) (injOn_mul_sq_Ioo ha)]
  have hcongr : ∫ t in Ioo (0 : ℝ) 1,
        |2 * a * t| • ((a * t ^ 2) ^ (ν / 2 - 1) * exp (-(a * t ^ 2))) =
      a ^ (ν / 2) * (2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (ν - 1) * exp (-a * t ^ 2)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpos : 0 < 2 * a * t := by positivity
    have hpow : (2 * a * t) * (a * t ^ 2) ^ (ν / 2 - 1) = a ^ (ν / 2) * (2 * t ^ (ν - 1)) := by
      rw [mul_rpow ha.le (sq_nonneg t), ← rpow_natCast t 2, ← rpow_mul ht0.le,
        show (2 : ℕ) * (ν / 2 - 1) = ν - 2 by push_cast; ring]
      calc 2 * a * t * (a ^ (ν / 2 - 1) * t ^ (ν - 2))
          = (a * a ^ (ν / 2 - 1)) * (2 * (t * t ^ ((ν - 1) - 1))) := by
              rw [show ν - 2 = (ν - 1) - 1 by ring]; ring
        _ = a ^ (ν / 2) * (2 * t ^ (ν - 1)) := by
              rw [mul_rpow_sub_one ha, mul_rpow_sub_one ht0]
    rw [smul_eq_mul, abs_of_pos hpos, ← mul_assoc, hpow]; simp_rw [neg_mul]; ring
  rw [hcongr, mul_div_cancel_left₀ _ (rpow_pos_of_pos ha _).ne', lowerCrandall_eq_integral hν x]
  simp_rw [a, neg_mul]

end Real

/-! ### Riemann–Crandall Gamma splitting -/

namespace Real

/-- **Real Riemann–Crandall Gamma splitting**: for `0 < ν`, `0 < lam`, and `x ≠ 0`,
`upperCrandall ν ((1 / lam) • x) + lowerCrandall ν ((1 / lam) • x) =`
`(‖x‖ ^ 2) ^ (-ν / 2) * Gamma (ν / 2) / (π / lam ^ 2) ^ (ν / 2)`. -/
theorem upperCrandall_add_lowerCrandall {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    upperCrandall ν ((1 / lam) • x) + lowerCrandall ν ((1 / lam) • x) =
      (‖x‖ ^ 2) ^ (-ν / 2) * Gamma (ν / 2) / (Real.pi / lam ^ 2) ^ (ν / 2) := by
  have hx' : (1 / lam) • x ≠ 0 := smul_ne_zero (one_div_ne_zero hlam.ne') hx
  have hnorm : Real.pi * ‖(1 / lam) • x‖ ^ 2 = (Real.pi / lam ^ 2) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hlam).le]; ring
  rw [upperCrandall_eq_upperIncompleteGamma ν hx', lowerCrandall_eq_lowerIncompleteGamma hν hx',
    add_comm, ← add_div, lowerIncompleteGamma_add_upperIncompleteGamma (half_pos hν), hnorm,
    mul_rpow (div_nonneg Real.pi_pos.le (sq_nonneg lam)) (sq_nonneg ‖x‖),
    show -ν / 2 = -(ν / 2) by ring, rpow_neg (sq_nonneg ‖x‖)]
  have h1 : 0 < (Real.pi / lam ^ 2) ^ (ν / 2) :=
    rpow_pos_of_pos (div_pos Real.pi_pos (sq_pos_of_pos hlam)) _
  have h2 : 0 < (‖x‖ ^ 2) ^ (ν / 2) := rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) _
  field_simp [h1.ne', h2.ne']

end Real

namespace Complex

private lemma cpow_sub_one_mul_self {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ (w - 1) * z = z ^ w := by
  calc z ^ (w - 1) * z = z ^ (w - 1) * z ^ (1 : ℂ) := by rw [cpow_one]
    _ = z ^ w := by rw [← cpow_add _ _ hz, sub_add_cancel]

private lemma upperCrandallAux_add_lowerCrandallAux_of_pos_real {ν : ℂ} (hν : 0 < ν.re)
    {lam w : ℝ} (hlam : 0 < lam) (hw : 0 < w) :
    upperCrandallAux ν ((w : ℂ) / (lam : ℂ) ^ 2) +
        lowerCrandallAux ν ((w : ℂ) / (lam : ℂ) ^ 2) =
      (w : ℂ) ^ (-ν / 2) * Gamma (ν / 2) / ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) := by
  set a : ℝ := (Real.pi / lam ^ 2) * w
  have ha : 0 < a := mul_pos (div_pos Real.pi_pos (sq_pos_of_pos hlam)) hw
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hw_div : -Real.pi * ((w : ℂ) / (lam : ℂ) ^ 2) = -(a : ℂ) := by
    dsimp [a]; push_cast; field_simp [hlam.ne']
  have hup : (a : ℂ) ^ (ν / 2) * upperCrandallAux ν ((w : ℂ) / (lam : ℂ) ^ 2) =
      ∫ s in Ioi a, (s : ℂ) ^ (ν / 2 - 1) * Complex.exp (-s) := by
    rw [← image_div_sq_Ioo ha, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (hasDerivAt_div_sq a ht.1.ne').hasDerivWithinAt)
      ((injOn_div_sq_Ioi ha).mono Ioo_subset_Ioi_self),
      upperCrandallAux, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpos : 0 < 2 * a / t ^ 3 := by positivity
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hpow : (((2 * a / t ^ 3 : ℝ) : ℂ) * ((a / t ^ 2 : ℝ) : ℂ) ^ (ν / 2 - 1)) =
        (a : ℂ) ^ (ν / 2) * 2 * (t : ℂ) ^ (-ν - 1) := by
      have hdiv : ((a / t ^ 2 : ℝ) : ℂ) ^ (ν / 2 - 1) =
          (a : ℂ) ^ (ν / 2 - 1) * (t : ℂ) ^ (2 - ν) := by
        rw [show ((a / t ^ 2 : ℝ) : ℂ) = (a : ℂ) * ((t ^ (-2 : ℝ) : ℝ) : ℂ) by
            rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le]; push_cast; rfl,
          ofReal_mul_cpow ha.le, ← cpow_mul_ofReal_nonneg ht0.le]
        congr 2; push_cast; ring
      have ht3 : (((t ^ 3 : ℝ) : ℂ))⁻¹ * (t : ℂ) ^ (2 - ν) = (t : ℂ) ^ (-ν - 1) := by
        rw [show ((t ^ 3 : ℝ) : ℂ) = (t : ℂ) ^ (3 : ℕ) by norm_cast, ← cpow_natCast,
          ← cpow_neg, ← cpow_add _ _ ht_ne]; congr 1; push_cast; ring
      rw [hdiv, show ((2 * a / t ^ 3 : ℝ) : ℂ) = 2 * (a : ℂ) * (((t ^ 3 : ℝ) : ℂ))⁻¹ by
        push_cast; ring]
      calc 2 * (a : ℂ) * (((t ^ 3 : ℝ) : ℂ))⁻¹ * ((a : ℂ) ^ (ν / 2 - 1) * (t : ℂ) ^ (2 - ν))
          = ((a : ℂ) ^ (ν / 2 - 1) * (a : ℂ)) * 2 *
              ((((t ^ 3 : ℝ) : ℂ))⁻¹ * (t : ℂ) ^ (2 - ν)) := by ring
        _ = (a : ℂ) ^ (ν / 2) * 2 * (t : ℂ) ^ (-ν - 1) := by rw [cpow_sub_one_mul_self ha_ne, ht3]
    rw [real_smul, show -2 * a / t ^ 3 = -(2 * a / t ^ 3) by ring, abs_neg, abs_of_pos hpos,
      hw_div, ← mul_assoc ((2 * a / t ^ 3 : ℝ) : ℂ), hpow]; push_cast; rw [neg_div]; ring
  have hlow : (a : ℂ) ^ (ν / 2) * lowerCrandallAux ν ((w : ℂ) / (lam : ℂ) ^ 2) =
      ∫ s in Ioc (0 : ℝ) a, (s : ℂ) ^ (ν / 2 - 1) * Complex.exp (-s) := by
    rw [integral_Ioc_eq_integral_Ioo, ← image_mul_sq_Ioo ha,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (hasDerivAt_mul_sq a t).hasDerivWithinAt) (injOn_mul_sq_Ioo ha),
      lowerCrandallAux_eq_integral hν, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpos : 0 < 2 * a * t := by positivity
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hpow : (((2 * a * t : ℝ) : ℂ) * ((a * t ^ 2 : ℝ) : ℂ) ^ (ν / 2 - 1)) =
        (a : ℂ) ^ (ν / 2) * 2 * (t : ℂ) ^ (ν - 1) := by
      have hmul : ((a * t ^ 2 : ℝ) : ℂ) ^ (ν / 2 - 1) =
          (a : ℂ) ^ (ν / 2 - 1) * (t : ℂ) ^ (ν - 2) := by
        rw [show ((a * t ^ 2 : ℝ) : ℂ) = (a : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ) by
            rw [Real.rpow_two]; push_cast; rfl,
          ofReal_mul_cpow ha.le, ← cpow_mul_ofReal_nonneg ht0.le]
        congr 2; push_cast; ring
      rw [hmul, show ((2 * a * t : ℝ) : ℂ) = 2 * (a : ℂ) * (t : ℂ) by push_cast; ring]
      calc 2 * (a : ℂ) * (t : ℂ) * ((a : ℂ) ^ (ν / 2 - 1) * (t : ℂ) ^ (ν - 2))
          = ((a : ℂ) ^ (ν / 2 - 1) * (a : ℂ)) * 2 * ((t : ℂ) ^ (ν - 1 - 1) * (t : ℂ)) := by
              rw [show ν - 2 = ν - 1 - 1 by ring]; ring
        _ = (a : ℂ) ^ (ν / 2) * 2 * (t : ℂ) ^ (ν - 1) := by
              rw [cpow_sub_one_mul_self ha_ne, cpow_sub_one_mul_self ht_ne]
    rw [real_smul, abs_of_pos hpos, hw_div, ← mul_assoc ((2 * a * t : ℝ) : ℂ), hpow]
    push_cast; rw [neg_mul]; ring
  have hre : 0 < (ν / 2).re := by simp; linarith
  have hgamma_int : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (ν / 2 - 1) * Complex.exp (-s)) (Ioi 0) :=
    (GammaIntegral_convergent hre).congr_fun
      (fun _ _ ↦ by simp only [ofReal_exp, ofReal_neg, mul_comm]) measurableSet_Ioi
  have hgamma_eq :
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (ν / 2 - 1) * Complex.exp (-s) = Gamma (ν / 2) := by
    rw [Gamma_eq_integral hre, GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun _ _ ↦ by simp only [ofReal_exp, ofReal_neg, mul_comm]
  have hsum : (a : ℂ) ^ (ν / 2) *
      (upperCrandallAux ν ((w : ℂ) / (lam : ℂ) ^ 2) +
        lowerCrandallAux ν ((w : ℂ) / (lam : ℂ) ^ 2)) = Gamma (ν / 2) := by
    rw [mul_add, hup, hlow, add_comm, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgamma_int.mono_set Ioc_subset_Ioi_self) (hgamma_int.mono_set (Ioi_subset_Ioi ha.le)),
      Ioc_union_Ioi_eq_Ioi ha.le, hgamma_eq]
  have ha_split : (a : ℂ) ^ (ν / 2) =
      ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) * (w : ℂ) ^ (ν / 2) := by
    dsimp [a]
    rw [ofReal_mul, ofReal_mul_cpow (div_nonneg Real.pi_pos.le (sq_nonneg lam))]
  have hpilam_ne : ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr
      (Or.inl (ofReal_ne_zero.mpr (div_pos Real.pi_pos (sq_pos_of_pos hlam)).ne'))
  have hw_ne : (w : ℂ) ^ (ν / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hw.ne'))
  rw [ha_split] at hsum
  rw [show -ν / 2 = -(ν / 2) by ring, cpow_neg, ← hsum]
  field_simp [hpilam_ne, hw_ne]

/-- **Complex Riemann–Crandall Gamma splitting**: for `0 < ν.re`, `0 < lam`, and
`hu : inComplexCone u`,
`upperCrandall ν (fun i ↦ u i / lam) + lowerCrandall ν (fun i ↦ u i / lam) =`
`(euclidSq u) ^ (-ν / 2) * Gamma (ν / 2) / (π / lam ^ 2) ^ (ν / 2)`. -/
theorem upperCrandall_add_lowerCrandall {ν : ℂ} {lam : ℝ} (hν : 0 < ν.re) (hlam : 0 < lam)
    {d : ℕ} {u : Fin d → ℂ} (hu : inComplexCone u) :
    upperCrandall ν (fun i ↦ u i / (lam : ℂ)) + lowerCrandall ν (fun i ↦ u i / (lam : ℂ)) =
      (euclidSq u) ^ (-ν / 2) * Gamma (ν / 2) / ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_re
  have hU_conv : Convex ℝ U := fun x (hx : 0 < x.re) y (hy : 0 < y.re) a b ha hb hab ↦ by
    change 0 < (a • x + b • y).re
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  let F₁ : ℂ → ℂ := fun z ↦
    upperCrandallAux ν (z / (lam : ℂ) ^ 2) + lowerCrandallAux ν (z / (lam : ℂ) ^ 2)
  let F₂ : ℂ → ℂ := fun z ↦
    z ^ (-ν / 2) * Gamma (ν / 2) / ((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2)
  have hν_ne : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0 := fun j h ↦ by
    have := congr_arg re h; simp at this; linarith
  have hdiv : Differentiable ℂ (fun z : ℂ ↦ z / (lam : ℂ) ^ 2) := differentiable_id.div_const _
  have hmaps : MapsTo (fun z : ℂ ↦ z / (lam : ℂ) ^ 2) U U := fun z (hz : 0 < z.re) ↦ by
    change 0 < (z / (lam : ℂ) ^ 2).re
    rw [show (lam : ℂ) ^ 2 = ((lam ^ 2 : ℝ) : ℂ) by norm_cast, div_ofReal_re]
    exact div_pos hz (sq_pos_of_pos hlam)
  have hF₁_diff : DifferentiableOn ℂ F₁ U :=
    ((differentiableOn_upperCrandallAux ν).comp hdiv.differentiableOn hmaps).add
      ((differentiable_lowerCrandallAux hν_ne).comp hdiv).differentiableOn
  have hF₂_diff : DifferentiableOn ℂ F₂ U := fun z (hz : 0 < z.re) ↦
    (((differentiableAt_id.cpow (differentiableAt_const (-ν / 2)) (Or.inl hz)).mul_const
      _).div_const _).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F₁ z = F₂ z := by
    rw [Filter.frequently_iff]; intro V hV
    obtain ⟨W, hW_open, h1W, hWV⟩ := mem_nhdsWithin.mp hV
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open 1 h1W
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hx_in_W : ((1 + δ : ℝ) : ℂ) ∈ W := by
      apply hr_ball; rw [Metric.mem_ball, dist_eq_norm]
      rw [show ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    refine ⟨((1 + δ : ℝ) : ℂ), hWV ⟨hx_in_W, fun h ↦ ?_⟩,
      upperCrandallAux_add_lowerCrandallAux_of_pos_real hν hlam (by positivity)⟩
    rw [mem_singleton_iff] at h
    have : (1 : ℝ) + δ = 1 := by exact_mod_cast h
    linarith
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_iff_differentiableOn hU_open).mpr hF₁_diff)
    ((analyticOnNhd_iff_differentiableOn hU_open).mpr hF₂_diff)
    hU_conv.isPreconnected (show (1 : ℂ) ∈ U by simp [U]) hfreq
    (inComplexCone_iff_re_euclidSq_pos.mp hu)
  rw [upperCrandall_of_ne_zero ν (ne_zero_of_inComplexCone (inComplexCone_div_ofReal hlam hu)),
    lowerCrandall_def, euclidSq_div_const]
  exact heq

end Complex

/-! ### Incomplete Bessel functions -/

namespace Complex

/-- The complex incomplete Bessel function `G_ν(k, u)` (`lowerCrandall (-ν) u` at `k = 0`,
two-Gaussian integral on `(0, 1)` for `k ≠ 0`). -/
@[pp_nodot]
def incompleteBessel (ν : ℂ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℂ) : ℂ :=
  if k = 0 then lowerCrandall (-ν) u
  else 2 * ∫ t in Ioo (0 : ℝ) 1,
    (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
      Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2)

/-- Unfolding lemma for `Complex.incompleteBessel`. -/
theorem incompleteBessel_def (ν : ℂ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℂ) :
    incompleteBessel ν k u = if k = 0 then lowerCrandall (-ν) u else 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2) := by rfl

@[simp, grind =]
theorem incompleteBessel_zero_left (ν : ℂ) {n m : ℕ} (u : Fin m → ℂ) :
    incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) u = lowerCrandall (-ν) u := by
  simp [incompleteBessel]

/-- Integral representation of `Complex.incompleteBessel` for `k ≠ 0`. -/
theorem incompleteBessel_of_ne_zero (ν : ℂ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0)
    (u : Fin m → ℂ) :
    incompleteBessel ν k u = 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2) :=
  ite_eq_right hk

/-- Integral representation of `Complex.incompleteBessel ν 0 u` when `ν.re < 0`. -/
theorem incompleteBessel_zero_left_eq_integral {ν : ℂ} (hν : ν.re < 0) {n m : ℕ} (u : Fin m → ℂ) :
    incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) u = 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2) := by
  rw [incompleteBessel_zero_left, lowerCrandall_eq_integral (by simp; linarith)]

/-- Unified integral representation of `Complex.incompleteBessel` whenever `k ≠ 0 ∨ ν.re < 0`. -/
theorem incompleteBessel_eq_integral {ν : ℂ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ν.re < 0) (u : Fin m → ℂ) :
    incompleteBessel ν k u = 2 * ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [incompleteBessel_zero_left_eq_integral (hkν.resolve_left (not_not.mpr rfl))]; simp
  · exact incompleteBessel_of_ne_zero ν hk u

private def incompleteBesselAux (ν : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  2 * ∫ t in Ioo (0 : ℝ) 1,
    (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2) *
      Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)

private lemma integrableOn_incompleteBesselAux (ν : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)) (Ioo 0 1) := by
  refine ((integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos ha)).const_mul
    (Real.exp (Real.pi * ‖z‖))).mono'
    (by simpa using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) (a : ℂ) z 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  rw [norm_mul, norm_cpow_mul_exp_div_sq ν (a : ℂ) ht0, ofReal_re, norm_exp, neg_mul]
  exact (mul_le_mul_of_nonneg_left (exp_re_neg_pi_mul_sq_le le_rfl ht) (by positivity)).trans_eq
    (mul_comm _ _)

private lemma differentiable_incompleteBesselAux (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (incompleteBesselAux ν a) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (-ν - 1) *
    Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2) * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -Real.pi * ((t : ℂ) ^ (-(ν - 2) - 1) *
    Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2) * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := Metric.ball z₀ 1) (x₀ := z₀) (F := F) (F' := F')
    (bound := fun t ↦ (Real.pi * Real.exp (Real.pi * R)) *
      (t ^ (-ν.re - 1) * Real.exp (-(Real.pi * a) / t ^ 2)))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Eventually.of_forall fun z ↦ (integrableOn_incompleteBesselAux ν ha z).aestronglyMeasurable)
    (integrableOn_incompleteBesselAux ν ha z₀)
    (by simpa [F'] using aestronglyMeasurable_cpow_exp_kernel (-(ν - 2) - 1) (a : ℂ) z₀ (-Real.pi))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      have ht0 : 0 < t := ht.1
      have hzR : ‖z‖ ≤ R := by
        rw [Metric.mem_ball, dist_eq_norm] at hz; linarith [norm_sub_norm_le z z₀]
      dsimp only [F']
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_mul,
        norm_cpow_mul_exp_div_sq (ν - 2) (a : ℂ) ht0, ofReal_re, norm_exp, neg_mul]
      simp only [sub_re, re_ofNat]
      have ht_le : t ^ (-(ν.re - 2) - 1) ≤ t ^ (-ν.re - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by linarith)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right ht_le
        (Real.exp_nonneg _)) (exp_re_neg_pi_mul_sq_le hzR ht) (Real.exp_nonneg _)
        (by positivity)) Real.pi_pos.le).trans_eq (by ring))
    ((integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos ha)).const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z _
      dsimp only [F, F']
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      have hlin : HasDerivAt (fun w : ℂ ↦ -Real.pi * w * (t : ℂ) ^ 2)
          (-Real.pi * (t : ℂ) ^ 2) z := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id z).const_mul (-Real.pi : ℂ)).mul_const ((t : ℂ) ^ 2)
      have hpow : (t : ℂ) ^ (-ν - 1) * (t : ℂ) ^ 2 = (t : ℂ) ^ (-(ν - 2) - 1) := by
        rw [← cpow_natCast, ← cpow_add _ _ ht0]; congr 1; push_cast; ring
      refine (hlin.cexp.const_mul
        ((t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2))).congr_deriv ?_
      rw [← hpow]; ring)).2
  exact (hd.const_mul 2).differentiableAt

/-- `Complex.incompleteBessel ν k` is entire on `Fin m → ℂ` when `k ≠ 0` or
`∀ j : ℕ, -ν + 2 * j ≠ 0`. -/
theorem differentiable_incompleteBessel {ν : ℂ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ∀ j : ℕ, -ν + 2 * (j : ℂ) ≠ 0) :
    Differentiable ℂ (incompleteBessel ν k (m := m)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) (m := m) = lowerCrandall (-ν) from
      funext (incompleteBessel_zero_left ν)]
    exact differentiable_lowerCrandall (hkν.resolve_left (not_not.mpr rfl))
  · rw [show incompleteBessel ν k (m := m) = fun u ↦ incompleteBesselAux ν (‖k‖ ^ 2) (euclidSq u)
      from funext (incompleteBessel_of_ne_zero ν hk)]
    exact (differentiable_incompleteBesselAux ν (sq_pos_of_pos (norm_pos_iff.mpr hk))).comp
      differentiable_euclidSq

/-- Modulus bound `‖incompleteBessel ν k u‖ ≤ exp (π * ‖euclidSq u‖) * Real.upperCrandall ν.re k`
for `k ≠ 0`. -/
theorem norm_incompleteBessel_le_exp_mul_upperCrandall (ν : ℂ) {n m : ℕ}
    {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) (u : Fin m → ℂ) :
    ‖incompleteBessel ν k u‖ ≤ Real.exp (Real.pi * ‖euclidSq u‖) * Real.upperCrandall ν.re k := by
  have hk2 : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  rw [incompleteBessel_of_ne_zero ν hk, Real.upperCrandall_of_ne_zero ν.re hk, norm_mul,
    norm_ofNat, show Real.exp (Real.pi * ‖euclidSq u‖) * (2 * ∫ t in Ioo (0 : ℝ) 1,
      t ^ (-ν.re - 1) * Real.exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2)) =
      2 * ∫ t in Ioo (0 : ℝ) 1, Real.exp (Real.pi * ‖euclidSq u‖) *
        (t ^ (-ν.re - 1) * Real.exp (-(Real.pi * ‖k‖ ^ 2) / t ^ 2)) by
      rw [integral_const_mul]; simp_rw [neg_mul]; ring]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) zero_le_two
  refine setIntegral_mono_on (integrableOn_incompleteBesselAux ν hk2 (euclidSq u)).norm
    ((integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos hk2)).const_mul _)
    measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  rw [norm_mul, norm_cpow_mul_exp_div_sq ν ((‖k‖ ^ 2 : ℝ) : ℂ) ht0, ofReal_re, norm_exp, neg_mul]
  exact (mul_le_mul_of_nonneg_left (exp_re_neg_pi_mul_sq_le le_rfl ht) (by positivity)).trans_eq
    (mul_comm _ _)

/-- Superexponential decay of `Complex.incompleteBessel ν k u` in `‖k‖` for `k ≠ 0`. -/
theorem norm_incompleteBessel_le_gamma_mul_exp (ν : ℂ) {n m : ℕ}
    {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) (u : Fin m → ℂ) :
    ‖incompleteBessel ν k u‖ ≤
      Real.exp (Real.pi * ‖euclidSq u‖) * Real.Gamma (max (ν.re / 2) 1) *
        (2 / (Real.pi * ‖k‖ ^ 2)) ^ max (ν.re / 2) 1 * Real.exp (-(Real.pi * ‖k‖ ^ 2 / 2)) := by
  have h2 : Real.upperCrandall ν.re k ≤
      Real.Gamma (max (ν.re / 2) 1) * (2 / (Real.pi * ‖k‖ ^ 2)) ^ max (ν.re / 2) 1 *
        Real.exp (-(Real.pi * ‖k‖ ^ 2 / 2)) := by
    rw [Real.upperCrandall_eq_upperIncompleteGamma ν.re hk]
    exact upperIncompleteGamma_div_rpow_le_gamma_mul_exp (ν.re / 2)
      (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hk)))
  exact (norm_incompleteBessel_le_exp_mul_upperCrandall ν hk u).trans
    ((mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans_eq (by ring))

end Complex

namespace Real

/-- The real incomplete Bessel function `G_ν(k, r)` (`lowerCrandall (-ν) r` at `k = 0`,
two-Gaussian integral on `(0, 1)` for `k ≠ 0`). -/
@[pp_nodot]
def incompleteBessel (ν : ℝ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if k = 0 then lowerCrandall (-ν) r
  else 2 * ∫ t in Ioo (0 : ℝ) 1,
    t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)

/-- Unfolding lemma for `Real.incompleteBessel`. -/
theorem incompleteBessel_def (ν : ℝ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin m)) :
    incompleteBessel ν k r = if k = 0 then lowerCrandall (-ν) r else 2 * ∫ t in Ioo (0 : ℝ) 1,
      t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) := by rfl

/-- Boundary evaluation `G_ν(0, r) = g_{-ν}(r)`. -/
@[simp, grind =]
theorem incompleteBessel_zero_left (ν : ℝ) {n m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) r = lowerCrandall (-ν) r := by
  simp [incompleteBessel]

/-- Integral representation of `Real.incompleteBessel` for `k ≠ 0`. -/
theorem incompleteBessel_of_ne_zero (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0)
    (r : EuclideanSpace ℝ (Fin m)) :
    incompleteBessel ν k r = 2 * ∫ t in Ioo (0 : ℝ) 1,
      t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) :=
  ite_eq_right hk

/-- Integral representation of `Real.incompleteBessel ν 0 r` when `ν < 0`. -/
theorem incompleteBessel_zero_left_eq_integral {ν : ℝ} (hν : ν < 0) {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin m)) :
    incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) r =
      2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (-ν - 1) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) := by
  rw [incompleteBessel_zero_left, lowerCrandall_eq_integral (neg_pos.mpr hν)]

/-- Unified integral representation of `Real.incompleteBessel` whenever `k ≠ 0 ∨ ν < 0`. -/
theorem incompleteBessel_eq_integral {ν : ℝ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ν < 0) (r : EuclideanSpace ℝ (Fin m)) :
    incompleteBessel ν k r = 2 * ∫ t in Ioo (0 : ℝ) 1,
      t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [incompleteBessel_zero_left_eq_integral (hkν.resolve_left (not_not.mpr rfl))]; simp
  · exact incompleteBessel_of_ne_zero ν hk r

/-- Compatibility between `Real.incompleteBessel` and `Complex.incompleteBessel`. -/
@[simp, grind =]
theorem ofReal_incompleteBessel (ν : ℝ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin m)) :
    (incompleteBessel ν k r : ℂ) =
      Complex.incompleteBessel (ν : ℂ) k (fun j ↦ (r.ofLp j : ℂ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Complex.ofReal_neg]
  · rw [incompleteBessel_of_ne_zero ν hk, Complex.incompleteBessel_of_ne_zero (ν : ℂ) hk,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [RCLike.ofReal_eq_complex_ofReal, Complex.euclidSq_ofReal, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_exp, Complex.ofReal_exp]
    congr 1
    · congr 1; · push_cast; rfl
      · congr 1; push_cast; rfl
    · congr 1; push_cast; rfl

/-- Boundary evaluation `G_ν(0, 0) = -2 / ν`. -/
@[grind =]
theorem incompleteBessel_zero_zero (ν : ℝ) {n m : ℕ} :
    incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = -2 / ν := by
  rw [incompleteBessel_zero_left, lowerCrandall_zero]; ring

/-- Boundary evaluation `G_ν(k, 0) = G_ν(k)`. -/
@[simp, grind =]
theorem incompleteBessel_zero_right (ν : ℝ) {n m : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    incompleteBessel ν k (0 : EuclideanSpace ℝ (Fin m)) = upperCrandall ν k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [incompleteBessel_zero_zero, upperCrandall_zero]
  · rw [incompleteBessel_of_ne_zero ν hk, upperCrandall_of_ne_zero ν hk]; simp

private lemma integrableOn_real_incompleteBessel (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hk : k ≠ 0) (r : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn
      (fun t : ℝ ↦
        t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2))
      (Ioo 0 1) := by
  refine (integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν
    (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hk)))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    exact ContinuousAt.continuousWithinAt (((continuousAt_rpow_const t (-ν - 1)
      (Or.inl ht.1.ne')).mul (continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht.1.ne')))).mul
      (continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.pow 2))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have hnonneg : 0 ≤ Real.pi * ‖r‖ ^ 2 * t ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))

/-- Strict positivity `0 < Real.incompleteBessel ν k r` for `k ≠ 0`. -/
theorem incompleteBessel_pos (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0)
    (r : EuclideanSpace ℝ (Fin m)) : 0 < incompleteBessel ν k r := by
  rw [incompleteBessel_of_ne_zero ν hk]
  refine mul_pos zero_lt_two ?_
  have hf : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) :=
    fun t ht ↦ mul_pos (mul_pos (rpow_pos_of_pos ht.1 _) (exp_pos _)) (exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_real_incompleteBessel ν hk r)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hf t ht).le
  · have hsup : Function.support
        (fun t : ℝ ↦ t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) *
          exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)) ∩ Ioo 0 1 = Ioo 0 1 :=
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf t h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioo]; norm_num

/-- Boundary singularity witness at `ν = 2`: for `r ≠ 0`,
`t ↦ 2 * t ^ (-3 : ℝ) * exp (-π * ‖r‖ ^ 2 * t ^ 2)` is not integrable on `Set.Ioo 0 1`. -/
theorem not_integrableOn_incompleteBessel_two_of_ne_zero {m : ℕ}
    {r : EuclideanSpace ℝ (Fin m)} (hr : r ≠ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-3 : ℝ) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)) (Ioo 0 1) := by
  set a : ℝ := Real.pi * ‖r‖ ^ 2
  have ha : 0 < a := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hr))
  intro hint
  have himg : IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ) * exp (-s)) (Ioo 0 a) := by
    rw [← image_mul_sq_Ioo ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (hasDerivAt_mul_sq a t).hasDerivWithinAt) (injOn_mul_sq_Ioo ha)]
    refine IntegrableOn.congr_fun (hint.const_mul a⁻¹) (fun t ht ↦ ?_) measurableSet_Ioo
    have ht0 : 0 < t := ht.1
    have hpos : 0 < 2 * a * t := by positivity
    have hpow : 2 * a * t * (a * t ^ 2) ^ (-2 : ℝ) = a⁻¹ * (2 * t ^ (-3 : ℝ)) := by
      rw [mul_rpow ha.le (sq_nonneg t), ← rpow_natCast t 2, ← rpow_mul ht0.le,
        show (2 : ℕ) * (-2 : ℝ) = -4 by norm_num]
      calc 2 * a * t * (a ^ (-2 : ℝ) * t ^ (-4 : ℝ))
          = (a * a ^ ((-1 : ℝ) - 1)) * (2 * (t * t ^ ((-3 : ℝ) - 1))) := by norm_num; ring
        _ = a⁻¹ * (2 * t ^ (-3 : ℝ)) := by
              rw [mul_rpow_sub_one ha, rpow_neg_one, mul_rpow_sub_one ht0]
    rw [smul_eq_mul, abs_of_pos hpos, ← mul_assoc (2 * a * t), hpow,
      show -(a * t ^ 2) = -Real.pi * ‖r‖ ^ 2 * t ^ 2 by dsimp [a]; ring]; ring
  exact TauCeti.not_intervalIntegrable_rpow_mul_exp_neg (by norm_num) ha
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
      (himg.congr_set_ae Ioo_ae_eq_Ioc.symm))

/-- **Macdonald–Bessel reflection formula**: for `ν : ℝ`, `k ≠ 0`, and `r ≠ 0`,
`incompleteBessel ν k r =`
`2 * (‖r‖ ^ 2 / ‖k‖ ^ 2) ^ (ν / 4) * besselK (ν / 2) (2 * π * √(‖k‖ ^ 2 * ‖r‖ ^ 2)) -`
`incompleteBessel (-ν) r k`. -/
theorem incompleteBessel_reflection (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0) :
    incompleteBessel ν k r =
      2 * (‖r‖ ^ 2 / ‖k‖ ^ 2) ^ (ν / 4) *
        besselK (ν / 2) (2 * Real.pi * sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
      incompleteBessel (-ν) r k := by
  set A : ℝ := ‖k‖; set B : ℝ := ‖r‖
  have hA : 0 < A := norm_pos_iff.mpr hk
  have hB : 0 < B := norm_pos_iff.mpr hr
  have hsqrt : sqrt (A ^ 2 * B ^ 2) = A * B := by rw [← mul_pow, sqrt_sq (mul_nonneg hA.le hB.le)]
  set x : ℝ := 2 * Real.pi * (A * B)
  have hx : 0 < x := mul_pos (mul_pos zero_lt_two Real.pi_pos) (mul_pos hA hB)
  set c : ℝ := A / B
  have hc : 0 < c := div_pos hA hB
  have himg_c : (fun t : ℝ ↦ c / t ^ 2) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ div_pos hc (sq_pos_of_pos ht), fun hu ↦
      ⟨sqrt (c / u), sqrt_pos.mpr (div_pos hc hu),
        by rw [sq_sqrt (div_nonneg hc.le hu.le), div_div_cancel₀ hc.ne']⟩⟩
  let g : ℝ → ℝ := fun t ↦
    2 * t ^ (-ν - 1) * exp (-Real.pi * A ^ 2 / t ^ 2) * exp (-Real.pi * B ^ 2 * t ^ 2)
  have hjac : ∀ t : ℝ, 0 < t →
      (B / A) ^ (ν / 2) * (|-2 * c / t ^ 3| •
        ((c / t ^ 2) ^ (ν / 2 - 1) * exp (-(x / 2) * (c / t ^ 2 + (c / t ^ 2)⁻¹)))) = g t := by
    intro t ht
    have hpos : 0 < 2 * c / t ^ 3 := by positivity
    have hpow : (B / A) ^ (ν / 2) * (2 * c / t ^ 3 * (c / t ^ 2) ^ (ν / 2 - 1)) =
        2 * t ^ (-ν - 1) := by
      rw [div_rpow hc.le (sq_nonneg t), ← rpow_natCast t 2, ← rpow_mul ht.le,
        show (2 : ℕ) * (ν / 2 - 1) = ν - 2 by push_cast; ring]
      have hc_pow : (B / A) ^ (ν / 2) * (c * c ^ (ν / 2 - 1)) = 1 := by
        rw [mul_rpow_sub_one hc, show B / A = c⁻¹ by dsimp [c]; rw [inv_div], inv_rpow hc.le,
          inv_mul_cancel₀ (rpow_pos_of_pos hc _).ne']
      have ht_pow : (t ^ 3)⁻¹ * (t ^ (ν - 2))⁻¹ = t ^ (-ν - 1) := by
        rw [show (t ^ 3 : ℝ) = t ^ (3 : ℝ) by norm_cast, ← rpow_neg ht.le, ← rpow_neg ht.le,
          ← rpow_add ht]; congr 1; ring
      calc (B / A) ^ (ν / 2) * (2 * c / t ^ 3 * (c ^ (ν / 2 - 1) / t ^ (ν - 2)))
          = ((B / A) ^ (ν / 2) * (c * c ^ (ν / 2 - 1))) * (2 * ((t ^ 3)⁻¹ * (t ^ (ν - 2))⁻¹)) := by
            simp only [div_eq_mul_inv]; ring
        _ = 2 * t ^ (-ν - 1) := by rw [hc_pow, ht_pow, one_mul]
    have hexp_arg : -(x / 2) * (c / t ^ 2 + (c / t ^ 2)⁻¹) =
        -Real.pi * A ^ 2 / t ^ 2 + (-Real.pi * B ^ 2 * t ^ 2) := by
      dsimp [x, c]; field_simp [hA.ne', hB.ne', ht.ne']; ring
    rw [smul_eq_mul, show -2 * c / t ^ 3 = -(2 * c / t ^ 3) by ring, abs_neg, abs_of_pos hpos,
      ← mul_assoc (2 * c / t ^ 3), ← mul_assoc ((B / A) ^ (ν / 2)), hpow, hexp_arg, exp_add]
    dsimp [g]; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hb := integrableOn_bassetMacdonald (ν / 2) hx
    rw [← himg_c, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t ht ↦ (hasDerivAt_div_sq c ht.ne').hasDerivWithinAt) (injOn_div_sq_Ioi hc)] at hb
    exact IntegrableOn.congr_fun (hb.const_mul ((B / A) ^ (ν / 2)))
      (fun t ht ↦ hjac t ht) measurableSet_Ioi
  have hK_eq : 2 * (B ^ 2 / A ^ 2) ^ (ν / 4) * besselK (ν / 2) x = ∫ t in Ioi (0 : ℝ), g t := by
    have hpow : (B ^ 2 / A ^ 2) ^ (ν / 4) = (B / A) ^ (ν / 2) := by
      rw [← div_pow, ← rpow_natCast (B / A) 2, ← rpow_mul (div_nonneg hB.le hA.le)]
      congr 1; push_cast; ring
    rw [hpow, besselK_eq_basset_integral (ν / 2) hx,
      show 2 * (B / A) ^ (ν / 2) * (1 / 2 * ∫ u in Ioi (0 : ℝ),
        u ^ (ν / 2 - 1) * exp (-(x / 2) * (u + u⁻¹))) =
        (B / A) ^ (ν / 2) * ∫ u in Ioi (0 : ℝ), u ^ (ν / 2 - 1) * exp (-(x / 2) * (u + u⁻¹))
        by ring]
    conv_lhs =>
      rw [← himg_c, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t ht ↦ (hasDerivAt_div_sq c ht.ne').hasDerivWithinAt) (injOn_div_sq_Ioi hc),
        ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hjac t ht
  have hsplit : ∫ t in Ioi (0 : ℝ), g t =
      (∫ t in Ioo (0 : ℝ) 1, g t) + ∫ t in Ioi (1 : ℝ), g t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hpart1 : ∫ t in Ioo (0 : ℝ) 1, g t = incompleteBessel ν k r := by
    rw [incompleteBessel_of_ne_zero ν hk, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [g, A, B]; ring
  have himg_inv : (fun s : ℝ ↦ s⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨s, ⟨hs0, hs1⟩, h⟩ ↦ h ▸ (one_lt_inv₀ hs0).mpr hs1, fun ht ↦
      ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩⟩
  have hpart2 : ∫ t in Ioi (1 : ℝ), g t = incompleteBessel (-ν) r k := by
    rw [← himg_inv, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ (hasDerivAt_inv hs.1.ne').hasDerivWithinAt) (fun _ _ _ _ h ↦ inv_injective h),
      incompleteBessel_of_ne_zero (-ν) hr, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs.1))]
    dsimp [g, A, B]
    have hs_pow : (s ^ 2)⁻¹ * (s⁻¹) ^ (-ν - 1) = s ^ (-(-ν) - 1) := by
      rw [← rpow_natCast s 2, ← rpow_neg hs.1.le, inv_rpow hs.1.le, ← rpow_neg hs.1.le,
        ← rpow_add hs.1]; congr 1; push_cast; ring
    have hexp1 : exp (-Real.pi * ‖k‖ ^ 2 / (s⁻¹) ^ 2) = exp (-Real.pi * ‖k‖ ^ 2 * s ^ 2) := by
      congr 1; field_simp [hs.1.ne']
    have hexp2 : exp (-Real.pi * ‖r‖ ^ 2 * (s⁻¹) ^ 2) = exp (-Real.pi * ‖r‖ ^ 2 / s ^ 2) := by
      congr 1; field_simp [hs.1.ne']
    rw [hexp1, hexp2, show (s ^ 2)⁻¹ * (2 * (s⁻¹) ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 * s ^ 2) *
        exp (-Real.pi * ‖r‖ ^ 2 / s ^ 2)) =
      2 * ((s ^ 2)⁻¹ * (s⁻¹) ^ (-ν - 1)) * exp (-Real.pi * ‖r‖ ^ 2 / s ^ 2) *
        exp (-Real.pi * ‖k‖ ^ 2 * s ^ 2) by ring, hs_pow]; ring
  rw [hsqrt]; linarith [hK_eq, hsplit, hpart1, hpart2]

/-- **Gaussian–Macdonald upper bound**: for `ν : ℝ`, `k ≠ 0`, and `r ≠ 0`,
`incompleteBessel ν k r ≤ 2 * (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) *`
`exp (ν ^ 2 / (16 * π * √(‖k‖ ^ 2 * ‖r‖ ^ 2)) - 2 * π * √(‖k‖ ^ 2 * ‖r‖ ^ 2))`. -/
theorem incompleteBessel_le_exp_bound (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin m)} (hk : k ≠ 0) (hr : r ≠ 0) :
    incompleteBessel ν k r ≤
      2 * (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) *
        exp (ν ^ 2 / (16 * Real.pi * sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) -
          2 * Real.pi * sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)) := by
  have hk2 : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  set S : ℝ := sqrt (‖k‖ ^ 2 * ‖r‖ ^ 2)
  have hS : 0 < S := sqrt_pos.mpr (mul_pos hk2 hr2)
  set x : ℝ := 2 * Real.pi * S
  have hx : 0 < x := mul_pos (mul_pos zero_lt_two Real.pi_pos) hS
  have h1 : incompleteBessel ν k r ≤ 2 * (‖r‖ ^ 2 / ‖k‖ ^ 2) ^ (ν / 4) * besselK (ν / 2) x := by
    linarith [incompleteBessel_reflection ν hk hr, incompleteBessel_pos (-ν) hr k]
  have hrad : sqrt (2 * Real.pi / x) = (‖k‖ ^ 2) ^ (-1 / 4 : ℝ) * (‖r‖ ^ 2) ^ (-1 / 4 : ℝ) := by
    rw [show 2 * Real.pi / x = S⁻¹ by dsimp [x]; field_simp [Real.pi_pos.ne', hS.ne'],
      sqrt_eq_rpow, inv_rpow hS.le, ← rpow_neg hS.le]
    dsimp [S]; rw [sqrt_eq_rpow, ← rpow_mul (mul_nonneg hk2.le hr2.le), mul_rpow hk2.le hr2.le]
    norm_num
  have hexp_eq : -x + (ν / 2) ^ 2 / (2 * x) = ν ^ 2 / (16 * Real.pi * S) - 2 * Real.pi * S := by
    dsimp [x]; field_simp [Real.pi_pos.ne', hS.ne']; ring
  have hpref : 2 * (‖r‖ ^ 2 / ‖k‖ ^ 2) ^ (ν / 4) *
        ((‖k‖ ^ 2) ^ (-1 / 4 : ℝ) * (‖r‖ ^ 2) ^ (-1 / 4 : ℝ)) =
      2 * (‖k‖ ^ 2) ^ (-(ν + 1) / 4) * (‖r‖ ^ 2) ^ ((ν - 1) / 4) := by
    rw [div_rpow hr2.le hk2.le, div_eq_mul_inv, ← rpow_neg hk2.le]
    calc 2 * ((‖r‖ ^ 2) ^ (ν / 4) * (‖k‖ ^ 2) ^ (-(ν / 4))) *
          ((‖k‖ ^ 2) ^ (-1 / 4 : ℝ) * (‖r‖ ^ 2) ^ (-1 / 4 : ℝ))
        = 2 * ((‖k‖ ^ 2) ^ (-(ν / 4)) * (‖k‖ ^ 2) ^ (-1 / 4 : ℝ)) *
            ((‖r‖ ^ 2) ^ (ν / 4) * (‖r‖ ^ 2) ^ (-1 / 4 : ℝ)) := by ring
      _ = _ := by rw [← rpow_add hk2, ← rpow_add hr2]; congr 2 <;> ring_nf
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (besselK_le_sqrt_two_mul_pi_div_mul_exp (ν / 2) hx) (by positivity)).trans_eq
    (by rw [hrad, hexp_eq, ← mul_assoc, hpref]))

/-- **Harris power-series expansion**: for `k ≠ 0`,
`incompleteBessel ν k r = ∑_{j=0}^∞ ((-π * ‖r‖ ^ 2) ^ j / j!) * upperCrandall (ν - 2 * j) k`. -/
theorem hasSum_incompleteBessel_series (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hk : k ≠ 0) (r : EuclideanSpace ℝ (Fin m)) :
    HasSum
      (fun j : ℕ ↦
        (-Real.pi * ‖r‖ ^ 2) ^ j / (j.factorial : ℝ) * upperCrandall (ν - 2 * (j : ℝ)) k)
      (incompleteBessel ν k r) := by
  have hpa : 0 < Real.pi * ‖k‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hk))
  let F : ℕ → ℝ → ℝ := fun j t ↦ (-Real.pi * ‖r‖ ^ 2) ^ j / (j.factorial : ℝ) *
    (2 * (t ^ (-(ν - 2 * (j : ℝ)) - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2)))
  let bound : ℕ → ℝ → ℝ := fun j t ↦ (Real.pi * ‖r‖ ^ 2) ^ j / (j.factorial : ℝ) *
    (2 * (t ^ (-ν - 1) * exp (-(Real.pi * ‖k‖ ^ 2) / t ^ 2)))
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := F) (f := fun t : ℝ ↦
      2 * (t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) * exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)))
    bound
    (fun j ↦ by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
      exact ContinuousAt.continuousWithinAt (continuousAt_const.mul (continuousAt_const.mul
        ((continuousAt_rpow_const t _ (Or.inl ht.1.ne')).mul (continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht.1.ne')))))))
    (fun j ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sq_nonneg ‖r‖), abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)),
        abs_of_pos (by positivity), neg_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        (exp_nonneg _)) zero_le_two) (by positivity))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      exact (summable_pow_div_factorial (Real.pi * ‖r‖ ^ 2)).mul_right _)
    (by
      have hbase := (integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν hpa).const_mul 2
      refine IntegrableOn.congr_fun (hbase.const_mul (exp (Real.pi * ‖r‖ ^ 2)))
        (fun t _ ↦ ?_) measurableSet_Ioo
      dsimp only [bound]
      rw [tsum_mul_right, exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div])
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hexp : HasSum (fun j : ℕ ↦ (-Real.pi * ‖r‖ ^ 2 * t ^ 2) ^ j / (j.factorial : ℝ))
          (exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)) := by
        rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (NormedSpace.expSeries_div_summable (𝔸 := ℝ) _).hasSum
      rw [show 2 * (t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2) *
          exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2)) =
        2 * (t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2)) *
          exp (-Real.pi * ‖r‖ ^ 2 * t ^ 2) by ring]
      refine (hexp.mul_left (2 * (t ^ (-ν - 1) * exp (-Real.pi * ‖k‖ ^ 2 / t ^ 2)))).congr_fun
        fun j ↦ ?_
      dsimp only [F]
      have hpow : t ^ (-ν - 1) * (t ^ 2) ^ j = t ^ (-(ν - 2 * (j : ℝ)) - 1) := by
        rw [← pow_mul, ← rpow_natCast, ← rpow_add ht.1]; congr 1; push_cast; ring
      rw [mul_pow, ← hpow]; ring)
  have hterm : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1, F j t =
      (-Real.pi * ‖r‖ ^ 2) ^ j / (j.factorial : ℝ) * upperCrandall (ν - 2 * (j : ℝ)) k := fun j ↦ by
    dsimp only [F]; rw [integral_const_mul, integral_const_mul, upperCrandall_of_ne_zero _ hk]
  simp_rw [hterm] at hsum
  rwa [integral_const_mul, ← incompleteBessel_of_ne_zero ν hk] at hsum

/-- `tsum` form of the Harris power-series expansion for `k ≠ 0`. -/
theorem incompleteBessel_eq_tsum (ν : ℝ) {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0)
    (r : EuclideanSpace ℝ (Fin m)) :
    incompleteBessel ν k r =
      ∑' j : ℕ, (-Real.pi * ‖r‖ ^ 2) ^ j / (j.factorial : ℝ) * upperCrandall (ν - 2 * (j : ℝ)) k :=
  (hasSum_incompleteBessel_series ν hk r).tsum_eq.symm

end Real

end
