module

public import PaperLib.Analysis.SpecialFunctions.MainardiWright
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Mellin Moments and Mittag-Leffler Laplace Transform of Mainardi's M-Wright Function

Develops the improper integrability on $(0, \infty)$,
unit total mass $\int_0^\infty M_\beta(z)\,dz = 1$,
fractional and integer Mellin moments
$\int_0^\infty z^r M_\beta(z)\,dz = \Gamma(r + 1) / \Gamma(\beta r + 1)$ for $r > 0$,
and half-line Laplace transform $\int_0^\infty e^{-s z} M_\beta(z)\,dz = E_\beta(-s)$
for $s \ge 0$ of Mainardi's $M$-Wright function `Real.mWright`.

## Main declarations

* `Real.integrableOn_rpow_mul_mWright_Ioi`, `Real.integrableOn_mWright_Ioi`:
  improper integrability of $z^r M_\beta(z)$ ($r > -1$) and $M_\beta(z)$ on $(0, \infty)$ for
  $0 < \beta < 1$.
* `Real.integral_mWright_Ioi`: unit total mass $\int_0^\infty M_\beta(z)\,dz = 1$.
* `Real.integral_rpow_mul_mWright_Ioi`, `Real.integral_pow_mul_mWright_Ioi`:
  fractional and integer Mellin moment formulas.
* `Real.laplace_mWright_eq_mittagLefflerOne`: half-line Laplace transform
  $\int_0^\infty e^{-s z} M_\beta(z)\,dz = E_\beta(-s)$ for $s \ge 0$.
* `Real.integral_mWright_half_Ioi`, `Real.integral_id_mul_mWright_half_Ioi`:
  concrete non-vacuity evaluations at $\beta = 1/2$.

## References

* Markus Kreer, *An elementary proof for dynamical scaling for certain fractional
  non-homogeneous Poisson processes*, arXiv:2103.07381 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Nat Topology Real

namespace Real

/-! ### Change-of-Variables Helper and Mellin Integrability -/

private lemma integral_comp_rpow_neg_inv_Ioi {β : ℝ} (hβ0 : 0 < β) {g : ℝ → ℝ} :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal ((β * z ^ (1 + 1 / β))⁻¹ * g (z ^ (-1 / β))) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s) := by
  let invPow : ℝ → ℝ := fun z ↦ z ^ (-1 / β)
  let invPow' : ℝ → ℝ := fun z ↦ (-1 / β) * z ^ (-1 / β - 1)
  have hinv_inj : InjOn invPow (Ioi 0) := by
    intro a ha b hb hab
    have h1 : (a ^ (-1 / β)) ^ (-β) = (b ^ (-1 / β)) ^ (-β) := congrArg (· ^ (-β)) hab
    rw [← Real.rpow_mul ha.out.le, ← Real.rpow_mul hb.out.le,
      show -1 / β * -β = 1 by field_simp [hβ0.ne'], Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hinv_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt invPow (invPow' z) (Ioi 0) z := by
    intro z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl hz.out.ne')).hasDerivWithinAt
  have hinv_im : invPow '' Ioi (0 : ℝ) = Ioi 0 := by
    ext s
    refine ⟨?_, fun hs ↦ ⟨s ^ (-β), Real.rpow_pos_of_pos hs _, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact Real.rpow_pos_of_pos hz _
    · dsimp [invPow]
      rw [← Real.rpow_mul hs.out.le, show -β * (-1 / β) = 1 by field_simp [hβ0.ne'],
        Real.rpow_one]
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hinv_deriv hinv_inj (fun s ↦ ENNReal.ofReal (g s))
  rw [hinv_im] at hchg
  rw [hchg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  have habs : |invPow' z| = (β * z ^ (1 + 1 / β))⁻¹ := by
    dsimp [invPow']
    rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hβ0,
      abs_of_pos (Real.rpow_pos_of_pos hz _), one_div, mul_inv,
      ← Real.rpow_neg hz.out.le]
    congr 2; ring
  have hden_nn : 0 ≤ (β * z ^ (1 + 1 / β))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg hβ0.le (Real.rpow_nonneg hz.out.le _))
  rw [habs, ENNReal.ofReal_mul hden_nn]

/-- Fractional Mellin integrability of `z ^ r * mWright β z` on `(0, ∞)` for `0 < β < 1` and
`r > -1`. -/
theorem integrableOn_rpow_mul_mWright_Ioi {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : -1 < r) :
    IntegrableOn (fun z : ℝ ↦ z ^ r * mWright β z) (Ioi 0) := by
  have hmeas : Measurable (fun z : ℝ ↦ z ^ r * mWright β z) :=
    (measurable_id.pow_const r).mul (continuous_mWright hβ0 hβ1).measurable
  have hnonneg : ∀ {r' : ℝ}, 0 ≤ r' → IntegrableOn (fun z : ℝ ↦ z ^ r' * mWright β z) (Ioi 0) := by
    intro r' hr'
    have hmeas' : Measurable (fun z : ℝ ↦ z ^ r' * mWright β z) :=
      (measurable_id.pow_const r').mul (continuous_mWright hβ0 hβ1).measurable
    refine ⟨hmeas'.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : EqOn (fun z : ℝ ↦ ‖z ^ r' * mWright β z‖ₑ)
        (fun z : ℝ ↦ ENNReal.ofReal ((β * z ^ (1 + 1 / β))⁻¹ *
          ((z ^ (-1 / β)) ^ (-(β * r')) *
            ProbabilityTheory.stableSubDensity (2 * β) 1 (z ^ (-1 / β))))) (Ioi 0) := by
      intro z hz
      dsimp only
      have hnn : 0 ≤ z ^ r' * mWright β z :=
        mul_nonneg (Real.rpow_nonneg hz.out.le _) (mWright_nonneg hβ0 hβ1 hz.out.le)
      rw [Real.eNorm_eq_ofReal hnn, mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hz]
      congr 1
      have hzr : (z ^ (-1 / β)) ^ (-(β * r')) = z ^ r' := by
        rw [← Real.rpow_mul hz.out.le, show -1 / β * -(β * r') = r' by field_simp [hβ0.ne']]
      rw [hzr]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi heq,
      integral_comp_rpow_neg_inv_Ioi hβ0
        (g := fun s ↦ s ^ (-(β * r')) * ProbabilityTheory.stableSubDensity (2 * β) 1 s)]
    rcases hr'.eq_or_lt with rfl | hr_pos
    · simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul]
      have hint := ProbabilityTheory.integrableOn_stableSubDensity (2 * β) 1
      have hfin := hint.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      have heq_s : EqOn
          (fun s : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.stableSubDensity (2 * β) 1 s))
          (fun s : ℝ ↦ ‖ProbabilityTheory.stableSubDensity (2 * β) 1 s‖ₑ) (Ioi 0) := by
        intro s _
        dsimp only
        rw [Real.eNorm_eq_ofReal (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s)]
      rwa [setLIntegral_congr_fun measurableSet_Ioi heq_s]
    · have hbr_pos : 0 < β * r' := by positivity
      have hint := ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity
        (by linarith : 0 < 2 * β) (by linarith : 2 * β < 2) zero_lt_one hbr_pos
      have hfin := hint.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      have heq_s : EqOn
          (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(β * r')) *
            ProbabilityTheory.stableSubDensity (2 * β) 1 s))
          (fun s : ℝ ↦ ‖s ^ (-(β * r')) *
            ProbabilityTheory.stableSubDensity (2 * β) 1 s‖ₑ) (Ioi 0) := by
        intro s hs
        dsimp only
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hs.out.le _)
          (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s))]
      rwa [setLIntegral_congr_fun measurableSet_Ioi heq_s]
  rcases le_or_gt 0 r with hr_ge | hr_lt
  · exact hnonneg hr_ge
  · have h0 : IntegrableOn (mWright β) (Ioi 0) := by
      simpa using hnonneg le_rfl
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuous_mWright hβ0 hβ1).continuousOn
      have hr_int : IntegrableOn (fun z : ℝ ↦ z ^ r) (Ioc 0 1) := by
        have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
        exact hi
      refine (hr_int.const_mul (max C 0)).mono'
        (hmeas.aestronglyMeasurable.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
      have hzm : 0 ≤ mWright β z := mWright_nonneg hβ0 hβ1 hz.1.le
      have hmC : mWright β z ≤ max C 0 := by
        have h1 := hC z ⟨hz.1.le, hz.2⟩
        rw [Real.norm_of_nonneg hzm] at h1
        exact le_trans h1 (le_max_left _ _)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hz.1.le _) hzm), mul_comm]
      exact mul_le_mul_of_nonneg_right hmC (Real.rpow_nonneg hz.1.le _)
    · refine (h0.mono_set (Ioi_subset_Ioi zero_le_one)).mono'
        (hmeas.aestronglyMeasurable.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_)
      have hz_pos : 0 < z := lt_trans zero_lt_one hz
      have hzm : 0 ≤ mWright β z := mWright_nonneg hβ0 hβ1 hz_pos.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hz_pos.le _) hzm)]
      exact mul_le_of_le_one_left hzm
        (Real.rpow_le_one_of_one_le_of_nonpos hz.out.le hr_lt.le)

/-- Improper integrability of `Real.mWright β` on `(0, ∞)` for `0 < β < 1`. -/
theorem integrableOn_mWright_Ioi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (mWright β) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_mWright_Ioi hβ0 hβ1 (r := 0) (by norm_num)

/-! ### Unit Total Mass and Mellin Moment Formulas -/

/-- Unit total mass $\int_0^\infty M_\beta(z)\,dz = 1$ for $0 < \beta < 1$. -/
theorem integral_mWright_Ioi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ z in Ioi (0 : ℝ), mWright β z = 1 := by
  have hint := integrableOn_mWright_Ioi hβ0 hβ1
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ mWright_nonneg hβ0 hβ1 hz.out.le)
    hint.aestronglyMeasurable]
  have heq : EqOn (fun z : ℝ ↦ ENNReal.ofReal (mWright β z))
      (fun z : ℝ ↦ ENNReal.ofReal ((β * z ^ (1 + 1 / β))⁻¹ *
        ProbabilityTheory.stableSubDensity (2 * β) 1 (z ^ (-1 / β)))) (Ioi 0) := by
    intro z hz
    dsimp only
    rw [mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hz]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    integral_comp_rpow_neg_inv_Ioi hβ0 (g := ProbabilityTheory.stableSubDensity (2 * β) 1)]
  have hint_sd := ProbabilityTheory.integrableOn_stableSubDensity (2 * β) 1
  rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s)
      hint_sd.aestronglyMeasurable,
    ProbabilityTheory.setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) zero_lt_one]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_aux {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (a - 1) * Real.exp (-w)) (Ioi 0) := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := a - 1) (by linarith) one_pos
  have hind : Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
      (fun w : ℝ ↦ w ^ (a - 1) * Real.exp (-w)) (t * r)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hr.ne'
  have h1 : IntegrableOn (fun t : ℝ ↦ (t * r) ^ (a - 1) * Real.exp (-(t * r))) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hind.congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [ht, mul_pos ht hr]
    · have htr : ¬ 0 < t * r := fun h ↦ ht ((mul_pos_iff_of_pos_right hr).mp h)
      simp [ht, htr]
  refine IntegrableOn.congr_fun (h1.const_mul (r ^ (a - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow ht.le hr.le]
  have hra : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hcomm : -(r * t) = -(t * r) := by ring
  rw [hcomm]; field_simp [hra]

private lemma lintegral_rpow_neg_mul_stableSubDensity_eq {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-q) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 s) =
      ENNReal.ofReal (Real.Gamma (q / β) / (β * Real.Gamma q)) := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  have h2b : 2 * β / 2 = β := by ring
  have hΓq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hrpow_id : ∀ s : ℝ, 0 < s →
      s ^ (-q) = (Real.Gamma q)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-(u * s)) := by
    intro s hs
    have hΓ := Real.Gamma_eq_integral hq
    have hchg := MeasureTheory.integral_comp_mul_right_Ioi
      (fun w : ℝ ↦ w ^ (q - 1) * Real.exp (-w)) 0 hs
    simp only [zero_mul, smul_eq_mul] at hchg
    have hpull : ∫ u in Ioi (0 : ℝ), (u * s) ^ (q - 1) * Real.exp (-(u * s)) =
        s ^ (q - 1) * ∫ u in Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-(u * s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.mul_rpow hu.le hs.le]; ring
    rw [hpull] at hchg
    have hΓ' : ∫ w in Ioi (0 : ℝ), w ^ (q - 1) * Real.exp (-w) = Real.Gamma q := by
      rw [hΓ]; refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
    rw [hΓ'] at hchg
    have hs_pow : s ^ (-q) = s⁻¹ * (s ^ (q - 1))⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
    have hsq : s ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hval : ∫ u in Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-(u * s)) =
        (s ^ (q - 1))⁻¹ * (s⁻¹ * Real.Gamma q) := by
      rw [← hchg, inv_mul_cancel_left₀ hsq]
    rw [hs_pow, hval]; field_simp [hΓq.ne', hs.ne', hsq]
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 ^ (q - 1) * Real.exp (-(p.2 * p.1)) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 p.1)) := by
    refine Measurable.ennreal_ofReal ?_
    exact ((measurable_snd.pow_const (q - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      ((ProbabilityTheory.measurable_stableSubDensity (2 * β) 1).comp measurable_fst)
  have hmeas_inner : Measurable (fun s : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(u * s)) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 s)) :=
    hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hswap : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-q) *
        ProbabilityTheory.stableSubDensity (2 * β) 1 s) =
      ENNReal.ofReal (Real.Gamma q)⁻¹ *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1) * Real.exp (-u ^ β)) := by
    have hstep1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-q) *
          ProbabilityTheory.stableSubDensity (2 * β) 1 s) =
        ENNReal.ofReal (Real.Gamma q)⁻¹ *
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(u * s)) *
              ProbabilityTheory.stableSubDensity (2 * β) 1 s) := by
      rw [← lintegral_const_mul _ hmeas_inner]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hrpow_id s hs]
      have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-(u * s))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi_aux hq hs).congr_fun
          (fun u _ ↦ by dsimp only; rw [mul_comm u s]) measurableSet_Ioi
      have hmul_int := hint_u.mul_const (ProbabilityTheory.stableSubDensity (2 * β) 1 s)
      rw [mul_assoc, ← integral_mul_const,
        ENNReal.ofReal_mul (inv_nonneg.mpr hΓq.le),
        ofReal_integral_eq_lintegral_ofReal hmul_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
              (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s))]
    rw [hstep1, lintegral_lintegral_swap hmeas2.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_s : Measurable (fun s : ℝ ↦
        Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * β) 1 s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (ProbabilityTheory.measurable_stableSubDensity (2 * β) 1)
    have hint_s : IntegrableOn (fun s : ℝ ↦
        Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity (2 * β) 1 s) (Ioi 0) := by
      refine (ProbabilityTheory.integrableOn_stableSubDensity (2 * β) 1).mono'
        hm_s.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hs.le]))
    have hmul : ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(u * s)) *
            ProbabilityTheory.stableSubDensity (2 * β) 1 s) =
        ENNReal.ofReal (u ^ (q - 1)) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(u * s)) *
            ProbabilityTheory.stableSubDensity (2 * β) 1 s) := by
      rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    have hlap := ProbabilityTheory.laplace_stableSubDensity hα0 hα2 zero_lt_one hu.le
    rw [h2b, one_mul] at hlap
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stableSubDensity_nonneg (2 * β) 1 s)),
      hlap, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  rw [hswap]
  have hsub : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1) * Real.exp (-u ^ β)) =
      ENNReal.ofReal (β⁻¹ * Real.Gamma (q / β)) := by
    let ψ : ℝ → ℝ := fun u ↦ u ^ β
    let ψ' : ℝ → ℝ := fun u ↦ β * u ^ (β - 1)
    have hψ_inj : InjOn ψ (Ioi 0) := by
      intro a ha b hb hab
      have h1 : (a ^ β) ^ (1 / β) = (b ^ β) ^ (1 / β) := congrArg (· ^ (1 / β)) hab
      rw [← Real.rpow_mul ha.out.le, ← Real.rpow_mul hb.out.le,
        mul_one_div_cancel hβ0.ne', Real.rpow_one, Real.rpow_one] at h1
      exact h1
    have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u := by
      intro u hu
      exact (Real.hasDerivAt_rpow_const (Or.inl hu.out.ne')).hasDerivWithinAt
    have hψ_im : ψ '' Ioi (0 : ℝ) = Ioi 0 := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨y ^ (1 / β), Real.rpow_pos_of_pos hy _, ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩; exact Real.rpow_pos_of_pos hu _
      · dsimp [ψ]; rw [← Real.rpow_mul hy.out.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
    have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      measurableSet_Ioi hψ_deriv hψ_inj
      (fun y : ℝ ↦ ENNReal.ofReal (β⁻¹ * (Real.exp (-y) * y ^ (q / β - 1))))
    rw [hψ_im] at hchg
    have heq_u : EqOn (fun u : ℝ ↦ ENNReal.ofReal (u ^ (q - 1) * Real.exp (-u ^ β)))
        (fun u : ℝ ↦ ENNReal.ofReal |ψ' u| *
          ENNReal.ofReal (β⁻¹ * (Real.exp (-ψ u) * ψ u ^ (q / β - 1))))
        (Ioi 0) := by
      intro u hu
      dsimp only
      have habs : |ψ' u| = β * u ^ (β - 1) := by
        dsimp [ψ']; rw [abs_mul, abs_of_pos hβ0, abs_of_pos (Real.rpow_pos_of_pos hu _)]
      rw [habs, ← ENNReal.ofReal_mul (mul_nonneg hβ0.le (Real.rpow_nonneg hu.out.le _))]
      congr 1
      dsimp [ψ]
      rw [← Real.rpow_mul hu.out.le,
        show β * (q / β - 1) = q - β by field_simp [hβ0.ne'],
        ← mul_assoc (β * u ^ (β - 1)) β⁻¹, mul_comm β (u ^ (β - 1)),
        mul_assoc (u ^ (β - 1)) β β⁻¹, mul_inv_cancel₀ hβ0.ne', mul_one,
        mul_comm (Real.exp (-u ^ β)), ← mul_assoc (u ^ (β - 1)), ← Real.rpow_add hu]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi heq_u, ← hchg]
    have hqb : 0 < q / β := div_pos hq hβ0
    have hint_y : IntegrableOn (fun y : ℝ ↦ β⁻¹ * (Real.exp (-y) * y ^ (q / β - 1))) (Ioi 0) :=
      (GammaIntegral_convergent hqb).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
          mul_nonneg (inv_nonneg.mpr hβ0.le)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))),
      integral_const_mul, ← Real.Gamma_eq_integral hqb]
  rw [hsub, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓq.le)]
  congr 1; field_simp [hβ0.ne', hΓq.ne']

/-- Mellin moment formula
$\int_0^\infty z^r M_\beta(z)\,dz = \frac{\Gamma(r + 1)}{\Gamma(\beta r + 1)}$
for $0 < \beta < 1$ and $r > 0$. -/
theorem integral_rpow_mul_mWright_Ioi {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    ∫ z in Ioi (0 : ℝ), z ^ r * mWright β z =
      Real.Gamma (r + 1) / Real.Gamma (β * r + 1) := by
  have hint := integrableOn_rpow_mul_mWright_Ioi hβ0 hβ1 (by linarith : -1 < r)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      mul_nonneg (Real.rpow_nonneg hz.out.le _) (mWright_nonneg hβ0 hβ1 hz.out.le))
    hint.aestronglyMeasurable]
  have heq : EqOn (fun z : ℝ ↦ ENNReal.ofReal (z ^ r * mWright β z))
      (fun z : ℝ ↦ ENNReal.ofReal ((β * z ^ (1 + 1 / β))⁻¹ *
        ((z ^ (-1 / β)) ^ (-(β * r)) *
          ProbabilityTheory.stableSubDensity (2 * β) 1 (z ^ (-1 / β))))) (Ioi 0) := by
    intro z hz
    dsimp only
    rw [mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hz]
    congr 1
    have hzr : (z ^ (-1 / β)) ^ (-(β * r)) = z ^ r := by
      rw [← Real.rpow_mul hz.out.le, show -1 / β * -(β * r) = r by field_simp [hβ0.ne']]
    rw [hzr]; ring
  have hbr_pos : 0 < β * r := by positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    integral_comp_rpow_neg_inv_Ioi hβ0
      (g := fun s ↦ s ^ (-(β * r)) * ProbabilityTheory.stableSubDensity (2 * β) 1 s),
    lintegral_rpow_neg_mul_stableSubDensity_eq hβ0 hβ1 hbr_pos,
    ENNReal.toReal_ofReal (by positivity),
    show β * r / β = r by field_simp [hβ0.ne'],
    Real.Gamma_add_one hr.ne', Real.Gamma_add_one hbr_pos.ne']
  field_simp [hβ0.ne', hr.ne']

/-- Integer power moments
$\int_0^\infty z^n M_\beta(z)\,dz = \frac{n!}{\Gamma(\beta n + 1)}$
for $0 < \beta < 1$ and $n \in \mathbb{N}$. -/
theorem integral_pow_mul_mWright_Ioi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∫ z in Ioi (0 : ℝ), z ^ n * mWright β z =
      (n ! : ℝ) / Real.Gamma (β * (n : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [integral_mWright_Ioi hβ0 hβ1]
  · have h1 := integral_rpow_mul_mWright_Ioi hβ0 hβ1 (r := (n : ℝ)) (by positivity)
    have hG : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
    rw [hG] at h1
    refine Eq.trans ?_ h1
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [Real.rpow_natCast]

/-! ### Half-Line Laplace Transform -/

/-- Half-line Laplace transform
$\int_0^\infty e^{-s z} M_\beta(z)\,dz = E_\beta(-s)$
for $0 < \beta < 1$ and $s \ge 0$. -/
theorem laplace_mWright_eq_mittagLefflerOne {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 ≤ s) :
    ∫ z in Ioi (0 : ℝ), Real.exp (-(s * z)) * mWright β z =
      Real.mittagLefflerOne β (-s) := by
  let term : ℕ → ℝ → ℝ := fun n z ↦ ((-s) ^ n / (n ! : ℝ)) * (z ^ n * mWright β z)
  have hterm_int : ∀ n : ℕ, IntegrableOn (term n) (Ioi 0) := fun n ↦
    ((integrableOn_rpow_mul_mWright_Ioi hβ0 hβ1 (r := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
      (fun z _ ↦ by rw [Real.rpow_natCast]) measurableSet_Ioi).const_mul _
  have hnorm_eq : ∀ n : ℕ, (∫ z in Ioi (0 : ℝ), ‖term n z‖) =
      s ^ n / Real.Gamma (β * (n : ℝ) + 1) := by
    intro n
    have heq : EqOn (fun z : ℝ ↦ ‖term n z‖)
        (fun z : ℝ ↦ (s ^ n / (n ! : ℝ)) * (z ^ n * mWright β z)) (Ioi 0) := by
      intro z hz
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hs,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        abs_of_nonneg (mul_nonneg (pow_nonneg hz.out.le n) (mWright_nonneg hβ0 hβ1 hz.out.le))]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_pow_mul_mWright_Ioi hβ0 hβ1 n]
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have hterm_sum : Summable fun n : ℕ ↦ ∫ z in Ioi (0 : ℝ), ‖term n z‖ := by
    simp_rw [hnorm_eq]
    have hs_c := Complex.summable_pow_div_norm_Gamma (α := (β : ℂ)) (by simp [hβ0]) (1 : ℂ) hs
    refine hs_c.congr fun n ↦ ?_
    have hG : Complex.Gamma ((β : ℂ) * (n : ℂ) + 1) =
        ((Real.Gamma (β * (n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    rw [hG, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ z in Ioi (0 : ℝ), ‖term n z‖ₑ) ≠ ⊤ := by
    have hfin : (∑' n : ℕ, ∫⁻ z in Ioi (0 : ℝ), ‖term n z‖ₑ) =
        ENNReal.ofReal (∑' n : ℕ, ∫ z in Ioi (0 : ℝ), ‖term n z‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_sum]
      congr 1; ext n
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)]
    rw [hfin]
    exact ENNReal.ofReal_ne_top
  have hpoint : EqOn (fun z : ℝ ↦ Real.exp (-(s * z)) * mWright β z)
      (fun z : ℝ ↦ ∑' n : ℕ, term n z) (Ioi 0) := by
    intro z _
    dsimp only
    have hsum_c : Summable fun n : ℕ ↦ (((-s) * z : ℝ) : ℂ) ^ n / (n ! : ℂ) := by
      refine (NormedSpace.expSeries_summable (𝕂 := ℂ) (((-s) * z : ℝ) : ℂ)).congr fun n ↦ ?_
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div]
    have hsum_r : Summable fun n : ℕ ↦ ((-s) * z) ^ n / (n ! : ℝ) := by
      have hre := Complex.reCLM.summable hsum_c
      refine hre.congr fun n ↦ ?_
      have h1 : ((((-s) * z : ℝ) : ℂ) ^ n / (n ! : ℂ)) =
          (((((-s) * z) ^ n / (n ! : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
      rw [h1, Complex.reCLM_apply, Complex.ofReal_re]
    have hexp_r : Real.exp ((-s) * z) = ∑' n : ℕ, ((-s) * z) ^ n / (n ! : ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ),
        Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [smul_eq_mul, inv_mul_eq_div]
      push_cast; rfl
    rw [show -(s * z) = (-s) * z by ring, hexp_r, ← hsum_r.tsum_mul_right]
    congr 1; ext n
    dsimp only [term]
    rw [mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_tsum (fun n ↦ (hterm_int n).aestronglyMeasurable) htsum_ne_top]
  have hval : ∀ n : ℕ, (∫ z in Ioi (0 : ℝ), term n z) =
      (-s) ^ n / Real.Gamma (β * (n : ℝ) + 1) := by
    intro n
    dsimp only [term]
    rw [integral_const_mul, integral_pow_mul_mWright_Ioi hβ0 hβ1 n]
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  rw [Real.mittagLefflerOne_def, Real.mittagLeffler_def, Complex.mittagLeffler_def]
  simp_rw [hval]
  have hsum_c : Summable fun n : ℕ ↦
      ((-s : ℝ) : ℂ) ^ n / Complex.Gamma ((β : ℂ) * (n : ℂ) + ↑(1 : ℝ)) := by
    refine Summable.of_norm ?_
    have hs_c := Complex.summable_pow_div_norm_Gamma (α := (β : ℂ)) (by simp [hβ0]) (1 : ℂ) hs
    refine hs_c.congr fun n ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs,
      Complex.ofReal_one]
  rw [Complex.re_tsum hsum_c]
  congr 1; ext n
  have hG : Complex.Gamma ((β : ℂ) * (n : ℂ) + 1) =
      ((Real.Gamma (β * (n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hpow_c : (((-s : ℝ) : ℂ) ^ n) = ((((-s) ^ n : ℝ) : ℂ)) := by push_cast; rfl
  rw [Complex.ofReal_one, hG, hpow_c, ← Complex.ofReal_div, Complex.ofReal_re]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness at $\beta = 1/2$: total mass $\int_0^\infty M_{1/2}(z)\,dz = 1$. -/
theorem integral_mWright_half_Ioi :
    ∫ z in Ioi (0 : ℝ), mWright (1 / 2) z = 1 :=
  integral_mWright_Ioi (by norm_num) (by norm_num)

/-- Non-vacuity witness at $\beta = 1/2$: first moment
$\int_0^\infty z M_{1/2}(z)\,dz = 1 / \Gamma(3/2)$. -/
theorem integral_id_mul_mWright_half_Ioi :
    ∫ z in Ioi (0 : ℝ), z * mWright (1 / 2) z = 1 / Real.Gamma (3 / 2) := by
  have h1 := integral_pow_mul_mWright_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) 1
  simpa [show (2⁻¹ : ℝ) + 1 = 3 / 2 by norm_num] using h1

end Real
