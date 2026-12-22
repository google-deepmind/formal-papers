module

public import PaperLib.Probability.Distributions.CorrelatedGamma
public import TauCeti.Probability.Distributions.Nakagami.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Multivariate Correlated Nakagami-m Distribution

Beaulieu--Hemachandra (2011) generalized-correlation multivariate Nakagami-m law constructed as
the coordinatewise square root of `ProbabilityTheory.bealieuGammaMeasure`, with joint Lebesgue
density, integral representation via `Complex.hypergeometric0F1`, coordinate Nakagami-m marginals,
squaring recovery, and independent-coordinate specialization at `lam = 0`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, Su Pan, *Inverse Moment Matching Based
  Analysis of Cooperative HARQ-IR over Time-Correlated Nakagami Fading Channels*,
  arXiv:2209.10946 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators Matrix Topology

namespace ProbabilityTheory

/-! ### Section 1: Correlated Multivariate Nakagami-m Density and Measure -/

/-- Joint probability density of the Beaulieu--Hemachandra correlated Nakagami-m law. -/
def bealieuNakagamiDensityReal {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  if 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) ∧ ∀ l, 0 < y l then
    (∏ l, 2 * y l) * bealieuGammaDensityReal m Ω lam (fun l ↦ y l ^ 2)
  else 0

/-- Unfolding formula for `bealieuNakagamiDensityReal`. -/
theorem bealieuNakagamiDensityReal_def {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) (y : Fin n → ℝ) :
    bealieuNakagamiDensityReal m Ω lam y =
      if 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) ∧ ∀ l, 0 < y l then
        (∏ l, 2 * y l) * bealieuGammaDensityReal m Ω lam (fun l ↦ y l ^ 2)
      else 0 := (rfl)

/-- On the valid domain and positive orthant, `bealieuNakagamiDensityReal` takes its
Jacobian-scaled Gamma density formula. -/
theorem bealieuNakagamiDensityReal_of_pos {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {y : Fin n → ℝ} (hy : ∀ l, 0 < y l) :
    bealieuNakagamiDensityReal m Ω lam y =
      (∏ l, 2 * y l) * bealieuGammaDensityReal m Ω lam (fun l ↦ y l ^ 2) := by
  rw [bealieuNakagamiDensityReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, hΩ, hlam, hy⟩ h]

/-- `bealieuNakagamiDensityReal` is everywhere nonnegative. -/
theorem bealieuNakagamiDensityReal_nonneg {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) (y : Fin n → ℝ) :
    0 ≤ bealieuNakagamiDensityReal m Ω lam y := by
  rw [bealieuNakagamiDensityReal_def]; split_ifs with h
  · exact mul_nonneg (Finset.prod_nonneg fun l _ ↦ by linarith [h.2.2.2 l])
      (bealieuGammaDensityReal_nonneg m Ω lam _)
  · exact le_rfl

/-- `bealieuNakagamiDensityReal m Ω lam` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_bealieuNakagamiDensityReal {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    Measurable (bealieuNakagamiDensityReal m Ω lam) := by
  change Measurable fun y ↦ bealieuNakagamiDensityReal m Ω lam y
  simp_rw [bealieuNakagamiDensityReal_def]
  by_cases hvalid : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · have hcond : MeasurableSet {y : Fin n → ℝ |
        0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) ∧ ∀ l, 0 < y l} := by
      rw [show {y : Fin n → ℝ | 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) ∧ ∀ l, 0 < y l} =
          ⋂ l : Fin n, {y : Fin n → ℝ | 0 < y l} by ext y; simp [hvalid]]
      exact MeasurableSet.iInter fun l ↦ measurableSet_lt measurable_const (measurable_pi_apply l)
    exact Measurable.ite hcond ((Finset.measurable_prod Finset.univ fun l _ ↦
        measurable_const.mul (measurable_pi_apply l)).mul
      ((measurable_bealieuGammaDensityReal m Ω lam).comp
        (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply l).pow_const 2))) measurable_const
  · convert measurable_const (a := (0 : ℝ)) using 2 with y
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hvalid

/-- **Explicit integral representation of `bealieuNakagamiDensityReal`** on the positive orthant. -/
theorem bealieuNakagamiDensityReal_eq_integral {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {y : Fin n → ℝ} (hy : ∀ l, 0 < y l) :
    bealieuNakagamiDensityReal m Ω lam y =
      ∫ t in Set.Ioi 0, gammaPDFReal m 1 t *
        ∏ l, (let a := Ω l * (1 - lam l ^ 2) / m
          2 * y l ^ (2 * m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-(y l ^ 2 / a)) *
            Real.exp (-(lam l ^ 2 * t / (1 - lam l ^ 2))) *
            (Complex.hypergeometric0F1 (m : ℂ)
              (((y l ^ 2 * lam l ^ 2 * t / (a * (1 - lam l ^ 2))) : ℝ) : ℂ)).re) := by
  rw [bealieuNakagamiDensityReal_of_pos hm hΩ hlam hy,
    bealieuGammaDensityReal_of_valid hm hΩ hlam _, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [← mul_assoc, mul_comm (∏ l, 2 * y l), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [bealieuGammaMixPDFReal_of_pos hm (hΩ l) (hlam l) (le_of_lt ht) (sq_nonneg (y l))]
  have hpow : 2 * y l * (y l ^ 2) ^ (m - 1) = 2 * y l ^ (2 * m - 1) := by
    rw [← Real.rpow_natCast (y l) 2, ← Real.rpow_mul (hy l).le,
      show 2 * y l * y l ^ ((2 : ℕ) * (m - 1)) = 2 * (y l ^ (1 : ℝ) * y l ^ ((2 : ℕ) * (m - 1)))
        by simp [mul_assoc], ← Real.rpow_add (hy l)]
    congr 2; push_cast; ring
  dsimp only; rw [← hpow]; ring

/-- The Beaulieu--Hemachandra correlated multivariate Nakagami-m law on `Fin n → ℝ`. -/
def bealieuNakagamiMeasure {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (bealieuGammaMeasure m Ω lam).map fun x l ↦ Real.sqrt (x l)

/-- Unfolding formula for `bealieuNakagamiMeasure`. -/
theorem bealieuNakagamiMeasure_def {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    bealieuNakagamiMeasure m Ω lam =
      (bealieuGammaMeasure m Ω lam).map fun x l ↦ Real.sqrt (x l) := (rfl)

private def nakagamiJacobianTerm (m Ω lam t y : ℝ) : ℝ :=
  if 0 < y then 2 * y * bealieuGammaMixPDFReal m Ω lam t (y ^ 2) else 0

private lemma measurable_uncurry_nakagamiJacobianTerm (m Ω lam : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ nakagamiJacobianTerm m Ω lam p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_const.mul measurable_snd).mul
      ((measurable_uncurry_bealieuGammaMixPDFReal m Ω lam).comp
        (measurable_fst.prodMk (measurable_snd.pow_const 2)))) measurable_const

private lemma measurable_nakagamiJacobianTerm (m Ω lam t : ℝ) :
    Measurable (nakagamiJacobianTerm m Ω lam t) :=
  (measurable_uncurry_nakagamiJacobianTerm m Ω lam).comp (measurable_const.prodMk measurable_id)

private lemma measurable_sqrt_pi (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ fun l ↦ Real.sqrt (x l)) :=
  measurable_pi_iff.mpr fun l ↦ Real.continuous_sqrt.measurable.comp (measurable_pi_apply l)

private lemma bealieuGammaMixMeasure_map_sqrt (m Ω lam t : ℝ) :
    (bealieuGammaMixMeasure m Ω lam t).map Real.sqrt =
      volume.withDensity fun y ↦ ENNReal.ofReal (nakagamiJacobianTerm m Ω lam t y) := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (bealieuGammaMixPDFReal m Ω lam t x)
  have hsq : ((volume.restrict (Ioi (0 : ℝ))).withDensity fun y ↦
      ENNReal.ofReal (2 * y) * f (y ^ 2)).map (fun y : ℝ ↦ y ^ 2) =
      bealieuGammaMixMeasure m Ω lam t := by
    rw [TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi f,
      ← restrict_withDensity measurableSet_Ioi, ← bealieuGammaMixMeasure_def,
      Measure.restrict_eq_self_of_ae_mem (ae_pos_bealieuGammaMixMeasure m Ω lam t)]
  have hsqrt : (bealieuGammaMixMeasure m Ω lam t).map Real.sqrt =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (2 * y) * f (y ^ 2) := by
    rw [← hsq]; refine Measure.map_sqrt_map_sq _ ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioi)] with y hy; exact le_of_lt hy
  rw [hsqrt, ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_); dsimp only [nakagamiJacobianTerm]
  by_cases hy : 0 < y
  · rw [Set.indicator_of_mem hy, ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
      ← ENNReal.ofReal_mul (by linarith)]
  · rw [Set.indicator_of_notMem hy, ite_eq_right_iff.mpr (fun h ↦ absurd h hy), ENNReal.ofReal_zero]

/-- **Joint Lebesgue density identification for `bealieuNakagamiMeasure`**. -/
theorem bealieuNakagamiMeasure_eq_withDensity {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    bealieuNakagamiMeasure m Ω lam =
      (volume : Measure (Fin n → ℝ)).withDensity
        fun y ↦ ENNReal.ofReal (bealieuNakagamiDensityReal m Ω lam y) := by
  by_cases hvalid : 0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)
  · obtain ⟨hm, hΩ, hlam⟩ := hvalid
    rw [bealieuNakagamiMeasure_def, bealieuGammaMeasure_eq_bind hm hΩ hlam,
      Measure.map_bind (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable
        (measurable_sqrt_pi n).aemeasurable]
    have hpi_map : ∀ t : ℝ, (Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t).map
        (fun x l ↦ Real.sqrt (x l)) =
        (volume : Measure (Fin n → ℝ)).withDensity
          (fun y ↦ ∏ l, ENNReal.ofReal (nakagamiJacobianTerm m (Ω l) (lam l) t (y l))) :=
      fun t ↦ by
        have _ (l : Fin n) :
            SigmaFinite ((bealieuGammaMixMeasure m (Ω l) (lam l) t).map Real.sqrt) := inferInstance
        rw [Measure.pi_map_pi fun _ ↦ Real.continuous_sqrt.measurable.aemeasurable]
        simp_rw [bealieuGammaMixMeasure_map_sqrt]
        have hpi := TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
          fun l ↦ (measurable_nakagamiJacobianTerm m (Ω l) (lam l) t).ennreal_ofReal
        rwa [← MeasureTheory.volume_pi] at hpi
    have hmeas_u : Measurable (Function.uncurry fun (t : ℝ) (y : Fin n → ℝ) ↦
        ∏ l, ENNReal.ofReal (nakagamiJacobianTerm m (Ω l) (lam l) t (y l))) :=
      Finset.measurable_prod Finset.univ fun l _ ↦
        ((measurable_uncurry_nakagamiJacobianTerm m (Ω l) (lam l)).comp
          (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))).ennreal_ofReal
    simp_rw [hpi_map]
    rw [Measure.bind_withDensity (gammaMeasure m 1) (volume : Measure (Fin n → ℝ))
      hmeas_u.aemeasurable]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    by_cases hy : ∀ l, 0 < y l
    · have hprod_y : ∀ t : ℝ, (∏ l, ENNReal.ofReal (nakagamiJacobianTerm m (Ω l) (lam l) t (y l))) =
          ENNReal.ofReal (∏ l, 2 * y l) *
            ENNReal.ofReal (∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (y l ^ 2)) := fun t ↦ by
        calc ∏ l, ENNReal.ofReal (nakagamiJacobianTerm m (Ω l) (lam l) t (y l))
            = ∏ l, ENNReal.ofReal (2 * y l * bealieuGammaMixPDFReal m (Ω l) (lam l) t (y l ^ 2)) :=
              Finset.prod_congr rfl fun l _ ↦ by
                simp only [nakagamiJacobianTerm, ite_eq_left_iff.mpr fun h ↦ absurd (hy l) h]
          _ = ENNReal.ofReal
                (∏ l, (2 * y l * bealieuGammaMixPDFReal m (Ω l) (lam l) t (y l ^ 2))) :=
              (ENNReal.ofReal_prod_of_nonneg fun l _ ↦ mul_nonneg (by linarith [hy l])
                (bealieuGammaMixPDFReal_nonneg _ _ _ _ _)).symm
          _ = ENNReal.ofReal (∏ l, 2 * y l) *
                ENNReal.ofReal (∏ l, bealieuGammaMixPDFReal m (Ω l) (lam l) t (y l ^ 2)) := by
              rw [Finset.prod_mul_distrib,
                ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦ by linarith [hy l])]
      simp_rw [hprod_y]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gammaMeasure_one_prod_mixPDF hm hΩ hlam (fun l ↦ y l ^ 2),
        bealieuNakagamiDensityReal_of_pos hm hΩ hlam hy,
        ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦ by linarith [hy l])]
    · obtain ⟨l₀, hl₀⟩ := not_forall.mp hy
      have hzero_t : ∀ t : ℝ,
          (∏ l, ENNReal.ofReal (nakagamiJacobianTerm m (Ω l) (lam l) t (y l))) = 0 := fun _ ↦
        Finset.prod_eq_zero (Finset.mem_univ l₀) (by
          simp only [nakagamiJacobianTerm, ite_eq_right_iff.mpr (fun h ↦ absurd h hl₀),
            ENNReal.ofReal_zero])
      simp_rw [hzero_t]
      rw [lintegral_zero, bealieuNakagamiDensityReal_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2.2 hy), ENNReal.ofReal_zero]
  · rw [bealieuNakagamiMeasure_def, bealieuGammaMeasure_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvalid), Measure.map_zero,
      show (fun y : Fin n → ℝ ↦ ENNReal.ofReal (bealieuNakagamiDensityReal m Ω lam y)) = 0 by
        ext y; rw [bealieuNakagamiDensityReal_def,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hvalid,
          ENNReal.ofReal_zero, Pi.zero_apply], withDensity_zero]

/-! ### Section 2: Probability Measure, Marginals, Squaring, and Witnesses -/

/-- On the valid domain, `bealieuNakagamiMeasure m Ω lam` is a probability measure. -/
theorem isProbabilityMeasure_bealieuNakagamiMeasure {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    IsProbabilityMeasure (bealieuNakagamiMeasure m Ω lam) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  rw [bealieuNakagamiMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sqrt_pi n).aemeasurable).mpr inferInstance

/-- `bealieuNakagamiMeasure m Ω lam` is a probability measure iff
`0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1)`. -/
@[simp]
theorem isProbabilityMeasure_bealieuNakagamiMeasure_iff {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ} :
    IsProbabilityMeasure (bealieuNakagamiMeasure m Ω lam) ↔
      0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) :=
  ⟨fun hp ↦ by
      by_contra h
      rw [bealieuNakagamiMeasure_def, bealieuGammaMeasure_def,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), Measure.map_zero] at hp
      exact not_isProbabilityMeasure_zero hp,
    fun ⟨hm, hΩ, hlam⟩ ↦ isProbabilityMeasure_bealieuNakagamiMeasure hm hΩ hlam⟩

/-- Every `bealieuNakagamiMeasure` is almost surely strictly positive in every coordinate. -/
theorem bealieuNakagamiMeasure_ae_pos {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    ∀ᵐ y ∂bealieuNakagamiMeasure m Ω lam, ∀ l, 0 < y l := by
  rw [bealieuNakagamiMeasure_def, ae_map_iff (measurable_sqrt_pi n).aemeasurable]
  · filter_upwards [bealieuGammaMeasure_ae_pos m Ω lam] with x hx l
    exact Real.sqrt_pos.mpr (hx l)
  · rw [show {y : Fin n → ℝ | ∀ l, 0 < y l} = ⋂ l : Fin n, {y : Fin n → ℝ | 0 < y l} by ext y; simp]
    exact MeasurableSet.iInter fun l ↦ measurableSet_lt measurable_const (measurable_pi_apply l)

/-- **Squaring `bealieuNakagamiMeasure` recovers `bealieuGammaMeasure`**. -/
theorem bealieuNakagamiMeasure_map_sq_eq {n : ℕ} (m : ℝ) (Ω lam : Fin n → ℝ) :
    (bealieuNakagamiMeasure m Ω lam).map (fun y l ↦ y l ^ 2) = bealieuGammaMeasure m Ω lam := by
  rw [bealieuNakagamiMeasure_def, Measure.map_map
    (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply l).pow_const 2) (measurable_sqrt_pi n)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [bealieuGammaMeasure_ae_pos m Ω lam] with x hx; ext l; exact Real.sq_sqrt (hx l).le

/-- **Coordinate marginals of `bealieuNakagamiMeasure`**: every coordinate `y l` follows
`TauCeti.Probability.nakagamiMeasure m (Ω l)`. -/
theorem bealieuNakagamiMeasure_map_eval {n : ℕ} {m : ℝ} {Ω lam : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ j, 0 < Ω j) (hlam : ∀ j, |lam j| < 1) (l : Fin n) :
    (bealieuNakagamiMeasure m Ω lam).map (Function.eval l) =
      TauCeti.Probability.nakagamiMeasure m (Ω l) := by
  rw [bealieuNakagamiMeasure_def, Measure.map_map (measurable_pi_apply l) (measurable_sqrt_pi n),
    show Function.eval l ∘ (fun x : Fin n → ℝ ↦ fun j ↦ Real.sqrt (x j)) =
      Real.sqrt ∘ Function.eval l by rfl,
    ← Measure.map_map Real.continuous_sqrt.measurable (measurable_pi_apply l),
    bealieuGammaMeasure_map_eval hm hΩ hlam l, TauCeti.Probability.nakagamiMeasure_of_pos hm (hΩ l)]

/-- When `lam = 0`, `bealieuNakagamiMeasure m Ω 0` reduces to the independent product of
`TauCeti.Probability.nakagamiMeasure m (Ω l)`. -/
theorem bealieuNakagamiMeasure_zero_lam {n : ℕ} {m : ℝ} {Ω : Fin n → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) :
    bealieuNakagamiMeasure m Ω 0 =
      Measure.pi fun l ↦ TauCeti.Probability.nakagamiMeasure m (Ω l) := by
  rw [bealieuNakagamiMeasure_def, bealieuGammaMeasure_zero_lam hm hΩ]
  have _ (l : Fin n) := isProbabilityMeasure_gammaMeasure hm (div_pos hm (hΩ l))
  have _ (l : Fin n) : IsProbabilityMeasure ((gammaMeasure m (m / Ω l)).map Real.sqrt) :=
    (Measure.isProbabilityMeasure_map_iff
      Real.continuous_sqrt.measurable.aemeasurable).mpr inferInstance
  have _ (l : Fin n) : SigmaFinite ((gammaMeasure m (m / Ω l)).map Real.sqrt) := inferInstance
  rw [Measure.pi_map_pi fun _ ↦ Real.continuous_sqrt.measurable.aemeasurable]
  congr 1; funext l; exact (TauCeti.Probability.nakagamiMeasure_of_pos hm (hΩ l)).symm

/-- **Intended-domain non-vacuity witness** for `bealieuNakagamiMeasure` at `n = 2`, `m = 2`,
`Ω = ![1, 2]`, `lam = ![1/2, 1/3]`. -/
theorem exists_isProbabilityMeasure_bealieuNakagamiMeasure :
    ∃ (m : ℝ) (Ω lam : Fin 2 → ℝ),
      0 < m ∧ (∀ l, 0 < Ω l) ∧ (∀ l, |lam l| < 1) ∧
        IsProbabilityMeasure (bealieuNakagamiMeasure m Ω lam) ∧
        (bealieuNakagamiMeasure m Ω lam).map (Function.eval 0) =
          TauCeti.Probability.nakagamiMeasure m (Ω 0) := by
  have hΩ : ∀ l : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) l := fun l ↦ by fin_cases l <;> norm_num
  have hlam : ∀ l : Fin 2, |((![1 / 2, 1 / 3] : Fin 2 → ℝ) l)| < 1 := fun l ↦ by
    fin_cases l <;> norm_num
  exact ⟨2, ![1, 2], ![1 / 2, 1 / 3], by norm_num, hΩ, hlam,
    isProbabilityMeasure_bealieuNakagamiMeasure (by norm_num) hΩ hlam,
    bealieuNakagamiMeasure_map_eval (by norm_num) hΩ hlam 0⟩

end ProbabilityTheory

end
