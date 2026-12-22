module

public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import PaperLib.Probability.Distributions.CountConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Moments

/-!
# Poisson-Stopped-Sum Sufficiency for Mixed Poisson Laws (Valero et al. 2013)

Formalizes Valero, Pérez-Casany, and Ginebra (2013) Theorem 3: a compound Poisson
distribution `TauCeti.Probability.compoundPoissonMeasure r ν` whose zero-truncated jump law
`ν[|{0}ᶜ]` belongs to the Mixed Zero-Truncated Poisson (MZTP) class (`IsMixedZTPoisson`) is
itself a Mixed Poisson distribution (`IsMixedPoisson`).

The mixing law on `ℝ≥0` is constructed explicitly as the unit-time subordinator law
`TauCeti.subordinatorMeasure ψ 1` associated to the drift-and-jump Bernstein function
`ψ(s) = b s + ∫_{(0, ∞)} (1 - e^{-s θ}) μ_jump(dθ)`, where
`r' = r (1 - ν({0}))`, `b = r' π({0})`, and
`dμ_jump(θ) = (r' / (1 - e^{-θ})) dπ|_{θ > 0}(θ)`.

## Main declarations

- **Subordinator construction**: `ProbabilityTheory.compoundPoissonMixedZTPLevyMeasure`,
  `ProbabilityTheory.compoundPoissonMixedZTPExponent`,
  `ProbabilityTheory.compoundPoissonMixedZTPMixingMeasure`,
  `ProbabilityTheory.isBernsteinLevyMeasure_compoundPoissonMixedZTPLevyMeasure`,
  `ProbabilityTheory.isBernsteinFunction_compoundPoissonMixedZTPExponent`,
  `ProbabilityTheory.isProbabilityMeasure_compoundPoissonMixedZTPMixingMeasure`.
- **Valero et al. (2013) Theorem 3**:
  `ProbabilityTheory.compoundPoissonMeasure_eq_mixedPoissonMeasure_of_cond_compl_zero`,
  `isMixedPoisson_compoundPoissonMeasure_of_cond_compl_zero_eq_mixedZTPoissonMeasure`,
  `ProbabilityTheory.isMixedPoisson_compoundPoissonMeasure_of_isMixedZTPoisson`.
- **Moments, variance & overdispersion of compound Poisson counts**:
  `ProbabilityTheory.integrable_natCast_compoundPoissonMeasure`,
  `ProbabilityTheory.integral_natCast_compoundPoissonMeasure`,
  `ProbabilityTheory.memLp_two_natCast_compoundPoissonMeasure`,
  `ProbabilityTheory.variance_natCast_compoundPoissonMeasure`,
  `ProbabilityTheory.integral_natCast_compoundPoissonMeasure_of_cond_compl_zero`,
  `ProbabilityTheory.variance_natCast_compoundPoissonMeasure_of_cond_compl_zero`,
  `ProbabilityTheory.integral_lt_variance_compoundPoissonMeasure_of_cond_compl_zero`.
- **Witnesses**:
  `ProbabilityTheory.isMixedPoisson_compoundPoissonMeasure_ztPoissonMeasure`,
  `ProbabilityTheory.not_isMixedPoisson_compoundPoissonMeasure_dirac_two`.

## References

* Marta Pérez-Casany, Ariel Duarte-López, Jordi Valero, *Exploring the Zipf Distribution Through
  the Lens of Mixtures*, arXiv:2511.11530 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Private analytic and compound-Poisson helpers -/

private lemma one_sub_exp_neg_pos_nnreal {θ : ℝ≥0} (hθ : 0 < θ) :
    0 < 1 - Real.exp (-(θ : ℝ)) := by
  rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  exact NNReal.coe_pos.mpr hθ

private lemma one_sub_exp_neg_inv_le_two {θ : ℝ≥0} (hθ : 1 ≤ θ) :
    (1 - Real.exp (-(θ : ℝ)))⁻¹ ≤ 2 := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; exact hexp2
  have hle : Real.exp (-(θ : ℝ)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hθ))
  have hhalf : (1 / 2 : ℝ) < 1 - Real.exp (-(θ : ℝ)) := by linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num; exact hhalf.le

private lemma min_one_mul_div_one_sub_exp_neg_le_two (θ : ℝ≥0) (hθ : 0 < θ) :
    min 1 (θ : ℝ) / (1 - Real.exp (-(θ : ℝ))) ≤ 2 := by
  by_cases h1 : (θ : ℝ) ≤ 1
  · rw [min_eq_right h1, ← ztpMean_of_pos (NNReal.coe_pos.mpr hθ)]
    exact (ztpMean_le_add_one θ.coe_nonneg).trans (by linarith)
  · push Not at h1
    rw [min_eq_left h1.le, one_div]
    exact one_sub_exp_neg_inv_le_two (by exact_mod_cast h1.le)

private lemma one_sub_ztpPgfFun_eq {θ : ℝ≥0} (hθ : 0 < θ) (z : ℝ) :
    (1 - Real.exp (-((1 - z) * (θ : ℝ)))) / (1 - Real.exp (-(θ : ℝ))) =
      1 - ztpPgfFun (θ : ℝ) z := by
  have hθpos : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  rw [ztpPgfFun_of_ne_zero hθpos.ne']
  have h1 : 1 - Real.exp (-(θ : ℝ)) ≠ 0 := (one_sub_exp_neg_pos_nnreal hθ).ne'
  have h2 : Real.exp (θ : ℝ) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hθpos)).ne'
  have hexp_ne : Real.exp (θ : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (-((1 - z) * (θ : ℝ))) =
      Real.exp (-(θ : ℝ)) * Real.exp ((θ : ℝ) * z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hmul, Real.exp_neg]
  field_simp; ring

private lemma map_natCast_compoundPoissonMeasure (r : ℝ≥0) (ν : Measure ℕ) :
    (TauCeti.Probability.compoundPoissonMeasure r ν).map (Nat.cast : ℕ → ℝ) =
      TauCeti.Probability.compoundPoissonMeasure r (ν.map (Nat.cast : ℕ → ℝ)) :=
  TauCeti.Probability.map_compoundPoissonMeasure r ν (Nat.castAddMonoidHom ℝ)
    Measurable.of_discrete

private lemma measure_eq_dirac_zero_of_ae_eq {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (h : ∀ᵐ r : ℝ≥0 ∂μ, r = 0) : μ = Measure.dirac 0 := by
  ext s hs
  have hcompl : μ {0}ᶜ = 0 := ae_iff.mp h
  by_cases h0s : (0 : ℝ≥0) ∈ s
  · have hμsc : μ sᶜ = 0 :=
      measure_mono_null (t := {0}ᶜ) (fun x hx h0x ↦ hx (Set.mem_singleton_iff.mp h0x ▸ h0s))
        hcompl
    rw [measure_compl hs (measure_ne_top μ s), measure_univ] at hμsc
    rw [le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hμsc), Measure.dirac_apply_of_mem h0s]
  · simp [Measure.dirac_apply, h0s,
      measure_mono_null (t := {0}ᶜ) (fun x hx h0x ↦ h0s (Set.mem_singleton_iff.mp h0x ▸ hx))
        hcompl]

/-! ### Subordinator construction for Valero et al. (2013) Theorem 3 -/

/-- Lévy jump measure on `(0, ∞)` in Valero et al. (2013) Theorem 3:
`dμ_jump(θ) = (r (1 - ν({0})) / (1 - e^{-θ})) dη|_{θ > 0}(θ)`. -/
noncomputable def compoundPoissonMixedZTPLevyMeasure (r : ℝ≥0) (ν : Measure ℕ)
    (η : Measure ℝ≥0) : Measure ℝ≥0 :=
  (η.restrict (Set.Ioi (0 : ℝ≥0))).withDensity
    fun θ : ℝ≥0 ↦ ENNReal.ofReal ((r : ℝ) * (1 - ν.real {0}) / (1 - Real.exp (-(θ : ℝ))))

/-- Definitional unfolding of `ProbabilityTheory.compoundPoissonMixedZTPLevyMeasure`. -/
lemma compoundPoissonMixedZTPLevyMeasure_def (r : ℝ≥0) (ν : Measure ℕ) (η : Measure ℝ≥0) :
    compoundPoissonMixedZTPLevyMeasure r ν η =
      (η.restrict (Set.Ioi (0 : ℝ≥0))).withDensity
        fun θ : ℝ≥0 ↦ ENNReal.ofReal ((r : ℝ) * (1 - ν.real {0}) / (1 - Real.exp (-(θ : ℝ)))) :=
  by rfl

/-- The jump measure `compoundPoissonMixedZTPLevyMeasure r ν η` is a Bernstein Lévy measure
whenever `ν` is a probability measure and `η` is a finite measure on `ℝ≥0`. -/
theorem isBernsteinLevyMeasure_compoundPoissonMixedZTPLevyMeasure (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (η : Measure ℝ≥0) [IsFiniteMeasure η] :
    IsBernsteinLevyMeasure (compoundPoissonMixedZTPLevyMeasure r ν η) := by
  rw [isBernsteinLevyMeasure_iff]
  refine ⟨?_, ?_⟩
  · rw [compoundPoissonMixedZTPLevyMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_restrict (measurableSet_singleton 0)]
    have hinter : ({0} : Set ℝ≥0) ∩ Set.Ioi 0 = ∅ := by ext x; simp
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure]
  · let w : ℝ≥0 → ℝ := fun θ ↦ (r : ℝ) * (1 - ν.real {0}) / (1 - Real.exp (-(θ : ℝ)))
    have hw_meas : Measurable fun θ : ℝ≥0 ↦ ENNReal.ofReal (w θ) := by fun_prop
    rw [compoundPoissonMixedZTPLevyMeasure_def, integrable_withDensity_iff hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    set r' : ℝ := (r : ℝ) * (1 - ν.real {0})
    have hr'_nn : 0 ≤ r' := mul_nonneg r.coe_nonneg (sub_nonneg.mpr measureReal_le_one)
    refine (integrable_const (2 * r')).mono' (by fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ ↦ ?_
    have hw_nn : 0 ≤ w θ :=
      div_nonneg hr'_nn (one_sub_exp_neg_pos_nnreal hθ).le
    rw [ENNReal.toReal_ofReal hw_nn, Real.norm_of_nonneg (mul_nonneg (by positivity) hw_nn)]
    have hmul : min 1 (θ : ℝ) * w θ = r' * (min 1 (θ : ℝ) / (1 - Real.exp (-(θ : ℝ)))) := by
      dsimp only [w]; ring
    rw [hmul, mul_comm 2 r']
    exact mul_le_mul_of_nonneg_left (min_one_mul_div_one_sub_exp_neg_le_two θ hθ) hr'_nn

/-- Subordinator Lévy–Khintchine exponent `ψ(s)` in Valero et al. (2013) Theorem 3, with
killing `0`, drift `r (1 - ν({0})) η({0})`, and jump measure
`compoundPoissonMixedZTPLevyMeasure r ν η`. -/
noncomputable def compoundPoissonMixedZTPExponent (r : ℝ≥0) (ν : Measure ℕ)
    (η : Measure ℝ≥0) : ℝ → ℝ :=
  bernsteinLevyKhintchineExponent 0 ((r : ℝ) * (1 - ν.real {0}) * η.real {0})
    (compoundPoissonMixedZTPLevyMeasure r ν η)

/-- Definitional unfolding of `ProbabilityTheory.compoundPoissonMixedZTPExponent`. -/
lemma compoundPoissonMixedZTPExponent_def (r : ℝ≥0) (ν : Measure ℕ) (η : Measure ℝ≥0) :
    compoundPoissonMixedZTPExponent r ν η =
      bernsteinLevyKhintchineExponent 0 ((r : ℝ) * (1 - ν.real {0}) * η.real {0})
        (compoundPoissonMixedZTPLevyMeasure r ν η) := by rfl

/-- `compoundPoissonMixedZTPExponent r ν η` is a Bernstein function whenever `ν` is a probability
measure and `η` is a finite measure on `ℝ≥0`. -/
theorem isBernsteinFunction_compoundPoissonMixedZTPExponent (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (η : Measure ℝ≥0) [IsFiniteMeasure η] :
    IsBernsteinFunction (compoundPoissonMixedZTPExponent r ν η) := by
  rw [compoundPoissonMixedZTPExponent_def]
  have hb_nn : 0 ≤ (r : ℝ) * (1 - ν.real {0}) * η.real {0} :=
    mul_nonneg (mul_nonneg r.coe_nonneg (sub_nonneg.mpr measureReal_le_one)) measureReal_nonneg
  exact isBernsteinFunction_bernsteinLevyKhintchineExponent
    (isBernsteinLevyMeasure_compoundPoissonMixedZTPLevyMeasure r ν η) le_rfl hb_nn

/-- At `0`, `compoundPoissonMixedZTPExponent r ν η 0 = 0`. -/
@[simp]
theorem compoundPoissonMixedZTPExponent_zero (r : ℝ≥0) (ν : Measure ℕ) (η : Measure ℝ≥0) :
    compoundPoissonMixedZTPExponent r ν η 0 = 0 := by
  rw [compoundPoissonMixedZTPExponent_def, bernsteinLevyKhintchineExponent_zero]

/-- Explicit mixing measure `ρ = η₁^ψ` (`subordinatorMeasure ψ 1`) on `ℝ≥0` realizing
`compoundPoissonMeasure r ν` as a mixed Poisson distribution. -/
noncomputable def compoundPoissonMixedZTPMixingMeasure (r : ℝ≥0) (ν : Measure ℕ)
    (η : Measure ℝ≥0) : Measure ℝ≥0 :=
  subordinatorMeasure (compoundPoissonMixedZTPExponent r ν η) 1

/-- Definitional unfolding of `ProbabilityTheory.compoundPoissonMixedZTPMixingMeasure`. -/
lemma compoundPoissonMixedZTPMixingMeasure_def (r : ℝ≥0) (ν : Measure ℕ) (η : Measure ℝ≥0) :
    compoundPoissonMixedZTPMixingMeasure r ν η =
      subordinatorMeasure (compoundPoissonMixedZTPExponent r ν η) 1 := by rfl

/-- `compoundPoissonMixedZTPMixingMeasure r ν η` is a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_compoundPoissonMixedZTPMixingMeasure (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (η : Measure ℝ≥0) [IsFiniteMeasure η] :
    IsProbabilityMeasure (compoundPoissonMixedZTPMixingMeasure r ν η) := by
  rw [compoundPoissonMixedZTPMixingMeasure_def]
  exact ((isBernsteinFunction_compoundPoissonMixedZTPExponent r ν
    η).isProbabilityMeasure_subordinatorMeasure_iff one_pos).mpr
      (compoundPoissonMixedZTPExponent_zero r ν η)

private lemma compoundPoissonMixedZTPExponent_one_sub (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (η : Measure ℝ≥0) [IsProbabilityMeasure η]
    {z : ℝ} (hz : |z| ≤ 1) :
    compoundPoissonMixedZTPExponent r ν η (1 - z) =
      (r : ℝ) * (1 - ν.real {0}) *
        (1 - TauCeti.Probability.pgf id (mixedZTPoissonMeasure η) z) := by
  set r' : ℝ := (r : ℝ) * (1 - ν.real {0})
  have hr'_nn : 0 ≤ r' := mul_nonneg r.coe_nonneg (sub_nonneg.mpr measureReal_le_one)
  have hs_nn : 0 ≤ 1 - z := sub_nonneg.mpr (abs_le.mp hz).2
  let w : ℝ≥0 → ℝ := fun θ ↦ r' / (1 - Real.exp (-(θ : ℝ)))
  have hw_meas : Measurable fun θ : ℝ≥0 ↦ ENNReal.ofReal (w θ) := by fun_prop
  have hjump_int : ∫ θ : ℝ≥0, (1 - Real.exp (-((1 - z) * (θ : ℝ))))
      ∂compoundPoissonMixedZTPLevyMeasure r ν η =
      ∫ θ : ℝ≥0 in Set.Ioi (0 : ℝ≥0), r' * (1 - ztpPgfFun (θ : ℝ) z) ∂η := by
    rw [compoundPoissonMixedZTPLevyMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun θ hθ ↦ ?_)
    have hw_nn : 0 ≤ w θ := div_nonneg hr'_nn (one_sub_exp_neg_pos_nnreal hθ).le
    rw [ENNReal.toReal_ofReal hw_nn, smul_eq_mul, ← one_sub_ztpPgfFun_eq hθ z]
    dsimp only [w]; ring
  have hzero_int : r' * η.real {0} * (1 - z) =
      ∫ θ : ℝ≥0 in ({0} : Set ℝ≥0), r' * (1 - ztpPgfFun (θ : ℝ) z) ∂η := by
    rw [integral_singleton, NNReal.coe_zero, ztpPgfFun_zero, smul_eq_mul]
    ring
  have htot_int : Integrable (fun θ : ℝ≥0 ↦ r' * (1 - ztpPgfFun (θ : ℝ) z)) η := by
    refine ((integrable_const (2 * r')).mono' ?_ (ae_of_all _ fun θ ↦ ?_))
    · exact ((continuous_const.sub (continuous_ztpPgfFun_fst z)).comp
        NNReal.continuous_coe).const_mul r' |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr'_nn]
      have hbd : |1 - ztpPgfFun (θ : ℝ) z| ≤ 2 := by
        have h1 : |1 - ztpPgfFun (θ : ℝ) z| ≤ |(1 : ℝ)| + |ztpPgfFun (θ : ℝ) z| := abs_sub _ _
        rw [abs_one] at h1
        linarith [abs_ztpPgfFun_le_one θ hz]
      nlinarith [abs_ztpPgfFun_le_one θ hz]
  have hcomp : ({0} : Set ℝ≥0)ᶜ = Set.Ioi 0 := by ext θ; simp [pos_iff_ne_zero]
  have hadd := integral_add_compl (measurableSet_singleton (0 : ℝ≥0)) htot_int
  rw [hcomp, ← hzero_int, ← hjump_int] at hadd
  have hcont_ztp : Continuous (fun θ : ℝ≥0 ↦ ztpPgfFun (θ : ℝ) z) :=
    (continuous_ztpPgfFun_fst z).comp NNReal.continuous_coe
  have hztp_int : Integrable (fun θ : ℝ≥0 ↦ ztpPgfFun (θ : ℝ) z) η :=
    (integrable_const 1).mono' hcont_ztp.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using abs_ztpPgfFun_le_one θ hz)
  rw [compoundPoissonMixedZTPExponent_def, bernsteinLevyKhintchineExponent_apply, zero_add,
    bernsteinLevyJumpExponent_apply, hadd, integral_const_mul,
    integral_sub (integrable_const 1) hztp_int, integral_const, probReal_univ, one_smul,
    pgf_mixedZTPoissonMeasure η hz]

/-! ### Valero et al. (2013) Theorem 3: Poisson-stopped-sum MZTP sufficiency -/

/-- **Valero et al. (2013) Theorem 3 (explicit identity)**: if `[IsProbabilityMeasure ν]` with
`ν {0} ≠ 1` and `ν[|{0}ᶜ] = mixedZTPoissonMeasure η` for `[IsProbabilityMeasure η]`, then
`compoundPoissonMeasure r ν = mixedPoissonMeasure (compoundPoissonMixedZTPMixingMeasure r ν η)`. -/
theorem compoundPoissonMeasure_eq_mixedPoissonMeasure_of_cond_compl_zero
    (r : ℝ≥0) {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν0 : ν {0} ≠ 1)
    {η : Measure ℝ≥0} [IsProbabilityMeasure η] (hν : ν[|{0}ᶜ] = mixedZTPoissonMeasure η) :
    TauCeti.Probability.compoundPoissonMeasure r ν =
      TauCeti.Probability.mixedPoissonMeasure (compoundPoissonMixedZTPMixingMeasure r ν η) := by
  let ρ : Measure ℝ≥0 := compoundPoissonMixedZTPMixingMeasure r ν η
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_compoundPoissonMixedZTPMixingMeasure r ν η
  have hψ := isBernsteinFunction_compoundPoissonMixedZTPExponent r ν η
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  have hint_mp : Integrable (fun k : ℕ ↦ z ^ k) (TauCeti.Probability.mixedPoissonMeasure ρ) := by
    simpa only [id_eq] using TauCeti.Probability.integrable_pow_of_abs_le_one
      (μ := TauCeti.Probability.mixedPoissonMeasure ρ) aemeasurable_id hz_abs
  have hpgf_mp : TauCeti.Probability.pgf id (TauCeti.Probability.mixedPoissonMeasure ρ) z =
      laplaceTransform ρ (1 - z) := by
    rw [TauCeti.Probability.pgf_def]; simp only [id_eq]
    rw [TauCeti.Probability.mixedPoissonMeasure_def, Measure.integral_bind
      (TauCeti.Probability.measurable_poissonMeasure).aemeasurable
      (by simpa only [TauCeti.Probability.mixedPoissonMeasure_def] using hint_mp),
      laplaceTransform_apply]
    refine integral_congr_ae (ae_of_all _ fun r₀ ↦ ?_)
    have h1 := TauCeti.Probability.pgf_poissonMeasure r₀ z
    rw [TauCeti.Probability.pgf_def] at h1
    simp only [id_eq] at h1
    dsimp only
    rw [h1]
    congr 1; ring
  have hs_nn : 0 ≤ 1 - z := by linarith [hz.2]
  have hlap : laplaceTransform ρ (1 - z) =
      Real.exp (-(compoundPoissonMixedZTPExponent r ν η (1 - z))) := by
    simpa [ρ, compoundPoissonMixedZTPMixingMeasure_def] using
      hψ.laplaceTransform_subordinatorMeasure 1 hs_nn
  have hint_ν : Integrable (fun k : ℕ ↦ z ^ k) ν :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hz_abs
  have hcond_pgf : TauCeti.Probability.pgf id (ν[|{0}ᶜ]) z =
      (TauCeti.Probability.pgf id ν z - ν.real {0}) / (1 - ν.real {0}) := by
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [integral_cond_compl_singleton hint_ν, pow_zero]
    simp only [smul_eq_mul, mul_one, inv_mul_eq_div]
  have h1ν_ne : 1 - ν.real {0} ≠ 0 := fun hzero ↦
    hν0 (by rw [← ENNReal.toReal_eq_one_iff]; exact (eq_of_sub_eq_zero hzero).symm)
  have hexp_eq : -(compoundPoissonMixedZTPExponent r ν η (1 - z)) =
      (r : ℝ) * (TauCeti.Probability.pgf id ν z - 1) := by
    rw [compoundPoissonMixedZTPExponent_one_sub r ν η hz_abs, ← hν, hcond_pgf]
    field_simp; ring
  rw [pgf_compoundPoissonMeasure_of_abs_le_one r ν hz_abs, hpgf_mp, hlap, hexp_eq]

/-- **Valero et al. (2013) Theorem 3 (`IsMixedPoisson` conclusion from MZTP witness)**:
a compound Poisson law whose zero-truncated jump law is `mixedZTPoissonMeasure η` is
`IsMixedPoisson`. -/
theorem isMixedPoisson_compoundPoissonMeasure_of_cond_compl_zero_eq_mixedZTPoissonMeasure
    (r : ℝ≥0) {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν0 : ν {0} ≠ 1)
    {η : Measure ℝ≥0} [IsProbabilityMeasure η] (hν : ν[|{0}ᶜ] = mixedZTPoissonMeasure η) :
    IsMixedPoisson (TauCeti.Probability.compoundPoissonMeasure r ν) :=
  ⟨compoundPoissonMixedZTPMixingMeasure r ν η,
    isProbabilityMeasure_compoundPoissonMixedZTPMixingMeasure r ν η,
    compoundPoissonMeasure_eq_mixedPoissonMeasure_of_cond_compl_zero r hν0 hν⟩

/-- **Valero et al. (2013) Theorem 3 (`IsMixedZTPoisson` predicate form)**:
for any probability measure `ν : Measure ℕ` with `IsMixedZTPoisson (ν[|{0}ᶜ])`,
`compoundPoissonMeasure r ν` is `IsMixedPoisson`. -/
theorem isMixedPoisson_compoundPoissonMeasure_of_isMixedZTPoisson
    (r : ℝ≥0) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : IsMixedZTPoisson (ν[|{0}ᶜ])) :
    IsMixedPoisson (TauCeti.Probability.compoundPoissonMeasure r ν) := by
  rcases hν with ⟨η, hη, hν_eq⟩
  have hν0 : ν {0} ≠ 1 := by
    intro h1
    have hzero : ν[|{0}ᶜ] = 0 := cond_compl_singleton_eq_zero_iff.mpr h1
    rw [hν_eq] at hzero
    exact IsProbabilityMeasure.ne_zero (mixedZTPoissonMeasure η) hzero
  exact isMixedPoisson_compoundPoissonMeasure_of_cond_compl_zero_eq_mixedZTPoissonMeasure
    r hν0 hν_eq

/-! ### Mean, variance, and overdispersion of compound Poisson counts -/

/-- A finite first jump moment gives a finite first compound Poisson count moment on `ℕ`. -/
theorem integrable_natCast_compoundPoissonMeasure (r : ℝ≥0) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.compoundPoissonMeasure r ν) := by
  have hνℝ : Integrable id (ν.map (Nat.cast : ℕ → ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hν
  have hcp := TauCeti.Probability.integrable_id_compoundPoissonMeasure hνℝ r
  rw [← map_natCast_compoundPoissonMeasure r ν] at hcp
  exact (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hcp

/-- Mean of a compound Poisson count law on `ℕ`: `E[S] = r * E[X]`. -/
theorem integral_natCast_compoundPoissonMeasure (r : ℝ≥0) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) :
    ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.compoundPoissonMeasure r ν =
      (r : ℝ) * ∫ k : ℕ, (k : ℝ) ∂ν := by
  have _ : Integrable id (ν.map (Nat.cast : ℕ → ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hν
  have hcp := TauCeti.Probability.integral_id_compoundPoissonMeasure
    (μ := ν.map (Nat.cast : ℕ → ℝ)) r
  rw [← map_natCast_compoundPoissonMeasure r ν] at hcp
  have hL : ∫ x : ℝ, x ∂(TauCeti.Probability.compoundPoissonMeasure r ν).map (Nat.cast : ℕ → ℝ) =
      ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.compoundPoissonMeasure r ν := by
    simpa only [id_eq] using
      integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id
  have hR : ∫ x : ℝ, x ∂ν.map (Nat.cast : ℕ → ℝ) = ∫ k : ℕ, (k : ℝ) ∂ν := by
    simpa only [id_eq] using
      integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id
  rw [hL, hR, smul_eq_mul] at hcp
  exact hcp

/-- A finite second jump moment gives a finite second compound Poisson count moment on `ℕ`. -/
theorem memLp_two_natCast_compoundPoissonMeasure (r : ℝ≥0) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (TauCeti.Probability.compoundPoissonMeasure r ν) := by
  have hνℝ : MemLp id 2 (ν.map (Nat.cast : ℕ → ℝ)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hν
  have hcp := TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hνℝ r
  rw [← map_natCast_compoundPoissonMeasure r ν] at hcp
  exact (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp hcp

/-- Variance of a compound Poisson count law on `ℕ`: `Var(S) = r * E[X ^ 2]`. -/
theorem variance_natCast_compoundPoissonMeasure (r : ℝ≥0) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    variance (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.compoundPoissonMeasure r ν) =
      (r : ℝ) * ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν := by
  have _ : MemLp id 2 (ν.map (Nat.cast : ℕ → ℝ)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hν
  have hcp := TauCeti.Probability.variance_id_compoundPoissonMeasure
    (ν := ν.map (Nat.cast : ℕ → ℝ)) r
  rw [← map_natCast_compoundPoissonMeasure r ν,
    variance_map aemeasurable_id Measurable.of_discrete.aemeasurable, Function.id_comp,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hcp
  exact hcp

/-- Mean of `compoundPoissonMeasure r ν` when `ν[|{0}ᶜ] = mixedZTPoissonMeasure η`. -/
theorem integral_natCast_compoundPoissonMeasure_of_cond_compl_zero
    (r : ℝ≥0) {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν0 : ν {0} ≠ 1)
    {η : Measure ℝ≥0} (hν : ν[|{0}ᶜ] = mixedZTPoissonMeasure η)
    (hη : Integrable (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ)) η) :
    ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.compoundPoissonMeasure r ν =
      (r : ℝ) * (1 - ν.real {0}) * ∫ θ : ℝ≥0, ztpMean (θ : ℝ) ∂η := by
  have hcond_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (ν[|{0}ᶜ]) := by
    rw [hν]; exact (integrable_natCast_mixedZTPoissonMeasure_iff η).mpr hη
  have hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
    (integrable_cond_compl_singleton_iff (μ := ν) (a := 0)).mp hcond_int
  have hmean_cond : ∫ k : ℕ, (k : ℝ) ∂ν[|{0}ᶜ] =
      (1 - ν.real {0})⁻¹ * ∫ k : ℕ, (k : ℝ) ∂ν := by
    rw [integral_cond_compl_singleton_of_eq_zero (by simp), smul_eq_mul]
  have h1ν_ne : 1 - ν.real {0} ≠ 0 := fun hzero ↦ by
    apply hν0; rw [← ENNReal.toReal_eq_one_iff]; exact (eq_of_sub_eq_zero hzero).symm
  rw [hν, integral_natCast_mixedZTPoissonMeasure η] at hmean_cond
  have hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = (1 - ν.real {0}) * ∫ θ : ℝ≥0, ztpMean (θ : ℝ) ∂η := by
    rw [hmean_cond]; field_simp
  rw [integral_natCast_compoundPoissonMeasure r hν_int, hν_mean, mul_assoc]

/-- Variance of `compoundPoissonMeasure r ν` when `ν[|{0}ᶜ] = mixedZTPoissonMeasure η`. -/
theorem variance_natCast_compoundPoissonMeasure_of_cond_compl_zero
    (r : ℝ≥0) {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν0 : ν {0} ≠ 1)
    {η : Measure ℝ≥0} (hν : ν[|{0}ᶜ] = mixedZTPoissonMeasure η)
    (hη : MemLp (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ)) 2 η) :
    variance (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.compoundPoissonMeasure r ν) =
      (r : ℝ) * (1 - ν.real {0}) * ∫ θ : ℝ≥0, ztpMean (θ : ℝ) * ((θ : ℝ) + 1) ∂η := by
  have hcond_2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (ν[|{0}ᶜ]) := by
    rw [hν]; exact (memLp_two_natCast_mixedZTPoissonMeasure_iff η).mpr hη
  have hν_sq_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν :=
    (integrable_cond_compl_singleton_iff (μ := ν) (a := 0)).mp
      ((memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mp hcond_2)
  have hν_2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mpr hν_sq_int
  have hsq_cond : ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν[|{0}ᶜ] =
      (1 - ν.real {0})⁻¹ * ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν := by
    rw [integral_cond_compl_singleton_of_eq_zero (by simp), smul_eq_mul]
  have h1ν_ne : 1 - ν.real {0} ≠ 0 := fun hzero ↦ by
    apply hν0; rw [← ENNReal.toReal_eq_one_iff]; exact (eq_of_sub_eq_zero hzero).symm
  rw [hν, integral_natCast_sq_mixedZTPoissonMeasure η] at hsq_cond
  have hν_sq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν =
      (1 - ν.real {0}) * ∫ θ : ℝ≥0, ztpMean (θ : ℝ) * ((θ : ℝ) + 1) ∂η := by
    rw [hsq_cond]; field_simp
  rw [variance_natCast_compoundPoissonMeasure r hν_2, hν_sq, mul_assoc]

/-- Strict overdispersion `E[S] < Var(S)` for a compound Poisson law with `r ≠ 0`, `ν {0} ≠ 1`,
and `ν[|{0}ᶜ] = mixedZTPoissonMeasure η` (`η ≠ δ₀`). -/
theorem integral_lt_variance_compoundPoissonMeasure_of_cond_compl_zero
    {r : ℝ≥0} (hr : r ≠ 0) {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν0 : ν {0} ≠ 1)
    {η : Measure ℝ≥0} [IsProbabilityMeasure η] (hη_ne : η ≠ Measure.dirac 0)
    (hν : ν[|{0}ᶜ] = mixedZTPoissonMeasure η)
    (hη : MemLp (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ)) 2 η) :
    ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.compoundPoissonMeasure r ν <
      variance (fun k : ℕ ↦ (k : ℝ)) (TauCeti.Probability.compoundPoissonMeasure r ν) := by
  have hη1 : Integrable (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ)) η := hη.integrable one_le_two
  have hη2 : Integrable (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ) * ((θ : ℝ) + 1)) η := by
    have hm := (memLp_two_iff_integrable_sq (hη.aestronglyMeasurable)).mp hη
    refine (hm.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun θ ↦ ?_)
    have h1 := one_le_ztpMean θ.coe_nonneg
    have h2 := ztpMean_le_add_one θ.coe_nonneg
    have h3 := self_le_ztpMean θ.coe_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg (ztpMean_pos _).le (by positivity))]
    nlinarith
  rw [integral_natCast_compoundPoissonMeasure_of_cond_compl_zero r hν0 hν hη1,
    variance_natCast_compoundPoissonMeasure_of_cond_compl_zero r hν0 hν hη]
  have hdiff_int : Integrable (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ) * (θ : ℝ)) η := by
    have heq : (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ) * (θ : ℝ)) =
        fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ) * ((θ : ℝ) + 1) - ztpMean (θ : ℝ) := by
      funext θ; ring
    rw [heq]; exact hη2.sub hη1
  have hpos_int : 0 < ∫ θ : ℝ≥0, ztpMean (θ : ℝ) * (θ : ℝ) ∂η := by
    refine lt_of_le_of_ne (integral_nonneg fun θ ↦ mul_nonneg (ztpMean_pos _).le θ.coe_nonneg)
      fun h0 ↦ ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun θ ↦ mul_nonneg (ztpMean_pos _).le θ.coe_nonneg)
      hdiff_int).mp h0.symm
    have hae0 : ∀ᵐ θ : ℝ≥0 ∂η, θ = 0 := hae.mono fun θ hθ ↦ by
      have hm_ne := ztpMean_ne_zero (θ : ℝ)
      exact NNReal.coe_injective ((mul_eq_zero.mp hθ).resolve_left hm_ne)
    exact hη_ne (measure_eq_dirac_zero_of_ae_eq hae0)
  have hlt_int : ∫ θ : ℝ≥0, ztpMean (θ : ℝ) ∂η <
      ∫ θ : ℝ≥0, ztpMean (θ : ℝ) * ((θ : ℝ) + 1) ∂η := by
    have heq : (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ) * ((θ : ℝ) + 1)) =
        fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ) + ztpMean (θ : ℝ) * (θ : ℝ) := by
      funext θ; ring
    rw [heq, integral_add hη1 hdiff_int]
    linarith
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have h1ν_pos : 0 < 1 - ν.real {0} := by
    refine lt_of_le_of_ne (sub_nonneg.mpr measureReal_le_one) fun h0 ↦ ?_
    apply hν0
    rw [← ENNReal.toReal_eq_one_iff]
    exact (eq_of_sub_eq_zero h0.symm).symm
  exact mul_lt_mul_of_pos_left hlt_int (mul_pos hr_pos h1ν_pos)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: compounding a ZTP(1) jump law at any rate `r : ℝ≥0` yields a genuine
mixed Poisson distribution (and strictly overdispersed whenever `r ≠ 0`). -/
theorem isMixedPoisson_compoundPoissonMeasure_ztPoissonMeasure (r : ℝ≥0) :
    IsMixedPoisson (TauCeti.Probability.compoundPoissonMeasure r (ztPoissonMeasure 1)) ∧
      (r ≠ 0 →
        ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.compoundPoissonMeasure r (ztPoissonMeasure 1) <
          variance (fun k : ℕ ↦ (k : ℝ))
            (TauCeti.Probability.compoundPoissonMeasure r (ztPoissonMeasure 1))) := by
  have hν0 : ztPoissonMeasure 1 {0} ≠ 1 := by simp
  have hν_eq : (ztPoissonMeasure 1)[|{0}ᶜ] = mixedZTPoissonMeasure (Measure.dirac 1) := by
    rw [mixedZTPoissonMeasure_dirac]
    ext s hs
    have hcompl1 : ztPoissonMeasure 1 ({0} : Set ℕ)ᶜ = 1 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton 0), ztPoissonMeasure_singleton_zero]
      simp
    have hs_split := measure_inter_add_sdiff s (measurableSet_singleton (0 : ℕ))
      (μ := ztPoissonMeasure 1)
    rw [measure_mono_null Set.inter_subset_right (ztPoissonMeasure_singleton_zero 1), zero_add,
      Set.sdiff_eq, Set.inter_comm] at hs_split
    rw [cond_apply (measurableSet_singleton 0).compl, hcompl1, inv_one, one_mul, hs_split]
  refine ⟨isMixedPoisson_compoundPoissonMeasure_of_cond_compl_zero_eq_mixedZTPoissonMeasure r
    hν0 hν_eq, fun hr ↦ ?_⟩
  have hη_ne : (Measure.dirac (1 : ℝ≥0)) ≠ Measure.dirac 0 := fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {0}) h
    norm_num at h0
  have hη_mem : MemLp (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ)) 2 (Measure.dirac 1) := by
    have hmeas : AEStronglyMeasurable (fun θ : ℝ≥0 ↦ ztpMean (θ : ℝ)) (Measure.dirac 1) :=
      (measurable_ztpMean.comp measurable_coe_nnreal_real).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    exact integrable_dirac (by simp)
  exact integral_lt_variance_compoundPoissonMeasure_of_cond_compl_zero hr hν0 hη_ne hν_eq hη_mem

/-- Sharpness witness: `compoundPoissonMeasure 1 (Measure.dirac 2)` is NOT `IsMixedPoisson`,
showing that Valero et al. (2013) fails without the MZTP condition on `ν[|{0}ᶜ]`. -/
theorem not_isMixedPoisson_compoundPoissonMeasure_dirac_two :
    ¬ IsMixedPoisson (TauCeti.Probability.compoundPoissonMeasure 1 (Measure.dirac 2)) := by
  rintro ⟨ρ, hρ_prob, heq⟩
  have hcp_1 : (TauCeti.Probability.compoundPoissonMeasure 1 (Measure.dirac 2)).real {1} = 0 := by
    rw [TauCeti.Probability.compoundPoissonMeasure_dirac, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)]
    have hpre : (fun n : ℕ ↦ n • (2 : ℕ)) ⁻¹' {1} = ∅ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul,
        Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty, ENNReal.toReal_zero]
  have hcp_2 : 0 < (TauCeti.Probability.compoundPoissonMeasure 1 (Measure.dirac 2)).real {2} := by
    rw [TauCeti.Probability.compoundPoissonMeasure_dirac, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 2)]
    have hpre : (fun n : ℕ ↦ n • (2 : ℕ)) ⁻¹' {2} = {1} := by
      ext n; simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul]; omega
    rw [hpre, ← Measure.real, poissonMeasure_real_singleton]
    positivity
  rw [heq] at hcp_1 hcp_2
  by_cases hρ0 : ρ = Measure.dirac 0
  · subst hρ0
    rw [TauCeti.Probability.mixedPoissonMeasure_dirac, TauCeti.Probability.poissonMeasure_zero]
      at hcp_2
    simp at hcp_2
  · rw [TauCeti.Probability.mixedPoissonMeasure_real_singleton] at hcp_1
    have hint : Integrable (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ 1 / (1 ! : ℝ)) ρ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun r ↦ ?_)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le r.coe_nonneg)]
      have h1 : (r : ℝ) + 1 ≤ Real.exp (r : ℝ) := Real.add_one_le_exp _
      have h2 : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(r : ℝ))]
    have hpos : 0 < ∫ r : ℝ≥0, Real.exp (-(r : ℝ)) * (r : ℝ) ^ 1 / (1 ! : ℝ) ∂ρ := by
      refine lt_of_le_of_ne (integral_nonneg fun r ↦ by positivity) fun h0 ↦ ?_
      have hae := (integral_eq_zero_iff_of_nonneg (fun r ↦ by positivity) hint).mp h0.symm
      have hae0 : ∀ᵐ r : ℝ≥0 ∂ρ, r = 0 := hae.mono fun r hr ↦ by
        simp only [Pi.zero_apply, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
          mul_eq_zero, (Real.exp_pos _).ne', false_or, NNReal.coe_eq_zero] at hr
        exact hr
      exact hρ0 (measure_eq_dirac_zero_of_ae_eq hae0)
    exact hpos.ne' hcp_1

end ProbabilityTheory

end
