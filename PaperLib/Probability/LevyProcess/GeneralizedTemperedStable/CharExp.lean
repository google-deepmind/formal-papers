module

public import PaperLib.Probability.LevyProcess.GeneralizedTemperedStable.Basic
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import PaperLib.Probability.LevyProcess.SubordinatorFourier
public import PaperLib.Probability.LevyProcess.TemperedStable

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Generalized Tempered Stable Processes, Characteristic Functions, and Subclasses

This module constructs the canonical GTS Lévy process via independent Poisson random measure
subordinators, establishes its closed-form $\Gamma(-\beta_\pm)$ characteristic function, and
bridges GTS to the CGMY, Bilateral Gamma, and KoBoL families:

1. **Canonical GTS law and independent subordinator decomposition**: `ProbabilityTheory.gtsMeasure`,
   `ProbabilityTheory.isProbabilityMeasure_gtsMeasure`, and
   `ProbabilityTheory.exists_independent_gts_subordinator_decomposition`.
2. **Closed-form characteristic exponent and characteristic function**:
   `ProbabilityTheory.gtsCharExp`, `ProbabilityTheory.charFun_gtsMeasure`, and
   `ProbabilityTheory.charFun_sub_eq_cexp_gtsCharExp`.
3. **Subclass reductions**: CGMY (`gtsLevyMeasure_cgmy`, `gtsCharExp_cgmy`), Bilateral Gamma
   (`gtsBilateralGammaCharExp`, `charFun_gtsMeasure_bilateralGamma`), and KoBoL
   (`kobolLevyDensity`, `kobolLevyMeasure`, `gtsLevyMeasure_kobol`).

## Main declarations

- `ProbabilityTheory.gtsCharExp`, `ProbabilityTheory.gtsMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gtsMeasure`,
  `ProbabilityTheory.exists_independent_gts_subordinator_decomposition`.
- `ProbabilityTheory.charFun_gtsMeasure`, `ProbabilityTheory.charFun_sub_eq_cexp_gtsCharExp`.
- `ProbabilityTheory.gtsLevyMeasure_cgmy`, `ProbabilityTheory.gtsCharExp_cgmy`,
  `ProbabilityTheory.gtsBilateralGammaCharExp`,
  `ProbabilityTheory.charFun_gtsMeasure_bilateralGamma`,
  `ProbabilityTheory.kobolLevyDensity`, `ProbabilityTheory.kobolLevyMeasure`,
  `ProbabilityTheory.gtsLevyMeasure_kobol`.

## References

* A. H. Nzokem, *Comparing Bitcoin and Ethereum tail behavior via Q-Q analysis of cryptocurrency
  returns*, arXiv:2507.01983 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### 1. Characteristic exponent and PRM subordinator decomposition -/

section SubordinatorAndCharExp

/-- GTS characteristic exponent
`i μ ξ + α₊ Γ(-β₊) ((λ₊ - i ξ)^β₊ - λ₊^β₊) + α₋ Γ(-β₋) ((λ₋ + i ξ)^β₋ - λ₋^β₋)`. -/
def gtsCharExp (p : GTSParameters) (ξ : ℝ) : ℂ :=
  Complex.I * p.μ * ξ +
    p.αPos * Complex.Gamma (-p.βPos) *
      (((p.lamPos : ℂ) - Complex.I * ξ) ^ (p.βPos : ℂ) - (p.lamPos : ℂ) ^ (p.βPos : ℂ)) +
    p.αNeg * Complex.Gamma (-p.βNeg) *
      (((p.lamNeg : ℂ) + Complex.I * ξ) ^ (p.βNeg : ℂ) - (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))

/-- Definitional unfolding of `gtsCharExp`. -/
theorem gtsCharExp_def (p : GTSParameters) (ξ : ℝ) :
    gtsCharExp p ξ =
      Complex.I * p.μ * ξ +
        p.αPos * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * ξ) ^ (p.βPos : ℂ) - (p.lamPos : ℂ) ^ (p.βPos : ℂ)) +
        p.αNeg * Complex.Gamma (-p.βNeg) *
          (((p.lamNeg : ℂ) + Complex.I * ξ) ^ (p.βNeg : ℂ) - (p.lamNeg : ℂ) ^ (p.βNeg : ℂ)) :=
  rfl

/-- Evaluation of `gtsCharExp` at frequency `0`. -/
@[simp, grind =]
theorem gtsCharExp_zero (p : GTSParameters) : gtsCharExp p 0 = 0 := by simp [gtsCharExp_def]

/-- Measurability of the jump-size sum functional on a measurable set `A ⊆ ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_prmJumpSum {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal p.2 ∂ω) := by
  have hm := Measure.measurable_lintegral
    (f := A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2))
    ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hA)
  convert hm using 1; ext ω; exact (lintegral_indicator hA _).symm

/-- Global measurability of `prmSubordinator Q t` for arbitrary `Q` and `t`. -/
@[fun_prop]
theorem measurable_prmSubordinator_uncond (Q : Measure ℝ) (t : ℝ) :
    Measurable (prmSubordinator Q t) := by
  classical
  by_cases h : IsSubordinatorLevyMeasure Q ∧ 0 ≤ t
  · have hS : MeasurableSet {ω : Measure (ℝ × ℝ) |
        ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞} := by
      rw [show {ω : Measure (ℝ × ℝ) |
          ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞} =
          ⋂ n : ℕ, {ω | ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞} by
        ext; simp]
      exact MeasurableSet.iInter fun n ↦
        measurableSet_lt (measurable_prmJumpSum (measurableSet_Ioc.prod measurableSet_Ioi))
          measurable_const
    have hfun : prmSubordinator Q t = {ω : Measure (ℝ × ℝ) |
        ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞}.indicator
        (fun ω ↦ (∫⁻ p in Ioc 0 t ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω).toReal) := by
      ext ω; rw [prmSubordinator_def]; by_cases hω :
          ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞
      · rw [ite_eq_left ⟨h.1, h.2, hω⟩, indicator_of_mem hω]
      · rw [ite_eq_right fun hc ↦ hω hc.2.2, indicator_of_notMem hω]
    rw [hfun]
    exact (measurable_prmJumpSum
      (measurableSet_Ioc.prod measurableSet_Ioi)).ennreal_toReal.indicator hS
  · have hfun : prmSubordinator Q t = fun _ ↦ 0 := by
      ext ω; rw [prmSubordinator_def]; exact ite_eq_right fun hc ↦ h ⟨hc.1, hc.2.1⟩
    rw [hfun]; exact measurable_const

/-- Marginal law of the GTS Lévy process at time `t`, realized as the pushforward of the product
of canonical Poisson random measure laws for `gtsPosLevyMeasure p` and `gtsNegLevyMeasure p`. -/
def gtsMeasure (p : GTSParameters) (t : ℝ) : Measure ℝ :=
  let PPos := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsPosLevyMeasure p)).poissonLaw
  let PNeg := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsNegLevyMeasure p)).poissonLaw
  (PPos.prod PNeg).map fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
    p.μ * t + prmSubordinator (gtsPosLevyMeasure p) t q.1 -
      prmSubordinator (gtsNegLevyMeasure p) t q.2

/-- Definitional unfolding of `gtsMeasure`. -/
theorem gtsMeasure_def (p : GTSParameters) (t : ℝ) :
    gtsMeasure p t =
      let PPos := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsPosLevyMeasure p)).poissonLaw
      let PNeg := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsNegLevyMeasure p)).poissonLaw
      (PPos.prod PNeg).map fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        p.μ * t + prmSubordinator (gtsPosLevyMeasure p) t q.1 -
          prmSubordinator (gtsNegLevyMeasure p) t q.2 := rfl

/-- `gtsMeasure p t` is a probability measure on `ℝ` for every `p : GTSParameters` and `t : ℝ`. -/
instance isProbabilityMeasure_gtsMeasure (p : GTSParameters) (t : ℝ) :
    IsProbabilityMeasure (gtsMeasure p t) := by
  rw [gtsMeasure_def]
  have hm : Measurable fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      p.μ * t + prmSubordinator (gtsPosLevyMeasure p) t q.1 -
        prmSubordinator (gtsNegLevyMeasure p) t q.2 :=
    (measurable_const.add ((measurable_prmSubordinator_uncond _ t).comp measurable_fst)).sub
      ((measurable_prmSubordinator_uncond _ t).comp measurable_snd)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- **Independent subordinator decomposition of GTS processes**: existence of independent zero-drift
càdlàg subordinators `XPos, XNeg` with Lévy measures `gtsPosLevyMeasure p` and
`gtsNegLevyMeasure p` such that `Y t ω = p.μ * t + XPos t ω - XNeg t ω` is a càdlàg Lévy process
with marginal law `gtsMeasure p t` for all `t ≥ 0`. -/
theorem exists_independent_gts_subordinator_decomposition {p : GTSParameters}
    (hβPos0 : 0 ≤ p.βPos) (hβPos1 : p.βPos < 1)
    (hβNeg0 : 0 ≤ p.βNeg) (hβNeg1 : p.βNeg < 1)
    (hαPos : 0 ≤ p.αPos) (hαNeg : 0 ≤ p.αNeg)
    (hlamPos : 0 < p.lamPos) (hlamNeg : 0 < p.lamNeg) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (XPos XNeg : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasZeroDriftSubordinatorLaw P XPos (gtsPosLevyMeasure p) ∧
      HasZeroDriftSubordinatorLaw P XNeg (gtsNegLevyMeasure p) ∧
      IndepFun (fun (ω : Ω) (t : ℝ≥0) ↦ XPos (t : ℝ) ω)
        (fun (ω : Ω) (t : ℝ≥0) ↦ XNeg (t : ℝ) ω) P ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → IndepFun (XPos s) (XNeg t) P) ∧
      IsLevyProcess P (fun t ω ↦ p.μ * t + XPos t ω - XNeg t ω) ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t →
        P.map (fun ω ↦ p.μ * t + XPos t ω - XNeg t ω) = gtsMeasure p t := by
  have hp : p.IsFiniteVar :=
    ⟨hβPos0, hβPos1, hβNeg0, hβNeg1, hαPos, hαNeg, hlamPos.le, hlamNeg.le⟩
  have hQPos := isSubordinatorLevyMeasure_gtsPosLevyMeasure hp (Or.inr (Or.inl hlamPos))
  have hQNeg := isSubordinatorLevyMeasure_gtsNegLevyMeasure hp (Or.inr (Or.inl hlamNeg))
  let PPos := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsPosLevyMeasure p)).poissonLaw
  let PNeg := ((volume.restrict (Ioi (0 : ℝ))).prod (gtsNegLevyMeasure p)).poissonLaw
  have hLPos := hasZeroDriftSubordinatorLaw_prmSubordinator hQPos
  have hLNeg := hasZeroDriftSubordinatorLaw_prmSubordinator hQNeg
  have hLevyDiff : IsLevyProcess (PPos.prod PNeg)
      (fun t (q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦
        prmSubordinator (gtsPosLevyMeasure p) t q.1 -
          prmSubordinator (gtsNegLevyMeasure p) t q.2) := by
    simpa only [sub_eq_add_neg] using
      isLevyProcess_prod_add hLPos.1.isLevyProcess (isLevyProcess_neg hLNeg.1.isLevyProcess)
  have hLevyY : IsLevyProcess (PPos.prod PNeg)
      (fun t (q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦
        p.μ * t + prmSubordinator (gtsPosLevyMeasure p) t q.1 -
          prmSubordinator (gtsNegLevyMeasure p) t q.2) := by
    convert isLevyProcess_add_mul_const hLevyDiff p.μ using 1
    ext t q
    simp only [smul_eq_mul]
    ring
  exact ⟨_, inferInstance, PPos.prod PNeg,
    fun t q ↦ prmSubordinator (gtsPosLevyMeasure p) t q.1,
    fun t q ↦ prmSubordinator (gtsNegLevyMeasure p) t q.2,
    inferInstance,
    hLPos.comp_measurePreserving (P := PPos.prod PNeg) MeasureTheory.measurePreserving_fst,
    hLNeg.comp_measurePreserving (P := PPos.prod PNeg) MeasureTheory.measurePreserving_snd,
    indepFun_prod_fst_snd_process (fun _ ht ↦ hLPos.1.isLevyProcess.measurable_eval ht)
      (fun _ ht ↦ hLNeg.1.isLevyProcess.measurable_eval ht),
    fun _ _ hs ht ↦ indepFun_prod_eval (fun _ hr ↦ hLPos.1.isLevyProcess.measurable_eval hr)
      (fun _ hr ↦ hLNeg.1.isLevyProcess.measurable_eval hr) hs ht,
    hLevyY, fun _ _ ↦ rfl⟩

private lemma ne_zero_of_re_pos_gts {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma integral_Ioi_rpow_mul_exp_neg_cexp_gts {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (v : ℝ) :
    ∫ x in Ioi (0 : ℝ),
      ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) =
      (Real.Gamma a : ℂ) * ((r : ℂ) - Complex.I * v) ^ (-(a : ℂ)) := by
  have hcf := TauCeti.Probability.charFun_gammaMeasure ha hr v
  rw [charFun_apply_real, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr,
    show ∫ x in Ioi (0 : ℝ), (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) •
        Complex.exp ((v : ℂ) * x * Complex.I) = ((r ^ a / Real.Gamma a : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * v * x) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.real_smul, show (v : ℂ) * x * Complex.I = Complex.I * v * x by ring]
      push_cast; ring] at hcf
  have hΓ : (Real.Gamma a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  have hra : ((r ^ a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr a).ne'
  have h1 := congrArg (((Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹) * ·) hcf
  rw [← mul_assoc, show (Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹ *
      ((r ^ a / Real.Gamma a : ℝ) : ℂ) = 1 by push_cast; field_simp [hΓ, hra], one_mul] at h1
  rw [h1, mul_assoc]; congr 1
  have hz_ne : (1 - Complex.I * (v : ℂ) / r) ≠ 0 :=
    ne_zero_of_re_pos_gts (by simp [Complex.div_ofReal_re])
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hprod : (r : ℂ) * (1 - Complex.I * v / r) = (r : ℂ) - Complex.I * v := by field_simp [hr_ne]
  rw [show ((r ^ a : ℝ) : ℂ)⁻¹ = Complex.exp (Complex.log (r : ℂ) * (-(a : ℂ))) by
        rw [← Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_neg, Complex.ofReal_cpow hr.le],
    Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (hprod ▸ mul_ne_zero hr_ne hz_ne), ← hprod,
    Complex.log_ofReal_mul hr hz_ne, Complex.ofReal_log hr.le]; congr 1; ring

private lemma neg_subordinatorCharExponent_oneSided_eq_intervalIntegral {α β lam : ℝ}
    (hα : 0 < α) (hβ1 : β < 1) (hlam : 0 < lam) (u : ℝ) :
    -subordinatorCharExponent (volume.withDensity fun x ↦
        ENNReal.ofReal (if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + β) else 0)) u =
      ∫ v in (0 : ℝ)..u, (Complex.I * (α : ℂ) * (Real.Gamma (1 - β) : ℂ)) *
        ((lam : ℂ) - Complex.I * v) ^ ((β - 1 : ℝ) : ℂ) := by
  let dens : ℝ → ℝ := fun x ↦ if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + β) else 0
  have hdens_nn : ∀ x, 0 ≤ dens x := fun x ↦ by dsimp [dens]; split_ifs <;> positivity
  have hdens_m : Measurable dens := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  let Q := volume.withDensity fun x ↦ ENNReal.ofReal (dens x)
  have hQ_eq : (volume.withDensity fun x ↦
      ENNReal.ofReal (if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + β) else 0)) = Q := rfl
  have hsub_eq : -subordinatorCharExponent Q u =
      ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * u * x) - 1) ∂Q := by
    rw [subordinatorCharExponent_def, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hQ_eq, hsub_eq, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (dens x))
      hdens_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hiter : (∫ x in Ioi (0 : ℝ),
        (ENNReal.ofReal (dens x)).toReal • (Complex.exp (Complex.I * u * x) - 1)) =
      ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (hdens_nn x), show dens x = α * Real.exp (-lam * x) / x ^ (1 + β) by
        dsimp [dens]; exact ite_eq_left hx,
      Complex.real_smul,
      show Complex.exp (Complex.I * u * x) - 1 =
        ∫ v in (0 : ℝ)..u, Complex.I * (x : ℂ) * Complex.exp (Complex.I * v * x) by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun w : ℝ ↦ Complex.exp (Complex.I * w * x))
          (fun v _ ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using
            (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).mul_const
              (x : ℂ)).cexp)
          ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _)]; simp,
      ← intervalIntegral.integral_const_mul]
    have hpowC : (x : ℂ) / ((x ^ (1 + β) : ℝ) : ℂ) = ((x ^ (-β) : ℝ) : ℂ) := by
      exact_mod_cast (by
        simpa [Real.rpow_one, sub_add_cancel_left] using (Real.rpow_sub hx 1 (1 + β)).symm :
        x / x ^ (1 + β) = x ^ (-β))
    refine intervalIntegral.integral_congr fun v _ ↦ ?_; push_cast; rw [← hpowC]; ring_nf
  have hprod_int (a b : ℝ) :
      Integrable (fun q : ℝ × ℝ ↦ (Complex.I * (α : ℂ)) *
          (((q.1 ^ (-β) * Real.exp (-(lam * q.1)) : ℝ) : ℂ) * Complex.exp (Complex.I * q.2 * q.1)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc a b))) := by
    have hx_int : IntegrableOn (fun x : ℝ ↦ α * (x ^ (-β) * Real.exp (-(lam * x)))) (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -β) (b := lam)
        (by linarith) one_pos hlam).congr_fun
        (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul α
    have hmeas : Measurable (fun q : ℝ × ℝ ↦ (Complex.I * (α : ℂ)) *
        (((q.1 ^ (-β) * Real.exp (-(lam * q.1)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * q.2 * q.1))) := by
      fun_prop
    refine (hx_int.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b))).mono' hmeas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with q ⟨hx, _⟩
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_pos (Real.exp_pos _)]
    rw [show Complex.I * (q.2 : ℂ) * (q.1 : ℂ) = ((q.2 * q.1 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  have hswap : (∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x))) =
      ∫ v in (0 : ℝ)..u, ∫ x in Ioi (0 : ℝ), (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    rcases le_total 0 u with hu | hu
    · rw [intervalIntegral.integral_of_le hu,
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_le hu]
      exact integral_integral_swap (hprod_int 0 u)
    · rw [intervalIntegral.integral_of_ge hu,
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_ge hu,
        integral_neg]
      exact congrArg Neg.neg (integral_integral_swap (hprod_int u 0))
  rw [hiter, hswap]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hinner := integral_Ioi_rpow_mul_exp_neg_cexp_gts (a := 1 - β) (r := lam)
    (by linarith) hlam v
  rw [show (1 - β : ℝ) - 1 = -β by ring] at hinner
  rw [integral_const_mul, hinner,
    show -((1 - β : ℝ) : ℂ) = ((β - 1 : ℝ) : ℂ) by push_cast; ring]; ring

/-- Closed-form negated subordinator Fourier exponent for one-sided GTS jump laws. -/
theorem neg_subordinatorCharExponent_oneSided {α β lam : ℝ}
    (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (u : ℝ) :
    -subordinatorCharExponent (volume.withDensity fun x ↦
        ENNReal.ofReal (if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + β) else 0)) u =
      (α : ℂ) * Complex.Gamma (-β) *
        (((lam : ℂ) - Complex.I * u) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hQ0 : (volume.withDensity fun x ↦ ENNReal.ofReal
        (if 0 < x then (0 : ℝ) * Real.exp (-lam * x) / x ^ (1 + β) else 0)) = 0 :=
      (withDensity_congr_ae (ae_of_all _ fun _ ↦ by simp)).trans withDensity_zero
    rw [hQ0]
    simp [subordinatorCharExponent_def]
  · rw [neg_subordinatorCharExponent_oneSided_eq_intervalIntegral hα_pos hβ1 hlam u]
    have hΓ_rel : Complex.Gamma (-(β : ℂ)) * (β : ℂ) = -(Real.Gamma (1 - β) : ℂ) := by
      have h1 := Complex.Gamma_add_one (-(β : ℂ)) (by exact_mod_cast (neg_ne_zero.mpr hβ0.ne'))
      rw [show -(β : ℂ) + 1 = ((1 - β : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at h1
      linear_combination h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ (α : ℂ) * Complex.Gamma (-β) * ((lam : ℂ) - Complex.I * w) ^ (β : ℂ))
      (f' := fun v : ℝ ↦ (Complex.I * (α : ℂ) * (Real.Gamma (1 - β) : ℂ)) *
        ((lam : ℂ) - Complex.I * v) ^ ((β - 1 : ℝ) : ℂ)) (a := (0 : ℝ)) (b := u)
      (fun v _ ↦ by
        have hlin : HasDerivAt (fun w : ℝ ↦ (lam : ℂ) - Complex.I * (w : ℂ)) (-Complex.I) v := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).const_sub
            (lam : ℂ)
        have hcomp := (((hasDerivAt_id ((lam : ℂ) - Complex.I * v)).cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hlam]))) (c := (β : ℂ))).scomp v
            hlin).const_mul ((α : ℂ) * Complex.Gamma (-β))
        simp only [Function.comp_def, smul_eq_mul, id_eq, mul_one] at hcomp; convert hcomp using 1
        rw [show ((β - 1 : ℝ) : ℂ) = (β : ℂ) - 1 by push_cast; ring]
        linear_combination Complex.I * (α : ℂ) * ((lam : ℂ) - Complex.I * v) ^ ((β : ℂ) - 1) *
          hΓ_rel)
      ((continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const fun _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hlam])))).intervalIntegrable _ _)
    rw [hftc]; simp only [Complex.ofReal_zero, mul_zero, sub_zero, mul_sub]

/-- Characteristic function of `gtsMeasure p t` expressed via `subordinatorCharExponent`. -/
theorem charFun_gtsMeasure_eq_cexp_subordinatorCharExponent {p : GTSParameters}
    (hQPos : IsSubordinatorLevyMeasure (gtsPosLevyMeasure p))
    (hQNeg : IsSubordinatorLevyMeasure (gtsNegLevyMeasure p))
    {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    charFun (gtsMeasure p t) ξ =
      Complex.exp ((t : ℂ) * (Complex.I * p.μ * ξ +
        (-subordinatorCharExponent (gtsPosLevyMeasure p) ξ) +
        (-subordinatorCharExponent (gtsNegLevyMeasure p) (-ξ)))) := by
  have hm : Measurable fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      p.μ * t + prmSubordinator (gtsPosLevyMeasure p) t q.1 -
        prmSubordinator (gtsNegLevyMeasure p) t q.2 :=
    (measurable_const.add ((measurable_prmSubordinator_uncond _ t).comp measurable_fst)).sub
      ((measurable_prmSubordinator_uncond _ t).comp measurable_snd)
  rw [gtsMeasure_def, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have hsplit : (fun q : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        Complex.exp ((ξ : ℂ) * (p.μ * t + prmSubordinator (gtsPosLevyMeasure p) t q.1 -
          prmSubordinator (gtsNegLevyMeasure p) t q.2 : ℝ) * Complex.I)) =
      fun q ↦ Complex.exp (Complex.I * p.μ * t * ξ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (prmSubordinator (gtsPosLevyMeasure p) t q.1 : ℂ)) *
        Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) *
          (prmSubordinator (gtsNegLevyMeasure p) t q.2 : ℂ))) := by
    ext q; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, integral_const_mul,
    MeasureTheory.integral_prod_mul
      (fun ω ↦ Complex.exp (Complex.I * (ξ : ℂ) * (prmSubordinator (gtsPosLevyMeasure p) t ω : ℂ)))
      (fun ω ↦ Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) *
        (prmSubordinator (gtsNegLevyMeasure p) t ω : ℂ))),
    charFun_prmSubordinator hQPos ht ξ, charFun_prmSubordinator hQNeg ht (-ξ),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- **Characteristic function of `gtsMeasure p t`**: for `0 < β₊, β₋ < 1`, `0 ≤ α₊, α₋`,
`0 < λ₊, λ₋`, and `t ≥ 0`, `charFun (gtsMeasure p t) ξ = exp (t * gtsCharExp p ξ)`. -/
theorem charFun_gtsMeasure {p : GTSParameters}
    (hβPos0 : 0 < p.βPos) (hβPos1 : p.βPos < 1)
    (hβNeg0 : 0 < p.βNeg) (hβNeg1 : p.βNeg < 1)
    (hαPos : 0 ≤ p.αPos) (hαNeg : 0 ≤ p.αNeg)
    (hlamPos : 0 < p.lamPos) (hlamNeg : 0 < p.lamNeg)
    {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    charFun (gtsMeasure p t) ξ = Complex.exp (t * gtsCharExp p ξ) := by
  have hp : p.IsFiniteVar :=
    ⟨hβPos0.le, hβPos1, hβNeg0.le, hβNeg1, hαPos, hαNeg, hlamPos.le, hlamNeg.le⟩
  rw [charFun_gtsMeasure_eq_cexp_subordinatorCharExponent
    (isSubordinatorLevyMeasure_gtsPosLevyMeasure hp (Or.inr (Or.inl hlamPos)))
    (isSubordinatorLevyMeasure_gtsNegLevyMeasure hp (Or.inr (Or.inl hlamNeg)))
    ht ξ, gtsPosLevyMeasure_def,
    neg_subordinatorCharExponent_oneSided hαPos hβPos0 hβPos1 hlamPos ξ,
    gtsNegLevyMeasure_def,
    neg_subordinatorCharExponent_oneSided hαNeg hβNeg0 hβNeg1 hlamNeg (-ξ), gtsCharExp_def]
  congr 2
  rw [show (p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) = (p.lamNeg : ℂ) + Complex.I * ξ by
    push_cast; ring]

/-- **Characteristic function of difference of independent GTS subordinators**: for any probability
space and measurable independent `XPos, XNeg` whose characteristic functions match
`gtsPosLevyMeasure p` and `gtsNegLevyMeasure p`, the law of `p.μ + XPos - XNeg` has characteristic
function `exp (gtsCharExp p ξ)`. -/
theorem charFun_sub_eq_cexp_gtsCharExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : GTSParameters}
    (hβPos0 : 0 < p.βPos) (hβPos1 : p.βPos < 1)
    (hβNeg0 : 0 < p.βNeg) (hβNeg1 : p.βNeg < 1)
    (hαPos : 0 ≤ p.αPos) (hαNeg : 0 ≤ p.αNeg)
    (hlamPos : 0 < p.lamPos) (hlamNeg : 0 < p.lamNeg)
    {XPos XNeg : Ω → ℝ} (hXm1 : AEMeasurable XPos P) (hXm2 : AEMeasurable XNeg P)
    (hind : IndepFun XPos XNeg P) {ξ : ℝ}
    (hPos : charFun (P.map XPos) ξ =
      Complex.exp (-subordinatorCharExponent (gtsPosLevyMeasure p) ξ))
    (hNeg : charFun (P.map XNeg) ξ =
      Complex.exp (-subordinatorCharExponent (gtsNegLevyMeasure p) ξ)) :
    charFun (P.map (fun ω ↦ p.μ + XPos ω - XNeg ω)) ξ = Complex.exp (gtsCharExp p ξ) := by
  have hadd : P.map (XPos + -XNeg) = P.map XPos ∗ P.map (-XNeg) :=
    hind.neg_right.map_add_eq_map_conv_map₀ hXm1 hXm2.neg
  have hmap_add : P.map (fun ω ↦ p.μ + XPos ω - XNeg ω) =
      (P.map (XPos + -XNeg)).map (fun z : ℝ ↦ p.μ + z) := by
    rw [(measurable_const_add p.μ).aemeasurable.map_map_of_aemeasurable (hXm1.add hXm2.neg)]
    congr 1; ext ω; simp; ring
  have hdrift : charFun ((P.map (XPos + -XNeg)).map (fun z : ℝ ↦ p.μ + z)) ξ =
      Complex.exp (Complex.I * p.μ * ξ) * charFun (P.map (XPos + -XNeg)) ξ := by
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (measurable_const_add p.μ).aemeasurable (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hneg_cf : charFun (P.map (-XNeg)) ξ = star (charFun (P.map XNeg) ξ) := by
    rw [charFun_apply_real, charFun_apply_real, integral_map hXm2.neg (by fun_prop),
      integral_map hXm2 (by fun_prop), Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change Complex.exp ((ξ : ℂ) * ((-XNeg ω : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp ((ξ : ℂ) * (XNeg ω : ℂ) * Complex.I))
    rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
  have hstar_sub : starRingEnd ℂ (subordinatorCharExponent (gtsNegLevyMeasure p) ξ) =
      subordinatorCharExponent (gtsNegLevyMeasure p) (-ξ) := by
    rw [subordinatorCharExponent_def, subordinatorCharExponent_def, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    change starRingEnd ℂ (1 - Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) =
      1 - Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ))
    rw [map_sub, map_one, ← Complex.exp_conj]; congr 2; simp [mul_comm]
  have : IsProbabilityMeasure (P.map XPos) :=
    (Measure.isProbabilityMeasure_map_iff hXm1).mpr inferInstance
  have : IsProbabilityMeasure (P.map (-XNeg)) :=
    (Measure.isProbabilityMeasure_map_iff hXm2.neg).mpr inferInstance
  rw [hmap_add, hdrift, hadd, charFun_conv, hPos, hneg_cf, hNeg,
    Complex.star_def, ← Complex.exp_conj, map_neg, hstar_sub,
    gtsPosLevyMeasure_def, neg_subordinatorCharExponent_oneSided hαPos hβPos0 hβPos1 hlamPos ξ,
    gtsNegLevyMeasure_def, neg_subordinatorCharExponent_oneSided hαNeg hβNeg0 hβNeg1 hlamNeg (-ξ),
    ← Complex.exp_add, ← Complex.exp_add, gtsCharExp_def]
  congr 1
  rw [show (p.lamNeg : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) = (p.lamNeg : ℂ) + Complex.I * ξ by
    push_cast; ring]
  ring

end SubordinatorAndCharExp

/-! ### 2. Subclass bridges: CGMY, Bilateral Gamma, and KoBoL -/

section Subclasses

/-- **CGMY Lévy measure bridge**: `gtsLevyMeasure ⟨0, Y, Y, C, C, M, G⟩ = cgmyLevyMeasure C G M Y`.
-/
theorem gtsLevyMeasure_cgmy {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M) (hY : Y < 2) :
    gtsLevyMeasure ⟨0, Y, Y, C, C, M, G⟩ = cgmyLevyMeasure C G M Y := by
  rw [gtsLevyMeasure_def, cgmyLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gtsLevyDensity_of_neg _ hx, cgmyLevyDensity_of_neg hC hG hM hY hx]
    simp only [neg_mul]
  · simp
  · rw [gtsLevyDensity_of_pos _ hx, cgmyLevyDensity_of_pos hC hG hM hY hx]
    simp only [neg_mul]

/-- **CGMY characteristic exponent bridge**:
`gtsCharExp ⟨0, Y, Y, C, C, M, G⟩ ξ = cgmyCharExp C G M Y ξ`. -/
theorem gtsCharExp_cgmy (C G M Y ξ : ℝ) :
    gtsCharExp ⟨0, Y, Y, C, C, M, G⟩ ξ = cgmyCharExp C G M Y ξ := by
  rw [gtsCharExp_def, cgmyCharExp_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  ring

/-- Bilateral Gamma characteristic exponent (`β₊ = β₋ = 0` limit of GTS):
`i μ ξ - α₊ log (1 - i ξ / λ₊) - α₋ log (1 + i ξ / λ₋)`. -/
def gtsBilateralGammaCharExp (p : GTSParameters) (ξ : ℝ) : ℂ :=
  Complex.I * p.μ * ξ -
    p.αPos * Complex.log (1 - Complex.I * ξ / p.lamPos) -
    p.αNeg * Complex.log (1 + Complex.I * ξ / p.lamNeg)

/-- Definitional unfolding of `gtsBilateralGammaCharExp`. -/
theorem gtsBilateralGammaCharExp_def (p : GTSParameters) (ξ : ℝ) :
    gtsBilateralGammaCharExp p ξ =
      Complex.I * p.μ * ξ -
        p.αPos * Complex.log (1 - Complex.I * ξ / p.lamPos) -
        p.αNeg * Complex.log (1 + Complex.I * ξ / p.lamNeg) := rfl

private lemma neg_subordinatorCharExponent_gamma_gts {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (u : ℝ) :
    -subordinatorCharExponent (volume.withDensity fun x ↦
        ENNReal.ofReal (if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + (0 : ℝ)) else 0)) u =
      -(α : ℂ) * Complex.log (1 - Complex.I * u / lam) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hQ0 : (volume.withDensity fun x ↦ ENNReal.ofReal
        (if 0 < x then (0 : ℝ) * Real.exp (-lam * x) / x ^ (1 + (0 : ℝ)) else 0)) = 0 :=
      (withDensity_congr_ae (ae_of_all _ fun _ ↦ by simp)).trans withDensity_zero
    rw [hQ0]
    simp [subordinatorCharExponent_def]
  · rw [neg_subordinatorCharExponent_oneSided_eq_intervalIntegral hα_pos zero_lt_one hlam u]
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hne : ∀ v : ℝ, (lam : ℂ) - Complex.I * v ≠ 0 :=
      fun v ↦ ne_zero_of_re_pos_gts (by simp [hlam])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ -(α : ℂ) * Complex.log (1 - Complex.I * w / lam))
      (f' := fun v : ℝ ↦ (Complex.I * (α : ℂ) * (Real.Gamma (1 - (0 : ℝ)) : ℂ)) *
        ((lam : ℂ) - Complex.I * v) ^ (((0 : ℝ) - 1 : ℝ) : ℂ))
      (a := (0 : ℝ)) (b := u)
      (fun v _ ↦ by
        have hlin :
            HasDerivAt (fun w : ℝ ↦ (1 : ℂ) - Complex.I * (w : ℂ) / lam) (-Complex.I / lam) v := by
          simpa [neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
            Complex.I).div_const (lam : ℂ)).const_sub (1 : ℂ)
        have hcomp := ((Complex.hasDerivAt_log
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [Complex.div_ofReal_re])))).scomp v
            hlin).const_mul (-(α : ℂ))
        simp only [Function.comp_def, smul_eq_mul] at hcomp; convert hcomp using 1
        simp only [sub_zero, Real.Gamma_one, Complex.ofReal_one, mul_one, zero_sub,
          Complex.ofReal_neg, Complex.cpow_neg_one]
        rw [show (1 : ℂ) - Complex.I * v / lam = ((lam : ℂ) - Complex.I * v) / lam by
          field_simp [hlam_ne]]
        field_simp [hlam_ne, hne v])
      ((continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const fun _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hlam])))).intervalIntegrable _ _)
    rw [hftc]; simp

/-- **Bilateral Gamma characteristic function**: when `p.βPos = 0 ∧ p.βNeg = 0`, `0 ≤ α₊, α₋`,
`0 < λ₊, λ₋`, and `t ≥ 0`, `charFun (gtsMeasure p t) ξ = exp (t * gtsBilateralGammaCharExp p ξ)`.
-/
theorem charFun_gtsMeasure_bilateralGamma {p : GTSParameters}
    (hβ : p.βPos = 0 ∧ p.βNeg = 0)
    (hαPos : 0 ≤ p.αPos) (hαNeg : 0 ≤ p.αNeg)
    (hlamPos : 0 < p.lamPos) (hlamNeg : 0 < p.lamNeg)
    {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    charFun (gtsMeasure p t) ξ = Complex.exp (t * gtsBilateralGammaCharExp p ξ) := by
  have hp : p.IsFiniteVar :=
    ⟨by rw [hβ.1], by rw [hβ.1]; norm_num, by rw [hβ.2], by rw [hβ.2]; norm_num,
      hαPos, hαNeg, hlamPos.le, hlamNeg.le⟩
  rw [charFun_gtsMeasure_eq_cexp_subordinatorCharExponent
    (isSubordinatorLevyMeasure_gtsPosLevyMeasure hp (Or.inr (Or.inl hlamPos)))
    (isSubordinatorLevyMeasure_gtsNegLevyMeasure hp (Or.inr (Or.inl hlamNeg)))
    ht ξ, gtsPosLevyMeasure_def, hβ.1, neg_subordinatorCharExponent_gamma_gts hαPos hlamPos ξ,
    gtsNegLevyMeasure_def, hβ.2, neg_subordinatorCharExponent_gamma_gts hαNeg hlamNeg (-ξ),
    gtsBilateralGammaCharExp_def]
  congr 2
  rw [show (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / p.lamNeg = 1 + Complex.I * ξ / p.lamNeg by
    push_cast; ring]
  ring

/-- KoBoL (Koponen–Boyarchenko–Levendorskii) tempered stable Lévy density on `ℝ`. -/
def kobolLevyDensity (cPos cNeg ν lamPos lamNeg x : ℝ) : ℝ :=
  if 0 < x then cPos * Real.exp (-lamPos * x) / x ^ (1 + ν)
  else if x < 0 then cNeg * Real.exp (-lamNeg * |x|) / |x| ^ (1 + ν)
  else 0

/-- Definitional unfolding of `kobolLevyDensity`. -/
theorem kobolLevyDensity_def (cPos cNeg ν lamPos lamNeg x : ℝ) :
    kobolLevyDensity cPos cNeg ν lamPos lamNeg x =
      if 0 < x then cPos * Real.exp (-lamPos * x) / x ^ (1 + ν)
      else if x < 0 then cNeg * Real.exp (-lamNeg * |x|) / |x| ^ (1 + ν)
      else 0 := rfl

/-- KoBoL (Koponen–Boyarchenko–Levendorskii) tempered stable Lévy measure on `ℝ`. -/
def kobolLevyMeasure (cPos cNeg ν lamPos lamNeg : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (kobolLevyDensity cPos cNeg ν lamPos lamNeg x)

/-- Definitional unfolding of `kobolLevyMeasure`. -/
theorem kobolLevyMeasure_def (cPos cNeg ν lamPos lamNeg : ℝ) :
    kobolLevyMeasure cPos cNeg ν lamPos lamNeg =
      volume.withDensity fun x ↦ ENNReal.ofReal (kobolLevyDensity cPos cNeg ν lamPos lamNeg x) :=
  rfl

/-- **KoBoL Lévy measure bridge**: equal-index GTS (`β₊ = β₋ = ν`) recovers `kobolLevyMeasure`. -/
theorem gtsLevyMeasure_kobol (μ cPos cNeg ν lamPos lamNeg : ℝ) :
    gtsLevyMeasure ⟨μ, ν, ν, cPos, cNeg, lamPos, lamNeg⟩ =
      kobolLevyMeasure cPos cNeg ν lamPos lamNeg := by
  rw [gtsLevyMeasure_def, kobolLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [kobolLevyDensity_def, not_lt.mpr hx.le, hx]
  · simp [kobolLevyDensity_def]
  · simp [kobolLevyDensity_def, hx]

end Subclasses

end ProbabilityTheory
