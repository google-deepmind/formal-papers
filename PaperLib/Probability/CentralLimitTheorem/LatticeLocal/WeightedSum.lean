module

public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Petrov's Lattice Local Central Limit Theorem for Weighted Integer Sums

This module develops moment bounds, characteristic-function estimates, and Petrov's lattice local
central limit theorem for weighted convolutions of integer-valued probability mass functions on
`ℤ`:

1. **Moments and consecutive-atom lattice predicates for `PMF ℤ`**: definitions of the mean
   `pmfIntMean`, variance `pmfIntVar`, absolute third moment `pmfIntThirdAbsMoment`, finite
   third moment predicate `HasFiniteThirdMomentPMF`, and the consecutive-atom condition
   `HasConsecutiveAtomsPMF` (a strictly stronger sufficient condition for lattice span `1`, since
   e.g. support `{0, 2, 5}` has span `1` without consecutive atoms), together with positivity of
   variance under consecutive atoms.
2. **Characteristic function decay and third-moment Taylor expansion**: exponential quadratic
   decay `‖φ_μ(t)‖ ≤ exp(-c t^2)` on `[-π, π]` under `HasConsecutiveAtomsPMF` and the cubic
   Taylor bound `‖φ_μ(t) - (1 + i m t - (v + m^2) t^2 / 2)‖ ≤ C |t|^3` under
   `HasFiniteThirdMomentPMF`.
3. **Weighted convolution PMF and Petrov's local limit theorem**: construction of
   `weightedIntConvPMF` combining `n k` independent copies of `μ k` and one copy of `ν k` across
   `k : Fin m`, its characteristic function factorization `charFun_weightedIntConvPMF`, Petrov's
   lattice local limit theorem `tendsto_sqrt_var_mul_weightedIntConvPMF_zero_sub_gaussian`, and a
   concrete `m = 1` shifted Bernoulli witness.

## Main declarations

* `ProbabilityTheory.pmfIntMean`, `ProbabilityTheory.pmfIntVar`,
  `ProbabilityTheory.pmfIntThirdAbsMoment`: first, second central, and third absolute moments of
  a `ℤ`-valued `PMF`.
* `ProbabilityTheory.HasFiniteThirdMomentPMF`, `ProbabilityTheory.hasFiniteThirdMomentPMF_def`,
  `ProbabilityTheory.hasFiniteThirdMomentPMF_iff`: finite third absolute moment predicate.
* `ProbabilityTheory.HasConsecutiveAtomsPMF`, `ProbabilityTheory.hasConsecutiveAtomsPMF_def`,
  `ProbabilityTheory.hasConsecutiveAtomsPMF_iff`: existence of consecutive atoms `a, a + 1 ∈ ℤ`
  with positive probability.
* `ProbabilityTheory.pmfIntVar_pos_of_hasConsecutiveAtoms`: positivity of variance under finite
  third moment and consecutive atoms.
* `ProbabilityTheory.norm_charFun_pmfInt_le_exp_neg_mul_sq`,
  `ProbabilityTheory.norm_charFun_pmfInt_sub_quadratic_le`: Gaussian upper bound on `[-π, π]` and
  third-order Taylor expansion at `0` for characteristic functions of `PMF ℤ`.
* `ProbabilityTheory.weightedIntConvPMF`, `ProbabilityTheory.weightedIntConvPMF_zero`,
  `ProbabilityTheory.charFun_weightedIntConvPMF`: additive convolution of weighted `PMF ℤ`
  families and its characteristic function product formula.
* `ProbabilityTheory.tendsto_sqrt_var_mul_weightedIntConvPMF_zero_sub_gaussian`,
  `ProbabilityTheory.exists_weightedIntConvPMF_localCLT_nontrivial`: Petrov's lattice local
  central limit theorem at `0` and concrete `m = 1` witness.

## References

* Jochem Hoogendijk, Ivan Kryven, Rik Versendaal, *A limit theorem for the total progeny
  distribution of multi-type branching processes*, arXiv:2503.22518 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Moments and Consecutive-Atom Lattice Predicates for `PMF ℤ` -/

/-- Mean `∑' x : ℤ, (μ x).toReal * x` of an integer-valued probability mass function `μ`. -/
@[expose] noncomputable def pmfIntMean (μ : PMF ℤ) : ℝ :=
  ∑' x : ℤ, (μ x).toReal * (x : ℝ)

/-- Variance `∑' x : ℤ, (μ x).toReal * (x - pmfIntMean μ)^2` of an integer-valued probability mass
function `μ`. -/
@[expose] noncomputable def pmfIntVar (μ : PMF ℤ) : ℝ :=
  ∑' x : ℤ, (μ x).toReal * ((x : ℝ) - pmfIntMean μ) ^ 2

/-- Third absolute moment `∑' x : ℤ, (μ x).toReal * |x|^3` of an integer-valued probability mass
function `μ`. -/
@[expose] noncomputable def pmfIntThirdAbsMoment (μ : PMF ℤ) : ℝ :=
  ∑' x : ℤ, (μ x).toReal * |(x : ℝ)| ^ 3

/-- Predicate asserting that `μ : PMF ℤ` has finite third absolute moment. -/
@[expose] def HasFiniteThirdMomentPMF (μ : PMF ℤ) : Prop :=
  Summable fun x : ℤ ↦ (μ x).toReal * |(x : ℝ)| ^ 3

/-- Definitional unfolding of `HasFiniteThirdMomentPMF`. -/
theorem hasFiniteThirdMomentPMF_def (μ : PMF ℤ) :
    HasFiniteThirdMomentPMF μ = Summable fun x : ℤ ↦ (μ x).toReal * |(x : ℝ)| ^ 3 :=
  rfl

/-- Characterization of `HasFiniteThirdMomentPMF`. -/
@[simp, grind =]
theorem hasFiniteThirdMomentPMF_iff (μ : PMF ℤ) :
    HasFiniteThirdMomentPMF μ ↔ Summable fun x : ℤ ↦ (μ x).toReal * |(x : ℝ)| ^ 3 :=
  Iff.rfl

/-- Consecutive-atom condition asserting that `μ : PMF ℤ` assigns strictly positive probability to
two consecutive integers `a` and `a + 1`. This is a strictly stronger sufficient condition for
maximal lattice span `1` (for example, a distribution supported on `{0, 2, 5}` has span `1`
without consecutive atoms). -/
@[expose] def HasConsecutiveAtomsPMF (μ : PMF ℤ) : Prop :=
  ∃ a : ℤ, 0 < (μ a).toReal ∧ 0 < (μ (a + 1)).toReal

/-- Definitional unfolding of `HasConsecutiveAtomsPMF`. -/
theorem hasConsecutiveAtomsPMF_def (μ : PMF ℤ) :
    HasConsecutiveAtomsPMF μ = ∃ a : ℤ, 0 < (μ a).toReal ∧ 0 < (μ (a + 1)).toReal :=
  rfl

/-- Characterization of `HasConsecutiveAtomsPMF`. -/
theorem hasConsecutiveAtomsPMF_iff (μ : PMF ℤ) :
    HasConsecutiveAtomsPMF μ ↔ ∃ a : ℤ, 0 < (μ a).toReal ∧ 0 < (μ (a + 1)).toReal :=
  Iff.rfl

private lemma summable_pmfInt_toReal (μ : PMF ℤ) :
    Summable fun x : ℤ ↦ (μ x).toReal :=
  ENNReal.summable_toReal (by simp [μ.tsum_coe])

private lemma tsum_pmfInt_toReal (μ : PMF ℤ) :
    ∑' x : ℤ, (μ x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ μ.apply_ne_top x), μ.tsum_coe, ENNReal.toReal_one]

private lemma pmfIntVar_nonneg (μ : PMF ℤ) : 0 ≤ pmfIntVar μ :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

private lemma pmfIntThirdAbsMoment_nonneg (μ : PMF ℤ) : 0 ≤ pmfIntThirdAbsMoment μ :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3)

private lemma summable_pmfInt_mul_abs {μ : PMF ℤ} (h3 : HasFiniteThirdMomentPMF μ) :
    Summable fun x : ℤ ↦ (μ x).toReal * |(x : ℝ)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun x ↦ ?_) ((summable_pmfInt_toReal μ).add h3)
  have hle : |(x : ℝ)| ≤ 1 + |(x : ℝ)| ^ 3 := by
    by_cases hx : |(x : ℝ)| ≤ 1
    · linarith [pow_nonneg (abs_nonneg (x : ℝ)) 3]
    · push Not at hx
      have hsq : |(x : ℝ)| ≤ |(x : ℝ)| ^ 2 := by nlinarith
      have hcu : |(x : ℝ)| ^ 2 ≤ |(x : ℝ)| ^ 3 := by nlinarith
      linarith
  calc (μ x).toReal * |(x : ℝ)|
      ≤ (μ x).toReal * (1 + |(x : ℝ)| ^ 3) :=
        mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    _ = (μ x).toReal + (μ x).toReal * |(x : ℝ)| ^ 3 := by ring

private lemma summable_pmfInt_mul_id {μ : PMF ℤ} (h3 : HasFiniteThirdMomentPMF μ) :
    Summable fun x : ℤ ↦ (μ x).toReal * (x : ℝ) := by
  refine (summable_pmfInt_mul_abs h3).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

private lemma summable_pmfInt_mul_sq {μ : PMF ℤ} (h3 : HasFiniteThirdMomentPMF μ) :
    Summable fun x : ℤ ↦ (μ x).toReal * (x : ℝ) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (fun x ↦ ?_) ((summable_pmfInt_toReal μ).add h3)
  have hle : (x : ℝ) ^ 2 ≤ 1 + |(x : ℝ)| ^ 3 := by
    rw [← sq_abs (x : ℝ)]
    by_cases hx : |(x : ℝ)| ≤ 1
    · nlinarith [abs_nonneg (x : ℝ), pow_nonneg (abs_nonneg (x : ℝ)) 3]
    · push Not at hx
      nlinarith
  calc (μ x).toReal * (x : ℝ) ^ 2
      ≤ (μ x).toReal * (1 + |(x : ℝ)| ^ 3) :=
        mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    _ = (μ x).toReal + (μ x).toReal * |(x : ℝ)| ^ 3 := by ring

private lemma summable_pmfInt_mul_sub_mean_sq {μ : PMF ℤ} (h3 : HasFiniteThirdMomentPMF μ) :
    Summable fun x : ℤ ↦ (μ x).toReal * ((x : ℝ) - pmfIntMean μ) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (fun x ↦ ?_)
    (((summable_pmfInt_mul_sq h3).mul_left 2).add
      ((summable_pmfInt_toReal μ).mul_left (2 * (pmfIntMean μ) ^ 2)))
  have hsq : ((x : ℝ) - pmfIntMean μ) ^ 2 ≤ 2 * (x : ℝ) ^ 2 + 2 * (pmfIntMean μ) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℝ) + pmfIntMean μ)]
  calc (μ x).toReal * ((x : ℝ) - pmfIntMean μ) ^ 2
      ≤ (μ x).toReal * (2 * (x : ℝ) ^ 2 + 2 * (pmfIntMean μ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    _ = 2 * ((μ x).toReal * (x : ℝ) ^ 2) + 2 * (pmfIntMean μ) ^ 2 * (μ x).toReal := by ring

private lemma tsum_pmfInt_mul_sq_eq_var_add_mean_sq {μ : PMF ℤ} (h3 : HasFiniteThirdMomentPMF μ) :
    ∑' x : ℤ, (μ x).toReal * (x : ℝ) ^ 2 = pmfIntVar μ + pmfIntMean μ ^ 2 := by
  have h1 := summable_pmfInt_mul_sq h3
  have h2 := (summable_pmfInt_mul_id h3).mul_left (2 * pmfIntMean μ)
  have h3' := (summable_pmfInt_toReal μ).mul_left (pmfIntMean μ ^ 2)
  have hvar : pmfIntVar μ =
      (∑' x : ℤ, (μ x).toReal * (x : ℝ) ^ 2) -
        2 * pmfIntMean μ * (∑' x : ℤ, (μ x).toReal * (x : ℝ)) +
        pmfIntMean μ ^ 2 * (∑' x : ℤ, (μ x).toReal) := by
    have hexp : (fun x : ℤ ↦ (μ x).toReal * ((x : ℝ) - pmfIntMean μ) ^ 2) =
        fun x : ℤ ↦
          ((μ x).toReal * (x : ℝ) ^ 2 - 2 * pmfIntMean μ * ((μ x).toReal * (x : ℝ))) +
            pmfIntMean μ ^ 2 * (μ x).toReal := by
      ext x; ring
    rw [pmfIntVar, hexp, (h1.sub h2).tsum_add h3', h1.tsum_sub h2, tsum_mul_left, tsum_mul_left]
  rw [hvar, tsum_pmfInt_toReal]
  dsimp only [pmfIntMean]
  ring

/-- Any `PMF ℤ` with finite third moment and two consecutive atoms `a, a + 1` of positive mass has
strictly positive variance. -/
theorem pmfIntVar_pos_of_hasConsecutiveAtoms {μ : PMF ℤ}
    (h3 : HasFiniteThirdMomentPMF μ) (hcons : HasConsecutiveAtomsPMF μ) :
    0 < pmfIntVar μ := by
  obtain ⟨a, ha, ha1⟩ := hcons
  let f : ℤ → ℝ := fun x ↦ (μ x).toReal * ((x : ℝ) - pmfIntMean μ) ^ 2
  have hf_nonneg : ∀ x : ℤ, 0 ≤ f x := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hne : a ≠ a + 1 := by omega
  have hle : f a + f (a + 1) ≤ pmfIntVar μ := by
    have hsum := (summable_pmfInt_mul_sub_mean_sq h3).sum_le_tsum ({a, a + 1} : Finset ℤ)
      (fun x _ ↦ hf_nonneg x)
    rwa [Finset.sum_pair hne] at hsum
  have hpair_pos : 0 < f a + f (a + 1) := by
    by_cases hzero : (a : ℝ) - pmfIntMean μ = 0
    · have h1 : ((a + 1 : ℤ) : ℝ) - pmfIntMean μ = 1 := by push_cast; linarith
      have hf1 : 0 < f (a + 1) := by dsimp only [f]; rw [h1]; nlinarith
      linarith [hf_nonneg a]
    · have hfa : 0 < f a := mul_pos ha (sq_pos_of_ne_zero hzero)
      linarith [hf_nonneg (a + 1)]
  exact lt_of_lt_of_le hpair_pos hle

/-! ### Characteristic Function Decay and Cubic Taylor Expansion -/

private lemma charFun_pmfInt_eq_tsum (μ : PMF ℤ) (t : ℝ) :
    charFun (μ.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      ∑' x : ℤ, ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  have hcast : Measurable (fun x : ℤ ↦ (x : ℝ)) := measurable_of_countable _
  rw [charFun_apply_real, integral_map hcast.aemeasurable (by fun_prop)]
  have hint : Integrable
      (fun x : ℤ ↦ Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I)) μ.toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [show (t : ℂ) * ((x : ℝ) : ℂ) * Complex.I =
        ((t * (x : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [MeasureTheory.integral_countable hint]
  refine tsum_congr fun x ↦ ?_
  rw [measureReal_def, μ.toMeasure_apply_singleton x (measurableSet_singleton x),
    Complex.real_smul, Complex.ofReal_intCast]
  ring_nf

private lemma summable_pmfInt_cexp (μ : PMF ℤ) (t : ℝ) :
    Summable fun x : ℤ ↦ ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun x : ℤ ↦ (μ x).toReal) (summable_pmfInt_toReal μ) ?_
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    show Complex.I * (t : ℂ) * (x : ℂ) = ((t * (x : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_one_add_cexp_I_mul_le {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖1 + Complex.exp (Complex.I * (t : ℂ))‖ ≤ 2 - t ^ 2 / Real.pi ^ 2 := by
  have hhalf_mem : t / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_nonneg : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc hhalf_mem
  have hnorm_sq : ‖1 + Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = (2 * Real.cos (t / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hexp : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, zero_add]
    have hcos_double : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rwa [h2] at h
    have hpyth := Real.sin_sq_add_cos_sq t
    nlinarith [hcos_double, hpyth]
  have hnorm_eq : ‖1 + Complex.exp (Complex.I * (t : ℂ))‖ = 2 * Real.cos (t / 2) := by
    have hpos1 : 0 ≤ ‖1 + Complex.exp (Complex.I * (t : ℂ))‖ := norm_nonneg _
    have hpos2 : 0 ≤ 2 * Real.cos (t / 2) := by positivity
    nlinarith
  have hhalf_abs : |t / 2| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hstep := Real.cos_le_one_sub_mul_cos_sq hhalf_abs
  rw [hnorm_eq]
  have hdiv : 2 / Real.pi ^ 2 * (t / 2) ^ 2 = t ^ 2 / (2 * Real.pi ^ 2) := by ring
  have h2 : 2 * (t ^ 2 / (2 * Real.pi ^ 2)) = t ^ 2 / Real.pi ^ 2 := by ring
  rw [hdiv] at hstep
  linarith [hstep, h2]

/-- Characteristic function decay bound on `[-π, π]` under consecutive atoms: if `μ : PMF ℤ` has
consecutive atoms `a, a + 1` of positive probability (a sufficient condition for lattice span `1`),
then there exists `c > 0` such that
`‖charFun (μ.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t‖ ≤ exp (-c t^2)` for all `t ∈ [-π, π]`. -/
theorem norm_charFun_pmfInt_le_exp_neg_mul_sq {μ : PMF ℤ} (hcons : HasConsecutiveAtomsPMF μ) :
    ∃ c > 0, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      ‖charFun (μ.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t‖ ≤ Real.exp (-c * t ^ 2) := by
  obtain ⟨a, ha, ha1⟩ := hcons
  let pa : ℝ := (μ a).toReal
  let pb : ℝ := (μ (a + 1)).toReal
  let m : ℝ := min pa pb
  have hm_pos : 0 < m := lt_min ha ha1
  refine ⟨m / Real.pi ^ 2, div_pos hm_pos (sq_pos_of_pos Real.pi_pos), fun t ht ↦ ?_⟩
  rw [charFun_pmfInt_eq_tsum]
  let s : Finset ℤ := {a, a + 1}
  let Sc : Set ℤ := (s : Set ℤ)ᶜ
  have hne : a ≠ a + 1 := by omega
  have hsplit := (summable_pmfInt_cexp μ t).sum_add_tsum_compl (s := s)
  have hreal_split := (summable_pmfInt_toReal μ).sum_add_tsum_compl (s := s)
  have htail_sum : (∑' x : Sc, (μ (x : ℤ)).toReal) = 1 - pa - pb := by
    have hsum_s : ∑ x ∈ s, (μ x).toReal = pa + pb := Finset.sum_pair hne
    linarith [tsum_pmfInt_toReal μ]
  have htail_norm :
      ‖∑' x : Sc, ((μ (x : ℤ)).toReal : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((x : ℤ) : ℂ))‖ ≤ 1 - pa - pb := by
    have hsum_c : Summable fun x : Sc ↦
        ((μ (x : ℤ)).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((x : ℤ) : ℂ)) :=
      (summable_pmfInt_cexp μ t).subtype _
    calc ‖∑' x : Sc, ((μ (x : ℤ)).toReal : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((x : ℤ) : ℂ))‖
        ≤ ∑' x : Sc, ‖((μ (x : ℤ)).toReal : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((x : ℤ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsum_c.norm
      _ = ∑' x : Sc, (μ (x : ℤ)).toReal := by
          refine tsum_congr fun x ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            show Complex.I * (t : ℂ) * ((x : ℤ) : ℂ) =
              ((t * ((x : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = 1 - pa - pb := htail_sum
  have hpair_eq :
      (∑ x ∈ s, ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) *
          (((pa - m : ℝ) : ℂ) + ((pb - m : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
            (m : ℂ) * (1 + Complex.exp (Complex.I * (t : ℂ)))) := by
    rw [Finset.sum_pair hne]
    have hcexp : Complex.exp (Complex.I * (t : ℂ) * ((a + 1 : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hcexp]
    dsimp only [pa, pb]
    push_cast
    ring
  have hpair_norm :
      ‖∑ x ∈ s, ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ ≤
        pa + pb - (m / Real.pi ^ 2) * t ^ 2 := by
    rw [hpair_eq, norm_mul,
      show Complex.I * (t : ℂ) * (a : ℂ) = ((t * (a : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have htri :
        ‖((pa - m : ℝ) : ℂ) + ((pb - m : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
            (m : ℂ) * (1 + Complex.exp (Complex.I * (t : ℂ)))‖ ≤
          ‖((pa - m : ℝ) : ℂ)‖ + ‖((pb - m : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ +
            ‖(m : ℂ) * (1 + Complex.exp (Complex.I * (t : ℂ)))‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have h1 : ‖((pa - m : ℝ) : ℂ)‖ = pa - m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    have h2 : ‖((pb - m : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = pb - m := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _)),
        show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h3 : ‖(m : ℂ) * (1 + Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        m * (2 - t ^ 2 / Real.pi ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
      exact mul_le_mul_of_nonneg_left (norm_one_add_cexp_I_mul_le ht) hm_pos.le
    calc ‖((pa - m : ℝ) : ℂ) + ((pb - m : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
            (m : ℂ) * (1 + Complex.exp (Complex.I * (t : ℂ)))‖
        ≤ (pa - m) + (pb - m) + m * (2 - t ^ 2 / Real.pi ^ 2) := by linarith
      _ = pa + pb - (m / Real.pi ^ 2) * t ^ 2 := by ring
  have htotal :
      ‖∑' x : ℤ, ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ ≤
        1 - (m / Real.pi ^ 2) * t ^ 2 := by
    rw [← hsplit]
    calc ‖(∑ x ∈ s, ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) +
            ∑' x : Sc, ((μ (x : ℤ)).toReal : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ((x : ℤ) : ℂ))‖
        ≤ ‖∑ x ∈ s, ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ +
            ‖∑' x : Sc, ((μ (x : ℤ)).toReal : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ((x : ℤ) : ℂ))‖ := norm_add_le _ _
      _ ≤ (pa + pb - (m / Real.pi ^ 2) * t ^ 2) + (1 - pa - pb) := add_le_add hpair_norm htail_norm
      _ = 1 - (m / Real.pi ^ 2) * t ^ 2 := by ring
  linarith [htotal, Real.add_one_le_exp (-(m / Real.pi ^ 2) * t ^ 2)]

private lemma norm_cexp_I_mul_ofReal_sub_quadratic_le_nonneg {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
        (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2)‖ ≤ u ^ 3 / 6 := by
  let f₁ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ))
  let f₁' : ℝ → ℂ := fun x ↦ Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)
  have hf₁_deriv : ∀ x : ℝ, HasDerivAt f₁ (f₁' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
        (Complex.exp (Complex.I * (x : ℂ)) * (Complex.I * 1)) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).cexp
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + Complex.I * (y : ℂ)) (Complex.I * 1) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).const_add 1
    simpa [f₁, f₁', mul_sub, mul_comm, mul_left_comm, mul_assoc] using h1.fun_sub h2
  have hf₁_bound : ∀ x ∈ Set.Icc (0 : ℝ) u, ‖f₁ x‖ ≤ x ^ 2 / 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (hf₁_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf₁_deriv x).hasDerivWithinAt)
      (by simp [f₁])
      (fun x ↦ by
        simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ)))
      (fun x hx ↦ ?_)
    dsimp only [f₁']
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1])
  let f₂ : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)
  let f₂' : ℝ → ℂ := fun x ↦ Complex.I * f₁ x
  have hf₂_deriv : ∀ x : ℝ, HasDerivAt f₂ (f₂' x) x := fun x ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 / 2) ((x : ℂ)) x := by
      have hd := ((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).div_const (2 : ℂ)
      simpa using hd
    have hsub := (hf₁_deriv x).fun_add hsq
    have heq : f₂ = fun y : ℝ ↦ f₁ y + (y : ℂ) ^ 2 / 2 := by
      ext y; dsimp only [f₂, f₁]; ring
    rw [heq]
    convert hsub using 1
    dsimp only [f₂', f₁]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(x : ℂ) * hI2
  have hf₂_bound : ∀ x ∈ Set.Icc (0 : ℝ) u, ‖f₂ x‖ ≤ x ^ 3 / 6 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (hf₂_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf₂_deriv x).hasDerivWithinAt)
      (by simp [f₂])
      (fun x ↦ by
        have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
          convert (hasDerivAt_pow 3 x).div_const (6 : ℝ) using 1
          ring
        exact hd)
      (fun x hx ↦ ?_)
    dsimp only [f₂']
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hf₁_bound x (Set.Ico_subset_Icc_self hx)
  exact hf₂_bound u ⟨hu, le_rfl⟩

private lemma norm_cexp_I_mul_ofReal_sub_quadratic_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
        (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2)‖ ≤ |u| ^ 3 / 6 := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    exact norm_cexp_I_mul_ofReal_sub_quadratic_le_nonneg hu
  · push Not at hu
    have hconj :
        starRingEnd ℂ (Complex.exp (Complex.I * ((-u : ℝ) : ℂ)) -
          (1 + Complex.I * ((-u : ℝ) : ℂ) - ((-u : ℝ) : ℂ) ^ 2 / 2)) =
        Complex.exp (Complex.I * (u : ℂ)) -
          (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2) := by
      simp only [map_sub, map_add, map_one, map_mul, map_div₀, map_pow, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat, ← Complex.exp_conj]
      push_cast
      congr 1
      · congr 1; ring
      · ring
    rw [← hconj, RCLike.norm_conj, abs_of_neg hu]
    exact norm_cexp_I_mul_ofReal_sub_quadratic_le_nonneg (neg_nonneg.mpr hu.le)

/-- Third-order Taylor remainder bound at `0` for the characteristic function of a `PMF ℤ` with
finite third absolute moment. -/
theorem norm_charFun_pmfInt_sub_quadratic_le {μ : PMF ℤ} (h3 : HasFiniteThirdMomentPMF μ) :
    ∃ C ≥ 0, ∀ t : ℝ,
      ‖charFun (μ.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
          (1 + Complex.I * (pmfIntMean μ : ℂ) * (t : ℂ) -
            ((pmfIntVar μ + pmfIntMean μ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤
        C * |t| ^ 3 := by
  refine ⟨pmfIntThirdAbsMoment μ / 6, div_nonneg (pmfIntThirdAbsMoment_nonneg μ) (by norm_num),
    fun t ↦ ?_⟩
  rw [charFun_pmfInt_eq_tsum]
  let poly : ℤ → ℂ := fun x ↦
    ((μ x).toReal : ℂ) * (1 + Complex.I * (t : ℂ) * (x : ℂ) - (t : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2)
  have hpoly_sum : Summable poly := by
    have h0 : Summable fun x : ℤ ↦ ((μ x).toReal : ℂ) :=
      Complex.ofRealCLM.summable (summable_pmfInt_toReal μ)
    have h1 : Summable fun x : ℤ ↦
        (Complex.I * (t : ℂ)) * (((μ x).toReal * (x : ℝ) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.summable (summable_pmfInt_mul_id h3)).mul_left _
    have h2 : Summable fun x : ℤ ↦
        ((t : ℂ) ^ 2 / 2) * (((μ x).toReal * (x : ℝ) ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.summable (summable_pmfInt_mul_sq h3)).mul_left _
    refine ((h0.add h1).sub h2).congr fun x ↦ ?_
    dsimp only [poly]
    push_cast
    ring
  have hpoly_tsum :
      ∑' x : ℤ, poly x =
        1 + Complex.I * (pmfIntMean μ : ℂ) * (t : ℂ) -
          ((pmfIntVar μ + pmfIntMean μ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 := by
    have h0 : Summable fun x : ℤ ↦ ((μ x).toReal : ℂ) :=
      Complex.ofRealCLM.summable (summable_pmfInt_toReal μ)
    have h1 : Summable fun x : ℤ ↦
        (Complex.I * (t : ℂ)) * (((μ x).toReal * (x : ℝ) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.summable (summable_pmfInt_mul_id h3)).mul_left _
    have h2 : Summable fun x : ℤ ↦
        ((t : ℂ) ^ 2 / 2) * (((μ x).toReal * (x : ℝ) ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.summable (summable_pmfInt_mul_sq h3)).mul_left _
    have hrew : poly = fun x : ℤ ↦
        (((μ x).toReal : ℂ) + (Complex.I * (t : ℂ)) * (((μ x).toReal * (x : ℝ) : ℝ) : ℂ)) -
          ((t : ℂ) ^ 2 / 2) * (((μ x).toReal * (x : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext x; dsimp only [poly]; push_cast; ring
    rw [hrew, (h0.add h1).tsum_sub h2, h0.tsum_add h1, tsum_mul_left, tsum_mul_left]
    simp_rw [← Complex.ofRealCLM_apply]
    rw [← Complex.ofRealCLM.map_tsum (summable_pmfInt_toReal μ),
      ← Complex.ofRealCLM.map_tsum (summable_pmfInt_mul_id h3),
      ← Complex.ofRealCLM.map_tsum (summable_pmfInt_mul_sq h3)]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, tsum_pmfInt_toReal,
      tsum_pmfInt_mul_sq_eq_var_add_mean_sq h3]
    dsimp only [pmfIntMean]
    ring
  rw [← hpoly_tsum, ← (summable_pmfInt_cexp μ t).tsum_sub hpoly_sum]
  have hrem_norm : ∀ x : ℤ,
      ‖((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - poly x‖ ≤
        (|t| ^ 3 / 6) * ((μ x).toReal * |(x : ℝ)| ^ 3) := fun x ↦ by
    have hfac :
        ((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - poly x =
          ((μ x).toReal : ℂ) *
            (Complex.exp (Complex.I * ((t * (x : ℝ) : ℝ) : ℂ)) -
              (1 + Complex.I * ((t * (x : ℝ) : ℝ) : ℂ) - ((t * (x : ℝ) : ℝ) : ℂ) ^ 2 / 2)) := by
      simp only [poly, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
      ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    calc (μ x).toReal *
          ‖Complex.exp (Complex.I * ((t * (x : ℝ) : ℝ) : ℂ)) -
            (1 + Complex.I * ((t * (x : ℝ) : ℝ) : ℂ) - ((t * (x : ℝ) : ℝ) : ℂ) ^ 2 / 2)‖
        ≤ (μ x).toReal * (|t * (x : ℝ)| ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left (norm_cexp_I_mul_ofReal_sub_quadratic_le (t * (x : ℝ)))
            ENNReal.toReal_nonneg
      _ = (|t| ^ 3 / 6) * ((μ x).toReal * |(x : ℝ)| ^ 3) := by
          rw [abs_mul, mul_pow]; ring
  calc ‖∑' x : ℤ, (((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - poly x)‖
      ≤ ∑' x : ℤ, ‖((μ x).toReal : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - poly x‖ :=
        norm_tsum_le_tsum_norm (((summable_pmfInt_cexp μ t).sub hpoly_sum).norm)
    _ ≤ ∑' x : ℤ, (|t| ^ 3 / 6) * ((μ x).toReal * |(x : ℝ)| ^ 3) :=
        Summable.tsum_le_tsum hrem_norm (((summable_pmfInt_cexp μ t).sub hpoly_sum).norm)
          (h3.mul_left _)
    _ = (pmfIntThirdAbsMoment μ / 6) * |t| ^ 3 := by
        rw [tsum_mul_left]; dsimp only [pmfIntThirdAbsMoment]; ring

/-! ### Weighted Convolution PMF and Characteristic Function Factorization -/

private noncomputable def pmfIntAdd (p q : PMF ℤ) : PMF ℤ :=
  p.bind fun x ↦ q.map fun y ↦ x + y

private lemma toMeasure_pmfIntAdd (p q : PMF ℤ) :
    (pmfIntAdd p q).toMeasure =
      (p.toMeasure.prod q.toMeasure).map (fun pair : ℤ × ℤ ↦ pair.1 + pair.2) := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  have hmeas : Measurable (fun pair : ℤ × ℤ ↦ pair.1 + pair.2) := measurable_of_countable _
  rw [(pmfIntAdd p q).toMeasure_apply_singleton z (measurableSet_singleton z),
    Measure.map_apply hmeas (measurableSet_singleton z),
    Measure.prod_apply (hmeas (measurableSet_singleton z)),
    lintegral_countable']
  simp only [pmfIntAdd, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  rw [mul_comm, p.toMeasure_apply_singleton x (measurableSet_singleton x),
    q.toMeasure_apply_eq_tsum]
  congr 1
  refine tsum_congr fun y ↦ ?_
  by_cases hy : z = x + y
  · subst hy; simp
  · have hy' : y ∉ Prod.mk x ⁻¹' ((fun pair : ℤ × ℤ ↦ pair.1 + pair.2) ⁻¹' {z}) := by
      simp [Ne.symm hy]
    simp [hy, hy']

private lemma charFun_pmfIntAdd (p q : PMF ℤ) (t : ℝ) :
    charFun ((pmfIntAdd p q).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t *
        charFun (q.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t := by
  have hcast : Measurable (fun x : ℤ ↦ (x : ℝ)) := measurable_of_countable _
  have hadd : Measurable (fun pair : ℤ × ℤ ↦ pair.1 + pair.2) := measurable_of_countable _
  rw [toMeasure_pmfIntAdd, charFun_apply_real, charFun_apply_real, charFun_apply_real,
    integral_map hcast.aemeasurable (by fun_prop),
    integral_map hadd.aemeasurable (by fun_prop),
    integral_map hcast.aemeasurable (by fun_prop),
    integral_map hcast.aemeasurable (by fun_prop)]
  have hint : Integrable
      (fun pair : ℤ × ℤ ↦ Complex.exp ((t : ℂ) * (((pair.1 + pair.2 : ℤ) : ℝ) : ℂ) * Complex.I))
      (p.toMeasure.prod q.toMeasure) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun pair ↦ ?_)
    rw [show (t : ℂ) * (((pair.1 + pair.2 : ℤ) : ℝ) : ℂ) * Complex.I =
        ((t * ((pair.1 + pair.2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [MeasureTheory.integral_prod _ hint]
  have hinner :
      (fun x : ℤ ↦ ∫ y : ℤ,
        Complex.exp ((t : ℂ) * (((x + y : ℤ) : ℝ) : ℂ) * Complex.I) ∂q.toMeasure) =
      fun x : ℤ ↦ Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) *
        ∫ y : ℤ, Complex.exp ((t : ℂ) * ((y : ℝ) : ℂ) * Complex.I) ∂q.toMeasure := by
    ext x
    have hfac :
        (fun y : ℤ ↦ Complex.exp ((t : ℂ) * (((x + y : ℤ) : ℝ) : ℂ) * Complex.I)) =
        fun y : ℤ ↦ Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((y : ℝ) : ℂ) * Complex.I) := by
      ext y
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfac, MeasureTheory.integral_const_mul]
  rw [hinner, MeasureTheory.integral_mul_const]

private lemma charFun_pmfIntPureZero (t : ℝ) :
    charFun ((PMF.pure (0 : ℤ)).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t = 1 := by
  rw [charFun_pmfInt_eq_tsum, tsum_eq_single (0 : ℤ)]
  · simp
  · intro x hx
    simp [PMF.pure_apply, hx]

private noncomputable def pmfIntPow (p : PMF ℤ) : ℕ → PMF ℤ
  | 0 => PMF.pure 0
  | k + 1 => pmfIntAdd (pmfIntPow p k) p

private lemma charFun_pmfIntPow (p : PMF ℤ) (k : ℕ) (t : ℝ) :
    charFun ((pmfIntPow p k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t ^ k := by
  induction k with
  | zero => simp [pmfIntPow, charFun_pmfIntPureZero]
  | succ k ih => rw [pmfIntPow, charFun_pmfIntAdd, ih, pow_succ]

private noncomputable def pmfIntFinProd : {m : ℕ} → (Fin m → PMF ℤ) → PMF ℤ
  | 0, _ => PMF.pure 0
  | m + 1, f => pmfIntAdd (pmfIntFinProd (fun k : Fin m ↦ f k.castSucc)) (f (Fin.last m))

private lemma charFun_pmfIntFinProd {m : ℕ} (f : Fin m → PMF ℤ) (t : ℝ) :
    charFun ((pmfIntFinProd f).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      ∏ k : Fin m, charFun ((f k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t := by
  induction m with
  | zero => simp [pmfIntFinProd, charFun_pmfIntPureZero]
  | succ m ih =>
    rw [pmfIntFinProd, charFun_pmfIntAdd, ih, Fin.prod_univ_castSucc]

/-- Additive convolution on `ℤ` combining `n k` independent copies of `μ k` and `1` copy of `ν k`
across `k : Fin m`. -/
noncomputable def weightedIntConvPMF {m : ℕ} (μ ν : Fin m → PMF ℤ) (n : Fin m → ℕ) : PMF ℤ :=
  pmfIntAdd (pmfIntFinProd (fun k ↦ pmfIntPow (μ k) (n k))) (pmfIntFinProd ν)

/-- The empty weighted integer convolution (`m = 0`) is the Dirac mass at `0`. -/
@[simp, grind =]
theorem weightedIntConvPMF_zero (μ ν : Fin 0 → PMF ℤ) (n : Fin 0 → ℕ) :
    weightedIntConvPMF μ ν n = PMF.pure 0 := by
  ext z
  simp only [weightedIntConvPMF, pmfIntFinProd, pmfIntAdd, PMF.bind_apply, PMF.map_apply,
    PMF.pure_apply]
  rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual

/-- Characteristic function factorization for `weightedIntConvPMF`. -/
theorem charFun_weightedIntConvPMF {m : ℕ} (μ ν : Fin m → PMF ℤ) (n : Fin m → ℕ) (t : ℝ) :
    charFun ((weightedIntConvPMF μ ν n).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t =
      (∏ k : Fin m, charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t ^ (n k)) *
        (∏ k : Fin m, charFun ((ν k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t) := by
  rw [weightedIntConvPMF, charFun_pmfIntAdd, charFun_pmfIntFinProd, charFun_pmfIntFinProd]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact charFun_pmfIntPow (μ k) (n k) t

/-! ### Petrov's Lattice Local Central Limit Theorem -/

private lemma norm_pow_sub_pow_le_of_norm_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (k : ℕ) : ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdecomp : z ^ (k + 1) - w ^ (k + 1) = z * (z ^ k - w ^ k) + (z - w) * w ^ k := by ring
    have hw_pow : ‖w ^ k‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw
    calc ‖z ^ (k + 1) - w ^ (k + 1)‖
        ≤ ‖z * (z ^ k - w ^ k)‖ + ‖(z - w) * w ^ k‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖z‖ * ‖z ^ k - w ^ k‖ + ‖z - w‖ * ‖w ^ k‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * ((k : ℝ) * ‖z - w‖) + ‖z - w‖ * 1 :=
          add_le_add (mul_le_mul hz ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hw_pow (norm_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

private lemma prod_le_single_of_nonneg_le_one {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (h0 : ∀ k ∈ s, 0 ≤ f k) (h1 : ∀ k ∈ s, f k ≤ 1) {k₀ : ι} (hk₀ : k₀ ∈ s) :
    ∏ k ∈ s, f k ≤ f k₀ := by
  classical
  rw [← Finset.mul_prod_erase s f hk₀]
  have hp : ∏ k ∈ s.erase k₀, f k ≤ 1 :=
    Finset.prod_le_one₀ (fun k hk ↦ h0 k (Finset.mem_of_mem_erase hk))
      (fun k hk ↦ h1 k (Finset.mem_of_mem_erase hk))
  exact mul_le_of_le_one_right (h0 k₀ hk₀) hp

private lemma norm_prod_sub_prod_le_of_norm_le_one {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hb : ∀ k ∈ s, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hprod_b : ‖∏ k ∈ s, b k‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        (fun k hk ↦ hb k (Finset.mem_insert_of_mem hk))
    have hdecomp : a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k =
        a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a j - b j) * ∏ k ∈ s, b k := by ring
    have hih := ih (fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hb k (Finset.mem_insert_of_mem hk))
    calc ‖a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k‖
        ≤ ‖a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k)‖ + ‖(a j - b j) * ∏ k ∈ s, b k‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = ‖a j‖ * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ + ‖a j - b j‖ * ‖∏ k ∈ s, b k‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ 1 * (∑ k ∈ s, ‖a k - b k‖) + ‖a j - b j‖ * 1 :=
          add_le_add
            (mul_le_mul (ha j (Finset.mem_insert_self j s)) hih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hprod_b (norm_nonneg _))
      _ = ‖a j - b j‖ + ∑ k ∈ s, ‖a k - b k‖ := by ring

private lemma norm_charFun_pmfInt_sub_cexp_quadratic_le {p : PMF ℤ}
    (hp3 : HasFiniteThirdMomentPMF p) :
    ∃ K ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
          Complex.exp (Complex.I * (pmfIntMean p : ℂ) * (t : ℂ) -
            ((pmfIntVar p : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ K * |t| ^ 3 := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := norm_charFun_pmfInt_sub_quadratic_le hp3
  let m : ℝ := pmfIntMean p
  let v : ℝ := pmfIntVar p
  have hv_nonneg : 0 ≤ v := pmfIntVar_nonneg p
  let B : ℝ := |m| + v / 2
  have hB_nonneg : 0 ≤ B := by positivity
  let K : ℝ := C₁ + B ^ 3 * Real.exp B + (|m| * v + v ^ 2 / 4) / 2
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  let z : ℂ := Complex.I * (m : ℂ) * (t : ℂ) - (v : ℂ) * (t : ℂ) ^ 2 / 2
  have hz_norm : ‖z‖ ≤ B * |t| := by
    dsimp only [z, B]
    calc ‖Complex.I * (m : ℂ) * (t : ℂ) - (v : ℂ) * (t : ℂ) ^ 2 / 2‖
        ≤ ‖Complex.I * (m : ℂ) * (t : ℂ)‖ + ‖(v : ℂ) * (t : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
      _ = |m| * |t| + (v / 2) * |t| ^ 2 := by
          simp [abs_of_nonneg hv_nonneg]; ring
      _ ≤ |m| * |t| + (v / 2) * |t| := by
          have hsq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
          nlinarith
      _ = (|m| + v / 2) * |t| := by ring
  have hz_le_B : ‖z‖ ≤ B := by nlinarith [abs_nonneg t]
  have hcexp_rem : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ (B ^ 3 * Real.exp B) * |t| ^ 3 := by
    have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    have hsum3 : (∑ k ∈ Finset.range 3, z ^ k / (k.factorial : ℂ)) = 1 + z + z ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum3] at h3
    calc ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
        ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := h3
      _ ≤ (B * |t|) ^ 3 * Real.exp B :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_norm 3) (Real.exp_le_exp.mpr hz_le_B)
            (Real.exp_pos _).le (pow_nonneg (mul_nonneg hB_nonneg (abs_nonneg t)) 3)
      _ = (B ^ 3 * Real.exp B) * |t| ^ 3 := by ring
  have hpoly_diff :
      ‖(1 + z + z ^ 2 / 2) -
          (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤
        ((|m| * v + v ^ 2 / 4) / 2) * |t| ^ 3 := by
    have hid :
        (1 + z + z ^ 2 / 2) -
            (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
          ((-Complex.I * (m : ℂ) * (v : ℂ) + (v : ℂ) ^ 2 * (t : ℂ) / 4) / 2) * (t : ℂ) ^ 3 := by
      dsimp only [z]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (1 / 2 : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) ^ 2 * hI2
    rw [hid, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff :
        ‖(-Complex.I * (m : ℂ) * (v : ℂ) + (v : ℂ) ^ 2 * (t : ℂ) / 4) / 2‖ ≤
          (|m| * v + v ^ 2 / 4) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      calc ‖-Complex.I * (m : ℂ) * (v : ℂ) + (v : ℂ) ^ 2 * (t : ℂ) / 4‖
          ≤ ‖-Complex.I * (m : ℂ) * (v : ℂ)‖ + ‖(v : ℂ) ^ 2 * (t : ℂ) / 4‖ := norm_add_le _ _
        _ = |m| * v + v ^ 2 / 4 * |t| := by
            simp [abs_of_nonneg hv_nonneg]; ring
        _ ≤ |m| * v + v ^ 2 / 4 := by nlinarith [sq_nonneg v]
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg t) 3)
  have htri :
      ‖charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t - Complex.exp z‖ ≤
        ‖charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
            (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ +
          ‖(1 + z + z ^ 2 / 2) -
            (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ +
          ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ := by
    have h1 := norm_sub_le
      (charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
        (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
      ((1 + z + z ^ 2 / 2) -
        (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
    have h2 := norm_sub_le
      (charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t - (1 + z + z ^ 2 / 2))
      (Complex.exp z - (1 + z + z ^ 2 / 2))
    have hrew1 :
        (charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
          (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) -
        ((1 + z + z ^ 2 / 2) -
          (1 + Complex.I * (m : ℂ) * (t : ℂ) - ((v + m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) =
        charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t - (1 + z + z ^ 2 / 2) := by ring
    have hrew2 :
        (charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t - (1 + z + z ^ 2 / 2)) -
        (Complex.exp z - (1 + z + z ^ 2 / 2)) =
        charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t - Complex.exp z := by ring
    rw [hrew1] at h1
    rw [hrew2] at h2
    linarith
  calc ‖charFun (p.toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t - Complex.exp z‖
      ≤ C₁ * |t| ^ 3 + ((|m| * v + v ^ 2 / 4) / 2) * |t| ^ 3 +
          (B ^ 3 * Real.exp B) * |t| ^ 3 := by linarith [hC₁ t, hpoly_diff, hcexp_rem]
    _ = K * |t| ^ 3 := by dsimp only [K]; ring

private lemma norm_cexp_I_mul_sub_half_sq_le_one (m : ℝ) {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) - (v : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ 1 := by
  rw [show Complex.I * (m : ℂ) * (t : ℂ) - (v : ℂ) * (t : ℂ) ^ 2 / 2 =
      ((-(v * t ^ 2 / 2) : ℝ) : ℂ) + ((m * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.exp_le_one_iff]
  nlinarith [sq_nonneg t]

private lemma tendsto_setIntegral_compl_Icc_exp_neg_half_sq {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun N : ℕ ↦
      ∫ s in (Set.Icc (-Real.pi * r N) (Real.pi * r N))ᶜ, Real.exp (-(s ^ 2 / 2)))
      atTop (𝓝 0) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) := by
    refine (_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).congr (ae_of_all _ fun s ↦ ?_)
    ring_nf
  have hmeas : ∀ N : ℕ, MeasurableSet (Set.Icc (-Real.pi * r N) (Real.pi * r N))ᶜ := fun _ ↦
    measurableSet_Icc.compl
  have hrew :
      (fun N : ℕ ↦
        ∫ s in (Set.Icc (-Real.pi * r N) (Real.pi * r N))ᶜ, Real.exp (-(s ^ 2 / 2))) =
      fun N : ℕ ↦
        ∫ s : ℝ, (Set.Icc (-Real.pi * r N) (Real.pi * r N))ᶜ.indicator
          (fun s ↦ Real.exp (-(s ^ 2 / 2))) s := by
    ext N; exact (integral_indicator (hmeas N)).symm
  rw [hrew, ← integral_zero (ℝ) (ℝ)]
  refine tendsto_integral_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
    (fun N ↦ hint.aestronglyMeasurable.indicator (hmeas N))
    hint
    (fun N ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s)]
      exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) s)
    (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_)
  have hpi_r : Tendsto (fun N : ℕ ↦ Real.pi * r N) atTop atTop :=
    Tendsto.const_mul_atTop Real.pi_pos hr
  filter_upwards [hpi_r.eventually_gt_atTop |s|] with N hN
  have hmem : s ∈ Set.Icc (-Real.pi * r N) (Real.pi * r N) := by
    have habs := abs_lt.mp hN
    exact ⟨by linarith, by linarith⟩
  exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _).symm

/-- Petrov's lattice local central limit theorem at `0` for weighted convolutions of `ℤ`-valued
probability mass functions: if `μ k` (`k : Fin m`) have finite third moments and consecutive atoms
of positive probability (a sufficient condition for lattice span `1`), `ν k` have finite third
moments, `∑ k, n N k → ∞`, and `n N k / (∑ j, n N j) → ρ k` with `ρ k ≥ 0` and `∑ k, ρ k = 1`,
then `√(V N) · P(S_N = 0) - (2π)^(-1/2) exp(-M_N^2 / (2 V_N)) → 0`. -/
theorem tendsto_sqrt_var_mul_weightedIntConvPMF_zero_sub_gaussian
    {m : ℕ} [NeZero m] (μ ν : Fin m → PMF ℤ)
    (hμ3 : ∀ k, HasFiniteThirdMomentPMF (μ k))
    (hμc : ∀ k, HasConsecutiveAtomsPMF (μ k))
    (hν3 : ∀ k, HasFiniteThirdMomentPMF (ν k))
    (n : ℕ → Fin m → ℕ) (ρ : Fin m → ℝ)
    (hN_top : Tendsto (fun N ↦ ∑ k, n N k) atTop atTop)
    (hρ_nonneg : ∀ k, 0 ≤ ρ k)
    (hρ_sum : ∑ k, ρ k = 1)
    (hρ_lim : ∀ k, Tendsto (fun N ↦ (n N k : ℝ) / ((∑ j, n N j : ℕ) : ℝ)) atTop (𝓝 (ρ k))) :
    let M : ℕ → ℝ := fun N ↦ ∑ k : Fin m, ((n N k : ℝ) * pmfIntMean (μ k) + pmfIntMean (ν k))
    let V : ℕ → ℝ := fun N ↦ ∑ k : Fin m, ((n N k : ℝ) * pmfIntVar (μ k) + pmfIntVar (ν k))
    Tendsto (fun N ↦ |Real.sqrt (V N) * ((weightedIntConvPMF μ ν (n N) 0).toReal) -
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N))|) atTop (𝓝 0) := by
  intro M V
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  let σ_min : ℝ := Finset.univ.inf' huniv_ne (fun k ↦ pmfIntVar (μ k))
  have hσ_min_pos : 0 < σ_min := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact pmfIntVar_pos_of_hasConsecutiveAtoms (hμ3 k) (hμc k)
  let S : ℕ → ℝ := fun N ↦ ((∑ k : Fin m, n N k : ℕ) : ℝ)
  have hS_top : Tendsto S atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN_top
  have hV_ge_S : ∀ N : ℕ, σ_min * S N ≤ V N := fun N ↦ by
    dsimp only [V, S]
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : σ_min ≤ pmfIntVar (μ k) := Finset.inf'_le _ (Finset.mem_univ k)
    have h1 : σ_min * (n N k : ℝ) ≤ (n N k : ℝ) * pmfIntVar (μ k) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg _)
    linarith [pmfIntVar_nonneg (ν k)]
  have hV_top : Tendsto V atTop atTop :=
    tendsto_atTop_mono hV_ge_S (Tendsto.const_mul_atTop hσ_min_pos hS_top)
  let r : ℕ → ℝ := fun N ↦ Real.sqrt (V N)
  have hr_top : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hV_top
  -- Choose an index `k₀ : Fin m` with strictly positive limiting proportion `ρ k₀ ∈ (0, 1]`.
  have hex_k₀ : ∃ k₀ : Fin m, 0 < ρ k₀ := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ k : Fin m, ρ k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hall k
    linarith [hρ_sum]
  obtain ⟨k₀, hρk₀_pos⟩ := hex_k₀
  have hρk₀_le_one : ρ k₀ ≤ 1 := by
    calc ρ k₀ ≤ ∑ k : Fin m, ρ k :=
          Finset.single_le_sum (fun j _ ↦ hρ_nonneg j) (Finset.mem_univ k₀)
      _ = 1 := hρ_sum
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := norm_charFun_pmfInt_le_exp_neg_mul_sq (hμc k₀)
  let C_V : ℝ := 1 + ∑ k : Fin m, (pmfIntVar (μ k) + pmfIntVar (ν k))
  have hC_V_pos : 0 < C_V := by
    have hsum_nonneg : 0 ≤ ∑ k : Fin m, (pmfIntVar (μ k) + pmfIntVar (ν k)) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (pmfIntVar_nonneg (μ k)) (pmfIntVar_nonneg (ν k))
    linarith
  have hV_le_S : ∀ᶠ N : ℕ in atTop, V N ≤ C_V * S N := by
    filter_upwards [hS_top.eventually_ge_atTop 1] with N hSN
    dsimp only [V, C_V]
    have hnk_le : ∀ k : Fin m, (n N k : ℝ) ≤ S N := fun k ↦ by
      dsimp only [S]
      exact_mod_cast Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n N j)) (Finset.mem_univ k)
    calc ∑ k : Fin m, ((n N k : ℝ) * pmfIntVar (μ k) + pmfIntVar (ν k))
        ≤ ∑ k : Fin m, (S N * pmfIntVar (μ k) + S N * pmfIntVar (ν k)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := mul_le_mul_of_nonneg_right (hnk_le k) (pmfIntVar_nonneg (μ k))
          have h2 : pmfIntVar (ν k) ≤ S N * pmfIntVar (ν k) := by
            nlinarith [pmfIntVar_nonneg (ν k)]
          linarith
      _ = (∑ k : Fin m, (pmfIntVar (μ k) + pmfIntVar (ν k))) * S N := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (1 + ∑ k : Fin m, (pmfIntVar (μ k) + pmfIntVar (ν k))) * S N := by nlinarith
  have hnk₀_ge_V : ∀ᶠ N : ℕ in atTop, (ρ k₀ / (2 * C_V)) * V N ≤ (n N k₀ : ℝ) := by
    have hratio := (hρ_lim k₀).eventually (lt_mem_nhds (half_lt_self hρk₀_pos))
    filter_upwards [hratio, hS_top.eventually_ge_atTop 1, hV_le_S] with N hrat hSN hVN
    have hSN_pos : 0 < S N := by linarith
    have h1 : (ρ k₀ / 2) * S N ≤ (n N k₀ : ℝ) := (le_div_iff₀ hSN_pos).mp hrat.le
    have h2 : V N / C_V ≤ S N := (div_le_iff₀' hC_V_pos).mpr hVN
    have h3 : (ρ k₀ / 2) * (V N / C_V) ≤ (ρ k₀ / 2) * S N :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [show (ρ k₀ / (2 * C_V)) * V N = (ρ k₀ / 2) * (V N / C_V) by field_simp]
  -- Pointwise cubic bounds for each `μ k` and `ν k`.
  have hKμ_ex : ∀ k : Fin m, ∃ K ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
          Complex.exp (Complex.I * (pmfIntMean (μ k) : ℂ) * (t : ℂ) -
            ((pmfIntVar (μ k) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ K * |t| ^ 3 :=
    fun k ↦ norm_charFun_pmfInt_sub_cexp_quadratic_le (hμ3 k)
  have hKν_ex : ∀ k : Fin m, ∃ K ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖charFun ((ν k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t -
          Complex.exp (Complex.I * (pmfIntMean (ν k) : ℂ) * (t : ℂ) -
            ((pmfIntVar (ν k) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ K * |t| ^ 3 :=
    fun k ↦ norm_charFun_pmfInt_sub_cexp_quadratic_le (hν3 k)
  choose Kμ hKμ_nonneg hKμ using hKμ_ex
  choose Kν hKν_nonneg hKν using hKν_ex
  -- Fourier bound reducing the target to an integral discrepancy on `[-π r_N, π r_N]` plus tail.
  let φ : ℕ → ℝ → ℂ := fun N t ↦
    charFun ((weightedIntConvPMF μ ν (n N)).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) t
  let g : ℕ → ℝ → ℂ := fun N s ↦
    Complex.exp (Complex.I * (s : ℂ) * ((M N / r N : ℝ) : ℂ) - ((s ^ 2 / 2 : ℝ) : ℂ))
  let I : ℕ → Set ℝ := fun N ↦ Set.Icc (-Real.pi * r N) (Real.pi * r N)
  have hf_bound : ∀ᶠ N : ℕ in atTop,
      |r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) -
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N))| ≤
        (2 * Real.pi)⁻¹ * (∫ s in I N, ‖φ N (s / r N) - g N s‖) +
          (2 * Real.pi)⁻¹ * ∫ s in (I N)ᶜ, Real.exp (-(s ^ 2 / 2)) := by
    filter_upwards [hV_top.eventually_ge_atTop 1] with N hVN
    have hVN_pos : 0 < V N := by linarith
    have hrN_pos : 0 < r N := Real.sqrt_pos.mpr hVN_pos
    have hrN_ne : r N ≠ 0 := hrN_pos.ne'
    have hrN_sq : r N ^ 2 = V N := Real.sq_sqrt hVN_pos.le
    let e : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s : ℂ) * ((-(M N / r N) : ℝ) : ℂ))
    let g₀ : ℝ → ℂ := fun s ↦ Complex.exp (-((1 * s ^ 2 / 2 : ℝ) : ℂ))
    have heg_eq : ∀ s : ℝ, e s * g₀ s = g N s := fun s ↦ by
      dsimp only [e, g₀, g]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s ↦ by
      dsimp only [e]
      rw [show -Complex.I * (s : ℂ) * ((-(M N / r N) : ℝ) : ℂ) =
          ((s * (M N / r N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hg₀_norm : ∀ s : ℝ, ‖g₀ s‖ = Real.exp (-(s ^ 2 / 2)) := fun s ↦ by
      dsimp only [g₀]
      rw [show -((1 * s ^ 2 / 2 : ℝ) : ℂ) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    have hLHS_repr :
        ((r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ * ∫ s in I N, φ N (s / r N) := by
      have hinv := ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun
        (weightedIntConvPMF μ ν (n N)).toMeasure measurable_id 0
      simp only [Int.cast_zero, mul_zero, Complex.exp_zero, one_mul, id_eq] at hinv
      have hprob_eq : (weightedIntConvPMF μ ν (n N)).toMeasure.real {ω : ℤ | ω = 0} =
          (weightedIntConvPMF μ ν (n N) 0).toReal := by
        have hset : {ω : ℤ | ω = 0} = {(0 : ℤ)} := by ext x; simp
        rw [hset, measureReal_def,
          (weightedIntConvPMF μ ν (n N)).toMeasure_apply_singleton 0 (measurableSet_singleton 0)]
      rw [hprob_eq] at hinv
      have hcomp := intervalIntegral.integral_comp_div
        (f := φ N) (a := -Real.pi * r N) (b := Real.pi * r N) (c := r N) hrN_ne
      rw [mul_div_cancel_right₀ _ hrN_ne, mul_div_cancel_right₀ _ hrN_ne] at hcomp
      have hmul :
          ((r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ))⁻¹ * (r N • ∫ t in (-Real.pi)..Real.pi, φ N t) := by
        rw [Complex.ofReal_mul, hinv, Complex.real_smul]; ring
      rw [hmul, ← hcomp, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hrN_pos]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hRHS_repr :
        (((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N)) : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, g N s := by
      have hg := ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp zero_lt_one (-(M N / r N))
      have hscalar : 2 * Real.pi * 1 = 2 * Real.pi := mul_one _
      have hexp_arg : -(-(M N / r N)) ^ 2 / (2 * 1) = -(M N ^ 2) / (2 * V N) := by
        rw [neg_sq, div_pow, hrN_sq]; field_simp [hVN_pos.ne']
      rw [hscalar, hexp_arg] at hg
      rw [hg]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      exact heg_eq s
    have hgN_int : Integrable (g N) := by
      have hint0 : Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) := by
        refine (_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).congr
          (ae_of_all _ fun s ↦ ?_)
        ring_nf
      refine hint0.mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
      rw [← heg_eq s, norm_mul, he_norm, one_mul, hg₀_norm]
    have hsplit : ∫ s : ℝ, g N s = (∫ s in I N, g N s) + ∫ s in (I N)ᶜ, g N s :=
      (MeasureTheory.integral_add_compl measurableSet_Icc hgN_int).symm
    have hφ_intOn : IntegrableOn (fun s : ℝ ↦ φ N (s / r N)) (I N) :=
      (continuous_charFun.comp (continuous_id.div_const (r N))).continuousOn.integrableOn_Icc
    have hdiff :
        ((r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) -
            (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N)) : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ((∫ s in I N, (φ N (s / r N) - g N s)) - ∫ s in (I N)ᶜ, g N s) := by
      rw [Complex.ofReal_sub, hLHS_repr, hRHS_repr, hsplit, ← mul_sub]
      congr 1
      rw [sub_add_eq_sub_sub, ← integral_sub hφ_intOn hgN_int.integrableOn]
    have h1 : ‖∫ s in I N, (φ N (s / r N) - g N s)‖ ≤ ∫ s in I N, ‖φ N (s / r N) - g N s‖ :=
      norm_integral_le_integral_norm _
    have h2 : ‖∫ s in (I N)ᶜ, g N s‖ ≤ ∫ s in (I N)ᶜ, Real.exp (-(s ^ 2 / 2)) := by
      calc ‖∫ s in (I N)ᶜ, g N s‖
          ≤ ∫ s in (I N)ᶜ, ‖g N s‖ := norm_integral_le_integral_norm _
        _ = ∫ s in (I N)ᶜ, Real.exp (-(s ^ 2 / 2)) :=
            setIntegral_congr_fun measurableSet_Icc.compl fun s _ ↦ by
              rw [← heg_eq s, norm_mul, he_norm, one_mul, hg₀_norm]
    have hnorm_eq :
        |r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) -
            (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N))| =
          ‖((r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) -
            (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N)) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hpref : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [abs_of_pos Real.pi_pos]
    calc |r N * ((weightedIntConvPMF μ ν (n N) 0).toReal) -
            (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N))|
        = ‖(2 * (Real.pi : ℂ))⁻¹ *
            ((∫ s in I N, (φ N (s / r N) - g N s)) - ∫ s in (I N)ᶜ, g N s)‖ := by
          rw [hnorm_eq, hdiff]
      _ = (2 * Real.pi)⁻¹ * ‖(∫ s in I N, (φ N (s / r N) - g N s)) - ∫ s in (I N)ᶜ, g N s‖ := by
          rw [norm_mul, hpref]
      _ ≤ (2 * Real.pi)⁻¹ *
            (‖∫ s in I N, (φ N (s / r N) - g N s)‖ + ‖∫ s in (I N)ᶜ, g N s‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ *
            ((∫ s in I N, ‖φ N (s / r N) - g N s‖) +
              ∫ s in (I N)ᶜ, Real.exp (-(s ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (2 * Real.pi)⁻¹ * (∫ s in I N, ‖φ N (s / r N) - g N s‖) +
            (2 * Real.pi)⁻¹ * ∫ s in (I N)ᶜ, Real.exp (-(s ^ 2 / 2)) := by ring
  -- Dominated convergence for the main integral on `I N`.
  let c₀ : ℝ := c₁ * (ρ k₀ / (2 * C_V))
  have hc₀_pos : 0 < c₀ := by positivity
  let dom : ℝ → ℝ := fun s ↦ Real.exp (-c₀ * s ^ 2) + Real.exp (-(s ^ 2 / 2))
  have hdom_int : Integrable dom := by
    have h1 : Integrable (fun s : ℝ ↦ Real.exp (-c₀ * s ^ 2)) :=
      (_root_.integrable_exp_neg_mul_sq hc₀_pos).congr (ae_of_all _ fun s ↦ by ring_nf)
    have h2 : Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) :=
      (_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).congr
        (ae_of_all _ fun s ↦ by ring_nf)
    exact h1.add h2
  have hmain_lim : Tendsto (fun N : ℕ ↦ ∫ s in I N, ‖φ N (s / r N) - g N s‖) atTop (𝓝 0) := by
    have hrew :
        (fun N : ℕ ↦ ∫ s in I N, ‖φ N (s / r N) - g N s‖) =
          fun N : ℕ ↦ ∫ s : ℝ, (I N).indicator (fun s ↦ ‖φ N (s / r N) - g N s‖) s := by
      ext N; exact (integral_indicator measurableSet_Icc).symm
    rw [hrew, ← integral_zero (ℝ) (ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · exact Eventually.of_forall fun N ↦
        (((continuous_charFun.comp (continuous_id.div_const (r N))).sub
          (by fun_prop)).norm.aestronglyMeasurable).indicator measurableSet_Icc
    · filter_upwards [hV_top.eventually_ge_atTop 1, hnk₀_ge_V] with N hVN hnk₀
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) s)]
      by_cases hs : s ∈ I N
      · rw [Set.indicator_of_mem hs]
        have hVN_pos : 0 < V N := by linarith
        have hrN_pos : 0 < r N := Real.sqrt_pos.mpr hVN_pos
        have hrN_sq : r N ^ 2 = V N := Real.sq_sqrt hVN_pos.le
        have ht_mem : s / r N ∈ Set.Icc (-Real.pi) Real.pi := by
          refine ⟨?_, ?_⟩
          · rw [le_div_iff₀ hrN_pos]; exact hs.1
          · rw [div_le_iff₀ hrN_pos]; exact hs.2
        have hφ_le_k₀ :
            ‖φ N (s / r N)‖ ≤
              ‖charFun ((μ k₀).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k₀) := by
          dsimp only [φ]
          rw [charFun_weightedIntConvPMF, norm_mul, norm_prod, norm_prod]
          simp_rw [norm_pow]
          have hp1 : ∏ k : Fin m,
              ‖charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k) ≤
              ‖charFun ((μ k₀).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k₀) :=
            prod_le_single_of_nonneg_le_one Finset.univ
              (fun k _ ↦ pow_nonneg (norm_nonneg _) _)
              (fun k _ ↦ pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
              (Finset.mem_univ k₀)
          have hp2 : ∏ k : Fin m,
              ‖charFun ((ν k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_charFun_le_one _)
          calc (∏ k : Fin m,
                  ‖charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k)) *
                (∏ k : Fin m,
                  ‖charFun ((ν k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖)
              ≤ (∏ k : Fin m,
                  ‖charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k)) *
                  1 :=
                mul_le_mul_of_nonneg_left hp2
                  (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
            _ ≤ ‖charFun ((μ k₀).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k₀) := by
                linarith
        have hφ_exp : ‖φ N (s / r N)‖ ≤ Real.exp (-c₀ * s ^ 2) := by
          calc ‖φ N (s / r N)‖
              ≤ ‖charFun ((μ k₀).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)‖ ^ (n N k₀) :=
                hφ_le_k₀
            _ ≤ (Real.exp (-c₁ * (s / r N) ^ 2)) ^ (n N k₀) :=
                pow_le_pow_left₀ (norm_nonneg _) (hc₁ (s / r N) ht_mem) (n N k₀)
            _ = Real.exp ((n N k₀ : ℝ) * (-c₁ * (s / r N) ^ 2)) := by
                rw [← exp_natCast_mul]
            _ ≤ Real.exp (-c₀ * s ^ 2) := by
                refine Real.exp_le_exp.mpr ?_
                have harg : (n N k₀ : ℝ) * (-c₁ * (s / r N) ^ 2) =
                    -(c₁ * ((n N k₀ : ℝ) / V N)) * s ^ 2 := by
                  rw [div_pow, hrN_sq]; field_simp [hVN_pos.ne']
                rw [harg]
                have hfrac : ρ k₀ / (2 * C_V) ≤ (n N k₀ : ℝ) / V N :=
                  (le_div_iff₀ hVN_pos).mpr hnk₀
                have hmul : c₁ * (ρ k₀ / (2 * C_V)) ≤ c₁ * ((n N k₀ : ℝ) / V N) :=
                  mul_le_mul_of_nonneg_left hfrac hc₁_pos.le
                dsimp only [c₀]
                nlinarith [sq_nonneg s]
        have hg_norm : ‖g N s‖ = Real.exp (-(s ^ 2 / 2)) := by
          dsimp only [g]
          rw [show Complex.I * (s : ℂ) * ((M N / r N : ℝ) : ℂ) - ((s ^ 2 / 2 : ℝ) : ℂ) =
              ((-(s ^ 2 / 2) : ℝ) : ℂ) + ((s * (M N / r N) : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
            Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I,
            mul_one]
        calc ‖φ N (s / r N) - g N s‖
            ≤ ‖φ N (s / r N)‖ + ‖g N s‖ := norm_sub_le _ _
          _ ≤ Real.exp (-c₀ * s ^ 2) + Real.exp (-(s ^ 2 / 2)) := by linarith
      · rw [Set.indicator_of_notMem hs]
        dsimp only [dom]
        positivity
    · refine ae_of_all _ fun s ↦ ?_
      let B_pt : ℝ :=
        (∑ k : Fin m, ((1 / σ_min) * Kμ k + Kν k)) * |s| ^ 3
      have hB_pt_nonneg : 0 ≤ B_pt := by
        dsimp only [B_pt]
        have hsum_nonneg : 0 ≤ ∑ k : Fin m, ((1 / σ_min) * Kμ k + Kν k) :=
          Finset.sum_nonneg fun k _ ↦ by
            have := hKμ_nonneg k; have := hKν_nonneg k; positivity
        positivity
      have hpt_bound : ∀ᶠ N : ℕ in atTop,
          ‖(I N).indicator (fun s ↦ ‖φ N (s / r N) - g N s‖) s‖ ≤ B_pt / r N := by
        filter_upwards [hV_top.eventually_ge_atTop 1, hr_top.eventually_ge_atTop (max 1 |s|)] with
          N hVN hrN
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) s)]
        by_cases hs : s ∈ I N
        · rw [Set.indicator_of_mem hs]
          have hVN_pos : 0 < V N := by linarith
          have hrN_pos : 0 < r N := Real.sqrt_pos.mpr hVN_pos
          have hrN_ge1 : 1 ≤ r N := le_trans (le_max_left _ _) hrN
          have hrN_ge_s : |s| ≤ r N := le_trans (le_max_right _ _) hrN
          have hrN_sq : r N ^ 2 = V N := Real.sq_sqrt hVN_pos.le
          have ht_le1 : |s / r N| ≤ 1 := by
            rw [abs_div, abs_of_pos hrN_pos, div_le_one hrN_pos]; exact hrN_ge_s
          let wμ : Fin m → ℂ := fun k ↦
            Complex.exp (Complex.I * (pmfIntMean (μ k) : ℂ) * ((s / r N : ℝ) : ℂ) -
              ((pmfIntVar (μ k) : ℝ) : ℂ) * ((s / r N : ℝ) : ℂ) ^ 2 / 2)
          let wν : Fin m → ℂ := fun k ↦
            Complex.exp (Complex.I * (pmfIntMean (ν k) : ℂ) * ((s / r N : ℝ) : ℂ) -
              ((pmfIntVar (ν k) : ℝ) : ℂ) * ((s / r N : ℝ) : ℂ) ^ 2 / 2)
          have hg_prod :
              (∏ k : Fin m, wμ k ^ (n N k)) * (∏ k : Fin m, wν k) = g N s := by
            simp only [wμ, wν, g, ← Complex.exp_natCast_mul]
            rw [← Finset.prod_mul_distrib]
            simp_rw [← Complex.exp_add]
            have hprod_exp : ∀ (s' : Finset (Fin m)) (f' : Fin m → ℂ),
                ∏ k ∈ s', Complex.exp (f' k) = Complex.exp (∑ k ∈ s', f' k) := by
              intro s' f'
              classical
              induction s' using Finset.induction_on with
              | empty => rw [Finset.prod_empty, Finset.sum_empty, Complex.exp_zero]
              | @insert j s' hj ih =>
                rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, Complex.exp_add]
            rw [hprod_exp]
            congr 1
            have hsum_id :
                (∑ k : Fin m,
                  ((n N k : ℂ) * (Complex.I * (pmfIntMean (μ k) : ℂ) * ((s / r N : ℝ) : ℂ) -
                      ((pmfIntVar (μ k) : ℝ) : ℂ) * ((s / r N : ℝ) : ℂ) ^ 2 / 2) +
                    (Complex.I * (pmfIntMean (ν k) : ℂ) * ((s / r N : ℝ) : ℂ) -
                      ((pmfIntVar (ν k) : ℝ) : ℂ) * ((s / r N : ℝ) : ℂ) ^ 2 / 2))) =
                  Complex.I * (s : ℂ) *
                    (((∑ k : Fin m,
                      ((n N k : ℝ) * pmfIntMean (μ k) + pmfIntMean (ν k))) / r N : ℝ) : ℂ) -
                  ((s ^ 2 / 2 : ℝ) : ℂ) *
                    (((∑ k : Fin m,
                      ((n N k : ℝ) * pmfIntVar (μ k) + pmfIntVar (ν k))) / r N ^ 2 : ℝ) : ℂ) := by
              push_cast
              simp only [Finset.sum_add_distrib, div_eq_mul_inv]
              have h1 :
                  (∑ k : Fin m,
                    (n N k : ℂ) *
                      (Complex.I * (pmfIntMean (μ k) : ℂ) * ((s : ℂ) * (r N : ℂ)⁻¹) -
                        (pmfIntVar (μ k) : ℂ) * ((s : ℂ) * (r N : ℂ)⁻¹) ^ 2 * 2⁻¹)) =
                  (Complex.I * (s : ℂ) * (r N : ℂ)⁻¹) *
                      (∑ k : Fin m, (n N k : ℂ) * (pmfIntMean (μ k) : ℂ)) -
                    ((s : ℂ) ^ 2 * ((r N : ℂ)⁻¹) ^ 2 * 2⁻¹) *
                      (∑ k : Fin m, (n N k : ℂ) * (pmfIntVar (μ k) : ℂ)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              have h2 :
                  (∑ k : Fin m,
                    (Complex.I * (pmfIntMean (ν k) : ℂ) * ((s : ℂ) * (r N : ℂ)⁻¹) -
                      (pmfIntVar (ν k) : ℂ) * ((s : ℂ) * (r N : ℂ)⁻¹) ^ 2 * 2⁻¹)) =
                  (Complex.I * (s : ℂ) * (r N : ℂ)⁻¹) *
                      (∑ k : Fin m, (pmfIntMean (ν k) : ℂ)) -
                    ((s : ℂ) ^ 2 * ((r N : ℂ)⁻¹) ^ 2 * 2⁻¹) *
                      (∑ k : Fin m, (pmfIntVar (ν k) : ℂ)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              rw [h1, h2]
              ring
            rw [hsum_id]
            have hV_div : V N / r N ^ 2 = 1 := by
              rw [hrN_sq, div_self hVN_pos.ne']
            change Complex.I * (s : ℂ) * ((M N / r N : ℝ) : ℂ) -
              ((s ^ 2 / 2 : ℝ) : ℂ) * ((V N / r N ^ 2 : ℝ) : ℂ) = _
            rw [hV_div, Complex.ofReal_one, mul_one]
          let aμ : Fin m → ℂ := fun k ↦
            charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N) ^ (n N k)
          let bμ : Fin m → ℂ := fun k ↦ wμ k ^ (n N k)
          let aν : Fin m → ℂ := fun k ↦
            charFun ((ν k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N)
          have haμ1 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ‖aμ k‖ ≤ 1 := fun k _ ↦ by
            dsimp only [aμ]
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
          have hbμ1 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ‖bμ k‖ ≤ 1 := fun k _ ↦ by
            dsimp only [bμ]; rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _)
              (norm_cexp_I_mul_sub_half_sq_le_one _ (pmfIntVar_nonneg _) _)
          have haν1 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ‖aν k‖ ≤ 1 := fun k _ ↦
            norm_charFun_le_one _
          have hwν1 : ∀ k ∈ (Finset.univ : Finset (Fin m)), ‖wν k‖ ≤ 1 := fun k _ ↦
            norm_cexp_I_mul_sub_half_sq_le_one _ (pmfIntVar_nonneg _) _
          have hprod_bound :
              ‖φ N (s / r N) - g N s‖ ≤
                (∑ k : Fin m, ‖aμ k - bμ k‖) + (∑ k : Fin m, ‖aν k - wν k‖) := by
            dsimp only [φ]
            rw [charFun_weightedIntConvPMF, ← hg_prod]
            change ‖(∏ k : Fin m, aμ k) * (∏ k : Fin m, aν k) -
              (∏ k : Fin m, bμ k) * (∏ k : Fin m, wν k)‖ ≤ _
            have hdecomp :
                (∏ k : Fin m, aμ k) * (∏ k : Fin m, aν k) -
                  (∏ k : Fin m, bμ k) * (∏ k : Fin m, wν k) =
                (∏ k : Fin m, aμ k) * ((∏ k : Fin m, aν k) - (∏ k : Fin m, wν k)) +
                  ((∏ k : Fin m, aμ k) - (∏ k : Fin m, bμ k)) * (∏ k : Fin m, wν k) := by ring
            have hpa1 : ‖∏ k : Fin m, aμ k‖ ≤ 1 := by
              rw [norm_prod]
              exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) haμ1
            have hpw1 : ‖∏ k : Fin m, wν k‖ ≤ 1 := by
              rw [norm_prod]
              exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) hwν1
            calc ‖(∏ k : Fin m, aμ k) * (∏ k : Fin m, aν k) -
                  (∏ k : Fin m, bμ k) * (∏ k : Fin m, wν k)‖
                ≤ ‖(∏ k : Fin m, aμ k) * ((∏ k : Fin m, aν k) - (∏ k : Fin m, wν k))‖ +
                    ‖((∏ k : Fin m, aμ k) - (∏ k : Fin m, bμ k)) * (∏ k : Fin m, wν k)‖ := by
                  rw [hdecomp]; exact norm_add_le _ _
              _ = ‖∏ k : Fin m, aμ k‖ * ‖(∏ k : Fin m, aν k) - (∏ k : Fin m, wν k)‖ +
                    ‖(∏ k : Fin m, aμ k) - (∏ k : Fin m, bμ k)‖ * ‖∏ k : Fin m, wν k‖ := by
                  rw [norm_mul, norm_mul]
              _ ≤ 1 * (∑ k : Fin m, ‖aν k - wν k‖) + (∑ k : Fin m, ‖aμ k - bμ k‖) * 1 :=
                  add_le_add
                    (mul_le_mul hpa1
                      (norm_prod_sub_prod_le_of_norm_le_one Finset.univ haν1 hwν1)
                      (norm_nonneg _) zero_le_one)
                    (mul_le_mul
                      (norm_prod_sub_prod_le_of_norm_le_one Finset.univ haμ1 hbμ1)
                      hpw1 (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
              _ = (∑ k : Fin m, ‖aμ k - bμ k‖) + (∑ k : Fin m, ‖aν k - wν k‖) := by ring
          have hsum_terms :
              (∑ k : Fin m, ‖aμ k - bμ k‖) + (∑ k : Fin m, ‖aν k - wν k‖) ≤
                (∑ k : Fin m, ((n N k : ℝ) * Kμ k + Kν k)) * (|s| ^ 3 / (V N * r N)) := by
            rw [← Finset.sum_add_distrib, Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hμ_k : ‖aμ k - bμ k‖ ≤ (n N k : ℝ) * (Kμ k * |s / r N| ^ 3) := by
              calc ‖aμ k - bμ k‖
                  ≤ (n N k : ℝ) *
                      ‖charFun ((μ k).toMeasure.map (fun x : ℤ ↦ (x : ℝ))) (s / r N) - wμ k‖ :=
                    norm_pow_sub_pow_le_of_norm_le_one (norm_charFun_le_one _)
                      (norm_cexp_I_mul_sub_half_sq_le_one _ (pmfIntVar_nonneg _) _) (n N k)
                _ ≤ (n N k : ℝ) * (Kμ k * |s / r N| ^ 3) :=
                    mul_le_mul_of_nonneg_left (hKμ k (s / r N) ht_le1) (Nat.cast_nonneg _)
            have hν_k : ‖aν k - wν k‖ ≤ Kν k * |s / r N| ^ 3 :=
              hKν k (s / r N) ht_le1
            have habs_cub : |s / r N| ^ 3 = |s| ^ 3 / (V N * r N) := by
              rw [abs_div, abs_of_pos hrN_pos, div_pow,
                show r N ^ 3 = r N ^ 2 * r N by ring, hrN_sq]
            calc ‖aμ k - bμ k‖ + ‖aν k - wν k‖
                ≤ (n N k : ℝ) * (Kμ k * |s / r N| ^ 3) + Kν k * |s / r N| ^ 3 :=
                  add_le_add hμ_k hν_k
              _ = ((n N k : ℝ) * Kμ k + Kν k) * (|s| ^ 3 / (V N * r N)) := by
                  rw [habs_cub]; ring
          have hnk_le_V : ∀ k : Fin m, (n N k : ℝ) ≤ (1 / σ_min) * V N := fun k ↦ by
            have h1 : (n N k : ℝ) ≤ S N := by
              dsimp only [S]
              exact_mod_cast
                Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n N j)) (Finset.mem_univ k)
            have h2 : S N ≤ V N / σ_min := (le_div_iff₀' hσ_min_pos).mpr (hV_ge_S N)
            linarith [show (1 / σ_min) * V N = V N / σ_min by ring]
          have hcoeff_V :
              (∑ k : Fin m, ((n N k : ℝ) * Kμ k + Kν k)) ≤
                (∑ k : Fin m, ((1 / σ_min) * Kμ k + Kν k)) * V N := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := mul_le_mul_of_nonneg_right (hnk_le_V k) (hKμ_nonneg k)
            have h2 : Kν k ≤ Kν k * V N := by nlinarith [hKν_nonneg k]
            linarith
          calc ‖φ N (s / r N) - g N s‖
              ≤ (∑ k : Fin m, ((n N k : ℝ) * Kμ k + Kν k)) * (|s| ^ 3 / (V N * r N)) :=
                hprod_bound.trans hsum_terms
            _ ≤ ((∑ k : Fin m, ((1 / σ_min) * Kμ k + Kν k)) * V N) * (|s| ^ 3 / (V N * r N)) :=
                mul_le_mul_of_nonneg_right hcoeff_V (by positivity)
            _ = B_pt / r N := by
                dsimp only [B_pt]
                field_simp [hVN_pos.ne', hrN_pos.ne']
        · rw [Set.indicator_of_notMem hs]
          exact div_nonneg hB_pt_nonneg (Real.sqrt_nonneg _)
      have hzero_lim : Tendsto (fun N : ℕ ↦ B_pt / r N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hr_top
      exact squeeze_zero_norm' hpt_bound hzero_lim
  have htail_lim := tendsto_setIntegral_compl_Icc_exp_neg_half_sq hr_top
  have hcomb_lim :
      Tendsto (fun N : ℕ ↦
        (2 * Real.pi)⁻¹ * (∫ s in I N, ‖φ N (s / r N) - g N s‖) +
          (2 * Real.pi)⁻¹ * ∫ s in (I N)ᶜ, Real.exp (-(s ^ 2 / 2))) atTop (𝓝 0) := by
    have hlim := (hmain_lim.const_mul (2 * Real.pi)⁻¹).add (htail_lim.const_mul (2 * Real.pi)⁻¹)
    rw [mul_zero, add_zero] at hlim
    exact hlim
  exact squeeze_zero_norm'
    (hf_bound.mono fun N hN ↦ by rwa [Real.norm_eq_abs, abs_abs])
    hcomb_lim

/-! ### Concrete Non-Vacuity Witness (`m = 1` Shifted Bernoulli Convolution) -/

private noncomputable def shiftedBernoulliPMF : PMF ℤ :=
  PMF.ofFinset (fun x : ℤ ↦ if x = 0 ∨ x = 1 then (2 : ℝ≥0∞)⁻¹ else 0) ({0, 1} : Finset ℤ)
    (by
      rw [Finset.sum_pair (by omega)]
      simp [ENNReal.inv_two_add_inv_two])
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2])

private lemma hasFiniteThirdMomentPMF_shiftedBernoulli :
    HasFiniteThirdMomentPMF shiftedBernoulliPMF := by
  rw [hasFiniteThirdMomentPMF_iff]
  refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun x hx ↦ ?_
  have h0 : shiftedBernoulliPMF x = 0 := PMF.ofFinset_apply_of_notMem _ _ hx
  simp [h0]

private lemma hasConsecutiveAtomsPMF_shiftedBernoulli :
    HasConsecutiveAtomsPMF shiftedBernoulliPMF := by
  refine ⟨0, ?_, ?_⟩
  · simp [shiftedBernoulliPMF]
  · simp [shiftedBernoulliPMF]

private lemma pmfIntMean_shiftedBernoulli : pmfIntMean shiftedBernoulliPMF = 1 / 2 := by
  rw [pmfIntMean, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by omega)]
    simp [shiftedBernoulliPMF]
  · intro x hx
    have h0 : shiftedBernoulliPMF x = 0 := PMF.ofFinset_apply_of_notMem _ _ hx
    simp [h0]

private lemma pmfIntVar_shiftedBernoulli : pmfIntVar shiftedBernoulliPMF = 1 / 4 := by
  rw [pmfIntVar, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by omega), pmfIntMean_shiftedBernoulli]
    simp [shiftedBernoulliPMF]
    norm_num
  · intro x hx
    have h0 : shiftedBernoulliPMF x = 0 := PMF.ofFinset_apply_of_notMem _ _ hx
    simp [h0]

private lemma hasFiniteThirdMomentPMF_pureZero : HasFiniteThirdMomentPMF (PMF.pure 0) := by
  rw [hasFiniteThirdMomentPMF_iff]
  refine summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun x hx ↦ ?_
  simp only [Finset.mem_singleton] at hx
  simp [PMF.pure_apply, hx]

private lemma pmfIntMean_pureZero : pmfIntMean (PMF.pure 0) = 0 := by
  rw [pmfIntMean, tsum_eq_single (0 : ℤ)]
  · simp
  · intro x hx; simp [PMF.pure_apply, hx]

private lemma pmfIntVar_pureZero : pmfIntVar (PMF.pure 0) = 0 := by
  rw [pmfIntVar, tsum_eq_single (0 : ℤ)]
  · simp [pmfIntMean_pureZero]
  · intro x hx; simp [PMF.pure_apply, hx]

/-- Concrete `m = 1` non-vacuity witness for
`tendsto_sqrt_var_mul_weightedIntConvPMF_zero_sub_gaussian`:
for `N + 1` i.i.d. fair `{0, 1}`-valued steps (`mean = 1/2`, `variance = 1/4`),
`√((N + 1)/4) · P(S_{N+1} = 0) - (2π)^(-1/2) exp(-(N + 1)/2) → 0` as `N → ∞`. -/
theorem exists_weightedIntConvPMF_localCLT_nontrivial :
    ∃ (μ ν : Fin 1 → PMF ℤ),
      (∀ k, HasFiniteThirdMomentPMF (μ k)) ∧
      (∀ k, HasConsecutiveAtomsPMF (μ k)) ∧
      (∀ k, HasFiniteThirdMomentPMF (ν k)) ∧
      Tendsto (fun N : ℕ ↦
        |Real.sqrt (((N + 1 : ℕ) : ℝ) / 4) *
            ((weightedIntConvPMF μ ν (fun _ : Fin 1 ↦ N + 1) 0).toReal) -
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(((N + 1 : ℕ) : ℝ) / 2))|)
        atTop (𝓝 0) := by
  refine ⟨fun _ ↦ shiftedBernoulliPMF, fun _ ↦ PMF.pure 0,
    fun _ ↦ hasFiniteThirdMomentPMF_shiftedBernoulli,
    fun _ ↦ hasConsecutiveAtomsPMF_shiftedBernoulli,
    fun _ ↦ hasFiniteThirdMomentPMF_pureZero, ?_⟩
  have hmain := tendsto_sqrt_var_mul_weightedIntConvPMF_zero_sub_gaussian
    (m := 1) (fun _ ↦ shiftedBernoulliPMF) (fun _ ↦ PMF.pure 0)
    (fun _ ↦ hasFiniteThirdMomentPMF_shiftedBernoulli)
    (fun _ ↦ hasConsecutiveAtomsPMF_shiftedBernoulli)
    (fun _ ↦ hasFiniteThirdMomentPMF_pureZero)
    (fun N _ ↦ N + 1) (fun _ ↦ 1)
    (by
      simpa using tendsto_add_atTop_nat 1)
    (fun _ ↦ zero_le_one)
    (by simp)
    (fun k ↦ by
      fin_cases k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
      simp [div_self hpos])
  refine hmain.congr fun N ↦ ?_
  have hM : (∑ k : Fin 1,
      (((N + 1 : ℕ) : ℝ) * pmfIntMean shiftedBernoulliPMF + pmfIntMean (PMF.pure 0))) =
      ((N + 1 : ℕ) : ℝ) / 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      pmfIntMean_shiftedBernoulli, pmfIntMean_pureZero, add_zero]
    ring
  have hV : (∑ k : Fin 1,
      (((N + 1 : ℕ) : ℝ) * pmfIntVar shiftedBernoulliPMF + pmfIntVar (PMF.pure 0))) =
      ((N + 1 : ℕ) : ℝ) / 4 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      pmfIntVar_shiftedBernoulli, pmfIntVar_pureZero, add_zero]
    ring
  dsimp only
  rw [hM, hV]
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hexp : -(((N + 1 : ℕ) : ℝ) / 2) ^ 2 / (2 * (((N + 1 : ℕ) : ℝ) / 4)) =
      -(((N + 1 : ℕ) : ℝ) / 2) := by
    field_simp [hpos.ne']; ring
  rw [hexp]

end ProbabilityTheory
