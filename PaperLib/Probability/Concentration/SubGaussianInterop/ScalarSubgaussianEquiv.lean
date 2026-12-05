module

public import PaperLib.Probability.Concentration.SubgaussianMomentClass
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Concentration.SubgaussianTail

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import PaperLib.Probability.Moments.OptimalVarianceProxy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Five-Way Equivalence for Scalar Sub-Gaussian Random Variables

Quantitative interoperability bridge uniting the five classical characterizations of scalar
sub-Gaussian random variables (Vershynin, *High-Dimensional Probability*, Proposition 2.5.2) across
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms:

1. Mathlib's moment-generating function predicate `ProbabilityTheory.HasSubgaussianMGF`,
2. Two-sided sub-Gaussian tail decay `ProbabilityTheory.SubgaussianInterop.HasSubgaussianTail`
   together with `TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF`,
3. $L^p$ moment growth `ProbabilityTheory.IsSubgaussianMomentBounded`,
4. Orlicz $\psi_2$ square-exponential integrability
   `ProbabilityTheory.SubgaussianInterop.HasPsi2SqExp`,
5. Quadratic moment-generating function bounds for centered random variables,

together with zero-mean extraction, the sharp variance bound `Var[X; P] ≤ c`, centering stability
`X - E[X]`, and non-degenerate positive and negative witnesses.

## Main declarations

* `ProbabilityTheory.SubgaussianInterop.HasSubgaussianTail`,
  `ProbabilityTheory.SubgaussianInterop.HasPsi2SqExp`
* `ProbabilityTheory.SubgaussianInterop.chernoffTail_of_hasSubgaussianMGF`
* `ProbabilityTheory.SubgaussianInterop.shifted_tail_of_hasSubgaussianMGF`
* `ProbabilityTheory.SubgaussianInterop.momentBounded_of_chernoffTail`
* `ProbabilityTheory.SubgaussianInterop.psi2SqExp_of_momentBounded`
* `ProbabilityTheory.SubgaussianInterop.chernoffTail_of_psi2SqExp`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianMGF_of_centered_momentBounded`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianMGF_of_centered_chernoffTail`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianMGF_of_centered_psi2SqExp`
* `ProbabilityTheory.SubgaussianInterop.integral_eq_zero_of_hasSubgaussianMGF`
* `ProbabilityTheory.SubgaussianInterop.variance_le_of_hasSubgaussianMGF`
* `ProbabilityTheory.SubgaussianInterop.integral_sq_le_of_hasSubgaussianMGF`
* `ProbabilityTheory.SubgaussianInterop.momentBounded_sub_integral`
* `ProbabilityTheory.SubgaussianInterop.hasSubgaussianMGF_centering_transfer`
* `ProbabilityTheory.SubgaussianInterop.tauCetiTail_iff_momentBounded`
* `ProbabilityTheory.SubgaussianInterop.psi2SqExp_iff_momentBounded`
* `ProbabilityTheory.SubgaussianInterop.scalar_fiveWay_subgaussian_equiv`
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.SubgaussianInterop

section Predicates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two-sided sub-Gaussian tail decay at scale $K \ge 0$: `X` is a.e. strongly measurable,
vanishes a.e. when $K = 0$, and satisfies
$P(\{|X| \ge t\}) \le \mathrm{ENNReal.ofReal}(2 \exp(-t^2 / K^2))$ for all $t \ge 0$ when $K > 0$.
Using the extended-real measure prevents vacuous satisfaction on infinite measure spaces where
`Measure.real ⊤ = 0`. -/
def HasSubgaussianTail (X : Ω → ℝ) (K : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  0 ≤ K ∧ AEStronglyMeasurable X P ∧ (K = 0 → X =ᵐ[P] 0) ∧
    ∀ t : ℝ, 0 ≤ t → 0 < K → P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / K ^ 2))

/-- Definitional equality for `HasSubgaussianTail`. -/
theorem hasSubgaussianTail_def (X : Ω → ℝ) (K : ℝ) (P : Measure Ω) :
    HasSubgaussianTail X K P =
      (0 ≤ K ∧ AEStronglyMeasurable X P ∧ (K = 0 → X =ᵐ[P] 0) ∧
        ∀ t : ℝ, 0 ≤ t → 0 < K →
          P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / K ^ 2))) := by
  rfl

/-- Logical equivalence characterizing `HasSubgaussianTail`. -/
@[simp, grind =]
theorem hasSubgaussianTail_iff {X : Ω → ℝ} {K : ℝ} {P : Measure Ω} :
    HasSubgaussianTail X K P ↔
      0 ≤ K ∧ AEStronglyMeasurable X P ∧ (K = 0 → X =ᵐ[P] 0) ∧
        ∀ t : ℝ, 0 ≤ t → 0 < K →
          P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / K ^ 2)) :=
  Iff.rfl

/-- Orlicz $\psi_2$ square-exponential integrability at scale $K \ge 0$: `X` is a.e. strongly
measurable, vanishes a.e. when $K = 0$, and satisfies
$\exp(X^2 / K^2) \in L^1(P)$ with $\int \exp(X^2 / K^2)\,dP \le 2$ when $K > 0$. -/
def HasPsi2SqExp (X : Ω → ℝ) (K : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  0 ≤ K ∧ AEStronglyMeasurable X P ∧ (K = 0 → X =ᵐ[P] 0) ∧
    (0 < K → Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) P ∧
      ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂P ≤ 2)

/-- Definitional equality for `HasPsi2SqExp`. -/
theorem hasPsi2SqExp_def (X : Ω → ℝ) (K : ℝ) (P : Measure Ω) :
    HasPsi2SqExp X K P =
      (0 ≤ K ∧ AEStronglyMeasurable X P ∧ (K = 0 → X =ᵐ[P] 0) ∧
        (0 < K → Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) P ∧
          ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂P ≤ 2)) := by
  rfl

/-- Logical equivalence characterizing `HasPsi2SqExp`. -/
@[simp, grind =]
theorem hasPsi2SqExp_iff {X : Ω → ℝ} {K : ℝ} {P : Measure Ω} :
    HasPsi2SqExp X K P ↔
      0 ≤ K ∧ AEStronglyMeasurable X P ∧ (K = 0 → X =ᵐ[P] 0) ∧
        (0 < K → Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) P ∧
          ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂P ≤ 2) :=
  Iff.rfl

namespace HasSubgaussianTail

variable {P : Measure Ω} {X Y : Ω → ℝ} {K K' : ℝ}

/-- Nonnegativity of the sub-Gaussian tail scale parameter. -/
theorem nonneg (h : HasSubgaussianTail X K P) : 0 ≤ K := h.1

/-- Strong a.e. measurability extracted from `HasSubgaussianTail`. -/
theorem aestronglyMeasurable (h : HasSubgaussianTail X K P) : AEStronglyMeasurable X P := h.2.1

/-- Vanishing a.e. when the sub-Gaussian tail scale parameter is zero. -/
theorem ae_eq_zero_of_zero (h : HasSubgaussianTail X 0 P) : X =ᵐ[P] 0 := h.2.2.1 rfl

/-- Extended-real quantitative tail bound for positive scale $K > 0$ and threshold $t \ge 0$. -/
theorem measure_abs_ge_le (h : HasSubgaussianTail X K P) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / K ^ 2)) :=
  h.2.2.2 t ht hK

/-- Real-valued quantitative tail bound for positive scale $K > 0$ and threshold $t \ge 0$. -/
theorem measureReal_abs_ge_le (h : HasSubgaussianTail X K P) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / K ^ 2) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (h.measure_abs_ge_le hK ht)

/-- Monotonicity of `HasSubgaussianTail` in the scale parameter $K$. -/
theorem mono [IsProbabilityMeasure P] (h : HasSubgaussianTail X K P) (hle : K ≤ K') :
    HasSubgaussianTail X K' P := by
  refine ⟨h.1.trans hle, h.2.1, fun hK'0 ↦ h.2.2.1 (le_antisymm (hle.trans hK'0.le) h.1),
    fun t ht hK'pos ↦ ?_⟩
  rcases eq_or_lt_of_le h.1 with rfl | hKpos
  · have hzero := h.2.2.1 rfl
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have hle1 : P {ω | (0 : ℝ) ≤ |X ω|} ≤ ENNReal.ofReal 1 := by
        calc P {ω | (0 : ℝ) ≤ |X ω|} ≤ P Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
          _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      exact hle1.trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · have hnull : P {ω | t ≤ |X ω|} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) hzero
        intro hX0
        have hmem : t ≤ |X ω| := Set.mem_ofPred_eq.mp hω
        have hX0' : X ω = 0 := hX0
        rw [hX0', abs_zero] at hmem
        linarith
      rw [hnull]
      exact zero_le
  · refine (h.2.2.2 t ht hKpos).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hKpos)
      (pow_le_pow_left₀ hKpos.le hle 2)

/-- Almost-everywhere congruence for `HasSubgaussianTail`. -/
theorem congr (h : HasSubgaussianTail X K P) (hXY : X =ᵐ[P] Y) :
    HasSubgaussianTail Y K P := by
  refine ⟨h.1, h.2.1.congr hXY, fun hK0 ↦ hXY.symm.trans (h.2.2.1 hK0), fun t ht hKpos ↦ ?_⟩
  have hset : ({ω | t ≤ |Y ω|} : Set Ω) =ᵐ[P] {ω | t ≤ |X ω|} := by
    filter_upwards [hXY] with ω hω
    simp [hω]
  rw [measure_congr hset]
  exact h.2.2.2 t ht hKpos

/-- Negation invariance for `HasSubgaussianTail`. -/
theorem neg (h : HasSubgaussianTail X K P) : HasSubgaussianTail (-X) K P := by
  refine ⟨h.1, h.2.1.neg, fun hK0 ↦ by simpa using (h.2.2.1 hK0).neg, fun t ht hKpos ↦ ?_⟩
  simpa only [Pi.neg_apply, abs_neg] using h.2.2.2 t ht hKpos

/-- Scaling stability for `HasSubgaussianTail`. -/
theorem const_mul (h : HasSubgaussianTail X K P) (a : ℝ) :
    HasSubgaussianTail (fun ω ↦ a * X ω) (|a| * K) P := by
  refine ⟨mul_nonneg (abs_nonneg a) h.1, h.2.1.const_mul a, fun haK ↦ ?_, fun t ht haKpos ↦ ?_⟩
  · rcases mul_eq_zero.mp haK with ha0 | hK0
    · have ha : a = 0 := abs_eq_zero.mp ha0
      exact ae_of_all P fun ω ↦ by simp [ha]
    · filter_upwards [h.2.2.1 hK0] with ω hω
      simp [hω]
  · have ha_pos : 0 < |a| := pos_of_mul_pos_left haKpos h.1
    have hK_pos : 0 < K := pos_of_mul_pos_right haKpos (abs_nonneg a)
    have hset : {ω | t ≤ |a * X ω|} = {ω | t / |a| ≤ |X ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, abs_mul, div_le_iff₀' ha_pos]
    rw [hset]
    refine (h.2.2.2 (t / |a|) (div_nonneg ht ha_pos.le) hK_pos).trans_eq ?_
    congr 3
    field_simp [ha_pos.ne', hK_pos.ne']

/-- The zero random variable satisfies `HasSubgaussianTail` at scale $0$. -/
theorem zero : HasSubgaussianTail (0 : Ω → ℝ) 0 P :=
  ⟨le_rfl, aestronglyMeasurable_const, fun _ ↦ ae_eq_rfl, fun _ _ h0 ↦ (lt_irrefl 0 h0).elim⟩

end HasSubgaussianTail

namespace HasPsi2SqExp

variable {P : Measure Ω} {X Y : Ω → ℝ} {K K' : ℝ}

/-- Nonnegativity of the $\psi_2$ Orlicz scale parameter. -/
theorem nonneg (h : HasPsi2SqExp X K P) : 0 ≤ K := h.1

/-- Strong a.e. measurability extracted from `HasPsi2SqExp`. -/
theorem aestronglyMeasurable (h : HasPsi2SqExp X K P) : AEStronglyMeasurable X P := h.2.1

/-- Vanishing a.e. when the $\psi_2$ Orlicz scale parameter is zero. -/
theorem ae_eq_zero_of_zero (h : HasPsi2SqExp X 0 P) : X =ᵐ[P] 0 := h.2.2.1 rfl

/-- Integrability of $\exp(X^2 / K^2)$ for positive scale $K > 0$. -/
theorem integrable_exp_sq_div (h : HasPsi2SqExp X K P) (hK : 0 < K) :
    Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) P :=
  (h.2.2.2 hK).1

/-- Integral bound $\int \exp(X^2 / K^2)\,dP \le 2$ for positive scale $K > 0$. -/
theorem integral_exp_sq_div_le (h : HasPsi2SqExp X K P) (hK : 0 < K) :
    ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂P ≤ 2 :=
  (h.2.2.2 hK).2

/-- Monotonicity of `HasPsi2SqExp` in the scale parameter $K$. -/
theorem mono [IsProbabilityMeasure P] (h : HasPsi2SqExp X K P) (hle : K ≤ K') :
    HasPsi2SqExp X K' P := by
  refine ⟨h.1.trans hle, h.2.1, fun hK'0 ↦ h.2.2.1 (le_antisymm (hle.trans hK'0.le) h.1),
    fun hK'pos ↦ ?_⟩
  rcases eq_or_lt_of_le h.1 with rfl | hKpos
  · have hzero := h.2.2.1 rfl
    have heq : (fun ω ↦ Real.exp (X ω ^ 2 / K' ^ 2)) =ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hzero] with ω hω
      simp [hω]
    refine ⟨(integrable_const (1 : ℝ)).congr heq.symm, ?_⟩
    rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]
    norm_num
  · have hpoint : ∀ ω, Real.exp (X ω ^ 2 / K' ^ 2) ≤ Real.exp (X ω ^ 2 / K ^ 2) := fun ω ↦
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hKpos)
        (pow_le_pow_left₀ hKpos.le hle 2)
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / K' ^ 2)) P :=
      (((h.2.1.aemeasurable.pow_const 2).div_const (K' ^ 2)).exp).aestronglyMeasurable
    have hint : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K' ^ 2)) P :=
      (h.2.2.2 hKpos).1.mono' hmeas (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hpoint ω)
    exact ⟨hint, (integral_mono hint (h.2.2.2 hKpos).1 hpoint).trans (h.2.2.2 hKpos).2⟩

/-- Almost-everywhere congruence for `HasPsi2SqExp`. -/
theorem congr (h : HasPsi2SqExp X K P) (hXY : X =ᵐ[P] Y) : HasPsi2SqExp Y K P := by
  refine ⟨h.1, h.2.1.congr hXY, fun hK0 ↦ hXY.symm.trans (h.2.2.1 hK0), fun hKpos ↦ ?_⟩
  have heq : (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) =ᵐ[P] (fun ω ↦ Real.exp (Y ω ^ 2 / K ^ 2)) := by
    filter_upwards [hXY] with ω hω
    simp [hω]
  exact ⟨(h.2.2.2 hKpos).1.congr heq, by rw [← integral_congr_ae heq]; exact (h.2.2.2 hKpos).2⟩

/-- Negation invariance for `HasPsi2SqExp`. -/
theorem neg (h : HasPsi2SqExp X K P) : HasPsi2SqExp (-X) K P := by
  refine ⟨h.1, h.2.1.neg, fun hK0 ↦ by simpa using (h.2.2.1 hK0).neg, fun hKpos ↦ ?_⟩
  simpa only [Pi.neg_apply, neg_sq] using h.2.2.2 hKpos

/-- Scaling stability for `HasPsi2SqExp`. -/
theorem const_mul (h : HasPsi2SqExp X K P) (a : ℝ) :
    HasPsi2SqExp (fun ω ↦ a * X ω) (|a| * K) P := by
  refine ⟨mul_nonneg (abs_nonneg a) h.1, h.2.1.const_mul a, fun haK ↦ ?_, fun haKpos ↦ ?_⟩
  · rcases mul_eq_zero.mp haK with ha0 | hK0
    · have ha : a = 0 := abs_eq_zero.mp ha0
      exact ae_of_all P fun ω ↦ by simp [ha]
    · filter_upwards [h.2.2.1 hK0] with ω hω
      simp [hω]
  · have ha_pos : 0 < |a| := pos_of_mul_pos_left haKpos h.1
    have ha_ne : a ≠ 0 := abs_pos.mp ha_pos
    have hK_pos : 0 < K := pos_of_mul_pos_right haKpos (abs_nonneg a)
    have hfn : (fun ω ↦ Real.exp ((a * X ω) ^ 2 / (|a| * K) ^ 2)) =
        (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) := by
      ext ω
      congr 1
      rw [mul_pow, mul_pow, sq_abs]
      field_simp [ha_ne, hK_pos.ne']
    rw [hfn]
    exact h.2.2.2 hK_pos

/-- The zero random variable satisfies `HasPsi2SqExp` at scale $0$. -/
theorem zero : HasPsi2SqExp (0 : Ω → ℝ) 0 P :=
  ⟨le_rfl, aestronglyMeasurable_const, fun _ ↦ ae_eq_rfl, fun h0 ↦ (lt_irrefl 0 h0).elim⟩

end HasPsi2SqExp

end Predicates

/-! ### Elementary Gamma and Series Estimates -/

section Helpers

private lemma gamma_two_eq_one : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  simp

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  rw [Real.Gamma_eq_integral (by linarith)]
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Ioi 0) volume := by
    have hG1 := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1)
    by_contra hnot
    rw [integral_undef hnot] at hG1
    norm_num [Real.Gamma_one] at hG1
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) volume := by
    have hG2 := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)
    by_contra hnot
    rw [integral_undef hnot] at hG2
    linarith [gamma_two_eq_one]
  have h1 : IntegrableOn (fun t : ℝ ↦ (2 - x) * (Real.exp (-t) * t ^ ((1 : ℝ) - 1)))
      (Ioi 0) volume := hint1.const_mul (2 - x)
  have h2 : IntegrableOn (fun t : ℝ ↦ (x - 1) * (Real.exp (-t) * t ^ ((2 : ℝ) - 1)))
      (Ioi 0) volume := hint2.const_mul (x - 1)
  have hfun : EqOn
      (fun t : ℝ ↦ (2 - x) * (Real.exp (-t) * t ^ ((1 : ℝ) - 1)) +
        (x - 1) * (Real.exp (-t) * t ^ ((2 : ℝ) - 1)))
      (fun t : ℝ ↦ ((2 - x) + (x - 1) * t) * Real.exp (-t)) (Ioi 0) := by
    intro t _
    norm_num
    ring
  have hdom : IntegrableOn (fun t : ℝ ↦ ((2 - x) + (x - 1) * t) * Real.exp (-t))
      (Ioi 0) volume := (h1.add h2).congr_fun hfun measurableSet_Ioi
  have hint_x : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (x - 1)) (Ioi 0) volume := by
    have hG := Real.Gamma_eq_integral (by linarith : 0 < x)
    by_contra hnot
    rw [integral_undef hnot] at hG
    linarith [Real.Gamma_pos_of_pos (by linarith : 0 < x)]
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-t) * t ^ (x - 1) ≤ ((2 - x) + (x - 1) * t) * Real.exp (-t) := by
    intro t ht
    rw [mem_Ioi] at ht
    have hyoung : t ^ (x - 1) ≤ (2 - x) + (x - 1) * t := by
      rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · norm_num
      · rcases eq_or_lt_of_le hx2 with rfl | hx2'
        · norm_num
        · have hgm := Real.geom_mean_le_arith_mean2_weighted (show (0 : ℝ) ≤ 2 - x by linarith)
            (show (0 : ℝ) ≤ x - 1 by linarith) zero_le_one ht.le (by ring)
          simpa using hgm
    nlinarith [Real.exp_pos (-t)]
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)
      ≤ ∫ t in Ioi (0 : ℝ), ((2 - x) + (x - 1) * t) * Real.exp (-t) :=
        setIntegral_mono_on hint_x hdom measurableSet_Ioi hpoint
    _ = (2 - x) * Real.Gamma 1 + (x - 1) * Real.Gamma 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioi hfun.symm, integral_add h1 h2,
          integral_const_mul, integral_const_mul,
          ← Real.Gamma_eq_integral zero_lt_one, ← Real.Gamma_eq_integral two_pos]
    _ = 1 := by rw [Real.Gamma_one, gamma_two_eq_one]; ring

private lemma nat_factorial_le_pow_pred (n : ℕ) (hn : 1 ≤ n) : n.factorial ≤ n ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : k.factorial ≤ k ^ (k - 1) := ih (Nat.pos_of_ne_zero hk)
      have h2 : k ^ (k - 1) ≤ (k + 1) ^ (k - 1) := Nat.pow_le_pow_left (Nat.le_succ k) _
      have h3 : (k + 1) * (k + 1) ^ (k - 1) = (k + 1) ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      calc (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        _ ≤ (k + 1) * (k + 1) ^ (k - 1) := Nat.mul_le_mul_left _ (h1.trans h2)
        _ = (k + 1) ^ k := h3

private lemma two_mul_gamma_half_add_one_le {p : ℝ} (hp : 1 ≤ p) :
    2 * Real.Gamma (p / 2 + 1) ≤ (2 * Real.sqrt p) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h2p : (2 : ℝ) ≤ 2 ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  have hsqrt : p ^ (p / 2) = (Real.sqrt p) ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]
    congr 1
    ring
  rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg p), ← hsqrt]
  by_cases hp2 : p ≤ 2
  · have hG : Real.Gamma (p / 2 + 1) ≤ 1 := gamma_le_one_of_mem_Icc (by linarith) (by linarith)
    have hpow : (1 : ℝ) ≤ p ^ (p / 2) := Real.one_le_rpow hp (by positivity)
    nlinarith
  · push Not at hp2
    set m : ℕ := ⌈p / 2⌉₊
    have hm_ge2 : 2 ≤ m := Nat.succ_le_of_lt
      (Nat.one_lt_cast.mp ((by linarith : (1 : ℝ) < p / 2).trans_le (Nat.le_ceil _)))
    have hm_lt : (m : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have ha : p / 2 + 1 ∈ Ici (2 : ℝ) := by change (2 : ℝ) ≤ p / 2 + 1; linarith
    have hb : (m : ℝ) + 1 ∈ Ici (2 : ℝ) := by
      change (2 : ℝ) ≤ (m : ℝ) + 1
      exact_mod_cast (by omega : 2 ≤ m + 1)
    have hG : Real.Gamma (p / 2 + 1) ≤ p ^ (p / 2) :=
      (Real.Gamma_strictMonoOn_Ici.monotoneOn ha hb (by linarith [Nat.le_ceil (p / 2)])).trans <|
        (Real.Gamma_nat_eq_factorial m).trans_le <|
          (by exact_mod_cast nat_factorial_le_pow_pred m (by omega) :
            (m.factorial : ℝ) ≤ ((m ^ (m - 1) : ℕ) : ℝ)).trans <|
            (by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) _ :
              ((m ^ (m - 1) : ℕ) : ℝ) ≤ p ^ (m - 1)).trans <|
              (Real.rpow_natCast p (m - 1)).symm.trans_le <|
                Real.rpow_le_rpow_of_exponent_le (by linarith)
                  (by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith)
    exact mul_le_mul h2p hG (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)

private lemma two_mul_pow_div_factorial_le_six_pow (k : ℕ) :
    ((2 * k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ 6 ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
      (Finset.single_le_sum (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
    have he3 : Real.exp (k : ℝ) ≤ 3 ^ k := by
      rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]]
      exact pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) k
    calc ((2 * k : ℕ) : ℝ) ^ k / (k.factorial : ℝ)
        = 2 ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_div_assoc]
      _ ≤ 2 ^ k * (3 ^ k) := mul_le_mul_of_nonneg_left (hexp.trans he3) (by positivity)
      _ = 6 ^ k := by rw [← mul_pow]; norm_num

private lemma ae_eq_zero_of_isSubgaussianMomentBounded_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : IsSubgaussianMomentBounded X P 0) :
    X =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ |X ω|) P := hX.integrable.abs
  have h1 : ∫ ω, |X ω| ∂P ≤ 0 := by
    have hle := hX.integral_abs_rpow_le (p := 1) le_rfl
    simpa using hle
  have h0 : ∫ ω, |X ω| ∂P = 0 := le_antisymm h1 (integral_nonneg fun _ ↦ abs_nonneg _)
  have habs := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint).mp h0
  filter_upwards [habs] with ω hω
  exact abs_eq_zero.mp hω

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma measure_ne_top_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c P) (s : Set Ω) :
    P s ≠ ⊤ := by
  have h0 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := by
    simpa using hX.integrable_exp_mul 0
  have : IsFiniteMeasure P := (integrable_const_iff.mp h0).resolve_left one_ne_zero
  exact measure_ne_top P s

end Helpers

/-! ### Quantitative Five-Way Sub-Gaussian Equivalence Cycle -/

section QuantitativeCycle

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- **MGF-to-tail bridge**: if `HasSubgaussianMGF X c P`, then `X` satisfies two-sided Chernoff
sub-Gaussian tail decay `HasSubgaussianTail X (√(2 * c)) P`. -/
theorem chernoffTail_of_hasSubgaussianMGF {c : ℝ≥0} (hX : HasSubgaussianMGF X c P) :
    HasSubgaussianTail X (Real.sqrt (2 * (c : ℝ))) P := by
  refine ⟨Real.sqrt_nonneg _, hX.aestronglyMeasurable, fun h0 ↦ ?_, fun t ht _ ↦ ?_⟩
  · have hc0 : c = 0 := by
      have hsq : 2 * (c : ℝ) = 0 := by
        have := congrArg (· ^ 2) h0
        simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (c : ℝ))] using this
      exact NNReal.coe_injective (by change (c : ℝ) = 0; linarith)
    subst hc0
    exact hX.ae_eq_zero_of_hasSubgaussianMGF_zero
  · rw [← ENNReal.ofReal_toReal (measure_ne_top_of_hasSubgaussianMGF hX _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htail := hX.measureReal_abs_ge_le_two_mul_exp ht
    rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (c : ℝ))]

/-- **Shifted-center TauCeti tail transfer**: direct interoperability wrapper over
`TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF`, transferring sub-Gaussian
concentration around a center $c_0$ to any nearby target $t$ with $|c_0 - t| \le \varepsilon / 2$.
-/
theorem shifted_tail_of_hasSubgaussianMGF {c₀ t ε : ℝ} {σ : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - c₀) σ P) (hct : |c₀ - t| ≤ ε / 2) :
    P.real {ω | ε ≤ |X ω - t|} ≤ 2 * Real.exp (-(ε / 2) ^ 2 / (2 * (σ : ℝ))) :=
  TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF hX hct

/-- **TauCeti zero-shift tail specialization**: evaluating the TauCeti shifted-center bound at
$t = c_0$ yields `HasSubgaussianTail (fun ω ↦ X ω - c₀) (2 * √(2 * σ)) P`. -/
theorem hasSubgaussianTail_sub_const_of_tauCeti {c₀ : ℝ} {σ : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - c₀) σ P) :
    HasSubgaussianTail (fun ω ↦ X ω - c₀) (2 * Real.sqrt (2 * (σ : ℝ))) P := by
  refine ⟨by positivity, hX.aestronglyMeasurable, fun h0 ↦ ?_, fun ε hε _ ↦ ?_⟩
  · have hσ0 : σ = 0 := by
      have hsqrt0 : Real.sqrt (2 * (σ : ℝ)) = 0 := by linarith
      have hsq : 2 * (σ : ℝ) = 0 := by
        have := congrArg (· ^ 2) hsqrt0
        simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (σ : ℝ))] using this
      exact NNReal.coe_injective (by change (σ : ℝ) = 0; linarith)
    subst hσ0
    exact hX.ae_eq_zero_of_hasSubgaussianMGF_zero
  · rw [← ENNReal.ofReal_toReal (measure_ne_top_of_hasSubgaussianMGF hX _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htau := TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF
      (c := c₀) (t := c₀) (ε := ε) hX (by simp; linarith)
    refine htau.trans_eq ?_
    congr 2
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (σ : ℝ))]
    ring

/-- **Tail-to-moment bridge**: on any measure space, two-sided sub-Gaussian tail decay at scale
$K$ implies $L^p$ sub-Gaussian moment bounds `IsSubgaussianMomentBounded X P (2 * K)`. -/
theorem momentBounded_of_chernoffTail {K : ℝ}
    (hX : HasSubgaussianTail X K P) :
    IsSubgaussianMomentBounded X P (2 * K) := by
  rw [isSubgaussianMomentBounded_iff]
  rcases eq_or_lt_of_le hX.1 with hK0 | hKpos
  · subst hK0
    have hzero := hX.ae_eq_zero_of_zero
    refine ⟨by norm_num, fun p hp ↦ ?_⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hmem : MemLp X (ENNReal.ofReal p) P :=
      (MemLp.zero (p := ENNReal.ofReal p)).ae_eq hzero.symm
    refine ⟨hmem, ?_⟩
    have habs : (fun ω ↦ |X ω| ^ p) =ᵐ[P] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hzero] with ω hω
      simp [hω, Real.zero_rpow hp_pos.ne']
    rw [integral_congr_ae habs, integral_zero, Real.zero_rpow (by positivity)]
    norm_num
  · refine ⟨by positivity, fun p hp ↦ ?_⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    set σ : ℝ := Real.sqrt 2 * K
    have hσpos : 0 < σ := by positivity
    have hmeas_abs : AEMeasurable (fun ω ↦ |X ω|) P :=
      continuous_abs.measurable.comp_aemeasurable hX.2.1.aemeasurable
    have hmeas_pow : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) P :=
      (hmeas_abs.pow_const p).aestronglyMeasurable
    have hgamma_eq := two_mul_mul_integral_rpow_exp_neg_two_div_sq_Ioi hp_pos hσpos
    have hGpos : 0 < 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p := by
      have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp_pos)
      positivity
    have hint_rhs : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2))
        (Ioi (0 : ℝ)) volume := by
      by_contra hnot
      rw [integral_undef hnot, mul_zero] at hgamma_eq
      linarith
    have hmeas_le : ∀ r : ℝ, 0 < r →
        P {ω | r ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * r ^ 2 / σ ^ 2)) := by
      intro r hr
      refine (hX.measure_abs_ge_le hKpos hr.le).trans_eq ?_
      congr 3
      dsimp [σ]
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      field_simp [hKpos.ne']
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P ≤
        ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
      rw [lintegral_rpow_eq_lintegral_meas_le_mul P (ae_of_all P fun _ ↦ abs_nonneg _)
        hmeas_abs hp_pos]
      calc ENNReal.ofReal p *
              ∫⁻ r in Ioi (0 : ℝ), P {ω | r ≤ |X ω|} * ENNReal.ofReal (r ^ (p - 1))
          ≤ ENNReal.ofReal p * ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (2 * (r ^ (p - 1) * Real.exp (-2 * r ^ 2 / σ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun r hr ↦
              (mul_le_mul_left (hmeas_le r hr) _).trans_eq ?_) zero_le
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        _ = ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_rhs.const_mul 2)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                  exact mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _)
                    (Real.exp_nonneg _))),
              integral_const_mul, ← ENNReal.ofReal_mul hp_pos.le]
            congr 1
            linarith [hgamma_eq]
    have hfin : ∫⁻ ω, ‖|X ω| ^ p‖ₑ ∂P ≤
        ENNReal.ofReal (2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p) := by
      simpa [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] using hlint_le
    have hint : Integrable (fun ω ↦ |X ω| ^ p) P :=
      ⟨hmeas_pow, hfin.trans_lt ENNReal.ofReal_lt_top⟩
    have hmem : MemLp X (ENNReal.ofReal p) P := by
      rw [← integrable_norm_rpow_iff hX.2.1 (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
      simpa only [Real.norm_eq_abs] using hint
    refine ⟨hmem, ?_⟩
    have hint_le : ∫ ω, |X ω| ^ p ∂P ≤ 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hmeas_pow]
      exact ENNReal.toReal_le_of_le_ofReal hGpos.le hlint_le
    have hsimp : 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p =
        2 * Real.Gamma (p / 2 + 1) * K ^ p := by
      have hrec : p * Real.Gamma (p / 2) = 2 * Real.Gamma (p / 2 + 1) := by
        rw [Real.Gamma_add_one (half_pos hp_pos).ne']
        ring
      have hσ_rpow : σ ^ p = 2 ^ (p / 2) * K ^ p := by
        dsimp [σ]
        rw [Real.mul_rpow (Real.sqrt_nonneg 2) hKpos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul zero_le_two]
        congr 2
        ring
      have h2cancel : (2 : ℝ) ^ (-p / 2) * (2 : ℝ) ^ (p / 2) = 1 := by
        rw [← Real.rpow_add two_pos, show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
      calc 2 ^ (-p / 2) * p * Real.Gamma (p / 2) * σ ^ p
          = (2 ^ (-p / 2) * 2 ^ (p / 2)) * (p * Real.Gamma (p / 2)) * K ^ p := by
              rw [hσ_rpow]; ring
        _ = 2 * Real.Gamma (p / 2 + 1) * K ^ p := by rw [h2cancel, one_mul, hrec]
    have hpow_le : ∫ ω, |X ω| ^ p ∂P ≤ (2 * K * Real.sqrt p) ^ p := by
      calc ∫ ω, |X ω| ^ p ∂P
          ≤ 2 * Real.Gamma (p / 2 + 1) * K ^ p := hsimp ▸ hint_le
        _ ≤ (2 * Real.sqrt p) ^ p * K ^ p :=
            mul_le_mul_of_nonneg_right (two_mul_gamma_half_add_one_le hp)
              (Real.rpow_nonneg hKpos.le p)
        _ = (2 * K * Real.sqrt p) ^ p := by
            rw [← Real.mul_rpow (by positivity) hKpos.le]
            congr 1
            ring
    have hnn : 0 ≤ ∫ ω, |X ω| ^ p ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    exact (Real.rpow_le_rpow hnn hpow_le (by positivity)).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Moment-to-$\psi_2$ Orlicz bridge**: on a probability space, $L^p$ sub-Gaussian moment bounds
`IsSubgaussianMomentBounded X P B` imply square-exponential integrability
`HasPsi2SqExp X (4 * B) P`. -/
theorem psi2SqExp_of_momentBounded [IsProbabilityMeasure P] {B : ℝ}
    (hX : IsSubgaussianMomentBounded X P B) :
    HasPsi2SqExp X (4 * B) P := by
  have hB : 0 ≤ B := hX.nonneg
  have hmeas : AEStronglyMeasurable X P := hX.integrable.aestronglyMeasurable
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hzero := ae_eq_zero_of_isSubgaussianMomentBounded_zero hX
    refine ⟨by norm_num, hmeas, fun _ ↦ hzero, fun h0 ↦ by norm_num at h0⟩
  · refine ⟨by positivity, hmeas, fun h0 ↦ by linarith, fun _ ↦ ?_⟩
    set L : ℝ := 4 * B
    have hpoint : ∀ ω, ∑' k : ℕ, ENNReal.ofReal ((X ω ^ 2 / L ^ 2) ^ k / (k.factorial : ℝ)) =
        ENNReal.ofReal (Real.exp (X ω ^ 2 / L ^ 2)) := fun ω ↦ by
      have hs := hasSum_exp_real (X ω ^ 2 / L ^ 2)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs.summable, hs.tsum_eq]
    have hterm_le : ∀ k : ℕ,
        ∫⁻ ω, ENNReal.ofReal ((X ω ^ 2 / L ^ 2) ^ k / (k.factorial : ℝ)) ∂P ≤
          ENNReal.ofReal ((3 / 8 : ℝ) ^ k) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have h2k_ge : (1 : ℝ) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
        have hmem_2k : MemLp X (ENNReal.ofReal ((2 * k : ℕ) : ℝ)) P := hX.memLp_ofReal h2k_ge
        have hint_2k : Integrable (fun ω ↦ |X ω| ^ ((2 * k : ℕ) : ℝ)) P := by
          have hpos : (0 : ℝ) < (2 * k : ℕ) := by positivity
          have h := (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hpos).ne'
            ENNReal.ofReal_ne_top).mpr hmem_2k
          simpa only [ENNReal.toReal_ofReal hpos.le, Real.norm_eq_abs] using h
        have hint_pow : Integrable (fun ω ↦ X ω ^ (2 * k)) P := by
          refine hint_2k.congr (ae_of_all P fun ω ↦ ?_)
          dsimp only
          rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
        have hint_term : Integrable (fun ω ↦ (X ω ^ 2 / L ^ 2) ^ k / (k.factorial : ℝ)) P := by
          refine ((hint_pow.div_const ((L ^ 2) ^ k)).div_const (k.factorial : ℝ)).congr
            (ae_of_all P fun ω ↦ ?_)
          dsimp only
          rw [div_pow, pow_mul (X ω) 2 k]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_term (ae_of_all P fun _ ↦ by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpull : ∫ ω, (X ω ^ 2 / L ^ 2) ^ k / (k.factorial : ℝ) ∂P =
            (∫ ω, X ω ^ (2 * k) ∂P) / ((L ^ 2) ^ k * (k.factorial : ℝ)) := by
          have hfun : (fun ω ↦ (X ω ^ 2 / L ^ 2) ^ k / (k.factorial : ℝ)) =
              fun ω ↦ (X ω ^ (2 * k)) / ((L ^ 2) ^ k * (k.factorial : ℝ)) := by
            ext ω
            rw [div_pow, ← pow_mul, div_div]
          rw [hfun, integral_div]
        rw [hpull]
        have hmom : ∫ ω, X ω ^ (2 * k) ∂P ≤ ((2 * k : ℕ) : ℝ) ^ k * B ^ (2 * k) := by
          have hle := hX.integral_abs_rpow_le h2k_ge
          have heq_int : ∫ ω, |X ω| ^ ((2 * k : ℕ) : ℝ) ∂P = ∫ ω, X ω ^ (2 * k) ∂P :=
            integral_congr_ae (ae_of_all P fun ω ↦ by
              dsimp only
              rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul])
          rw [heq_int] at hle
          refine hle.trans_eq ?_
          rw [Real.rpow_natCast, mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
        have hcomb := two_mul_pow_div_factorial_le_six_pow k
        have hL_sq : (L ^ 2) ^ k = 16 ^ k * B ^ (2 * k) := by
          dsimp [L]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
            show (4 : ℝ) ^ (2 * k) = 16 ^ k by rw [pow_mul]; norm_num]
        calc (∫ ω, X ω ^ (2 * k) ∂P) / ((L ^ 2) ^ k * (k.factorial : ℝ))
            ≤ (((2 * k : ℕ) : ℝ) ^ k * B ^ (2 * k)) / ((L ^ 2) ^ k * (k.factorial : ℝ)) :=
              div_le_div_of_nonneg_right hmom (by positivity)
          _ = (((2 * k : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) / 16 ^ k := by
              rw [hL_sq]
              have hBne : B ^ (2 * k) ≠ 0 := (pow_pos hBpos _).ne'
              have hfac : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
              field_simp [hBne, hfac]
          _ ≤ 6 ^ k / 16 ^ k := div_le_div_of_nonneg_right hcomb (by positivity)
          _ = (3 / 8 : ℝ) ^ k := by
              rw [← div_pow]
              norm_num
    have hs_geom : HasSum (fun k : ℕ ↦ (3 / 8 : ℝ) ^ k) (8 / 5) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num)
      simpa only [show (1 - (3 / 8 : ℝ))⁻¹ = (8 / 5 : ℝ) by norm_num] using h
    have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / L ^ 2)) ∂P ≤
        ENNReal.ofReal (8 / 5) := by
      rw [lintegral_congr fun ω ↦ (hpoint ω).symm, lintegral_tsum fun k ↦
        ((((hmeas.aemeasurable.pow_const 2).div_const (L ^ 2)).pow_const k).div_const
          _).ennreal_ofReal]
      exact (tsum_le_tsum hterm_le).trans_eq <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_geom.summable,
          hs_geom.tsum_eq]
    have hmeas_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / L ^ 2)) P :=
      (((hmeas.aemeasurable.pow_const 2).div_const (L ^ 2)).exp).aestronglyMeasurable
    have hint_exp : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / L ^ 2)) P :=
      ⟨hmeas_exp, (hasFiniteIntegral_iff_ofReal (ae_of_all P fun _ ↦ Real.exp_nonneg _)).mpr
        (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint_exp, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all P fun _ ↦ Real.exp_nonneg _)]
      at hlint
    have h85 : ∫ ω, Real.exp (X ω ^ 2 / L ^ 2) ∂P ≤ 8 / 5 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlint
    linarith

/-- **$\psi_2$ Orlicz-to-tail bridge**: Markov's inequality on $\exp(X^2 / K^2)$ transfers
`HasPsi2SqExp X K P` directly to `HasSubgaussianTail X K P` with no constant loss. -/
theorem chernoffTail_of_psi2SqExp {K : ℝ} (hX : HasPsi2SqExp X K P) :
    HasSubgaussianTail X K P := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun t ht hKpos ↦ ?_⟩
  have ⟨hint, hle⟩ := hX.2.2.2 hKpos
  have hsub : {ω | t ≤ |X ω|} ⊆
      {ω | Real.exp (t ^ 2 / K ^ 2) ≤ Real.exp (X ω ^ 2 / K ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg K))
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ ht hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ Real.exp_nonneg _)
    hint (Real.exp (t ^ 2 / K ^ 2))
  have hfin : P {ω | Real.exp (t ^ 2 / K ^ 2) ≤ Real.exp (X ω ^ 2 / K ^ 2)} ≠ ⊤ := by
    have hpos := Real.exp_pos (t ^ 2 / K ^ 2)
    intro htop
    have := mul_meas_ge_le_lintegral₀ (hint.aemeasurable.ennreal_ofReal)
      (ENNReal.ofReal (Real.exp (t ^ 2 / K ^ 2)))
    have hlt : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂P < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all P fun _ ↦ Real.exp_nonneg _)).mp hint.2
    have hset_eq : {ω | ENNReal.ofReal (Real.exp (t ^ 2 / K ^ 2)) ≤
        ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2))} =
        {ω | Real.exp (t ^ 2 / K ^ 2) ≤ Real.exp (X ω ^ 2 / K ^ 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)]
    rw [hset_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at this
    exact (not_lt_of_ge this hlt).elim
  have hfin_sub : P {ω | t ≤ |X ω|} ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hsub)
  have hreal_le : Real.exp (t ^ 2 / K ^ 2) * P.real {ω | t ≤ |X ω|} ≤ 2 := by
    calc Real.exp (t ^ 2 / K ^ 2) * P.real {ω | t ≤ |X ω|}
        ≤ Real.exp (t ^ 2 / K ^ 2) *
            P.real {ω | Real.exp (t ^ 2 / K ^ 2) ≤ Real.exp (X ω ^ 2 / K ^ 2)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (Real.exp_nonneg _)
      _ ≤ ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂P := hmarkov
      _ ≤ 2 := hle
  have hpos := Real.exp_pos (t ^ 2 / K ^ 2)
  rw [← ENNReal.ofReal_toReal hfin_sub]
  refine ENNReal.ofReal_le_ofReal ?_
  calc P.real {ω | t ≤ |X ω|}
      ≤ 2 / Real.exp (t ^ 2 / K ^ 2) := (le_div_iff₀' hpos).mpr hreal_le
    _ = 2 * Real.exp (-t ^ 2 / K ^ 2) := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]

/-- **Centered moment-to-MGF bridge**: on a probability space, a centered random variable
satisfying `IsSubgaussianMomentBounded X P B` has `HasSubgaussianMGF X ⟨32 * B ^ 2, _⟩ P`. -/
theorem hasSubgaussianMGF_of_centered_momentBounded [IsProbabilityMeasure P] {B : ℝ}
    (hX : IsSubgaussianMomentBounded X P B) (hmean : ∫ ω, X ω ∂P = 0) :
    HasSubgaussianMGF X ⟨32 * B ^ 2, by positivity⟩ P :=
  hX.hasSubgaussianMGF_of_integral_eq_zero hmean

/-- **Centered tail-to-MGF bridge**: on a probability space, a centered random variable
satisfying `HasSubgaussianTail X K P` has `HasSubgaussianMGF X ⟨128 * K ^ 2, _⟩ P`. -/
theorem hasSubgaussianMGF_of_centered_chernoffTail [IsProbabilityMeasure P] {K : ℝ}
    (hX : HasSubgaussianTail X K P) (hmean : ∫ ω, X ω ∂P = 0) :
    HasSubgaussianMGF X ⟨128 * K ^ 2, by positivity⟩ P := by
  have h := hasSubgaussianMGF_of_centered_momentBounded (momentBounded_of_chernoffTail hX) hmean
  have heq : (⟨32 * (2 * K) ^ 2, by positivity⟩ : ℝ≥0) = ⟨128 * K ^ 2, by positivity⟩ := by
    ext
    simp
    ring
  exact heq ▸ h

/-- **Centered $\psi_2$ Orlicz-to-MGF bridge**: on a probability space, a centered random variable
satisfying `HasPsi2SqExp X K P` has `HasSubgaussianMGF X ⟨128 * K ^ 2, _⟩ P`. -/
theorem hasSubgaussianMGF_of_centered_psi2SqExp [IsProbabilityMeasure P] {K : ℝ}
    (hX : HasPsi2SqExp X K P) (hmean : ∫ ω, X ω ∂P = 0) :
    HasSubgaussianMGF X ⟨128 * K ^ 2, by positivity⟩ P :=
  hasSubgaussianMGF_of_centered_chernoffTail (chernoffTail_of_psi2SqExp hX) hmean

end QuantitativeCycle

/-! ### Mean Vanishing, Variance Bound, and Centering Stability -/

section MeanVarianceCentering

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- **Zero-mean extraction**: on a probability space, every random variable satisfying
`HasSubgaussianMGF X c P` has zero expectation $\int X\,dP = 0$. -/
theorem integral_eq_zero_of_hasSubgaussianMGF [IsProbabilityMeasure P] {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    ∫ ω, X ω ∂P = 0 := by
  have hle : ∀ t : ℝ, t * ∫ ω, X ω ∂P ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) - 1 := by
    intro t
    have h1 : Integrable (fun ω ↦ 1 + t * X ω) P :=
      (integrable_const 1).add (hX.integrable.const_mul t)
    have hmono := integral_mono h1 (hX.integrable_exp_mul t) fun ω ↦ by
      linarith [Real.add_one_le_exp (t * X ω)]
    rw [integral_add (integrable_const 1) (hX.integrable.const_mul t), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hmono
    have hmgf := hX.mgf_le t
    rw [mgf] at hmgf
    linarith
  have hbound : ∀ t : ℝ, (c : ℝ) * t ^ 2 / 2 ≤ 1 →
      t * ∫ ω, X ω ∂P ≤ (c : ℝ) * t ^ 2 := by
    intro t ht
    have hquad : Real.exp ((c : ℝ) * t ^ 2 / 2) ≤ 1 + 2 * ((c : ℝ) * t ^ 2 / 2) := by
      have hx0 : 0 ≤ (c : ℝ) * t ^ 2 / 2 := by positivity
      have hexp := Real.exp_bound (x := (c : ℝ) * t ^ 2 / 2) (by rw [abs_of_nonneg hx0]; exact ht)
        (n := 1) (by norm_num)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one] at hexp
      rw [abs_of_nonneg hx0, abs_le] at hexp
      nlinarith
    linarith [hle t]
  set m : ℝ := ∫ ω, X ω ∂P
  by_contra hm
  have hpos_m : 0 < |m| := abs_pos.mpr hm
  set δ : ℝ := min (1 / ((c : ℝ) + 1)) (|m| / (2 * ((c : ℝ) + 1)))
  have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / ((c : ℝ) + 1) := min_le_left _ _
  have hδ2 : δ ≤ |m| / (2 * ((c : ℝ) + 1)) := min_le_right _ _
  set s : ℝ := if 0 < m then δ else -δ
  have hs_sq : s ^ 2 = δ ^ 2 := by
    dsimp [s]
    split_ifs <;> ring
  have hs_m : s * m = δ * |m| := by
    dsimp [s]
    split_ifs with h
    · rw [abs_of_pos h]
    · push Not at h
      rw [abs_of_nonpos h]
      ring
  have hδ_le_one : δ ≤ 1 := hδ1.trans ((div_le_one hc1_pos).mpr (by linarith [c.coe_nonneg]))
  have hsmall : (c : ℝ) * s ^ 2 / 2 ≤ 1 := by
    rw [hs_sq]
    have h1 : (c : ℝ) * δ ≤ 1 := by
      calc (c : ℝ) * δ ≤ ((c : ℝ) + 1) * (1 / ((c : ℝ) + 1)) :=
            mul_le_mul (by linarith) hδ1 hδpos.le hc1_pos.le
        _ = 1 := by field_simp [hc1_pos.ne']
    nlinarith
  have hsm_le : δ * |m| ≤ (c : ℝ) * δ ^ 2 := by
    rw [← hs_m, ← hs_sq]
    exact hbound s hsmall
  have hcδ_le : (c : ℝ) * δ ≤ |m| / 2 := by
    calc (c : ℝ) * δ ≤ ((c : ℝ) + 1) * (|m| / (2 * ((c : ℝ) + 1))) :=
          mul_le_mul (by linarith) hδ2 hδpos.le hc1_pos.le
      _ = |m| / 2 := by field_simp [hc1_pos.ne']
  have hcontr : δ * |m| ≤ δ * (|m| / 2) := by
    calc δ * |m| ≤ (c : ℝ) * δ ^ 2 := hsm_le
      _ = δ * ((c : ℝ) * δ) := by ring
      _ ≤ δ * (|m| / 2) := mul_le_mul_of_nonneg_left hcδ_le hδpos.le
  nlinarith

/-- **Variance bound from `HasSubgaussianMGF`**: on a probability space, a random variable with
`HasSubgaussianMGF X c P` satisfies $\mathrm{Var}_P(X) \le c$. -/
theorem variance_le_of_hasSubgaussianMGF [IsProbabilityMeasure P] {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    Var[X; P] ≤ (c : ℝ) := by
  have h0 : ∫ ω, X ω ∂P = 0 := integral_eq_zero_of_hasSubgaussianMGF hX
  have hopt : optimalVarianceProxy X P ≤ (c : ℝ≥0∞) :=
    hX.optimalVarianceProxy_le_of_integral_eq_zero h0
  have hvar : ENNReal.ofReal (Var[X; P]) ≤ (c : ℝ≥0∞) :=
    (variance_le_optimalVarianceProxy (X := X) (μ := P)).trans hopt
  simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hvar

/-- **Second-moment bound from `HasSubgaussianMGF`**: on a probability space, a random variable
with `HasSubgaussianMGF X c P` satisfies $\int X^2\,dP \le c$. -/
theorem integral_sq_le_of_hasSubgaussianMGF [IsProbabilityMeasure P] {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    ∫ ω, X ω ^ 2 ∂P ≤ (c : ℝ) := by
  have h0 : ∫ ω, X ω ∂P = 0 := integral_eq_zero_of_hasSubgaussianMGF hX
  have hvar := variance_le_of_hasSubgaussianMGF hX
  rw [variance_eq_integral hX.aemeasurable] at hvar
  simpa [h0] using hvar

/-- **Centering stability in $L^p$ moments**: if `IsSubgaussianMomentBounded X P B` on a
probability space, then $X - \mathbb{E}[X]$ satisfies `IsSubgaussianMomentBounded` with
parameter $2 B$. -/
theorem momentBounded_sub_integral [IsProbabilityMeasure P] {B : ℝ}
    (hX : IsSubgaussianMomentBounded X P B) :
    IsSubgaussianMomentBounded (fun ω ↦ X ω - ∫ y, X y ∂P) P (2 * B) := by
  have hB : 0 ≤ B := hX.nonneg
  have hmean_le : |∫ y, X y ∂P| ≤ B := by
    calc |∫ y, X y ∂P|
        ≤ ∫ y, |X y| ∂P := abs_integral_le_integral_abs
      _ ≤ B := by
          have h1 := hX.integral_abs_rpow_le (p := 1) le_rfl
          simpa using h1
  have hconst : IsSubgaussianMomentBounded (fun _ : Ω ↦ -(∫ y, X y ∂P)) P B := by
    rw [isSubgaussianMomentBounded_iff]
    refine ⟨hB, fun p hp ↦ ⟨memLp_const _, ?_⟩⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hconst_int : ∫ _ : Ω, |-(∫ y, X y ∂P)| ^ p ∂P = |∫ y, X y ∂P| ^ p := by
      rw [integral_const, probReal_univ, one_smul, abs_neg]
    rw [hconst_int, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    exact hmean_le.trans (le_mul_of_one_le_right hB (Real.one_le_sqrt.mpr hp))
  have hsum := hX.add hconst
  simpa only [sub_eq_add_neg, two_mul] using hsum

/-- **Centering transfer to `HasSubgaussianMGF`**: on a probability space, any (possibly
non-centered) random variable satisfying `IsSubgaussianMomentBounded X P B` has centered
sub-Gaussian MGF `HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) ⟨128 * B ^ 2, _⟩ P`. -/
theorem hasSubgaussianMGF_centering_transfer [IsProbabilityMeasure P] {B : ℝ}
    (hX : IsSubgaussianMomentBounded X P B) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) ⟨128 * B ^ 2, by positivity⟩ P := by
  have hcent := momentBounded_sub_integral hX
  have hmean : ∫ ω, (X ω - ∫ y, X y ∂P) ∂P = 0 := by
    rw [integral_sub hX.integrable (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hmgf := hasSubgaussianMGF_of_centered_momentBounded hcent hmean
  have heq : (⟨32 * (2 * B) ^ 2, by positivity⟩ : ℝ≥0) = ⟨128 * B ^ 2, by positivity⟩ := by
    ext
    simp
    ring
  exact heq ▸ hmgf

/-- **Centering transfer from two-sided tail**: on a probability space, `HasSubgaussianTail X K P`
implies `HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) ⟨512 * K ^ 2, _⟩ P`. -/
theorem hasSubgaussianMGF_centering_of_chernoffTail [IsProbabilityMeasure P] {K : ℝ}
    (hX : HasSubgaussianTail X K P) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) ⟨512 * K ^ 2, by positivity⟩ P := by
  have h := hasSubgaussianMGF_centering_transfer (momentBounded_of_chernoffTail hX)
  have heq : (⟨128 * (2 * K) ^ 2, by positivity⟩ : ℝ≥0) = ⟨512 * K ^ 2, by positivity⟩ := by
    ext
    simp
    ring
  exact heq ▸ h

/-- **Centering transfer from $\psi_2$ Orlicz bound**: on a probability space, `HasPsi2SqExp X K P`
implies `HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) ⟨512 * K ^ 2, _⟩ P`. -/
theorem hasSubgaussianMGF_centering_of_psi2SqExp [IsProbabilityMeasure P] {K : ℝ}
    (hX : HasPsi2SqExp X K P) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) ⟨512 * K ^ 2, by positivity⟩ P :=
  hasSubgaussianMGF_centering_of_chernoffTail (chernoffTail_of_psi2SqExp hX)

/-- **Exact mean recovery from shifted `HasSubgaussianMGF`**: if $X - a$ has a sub-Gaussian MGF
with variance proxy $c$ on a probability space, then $\int X\,dP = a$ and $X - \mathbb{E}[X]$
satisfies `HasSubgaussianMGF` with the same proxy $c$. -/
theorem hasSubgaussianMGF_sub_integral_of_sub_const [IsProbabilityMeasure P] {a : ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - a) c P) :
    ∫ ω, X ω ∂P = a ∧ HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂P) c P := by
  have h0 := integral_eq_zero_of_hasSubgaussianMGF hX
  have hint : Integrable X P := by
    have hfun : X = fun ω ↦ (X ω - a) + a := by
      ext ω
      ring
    rw [hfun]
    exact hX.integrable.add (integrable_const a)
  have hmean : ∫ ω, X ω ∂P = a := by
    rw [integral_sub hint (integrable_const a), integral_const, probReal_univ, one_smul] at h0
    linarith
  exact ⟨hmean, by simpa [hmean] using hX⟩

end MeanVarianceCentering

/-! ### Global Equivalence Theorems -/

section Equivalences

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Equivalence between `HasSubgaussianMGF X c P` and the explicit quadratic exponential-moment
bound $\int \exp(t X)\,dP \le \exp((c / 2) t^2)$ for all $t \in \mathbb{R}$. -/
theorem hasSubgaussianMGF_iff_quadMGF {c : ℝ≥0} :
    HasSubgaussianMGF X c P ↔
      ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P ∧
        ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp ((c : ℝ) / 2 * t ^ 2) := by
  constructor
  · intro h t
    refine ⟨h.integrable_exp_mul t, ?_⟩
    have hm := h.mgf_le t
    rw [mgf] at hm
    refine hm.trans_eq ?_
    congr 1
    ring
  · intro h
    refine ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩
    rw [mgf]
    refine (h t).2.trans_eq ?_
    congr 1
    ring

/-- **Tail-to-moment equivalence** (no centering required): on a probability space, a random
variable admits a two-sided sub-Gaussian tail bound if and only if it is sub-Gaussian in $L^p$
moments. -/
theorem tauCetiTail_iff_momentBounded [IsProbabilityMeasure P] :
    (∃ K : ℝ, HasSubgaussianTail X K P) ↔ (∃ B : ℝ, IsSubgaussianMomentBounded X P B) :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨2 * K, momentBounded_of_chernoffTail hK⟩,
    fun ⟨B, hB⟩ ↦ ⟨4 * B, chernoffTail_of_psi2SqExp (psi2SqExp_of_momentBounded hB)⟩⟩

/-- **Orlicz $\psi_2$-to-moment equivalence** (no centering required): on a probability space,
square-exponential integrability is equivalent to $L^p$ sub-Gaussian moment bounds. -/
theorem psi2SqExp_iff_momentBounded [IsProbabilityMeasure P] :
    (∃ K : ℝ, HasPsi2SqExp X K P) ↔ (∃ B : ℝ, IsSubgaussianMomentBounded X P B) :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨2 * K, momentBounded_of_chernoffTail (chernoffTail_of_psi2SqExp hK)⟩,
    fun ⟨B, hB⟩ ↦ ⟨4 * B, psi2SqExp_of_momentBounded hB⟩⟩

/-- **Vershynin's five-way equivalence for centered scalar sub-Gaussian random variables**:
for any mean-zero random variable $X$ on a probability space, the following five properties are
pairwise equivalent:
1. Mathlib's `HasSubgaussianMGF X c P` for some $c \in \mathbb{R}_{\ge 0}$,
2. Two-sided Chernoff tail `HasSubgaussianTail X K P` for some $K \ge 0$,
3. $L^p$ moment growth `IsSubgaussianMomentBounded X P B` for some $B \ge 0$,
4. Orlicz $\psi_2$ square-exponential bound `HasPsi2SqExp X K P` for some $K \ge 0$,
5. Quadratic MGF bound $\mathbb{E}[\exp(t X)] \le \exp(C t^2)$ for some $C \ge 0$ and all $t$. -/
theorem scalar_fiveWay_subgaussian_equiv [IsProbabilityMeasure P]
    (hmean : ∫ ω, X ω ∂P = 0) :
    List.TFAE [
      ∃ c : ℝ≥0, HasSubgaussianMGF X c P,
      ∃ K : ℝ, HasSubgaussianTail X K P,
      ∃ B : ℝ, IsSubgaussianMomentBounded X P B,
      ∃ K : ℝ, HasPsi2SqExp X K P,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P ∧
        ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (C * t ^ 2)
    ] := by
  tfae_have 1 → 2 := fun ⟨c, hc⟩ ↦ ⟨Real.sqrt (2 * (c : ℝ)), chernoffTail_of_hasSubgaussianMGF hc⟩
  tfae_have 2 → 3 := fun ⟨K, hK⟩ ↦ ⟨2 * K, momentBounded_of_chernoffTail hK⟩
  tfae_have 3 → 4 := fun ⟨B, hB⟩ ↦ ⟨4 * B, psi2SqExp_of_momentBounded hB⟩
  tfae_have 4 → 5 := by
    rintro ⟨K, hK⟩
    have hmgf := hasSubgaussianMGF_of_centered_psi2SqExp hK hmean
    refine ⟨64 * K ^ 2, by positivity, fun t ↦ ?_⟩
    have ht := (hasSubgaussianMGF_iff_quadMGF.mp hmgf) t
    refine ⟨ht.1, ht.2.trans_eq ?_⟩
    congr 1
    change (128 * K ^ 2) / 2 * t ^ 2 = 64 * K ^ 2 * t ^ 2
    ring
  tfae_have 5 → 1 := by
    rintro ⟨C, hC, h⟩
    refine ⟨⟨2 * C, by positivity⟩, hasSubgaussianMGF_iff_quadMGF.mpr fun t ↦ ?_⟩
    refine ⟨(h t).1, (h t).2.trans_eq ?_⟩
    congr 1
    change C * t ^ 2 = (2 * C) / 2 * t ^ 2
    ring
  tfae_finish

end Equivalences

/-! ### Non-Vacuity Witnesses and Negative Examples -/

section Witnesses

/-- Rademacher random variable satisfies `HasSubgaussianTail` at scale $4$. -/
theorem hasSubgaussianTail_rademacherMeasure :
    HasSubgaussianTail id 4 TauCeti.Probability.rademacherMeasure :=
  chernoffTail_of_psi2SqExp (by
    simpa using psi2SqExp_of_momentBounded
      isSubgaussianUnitVar_rademacherMeasure.isSubgaussianMomentBounded)

/-- Rademacher random variable satisfies `HasPsi2SqExp` at scale $4$. -/
theorem hasPsi2SqExp_rademacherMeasure :
    HasPsi2SqExp id 4 TauCeti.Probability.rademacherMeasure := by
  simpa using psi2SqExp_of_momentBounded
    isSubgaussianUnitVar_rademacherMeasure.isSubgaussianMomentBounded

/-- Standard normal random variable satisfies `HasSubgaussianTail` at scale $\sqrt{2}$. -/
theorem hasSubgaussianTail_gaussianReal_zero_one :
    HasSubgaussianTail id (Real.sqrt 2) (gaussianReal 0 1) := by
  have hmgf : HasSubgaussianMGF id 1 (gaussianReal 0 1) := by
    refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
    rw [mgf_id_gaussianReal]
    simp
  simpa using chernoffTail_of_hasSubgaussianMGF hmgf

/-- Standard normal random variable satisfies `HasPsi2SqExp` at scale $8$. -/
theorem hasPsi2SqExp_gaussianReal_zero_one :
    HasPsi2SqExp id 8 (gaussianReal 0 1) := by
  have h := psi2SqExp_of_momentBounded
    isSubgaussianUnitVar_gaussianReal_zero_one.isSubgaussianMomentBounded
  have h8 : (4 : ℝ) * 2 = 8 := by norm_num
  rwa [h8] at h

/-- Non-sub-Gaussian counterexample: $x \mapsto \exp(x^2)$ under $\mathcal{N}(0, 1)$ fails
`HasSubgaussianTail` at every scale $K$. -/
theorem not_hasSubgaussianTail_exp_sq_gaussianReal (K : ℝ) :
    ¬ HasSubgaussianTail (fun x : ℝ ↦ Real.exp (x ^ 2)) K (gaussianReal 0 1) := fun h ↦
  not_isSubgaussianMomentBounded_exp_sq_gaussianReal (2 * K) (momentBounded_of_chernoffTail h)

/-- Non-sub-Gaussian counterexample: $x \mapsto \exp(x^2)$ under $\mathcal{N}(0, 1)$ fails
`HasPsi2SqExp` at every scale $K$. -/
theorem not_hasPsi2SqExp_exp_sq_gaussianReal (K : ℝ) :
    ¬ HasPsi2SqExp (fun x : ℝ ↦ Real.exp (x ^ 2)) K (gaussianReal 0 1) := fun h ↦
  not_hasSubgaussianTail_exp_sq_gaussianReal K (chernoffTail_of_psi2SqExp h)

/-- Infinite-measure counterexample: the constant function $1$ under Lebesgue measure on
$\mathbb{R}$ fails `HasSubgaussianTail` at every scale $K$, ruling out vacuous satisfaction via
`Measure.real ⊤ = 0`. -/
theorem not_hasSubgaussianTail_const_one_volume (K : ℝ) :
    ¬ HasSubgaussianTail (fun _ : ℝ ↦ (1 : ℝ)) K (volume : Measure ℝ) := by
  intro h
  rcases eq_or_lt_of_le h.1 with rfl | hKpos
  · have hzero := h.ae_eq_zero_of_zero
    have hfalse : ∀ᵐ (_ : ℝ) ∂volume, False := by
      filter_upwards [hzero] with x hx
      exact one_ne_zero hx
    simp [ae_iff] at hfalse
  · have hle := h.measure_abs_ge_le hKpos (t := 0) le_rfl
    have hset : ({x : ℝ | (0 : ℝ) ≤ |(1 : ℝ)|} : Set ℝ) = Set.univ := by
      ext x
      simp
    rw [hset] at hle
    simp at hle

end Witnesses

end ProbabilityTheory.SubgaussianInterop
