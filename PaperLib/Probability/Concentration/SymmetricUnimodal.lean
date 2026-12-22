module

public import PaperLib.Probability.Distributions.Benford.DensityFourier
public import PaperLib.Probability.Concentration.Cantelli

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.OddSymmetric
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Symmetric and Unimodal One-Sided Tail Bounds and Quantile Inequalities

This module develops distribution-free and shape-constrained one-sided quantile upper bounds and
tail probability inequalities for real random variables:

- **One-sided reliability-index (quantile) bound functions**:
  - `ProbabilityTheory.cantelliQuantileBound`: $\sqrt{(1 - \varepsilon)/\varepsilon}$ for
    arbitrary square-integrable laws;
  - `ProbabilityTheory.symmetricChebyshevQuantileBound`: $\sqrt{1/(2\varepsilon)}$ for
    $\varepsilon \le 1/2$ and $0$ otherwise, for symmetric square-integrable laws;
  - `ProbabilityTheory.unimodalQuantileBound`: $\sqrt{(4 - 9\varepsilon)/(9\varepsilon)}$ for
    $\varepsilon \le 1/6$ and $\sqrt{(3 - 3\varepsilon)/(1 + 3\varepsilon)}$ otherwise, for
    unimodal square-integrable laws (Vysochanskij--Petunin);
  - `ProbabilityTheory.symmetricUnimodalQuantileBound`: $\sqrt{2/(9\varepsilon)}$ for
    $\varepsilon \le 1/6$, $\sqrt{3}(1 - 2\varepsilon)$ for $1/6 < \varepsilon \le 1/2$, and $0$
    otherwise, for symmetric unimodal square-integrable laws (Gauss).
- **Monotonicity and domination hierarchy**: nonnegativity, antitonicity on $(0, 1]$, and the
  pointwise ordering comparing symmetric unimodal, unimodal, symmetric Chebyshev, and Cantelli
  quantile bounds on $(0, 1]$.
- **Distribution-free and symmetric coverage theorems with sharpness**:
  - Cantelli CDF coverage
    `1 - ε ≤ μ.real {ω | X ω ≤ μ[X] + √(variance X μ) * cantelliQuantileBound ε}` for every
    $X \in L^2(\mu)$ on a probability space;
  - Symmetric Chebyshev upper-tail bound and CDF coverage for negation-invariant $L^2$ laws on
    $\mathbb{R}$, with sharpness attained by a symmetric three-point law on $(0, 1/2]$.
- **Gauss's unimodal inequalities and symmetric-unimodal coverage**:
  - Half-line monotonicity and two-parameter Gauss tail bounds for antitone densities on
    $[0, \infty)$;
  - Symmetric unimodal CDF coverage and uniform-law sharpness on $(1/6, 1/2]$.

## Main declarations

- `ProbabilityTheory.cantelliQuantileBound`,
  `ProbabilityTheory.symmetricChebyshevQuantileBound`,
  `ProbabilityTheory.unimodalQuantileBound`,
  `ProbabilityTheory.symmetricUnimodalQuantileBound`
- `ProbabilityTheory.symmetricUnimodalQuantileBound_le_symmetricChebyshevQuantileBound`,
  `ProbabilityTheory.symmetricUnimodalQuantileBound_le_unimodalQuantileBound`,
  `ProbabilityTheory.symmetricChebyshevQuantileBound_le_cantelliQuantileBound`,
  `ProbabilityTheory.unimodalQuantileBound_le_cantelliQuantileBound`
- `ProbabilityTheory.measureReal_le_integral_add_sqrt_variance_mul_cantelliQuantileBound`
- `ProbabilityTheory.measureReal_Ioi_le_variance_div_two_mul_sq`,
  `ProbabilityTheory.measureReal_Iic_ge_of_isNegInvariant`,
  `ProbabilityTheory.symmetricChebyshevExtremalMeasure`,
  `ProbabilityTheory.exists_symmetric_chebyshev_sharp`
- `ProbabilityTheory.aemeasurable_of_isUnimodalAt`,
  `ProbabilityTheory.gauss_antitoneOn_Ici_tail_le_four_ninths_div_sq`,
  `ProbabilityTheory.gauss_antitoneOn_Ici_tail_le_linear`,
  `ProbabilityTheory.antitoneOn_Ici_second_moment_ge_of_first_moment`,
  `ProbabilityTheory.measureReal_Iic_ge_of_isUnimodalAt_zero_of_even`,
  `ProbabilityTheory.exists_symmetric_unimodal_sharp_Ioc`

## References

* Ning Qi, Bolun Xu, *Locational Energy Storage Bid Bounds for Facilitating Social Welfare
  Convergence*, arXiv:2502.18598 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PaperLib.ProbabilityTheory (IsUnimodalAt isUnimodalAt_iff)

namespace ProbabilityTheory

/-! ### 1. One-sided quantile bound functions, antitonicity, and domination -/

section QuantileBounds

/-- Cantelli one-sided quantile bound $\sqrt{(1 - \varepsilon)/\varepsilon}$ at upper-tail level
$\varepsilon \in (0, 1]$. -/
noncomputable def cantelliQuantileBound (ε : ℝ) : ℝ :=
  Real.sqrt ((1 - ε) / ε)

/-- Definitional unfolding of `cantelliQuantileBound`. -/
theorem cantelliQuantileBound_def (ε : ℝ) :
    cantelliQuantileBound ε = Real.sqrt ((1 - ε) / ε) := (rfl)

/-- `cantelliQuantileBound ε` is nonnegative for every `ε : ℝ`. -/
theorem cantelliQuantileBound_nonneg (ε : ℝ) : 0 ≤ cantelliQuantileBound ε :=
  Real.sqrt_nonneg _

/-- `cantelliQuantileBound` is antitone on `(0, 1]`. -/
theorem cantelliQuantileBound_antitoneOn : AntitoneOn cantelliQuantileBound (Ioc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  have hε₁0 : 0 < ε₁ := (mem_Ioc.mp hε₁).1
  have hε₂0 : 0 < ε₂ := (mem_Ioc.mp hε₂).1
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ hε₂0 hε₁0]
  nlinarith

/-- Symmetric Chebyshev one-sided quantile bound $\sqrt{1/(2\varepsilon)}$ for $\varepsilon \le 1/2$
and $0$ otherwise. -/
noncomputable def symmetricChebyshevQuantileBound (ε : ℝ) : ℝ :=
  if ε ≤ 1 / 2 then Real.sqrt (1 / (2 * ε)) else 0

/-- Definitional unfolding of `symmetricChebyshevQuantileBound`. -/
theorem symmetricChebyshevQuantileBound_def (ε : ℝ) :
    symmetricChebyshevQuantileBound ε = if ε ≤ 1 / 2 then Real.sqrt (1 / (2 * ε)) else 0 := (rfl)

/-- `symmetricChebyshevQuantileBound ε` is nonnegative for every `ε : ℝ`. -/
theorem symmetricChebyshevQuantileBound_nonneg (ε : ℝ) :
    0 ≤ symmetricChebyshevQuantileBound ε := by
  rw [symmetricChebyshevQuantileBound_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- `symmetricChebyshevQuantileBound` is antitone on `(0, 1]`. -/
theorem symmetricChebyshevQuantileBound_antitoneOn :
    AntitoneOn symmetricChebyshevQuantileBound (Ioc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  have hε₁0 : 0 < ε₁ := (mem_Ioc.mp hε₁).1
  have hε₂0 : 0 < ε₂ := (mem_Ioc.mp hε₂).1
  simp only [symmetricChebyshevQuantileBound_def]
  split_ifs with h₂ h₁ h₁
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exfalso; linarith
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- General unimodal (Vysochanskij--Petunin) one-sided quantile bound:
$\sqrt{(4 - 9\varepsilon)/(9\varepsilon)}$ for $\varepsilon \le 1/6$ and
$\sqrt{(3 - 3\varepsilon)/(1 + 3\varepsilon)}$ otherwise. -/
noncomputable def unimodalQuantileBound (ε : ℝ) : ℝ :=
  if ε ≤ 1 / 6 then Real.sqrt ((4 - 9 * ε) / (9 * ε))
  else Real.sqrt ((3 - 3 * ε) / (1 + 3 * ε))

/-- Definitional unfolding of `unimodalQuantileBound`. -/
theorem unimodalQuantileBound_def (ε : ℝ) :
    unimodalQuantileBound ε =
      if ε ≤ 1 / 6 then Real.sqrt ((4 - 9 * ε) / (9 * ε))
      else Real.sqrt ((3 - 3 * ε) / (1 + 3 * ε)) := (rfl)

/-- `unimodalQuantileBound ε` is nonnegative for every `ε : ℝ`. -/
theorem unimodalQuantileBound_nonneg (ε : ℝ) : 0 ≤ unimodalQuantileBound ε := by
  rw [unimodalQuantileBound_def]
  split_ifs <;> exact Real.sqrt_nonneg _

/-- `unimodalQuantileBound` is antitone on `(0, 1]`. -/
theorem unimodalQuantileBound_antitoneOn : AntitoneOn unimodalQuantileBound (Ioc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  have hε₁0 : 0 < ε₁ := (mem_Ioc.mp hε₁).1
  have hε₂0 : 0 < ε₂ := (mem_Ioc.mp hε₂).1
  simp only [unimodalQuantileBound_def]
  split_ifs with h₂ h₁ h₁
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exfalso; linarith
  · refine Real.sqrt_le_sqrt ?_
    have h₁' : (5 : ℝ) / 3 ≤ (4 - 9 * ε₁) / (9 * ε₁) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h₂' : (3 - 3 * ε₂) / (1 + 3 * ε₂) ≤ 5 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h₂'.trans h₁'
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Symmetric unimodal (Gauss) one-sided quantile bound: $\sqrt{2/(9\varepsilon)}$ for
$\varepsilon \le 1/6$, $\sqrt{3}(1 - 2\varepsilon)$ for $1/6 < \varepsilon \le 1/2$, and $0$
otherwise. -/
noncomputable def symmetricUnimodalQuantileBound (ε : ℝ) : ℝ :=
  if ε ≤ 1 / 6 then Real.sqrt (2 / (9 * ε))
  else if ε ≤ 1 / 2 then Real.sqrt 3 * (1 - 2 * ε)
  else 0

/-- Definitional unfolding of `symmetricUnimodalQuantileBound`. -/
theorem symmetricUnimodalQuantileBound_def (ε : ℝ) :
    symmetricUnimodalQuantileBound ε =
      if ε ≤ 1 / 6 then Real.sqrt (2 / (9 * ε))
      else if ε ≤ 1 / 2 then Real.sqrt 3 * (1 - 2 * ε)
      else 0 := (rfl)

/-- `symmetricUnimodalQuantileBound ε` is nonnegative for every `ε : ℝ`. -/
theorem symmetricUnimodalQuantileBound_nonneg (ε : ℝ) :
    0 ≤ symmetricUnimodalQuantileBound ε := by
  rw [symmetricUnimodalQuantileBound_def]
  split_ifs with h₁ h₂
  · exact Real.sqrt_nonneg _
  · exact mul_nonneg (Real.sqrt_nonneg 3) (by linarith)
  · exact le_rfl

/-- `symmetricUnimodalQuantileBound` is antitone on `(0, 1]`. -/
theorem symmetricUnimodalQuantileBound_antitoneOn :
    AntitoneOn symmetricUnimodalQuantileBound (Ioc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  have hε₁0 : 0 < ε₁ := (mem_Ioc.mp hε₁).1
  have hε₂0 : 0 < ε₂ := (mem_Ioc.mp hε₂).1
  simp only [symmetricUnimodalQuantileBound_def]
  split_ifs with h₂₁ h₁₁ h₂₂ h₁₂ h₁₂
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exfalso; linarith
  · exfalso; linarith
  · have hstep1 : Real.sqrt 3 * (1 - 2 * ε₂) ≤ Real.sqrt 3 * (2 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 3)
    have hstep2 : Real.sqrt 3 * (2 / 3) ≤ Real.sqrt (2 / (9 * ε₁)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), le_div_iff₀ (by linarith)]
      nlinarith
    exact hstep1.trans hstep2
  · exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 3)
  · exfalso; linarith
  · exact Real.sqrt_nonneg _
  · exact mul_nonneg (Real.sqrt_nonneg 3) (by linarith)
  · exact le_rfl

/-- On `(0, 1]`, the symmetric unimodal quantile bound dominates the symmetric Chebyshev quantile
bound. -/
theorem symmetricUnimodalQuantileBound_le_symmetricChebyshevQuantileBound {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    symmetricUnimodalQuantileBound ε ≤ symmetricChebyshevQuantileBound ε := by
  have hnum : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  simp only [symmetricUnimodalQuantileBound_def, symmetricChebyshevQuantileBound_def]
  split_ifs with h₁ h₂
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exfalso; linarith
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (1 - 6 * ε), hnum]
  · exact le_rfl

/-- On `(0, 1]`, the symmetric unimodal quantile bound dominates the general unimodal quantile
bound. -/
theorem symmetricUnimodalQuantileBound_le_unimodalQuantileBound {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    symmetricUnimodalQuantileBound ε ≤ unimodalQuantileBound ε := by
  have hnum : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  simp only [symmetricUnimodalQuantileBound_def, unimodalQuantileBound_def]
  split_ifs with h₁ h₂
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hnum]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg ε]
  · exact Real.sqrt_nonneg _

/-- On `(0, 1]`, the symmetric Chebyshev quantile bound dominates Cantelli's quantile bound. -/
theorem symmetricChebyshevQuantileBound_le_cantelliQuantileBound {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    symmetricChebyshevQuantileBound ε ≤ cantelliQuantileBound ε := by
  have hnum : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  simp only [symmetricChebyshevQuantileBound_def, cantelliQuantileBound_def]
  split_ifs with h₁
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) hε0]
    nlinarith [hnum]
  · exact Real.sqrt_nonneg _

/-- On `(0, 1]`, the general unimodal quantile bound dominates Cantelli's quantile bound. -/
theorem unimodalQuantileBound_le_cantelliQuantileBound {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    unimodalQuantileBound ε ≤ cantelliQuantileBound ε := by
  simp only [unimodalQuantileBound_def, cantelliQuantileBound_def]
  split_ifs with h₁
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) hε0]
    nlinarith
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by linarith) hε0]
    nlinarith

end QuantileBounds

/-! ### 2. Cantelli one-sided quantile coverage -/

section CantelliCoverage

/-- **Cantelli one-sided CDF coverage**: for every $X \in L^2(\mu)$ on a probability space and
every $\varepsilon \in (0, 1]$,
$1 - \varepsilon \le \mu(\{X \le \mathbb{E}[X] +
  \sqrt{\mathrm{Var}(X)}\,q_{\mathrm{Cant}}(\varepsilon)\})$. -/
theorem measureReal_le_integral_add_sqrt_variance_mul_cantelliQuantileBound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ μ.real {ω | X ω ≤ μ[X] + √(variance X μ) * cantelliQuantileBound ε} := by
  rcases hε1.eq_or_lt with rfl | hε_lt
  · simp only [sub_self]
    exact measureReal_nonneg
  · set v : ℝ := variance X μ
    have hv_nn : 0 ≤ v := variance_nonneg X μ
    rcases hv_nn.eq_or_lt with hv0 | hv_pos
    · have h0 : ∫ ω, (X ω - μ[X]) ^ 2 ∂μ = 0 := by
        rw [integral_sub_const_sq hX μ[X], sub_self, zero_pow two_ne_zero, add_zero]
        exact hv0.symm
      have hae : (fun ω ↦ (X ω - μ[X]) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_sub_const_sq hX μ[X])).1 h0
      have hset : ({ω | X ω ≤ μ[X] + √v * cantelliQuantileBound ε} : Set Ω) =ᵐ[μ] univ := by
        filter_upwards [hae] with ω hω
        have hsq : (X ω - μ[X]) ^ 2 = 0 := hω
        have hXω : X ω = μ[X] := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        have hnonneg : 0 ≤ √v * cantelliQuantileBound ε :=
          mul_nonneg (Real.sqrt_nonneg _) (cantelliQuantileBound_nonneg ε)
        rw [Set.mem_ofPred_eq, hXω]
        exact iff_of_true (le_add_of_nonneg_right hnonneg) (mem_univ _)
      rw [measureReal_def, measure_congr hset, ← measureReal_def, probReal_univ]
      linarith
    · set q : ℝ := cantelliQuantileBound ε
      set t : ℝ := √v * q
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hε_lt) hε0)
      have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hv_pos) hq_pos
      have ht_sq : t ^ 2 = v * ((1 - ε) / ε) := by
        simp only [t, q, cantelliQuantileBound_def, mul_pow, Real.sq_sqrt hv_nn,
          Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hε1) hε0.le)]
      have hratio : v / (v + t ^ 2) = ε := by
        rw [ht_sq]
        field_simp [hv_pos.ne', hε0.ne']
        ring
      have htail : μ.real {ω | μ[X] + t ≤ X ω} ≤ ε :=
        (measureReal_integral_add_le_variance_div hX ht_pos).trans_eq hratio
      let Y : Ω → ℝ := hX.aemeasurable.mk X
      have hYm : Measurable Y := hX.aemeasurable.measurable_mk
      have hXY : X =ᵐ[μ] Y := hX.aemeasurable.ae_eq_mk
      have hm : μ[X] = μ[Y] := integral_congr_ae hXY
      set A : Set Ω := {ω | Y ω ≤ μ[Y] + t}
      have hAm : MeasurableSet A := measurableSet_le hYm measurable_const
      have hA_ae : ({ω | X ω ≤ μ[X] + t} : Set Ω) =ᵐ[μ] A := by
        filter_upwards [hXY] with ω hω
        simp only [Set.mem_ofPred_eq, A, hω, hm]
      have hAc_sub : Aᶜ ⊆ {ω | μ[Y] + t ≤ Y ω} := fun ω hω ↦ by
        rw [mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        rw [Set.mem_ofPred_eq]
        exact hω.le
      have htop_ae : ({ω | μ[Y] + t ≤ Y ω} : Set Ω) =ᵐ[μ] {ω | μ[X] + t ≤ X ω} := by
        filter_upwards [hXY] with ω hω
        simp only [hω, hm]
      have hAc_le : μ.real Aᶜ ≤ ε := by
        calc μ.real Aᶜ ≤ μ.real {ω | μ[Y] + t ≤ Y ω} := measureReal_mono hAc_sub
          _ = μ.real {ω | μ[X] + t ≤ X ω} := by
              rw [measureReal_def, measure_congr htop_ae, ← measureReal_def]
          _ ≤ ε := htail
      have hA_eq : μ.real {ω | X ω ≤ μ[X] + t} = 1 - μ.real Aᶜ := by
        rw [measureReal_def, measure_congr hA_ae, ← measureReal_def,
          probReal_compl_eq_one_sub hAm, sub_sub_cancel]
      linarith

end CantelliCoverage

/-! ### 3. Symmetric Chebyshev tail bound, quantile coverage, and sharpness -/

section SymmetricChebyshev

/-- **Symmetric Chebyshev upper-tail inequality**: if $\mu$ is a negation-invariant probability
measure on $\mathbb{R}$ with $\mathrm{id} \in L^2(\mu)$, then for every $t > 0$,
$\mu((t, \infty)) \le \mathrm{Var}(\mathrm{id}; \mu) / (2 t^2)$. -/
theorem measureReal_Ioi_le_variance_div_two_mul_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hX : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real (Ioi t) ≤ variance id μ / (2 * t ^ 2) := by
  have hmean : ∫ x, x ∂μ = 0 := MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ fun _ ↦ rfl)
  have hvar : variance id μ = ∫ x, x ^ 2 ∂μ := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmean, sub_zero]
  have hneg_eq : μ.real (Iio (-t)) = μ.real (Ioi t) := by
    rw [← neg_Ioi, measureReal_def, Measure.measure_neg, ← measureReal_def]
  have hdisj : Disjoint (Iio (-t)) (Ioi t) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_Iio, mem_Ioi] at hx1 hx2
      linarith
  have hsub : Iio (-t) ∪ Ioi t ⊆ {x : ℝ | t ^ 2 ≤ x ^ 2} := by
    rintro x (hx | hx)
    · simp only [mem_Iio] at hx
      rw [Set.mem_ofPred_eq]
      nlinarith
    · simp only [mem_Ioi] at hx
      rw [Set.mem_ofPred_eq]
      nlinarith
  have hmeas_sq : MeasurableSet ({x : ℝ | t ^ 2 ≤ x ^ 2} : Set ℝ) :=
    measurableSet_le measurable_const (measurable_id.pow_const 2)
  have hpt : ∀ x : ℝ,
      ({x : ℝ | t ^ 2 ≤ x ^ 2} : Set ℝ).indicator (fun _ ↦ t ^ 2) x ≤ x ^ 2 := fun x ↦ by
    by_cases hx : t ^ 2 ≤ x ^ 2
    · simp [hx]
    · simp [hx, sq_nonneg x]
  have hmarkov : t ^ 2 * μ.real {x : ℝ | t ^ 2 ≤ x ^ 2} ≤ ∫ x, x ^ 2 ∂μ := by
    have hle := integral_mono ((integrable_const (t ^ 2)).indicator hmeas_sq) hX.integrable_sq hpt
    rwa [integral_indicator_const _ hmeas_sq, smul_eq_mul, mul_comm] at hle
  have hunion : 2 * μ.real (Ioi t) ≤ μ.real {x : ℝ | t ^ 2 ≤ x ^ 2} := by
    calc 2 * μ.real (Ioi t)
        = μ.real (Iio (-t)) + μ.real (Ioi t) := by linarith
      _ = μ.real (Iio (-t) ∪ Ioi t) :=
          (measureReal_union hdisj measurableSet_Ioi).symm
      _ ≤ μ.real {x : ℝ | t ^ 2 ≤ x ^ 2} := measureReal_mono hsub
  rw [le_div_iff₀ (by positivity), hvar]
  nlinarith [sq_pos_of_pos ht]

/-- **Symmetric Chebyshev one-sided CDF coverage**: for every negation-invariant probability
measure $\mu$ on $\mathbb{R}$ with $\mathrm{id} \in L^2(\mu)$ and every $\varepsilon \in (0, 1]$,
$1 - \varepsilon \le \mu\bigl((-\infty, \sqrt{\mathrm{Var}(\mathrm{id}; \mu)}\,
q_{\mathrm{SymCheb}}(\varepsilon)]\bigr)$. -/
theorem measureReal_Iic_ge_of_isNegInvariant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hX : MemLp id 2 μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ μ.real (Iic (√(variance id μ) * symmetricChebyshevQuantileBound ε)) := by
  by_cases hε_half : ε ≤ 1 / 2
  · set v : ℝ := variance id μ
    have hv_nn : 0 ≤ v := variance_nonneg id μ
    rcases hv_nn.eq_or_lt with hv0 | hv_pos
    · have hmean : ∫ x, x ∂μ = 0 := MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ fun _ ↦ rfl)
      have h0 : ∫ x, x ^ 2 ∂μ = 0 := by
        have hv_eq := variance_eq_integral measurable_id.aemeasurable (μ := μ)
        simp only [id_eq, hmean, sub_zero] at hv_eq
        linarith
      have hae : (fun x : ℝ ↦ x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hX.integrable_sq).1 h0
      have hset : (Iic (√v * symmetricChebyshevQuantileBound ε) : Set ℝ) =ᵐ[μ] univ := by
        filter_upwards [hae] with x hx
        have hx0 : x = 0 := sq_eq_zero_iff.mp hx
        have hnn : 0 ≤ √v * symmetricChebyshevQuantileBound ε :=
          mul_nonneg (Real.sqrt_nonneg _) (symmetricChebyshevQuantileBound_nonneg ε)
        rw [mem_Iic, hx0]
        exact iff_of_true hnn (mem_univ _)
      rw [measureReal_def, measure_congr hset, ← measureReal_def, probReal_univ]
      linarith
    · set q : ℝ := symmetricChebyshevQuantileBound ε
      have hq_eq : q = Real.sqrt (1 / (2 * ε)) := by
        dsimp only [q]
        rw [symmetricChebyshevQuantileBound_def]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hε_half h
      have hq_pos : 0 < q := by
        rw [hq_eq]
        exact Real.sqrt_pos.mpr (by positivity)
      set t : ℝ := √v * q
      have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hv_pos) hq_pos
      have ht_sq : 2 * t ^ 2 = v / ε := by
        simp only [t, hq_eq, mul_pow, Real.sq_sqrt hv_nn,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (2 * ε))]
        field_simp [hε0.ne']
      have hratio : v / (2 * t ^ 2) = ε := by
        rw [ht_sq]
        field_simp [hv_pos.ne', hε0.ne']
      have htail : μ.real (Ioi t) ≤ ε :=
        (measureReal_Ioi_le_variance_div_two_mul_sq hX ht_pos).trans_eq hratio
      have hcompl : Iic t = (Ioi t)ᶜ := compl_Ioi.symm
      rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioi]
      linarith
  · have hnum : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
    have hq0 : symmetricChebyshevQuantileBound ε = 0 := by
      rw [symmetricChebyshevQuantileBound_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hε_half
    rw [hq0, mul_zero]
    have hneg_eq : μ.real (Iio 0) = μ.real (Ioi 0) := by
      have h := congrArg (fun s ↦ μ.real s) (neg_Ioi (0 : ℝ))
      simpa only [neg_zero, measureReal_def, Measure.measure_neg] using h.symm
    have hmono : μ.real (Iio 0) ≤ μ.real (Iic 0) := measureReal_mono Iio_subset_Iic_self
    have hcompl : Iic (0 : ℝ) = (Ioi 0)ᶜ := compl_Ioi.symm
    have hsum : μ.real (Iic 0) + μ.real (Ioi 0) = 1 := by
      rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioi]
      ring
    linarith [hnum]

/-- Symmetric three-point discrete probability measure on $\mathbb{R}$ placing mass $\varepsilon$
at $\pm\sqrt{1/(2\varepsilon)}$ and mass $1 - 2\varepsilon$ at $0$, attaining the symmetric
Chebyshev quantile bound for $0 < \varepsilon \le 1/2$. -/
noncomputable def symmetricChebyshevExtremalMeasure (ε : ℝ) : Measure ℝ :=
  let a := Real.sqrt (1 / (2 * ε))
  ENNReal.ofReal ε • Measure.dirac (-a) +
    ENNReal.ofReal (1 - 2 * ε) • Measure.dirac 0 +
    ENNReal.ofReal ε • Measure.dirac a

/-- **Sharpness of the symmetric Chebyshev quantile bound**: for every $\varepsilon \in (0, 1/2]$,
there exists a negation-invariant Borel probability measure $\mu$ on $\mathbb{R}$ with
$\mathrm{id} \in L^2(\mu)$, mean $0$, and variance $1$ whose open left tail up to
$\sqrt{\mathrm{Var}(\mathrm{id}; \mu)}\,q_{\mathrm{SymCheb}}(\varepsilon)$ equals $1 - \varepsilon$
and every smaller closed left tail has probability at most $1 - \varepsilon$. -/
theorem exists_symmetric_chebyshev_sharp {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧ μ.IsNegInvariant ∧ MemLp id 2 μ ∧
        (∫ x, x ∂μ = 0) ∧ variance id μ = 1 ∧
        μ.real (Iio (√(variance id μ) * symmetricChebyshevQuantileBound ε)) = 1 - ε ∧
        ∀ r < √(variance id μ) * symmetricChebyshevQuantileBound ε, μ.real (Iic r) ≤ 1 - ε := by
  let a : ℝ := Real.sqrt (1 / (2 * ε))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 1 / (2 * ε) := Real.sq_sqrt (by positivity)
  let μ : Measure ℝ := symmetricChebyshevExtremalMeasure ε
  have hε_nn : 0 ≤ ε := hε0.le
  have hmid_nn : 0 ≤ 1 - 2 * ε := by linarith
  have huniv : μ univ = 1 := by
    simp only [μ, symmetricChebyshevExtremalMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hε_nn hmid_nn, ← ENNReal.ofReal_add (add_nonneg hε_nn hmid_nn) hε_nn]
    norm_num [show ε + (1 - 2 * ε) + ε = 1 by ring]
  have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
  have hneg_inv : μ.IsNegInvariant := ⟨Measure.ext fun s hs ↦ by
    rw [Measure.neg_def, Measure.map_apply measurable_neg hs]
    dsimp only [μ, symmetricChebyshevExtremalMeasure]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ (measurable_neg hs),
      Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    have h1 : (Neg.neg ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) (-a) = s.indicator 1 a := by
      by_cases h : a ∈ s <;> simp [indicator, h]
    have h2 : (Neg.neg ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) 0 = s.indicator 1 0 := by
      by_cases h : (0 : ℝ) ∈ s <;> simp [indicator, h]
    have h3 : (Neg.neg ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) a = s.indicator 1 (-a) := by
      by_cases h : -a ∈ s <;> simp [indicator, h]
    rw [h1, h2, h3]
    abel⟩
  have hint_fn : ∀ f : ℝ → ℝ, Integrable f μ ∧
      ∫ x, f x ∂μ = ε * f (-a) + (1 - 2 * ε) * f 0 + ε * f a := by
    intro f
    have h1 : Integrable f (ENNReal.ofReal ε • Measure.dirac (-a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (1 - 2 * ε) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h3 : Integrable f (ENNReal.ofReal ε • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨(h1.add_measure h2).add_measure h3, ?_⟩
    simp only [μ, symmetricChebyshevExtremalMeasure, a,
      integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hε_nn,
      ENNReal.toReal_ofReal hmid_nn, smul_eq_mul]
  have hLp : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (hint_fn fun x ↦ x ^ 2).1
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [(hint_fn fun x ↦ x).2]
    ring
  have hvar : variance id μ = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmean, sub_zero]
    rw [(hint_fn fun x ↦ x ^ 2).2]
    have h2 : ε * (-a) ^ 2 + (1 - 2 * ε) * 0 ^ 2 + ε * a ^ 2 = 2 * ε * a ^ 2 := by ring
    rw [h2, ha_sq]
    field_simp [hε0.ne']
  have hthresh : √(variance id μ) * symmetricChebyshevQuantileBound ε = a := by
    rw [hvar, Real.sqrt_one, one_mul, symmetricChebyshevQuantileBound_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hε_half h
  have hIio : μ.real (Iio a) = 1 - ε := by
    rw [measureReal_def]
    dsimp only [μ, symmetricChebyshevExtremalMeasure]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_Iio.mpr (by linarith : -a < a)),
      Measure.dirac_apply_of_mem (mem_Iio.mpr ha_pos),
      Measure.dirac_apply' a measurableSet_Iio,
      indicator_of_notMem (mem_Iio.not.mpr (lt_irrefl a))]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero,
      ← ENNReal.ofReal_add hε_nn hmid_nn,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ ε + (1 - 2 * ε))]
    ring
  refine ⟨μ, hprob, hneg_inv, hLp, hmean, hvar, ?_, ?_⟩
  · rwa [hthresh]
  · intro r hr
    rw [hthresh] at hr
    calc μ.real (Iic r) ≤ μ.real (Iio a) := measureReal_mono (Iic_subset_Iio.mpr hr)
      _ = 1 - ε := hIio

end SymmetricChebyshev

/-! ### 4. Gauss's unimodal inequalities and symmetric-unimodal coverage -/

section GaussAndUnimodal

/-- Any unimodal real function is almost everywhere measurable with respect to every Borel
measure on `ℝ`. -/
theorem aemeasurable_of_isUnimodalAt {g : ℝ → ℝ} {m₀ : ℝ} (hg : IsUnimodalAt g m₀)
    (μ : Measure ℝ) : AEMeasurable g μ := by
  have heq : g = (Iic m₀).indicator g + (Ioi m₀).indicator g := by
    ext x
    by_cases hx : x ≤ m₀
    · have hnot : ¬ m₀ < x := not_lt.mpr hx
      simp [indicator, hx, hnot]
    · have hlt : m₀ < x := lt_of_not_ge hx
      simp [indicator, hx, hlt]
  rw [heq]
  have h1 : AEMeasurable ((Iic m₀).indicator g) μ :=
    (aemeasurable_indicator_iff measurableSet_Iic).mpr
      (aemeasurable_restrict_of_monotoneOn measurableSet_Iic ((isUnimodalAt_iff _ _).mp hg).1)
  have h2 : AEMeasurable ((Ioi m₀).indicator g) μ :=
    (aemeasurable_indicator_iff measurableSet_Ioi).mpr
      ((aemeasurable_restrict_of_antitoneOn measurableSet_Ici
          ((isUnimodalAt_iff _ _).mp hg).2).mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))
  exact h1.add h2

private lemma setIntegral_Ici_eq_Ioi {f : ℝ → ℝ} (a : ℝ) :
    ∫ x in Ici a, f x = ∫ x in Ioi a, f x :=
  setIntegral_congr_set Ioi_ae_eq_Ici.symm

private lemma setIntegral_Ioc_add_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ici a) volume) :
    (∫ x in Ioc a b, f x) + ∫ x in Ici b, f x = ∫ x in Ici a, f x := by
  have hf_Ioi : IntegrableOn f (Ioi a) volume := hf.congr_set_ae Ioi_ae_eq_Ici
  have h1 : IntegrableOn f (Ioc a b) volume := hf_Ioi.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn f (Ioi b) volume := hf_Ioi.mono_set (Ioi_subset_Ioi hab)
  have hdisj : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge (mem_Ioc.mp hx1).2 (mem_Ioi.mp hx2)
  rw [setIntegral_Ici_eq_Ioi a, setIntegral_Ici_eq_Ioi b, ← Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union hdisj measurableSet_Ioi h1 h2]

private lemma setIntegral_Ioc_add_Ioc {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c) volume) :
    (∫ x in Ioc a b, f x) + ∫ x in Ioc b c, f x = ∫ x in Ioc a c, f x := by
  have h1 : IntegrableOn f (Ioc a b) volume := hf.mono_set (Ioc_subset_Ioc_right hbc)
  have h2 : IntegrableOn f (Ioc b c) volume := hf.mono_set (Ioc_subset_Ioc_left hab)
  have hdisj : Disjoint (Ioc a b) (Ioc b c) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge (mem_Ioc.mp hx1).2 (mem_Ioc.mp hx2).1
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, setIntegral_union hdisj measurableSet_Ioc h1 h2]

private lemma integrableOn_pow_two_Ioc (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc a b) volume :=
  ((continuous_pow 2).intervalIntegrable a b).1

private lemma integrableOn_id_Ioc (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x) (Ioc a b) volume :=
  (continuous_id.intervalIntegrable a b).1

private lemma setIntegral_pow_two_Ioc {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioc a b, x ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
    simpa using (hasDerivAt_pow 3 x).div_const (3 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable a b)]
  ring

private lemma setIntegral_id_Ioc {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioc a b, x = (b ^ 2 - a ^ 2) / 2 := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x _ ↦ by
    simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable a b)]
  ring

private lemma antitoneOn_Ici_bathtub_cube_le {g : ℝ → ℝ}
    (hg_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g x) (hg_anti : AntitoneOn g (Ici 0))
    (hg_int : IntegrableOn g (Ici 0) volume)
    (hg_sq : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ici 0) volume)
    {t : ℝ} (ht_pos : 0 < t) (hh_pos : 0 < g t) :
    g t * (t + (∫ x in Ici t, g x) / g t) ^ 3 ≤ 3 * ∫ x in Ici (0 : ℝ), x ^ 2 * g x := by
  have ht : 0 ≤ t := ht_pos.le
  set T : ℝ := ∫ x in Ici t, g x
  set h : ℝ := g t
  have hT_nn : 0 ≤ T := setIntegral_nonneg measurableSet_Ici fun x hx ↦
    hg_nonneg x (le_trans ht hx)
  have hg_sq_Ioi : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ioi 0) volume :=
    hg_sq.congr_set_ae Ioi_ae_eq_Ici
  have hsq_0t : h * t ^ 3 / 3 ≤ ∫ x in Ioc 0 t, x ^ 2 * g x := by
    have h1 := setIntegral_mono_on ((integrableOn_pow_two_Ioc 0 t).mul_const h)
      (hg_sq_Ioi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      (fun x hx ↦ mul_le_mul_of_nonneg_left
        (hg_anti (le_of_lt (mem_Ioc.mp hx).1) ht (mem_Ioc.mp hx).2) (sq_nonneg x))
    rw [integral_mul_const, setIntegral_pow_two_Ioc ht] at h1
    linarith [show (t ^ 3 - (0 : ℝ) ^ 3) / 3 * h = h * t ^ 3 / 3 by ring]
  set b : ℝ := t + T / h
  have htb : t ≤ b := le_add_of_nonneg_right (div_nonneg hT_nn hh_pos.le)
  have hb_sub : h * (b - t) = T := by
    dsimp [b]; rw [add_sub_cancel_left]; exact mul_div_cancel₀ T hh_pos.ne'
  have hg_int_t : IntegrableOn g (Ici t) volume := hg_int.mono_set (Ici_subset_Ici.mpr ht)
  have hg_sq_t : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ici t) volume :=
    hg_sq.mono_set (Ici_subset_Ici.mpr ht)
  have hIoc_sub_Ici : Ioc t b ⊆ Ici t := fun _ hx ↦ le_of_lt (mem_Ioc.mp hx).1
  have hsplit_g : (∫ x in Ioc t b, g x) + ∫ x in Ici b, g x = T :=
    setIntegral_Ioc_add_Ioi htb hg_int_t
  have hsplit_sq : (∫ x in Ioc t b, x ^ 2 * g x) + ∫ x in Ici b, x ^ 2 * g x =
      ∫ x in Ici t, x ^ 2 * g x :=
    setIntegral_Ioc_add_Ioi htb hg_sq_t
  have hpt_tb : ∀ x ∈ Ioc t b, b ^ 2 * g x - b ^ 2 * h + x ^ 2 * h ≤ x ^ 2 * g x := by
    intro x hx
    have hx_mem := mem_Ioc.mp hx
    have hx_ge : t ≤ x := le_of_lt hx_mem.1
    have hgx_le : g x ≤ h := hg_anti ht (le_trans ht hx_ge) hx_ge
    have h1 : 0 ≤ (b ^ 2 - x ^ 2) * (h - g x) :=
      mul_nonneg (by nlinarith [le_trans ht hx_ge, hx_mem.2]) (sub_nonneg.mpr hgx_le)
    have hexp : (b ^ 2 - x ^ 2) * (h - g x) =
        x ^ 2 * g x - (b ^ 2 * g x - b ^ 2 * h + x ^ 2 * h) := by ring
    rw [hexp] at h1
    exact sub_nonneg.mp h1
  have hconst_b2h : IntegrableOn (fun _ : ℝ ↦ b ^ 2 * h) (Ioc t b) volume :=
    integrableOn_const (by simp)
  have hg_Ioctb : IntegrableOn g (Ioc t b) volume := hg_int_t.mono_set hIoc_sub_Ici
  have h1 : ∫ x in Ioc t b, (b ^ 2 * g x - b ^ 2 * h + x ^ 2 * h) ≤
      ∫ x in Ioc t b, x ^ 2 * g x :=
    setIntegral_mono_on
      (((hg_Ioctb.const_mul (b ^ 2)).sub hconst_b2h).add
        ((integrableOn_pow_two_Ioc t b).mul_const h))
      (hg_sq_t.mono_set hIoc_sub_Ici)
      measurableSet_Ioc hpt_tb
  have heval1 :
      ∫ x in Ioc t b, (b ^ 2 * g x - b ^ 2 * h + x ^ 2 * h) =
        b ^ 2 * (∫ x in Ioc t b, g x) - b ^ 2 * h * (b - t) + h * (b ^ 3 - t ^ 3) / 3 := by
    have ha1 : ∫ x in Ioc t b, (b ^ 2 * g x - b ^ 2 * h + x ^ 2 * h) =
        (∫ x in Ioc t b, (b ^ 2 * g x - b ^ 2 * h)) + ∫ x in Ioc t b, x ^ 2 * h :=
      integral_add ((hg_Ioctb.const_mul (b ^ 2)).sub hconst_b2h)
        ((integrableOn_pow_two_Ioc t b).mul_const h)
    have ha2 : ∫ x in Ioc t b, (b ^ 2 * g x - b ^ 2 * h) =
        (∫ x in Ioc t b, b ^ 2 * g x) - ∫ _ in Ioc t b, (b ^ 2 * h) :=
      integral_sub (hg_Ioctb.const_mul (b ^ 2)) hconst_b2h
    rw [ha1, ha2, integral_const_mul, setIntegral_const,
      Real.volume_real_Ioc_of_le htb, smul_eq_mul,
      integral_mul_const, setIntegral_pow_two_Ioc htb]
    ring
  have h2 : b ^ 2 * (∫ x in Ici b, g x) ≤ ∫ x in Ici b, x ^ 2 * g x := by
    have hm := setIntegral_mono_on
      ((hg_int_t.mono_set (Ici_subset_Ici.mpr htb)).const_mul (b ^ 2))
      (hg_sq_t.mono_set (Ici_subset_Ici.mpr htb))
      measurableSet_Ici
      (fun x hx ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (le_trans ht htb) hx 2)
        (hg_nonneg x (le_trans ht (le_trans htb hx))))
    rwa [integral_const_mul] at hm
  rw [heval1] at h1
  have hsum_tb :
      b ^ 2 * (∫ x in Ioc t b, g x) + b ^ 2 * (∫ x in Ici b, g x) = b ^ 2 * T := by
    rw [← hsplit_g]; ring
  have hb2h : b ^ 2 * h * (b - t) = b ^ 2 * T := by
    calc b ^ 2 * h * (b - t) = b ^ 2 * (h * (b - t)) := by ring
      _ = b ^ 2 * T := by rw [hb_sub]
  have hsq_t_inf : h * (b ^ 3 - t ^ 3) / 3 ≤ ∫ x in Ici t, x ^ 2 * g x := by linarith
  have hM_split : (∫ x in Ioc 0 t, x ^ 2 * g x) + ∫ x in Ici t, x ^ 2 * g x =
      ∫ x in Ici (0 : ℝ), x ^ 2 * g x :=
    setIntegral_Ioc_add_Ioi ht hg_sq
  linarith

/-- **Gauss's inverse-square half-line tail inequality**: if `g : ℝ → ℝ` is nonnegative and
antitone on `[0, ∞)` with finite zeroth and second moments on `[0, ∞)`, then for every `t > 0`,
`∫ x in Ici t, g x ≤ (4 / (9 * t ^ 2)) * ∫ x in Ici (0 : ℝ), x ^ 2 * g x`. -/
theorem gauss_antitoneOn_Ici_tail_le_four_ninths_div_sq {g : ℝ → ℝ}
    (hg_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g x) (hg_anti : AntitoneOn g (Ici 0))
    (hg_int : IntegrableOn g (Ici 0) volume)
    (hg_sq : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ici 0) volume)
    {t : ℝ} (ht : 0 < t) :
    ∫ x in Ici t, g x ≤ (4 / (9 * t ^ 2)) * ∫ x in Ici (0 : ℝ), x ^ 2 * g x := by
  set T : ℝ := ∫ x in Ici t, g x
  set M₂ : ℝ := ∫ x in Ici (0 : ℝ), x ^ 2 * g x
  have hM₂_nn : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ici fun x hx ↦
    mul_nonneg (sq_nonneg x) (hg_nonneg x hx)
  have hh_nn : 0 ≤ g t := hg_nonneg t ht.le
  rcases hh_nn.eq_or_lt with hh0 | hh_pos
  · have hT_le : T ≤ ∫ _ in Ici t, (0 : ℝ) := by
      refine setIntegral_mono_on (hg_int.mono_set (Ici_subset_Ici.mpr ht.le))
        integrableOn_zero measurableSet_Ici fun x hx ↦ ?_
      have hle := hg_anti ht.le (le_trans ht.le hx) hx
      linarith
    rw [integral_zero] at hT_le
    exact hT_le.trans (mul_nonneg (by positivity) hM₂_nn)
  · have hcube := antitoneOn_Ici_bathtub_cube_le hg_nonneg hg_anti hg_int hg_sq ht hh_pos
    have hT_nn : 0 ≤ T := setIntegral_nonneg measurableSet_Ici fun x hx ↦
      hg_nonneg x (le_trans ht.le hx)
    set s : ℝ := T / g t
    have hs_nn : 0 ≤ s := div_nonneg hT_nn hh_pos.le
    have hamgm : (27 / 4) * t ^ 2 * s ≤ (t + s) ^ 3 := by
      have hid : (t + s) ^ 3 - (27 / 4) * t ^ 2 * s =
          (t - 2 * s) ^ 2 * (t + s / 4) := by ring
      have hpos : 0 ≤ (t - 2 * s) ^ 2 * (t + s / 4) := by positivity
      linarith
    have hmul : g t * ((27 / 4) * t ^ 2 * s) ≤ 3 * M₂ :=
      (mul_le_mul_of_nonneg_left hamgm hh_pos.le).trans hcube
    have hs_mul : g t * ((27 / 4) * t ^ 2 * s) = (27 / 4) * t ^ 2 * T := by
      calc g t * ((27 / 4) * t ^ 2 * s) = (27 / 4) * t ^ 2 * (g t * s) := by ring
        _ = (27 / 4) * t ^ 2 * T := by dsimp [s]; rw [mul_div_cancel₀ T hh_pos.ne']
    rw [hs_mul] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- **Gauss's linear half-line tail inequality**: if `g : ℝ → ℝ` is nonnegative and antitone on
`[0, ∞)` with strictly positive zeroth moment `P = ∫ x in Ici (0 : ℝ), g x` and second moment
`M₂ = ∫ x in Ici (0 : ℝ), x ^ 2 * g x`, then for every `t ≥ 0`,
`∫ x in Ici t, g x ≤ max (P / 3) (P * (1 - t * Real.sqrt (P / (3 * M₂))))`. -/
theorem gauss_antitoneOn_Ici_tail_le_linear {g : ℝ → ℝ}
    (hg_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g x) (hg_anti : AntitoneOn g (Ici 0))
    (hg_int : IntegrableOn g (Ici 0) volume)
    (hg_sq : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ici 0) volume)
    (hP : 0 < ∫ x in Ici (0 : ℝ), g x) (hM : 0 < ∫ x in Ici (0 : ℝ), x ^ 2 * g x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ici t, g x ≤
      max ((∫ x in Ici (0 : ℝ), g x) / 3)
        ((∫ x in Ici (0 : ℝ), g x) *
          (1 - t * Real.sqrt ((∫ x in Ici (0 : ℝ), g x) /
            (3 * ∫ x in Ici (0 : ℝ), x ^ 2 * g x)))) := by
  set P : ℝ := ∫ x in Ici (0 : ℝ), g x
  set M₂ : ℝ := ∫ x in Ici (0 : ℝ), x ^ 2 * g x
  set T : ℝ := ∫ x in Ici t, g x
  by_cases hTP3 : T ≤ P / 3
  · exact hTP3.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hP3_lt : P / 3 < T := lt_of_not_ge hTP3
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [T, P]
    · set I₀ : ℝ := ∫ x in Ioc 0 t, g x
      set h : ℝ := g t
      have hP_split : I₀ + T = P := setIntegral_Ioc_add_Ioi ht hg_int
      have hT_pos : 0 < T := by linarith
      have hh_nn : 0 ≤ h := hg_nonneg t ht
      have hh_pos : 0 < h := by
        rcases hh_nn.eq_or_lt with hh0 | hh_lt
        · exfalso
          have hT_le : T ≤ ∫ _ in Ici t, (0 : ℝ) := by
            refine setIntegral_mono_on (hg_int.mono_set (Ici_subset_Ici.mpr ht))
              integrableOn_zero measurableSet_Ici fun x hx ↦ ?_
            have hle := hg_anti ht (le_trans ht hx) hx
            dsimp [h] at hh0
            linarith
          rw [integral_zero] at hT_le
          linarith
        · exact hh_lt
      have hg_int_Ioi : IntegrableOn g (Ioi 0) volume := hg_int.congr_set_ae Ioi_ae_eq_Ici
      have hI₀_ge : h * t ≤ I₀ := by
        have h1 := setIntegral_mono_on (integrableOn_const (C := h) (by simp))
          (hg_int_Ioi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
          (fun x hx ↦ hg_anti (le_of_lt (mem_Ioc.mp hx).1) ht (mem_Ioc.mp hx).2)
        rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_comm] at h1
        exact h1
      set b : ℝ := t + T / h
      have hhb3_le : h * b ^ 3 ≤ 3 * M₂ :=
        antitoneOn_Ici_bathtub_cube_le hg_nonneg hg_anti hg_int hg_sq ht_pos hh_pos
      set u : ℝ := h * t
      set u₀ : ℝ := P - T
      have hu_pos : 0 < u := mul_pos hh_pos ht_pos
      have hu_le_u₀ : u ≤ u₀ := by dsimp [u, u₀]; linarith
      have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hu_pos hu_le_u₀
      have hu₀_lt_2T : u₀ < 2 * T := by dsimp [u₀]; linarith
      have hhb_eq : h * b = u + T := by
        dsimp [b, u]; rw [mul_add, mul_div_cancel₀ T hh_pos.ne']
      have hpoly_diff :
          0 ≤ (u + T) ^ 3 * u₀ ^ 2 - (u₀ + T) ^ 3 * u ^ 2 := by
        have hid : (u + T) ^ 3 * u₀ ^ 2 - (u₀ + T) ^ 3 * u ^ 2 =
            (u₀ - u) * (u * u₀ * ((2 * T - u) * (2 * T) + u * (2 * T - u₀)) +
              T ^ 2 * (u₀ * (2 * T - u) + u * (2 * T - u₀)) / 2) := by ring
        rw [hid]
        have hsub_u₀ : 0 ≤ u₀ - u := sub_nonneg.mpr hu_le_u₀
        have h2Tu : 0 ≤ 2 * T - u := by linarith
        have h2Tu₀ : 0 ≤ 2 * T - u₀ := by linarith
        positivity
      have hP_u₀ : u₀ + T = P := sub_add_cancel P T
      have hhb_u2 : (h * b ^ 3) * u ^ 2 = t ^ 2 * (u + T) ^ 3 := by
        calc (h * b ^ 3) * u ^ 2 = t ^ 2 * (h * b) ^ 3 := by dsimp [u]; ring
          _ = t ^ 2 * (u + T) ^ 3 := by rw [hhb_eq]
      have hcube_ineq : P ^ 3 * t ^ 2 ≤ 3 * M₂ * u₀ ^ 2 := by
        have h1' : P ^ 3 * u ^ 2 ≤ (u + T) ^ 3 * u₀ ^ 2 := by
          rw [← hP_u₀]; linarith
        have h2' : t ^ 2 * (P ^ 3 * u ^ 2) ≤ t ^ 2 * ((u + T) ^ 3 * u₀ ^ 2) :=
          mul_le_mul_of_nonneg_left h1' (sq_nonneg t)
        have h3' : (t ^ 2 * (u + T) ^ 3) * u₀ ^ 2 ≤ (3 * M₂ * u ^ 2) * u₀ ^ 2 := by
          rw [← hhb_u2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hhb3_le (sq_nonneg u)) (sq_nonneg u₀)
        have h4' : (P ^ 3 * t ^ 2) * u ^ 2 ≤ (3 * M₂ * u₀ ^ 2) * u ^ 2 := by linarith
        exact le_of_mul_le_mul_right h4' (sq_pos_of_pos hu_pos)
      have hsqrt_le : t * P * Real.sqrt (P / (3 * M₂)) ≤ u₀ := by
        rw [← Real.sqrt_sq hu₀_pos.le]
        have htp_nn : 0 ≤ t * P := mul_nonneg ht hP.le
        calc t * P * Real.sqrt (P / (3 * M₂))
            = Real.sqrt ((t * P) ^ 2) * Real.sqrt (P / (3 * M₂)) := by
                rw [Real.sqrt_sq htp_nn]
          _ = Real.sqrt ((t * P) ^ 2 * (P / (3 * M₂))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
          _ ≤ Real.sqrt (u₀ ^ 2) := by
                refine Real.sqrt_le_sqrt ?_
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                linarith [show (t * P) ^ 2 * P = P ^ 3 * t ^ 2 by ring]
      dsimp [u₀] at hsqrt_le
      linarith

/-- **Half-line moment inequality for antitone densities**: if `g : ℝ → ℝ` is nonnegative and
antitone on `[0, ∞)` with finite zeroth, first, and second moments on `[0, ∞)`, then
`4 * (∫ x in Ici (0 : ℝ), x * g x) ^ 2 ≤
  3 * (∫ x in Ici (0 : ℝ), g x) * (∫ x in Ici (0 : ℝ), x ^ 2 * g x)`. -/
theorem antitoneOn_Ici_second_moment_ge_of_first_moment {g : ℝ → ℝ}
    (hg_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g x) (hg_anti : AntitoneOn g (Ici 0))
    (hg_int : IntegrableOn g (Ici 0) volume)
    (hg_lin : IntegrableOn (fun x ↦ x * g x) (Ici 0) volume)
    (hg_sq : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ici 0) volume) :
    4 * (∫ x in Ici (0 : ℝ), x * g x) ^ 2 ≤
      3 * (∫ x in Ici (0 : ℝ), g x) * (∫ x in Ici (0 : ℝ), x ^ 2 * g x) := by
  classical
  set P : ℝ := ∫ x in Ici (0 : ℝ), g x
  set M₁ : ℝ := ∫ x in Ici (0 : ℝ), x * g x
  set M₂ : ℝ := ∫ x in Ici (0 : ℝ), x ^ 2 * g x
  have hP_nn : 0 ≤ P := setIntegral_nonneg measurableSet_Ici hg_nonneg
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ici fun x hx ↦
    mul_nonneg hx (hg_nonneg x hx)
  have hM₂_nn : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ici fun x hx ↦
    mul_nonneg (sq_nonneg x) (hg_nonneg x hx)
  rcases hM₁_nn.eq_or_lt with hM₁_0 | hM₁_pos
  · rw [← hM₁_0]
    nlinarith
  · have hP_pos : 0 < P := by
      rcases hP_nn.eq_or_lt with hP0 | hPpos
      · exfalso
        have hae0 : ∀ᵐ x ∂(volume.restrict (Ici (0 : ℝ))), g x = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall hg_nonneg))
            hg_int).1 hP0.symm
        have hae1 : (fun x ↦ x * g x) =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 := by
          filter_upwards [hae0] with x hx
          simp [hx]
        have hM₁_eq : M₁ = 0 := by
          rw [show M₁ = ∫ x in Ici (0 : ℝ), (0 : ℝ) from integral_congr_ae hae1, integral_zero]
        linarith
      · exact hPpos
    set L : ℝ := 2 * M₁ / P
    have hL_pos : 0 < L := by positivity
    set H : ℝ := P ^ 2 / (2 * M₁)
    have hH_pos : 0 < H := by positivity
    have hHL : H * L = P := by
      dsimp [H, L]
      field_simp [hP_pos.ne', hM₁_pos.ne']
    have hHL2 : H * L ^ 2 / 2 = M₁ := by
      dsimp [H, L]
      field_simp [hP_pos.ne', hM₁_pos.ne']
    have hHL3 : H * L ^ 3 / 3 = 4 * M₁ ^ 2 / (3 * P) := by
      dsimp [H, L]
      field_simp [hP_pos.ne', hM₁_pos.ne']
      ring
    let S : Set ℝ := {y ∈ Ioc 0 L | H ≤ g y}
    have hS_bdd : BddAbove S := ⟨L, fun _ hy ↦ (mem_Ioc.mp hy.1).2⟩
    set y₀ : ℝ := if hS : S.Nonempty then sSup S else 0
    have hy₀_nn : 0 ≤ y₀ := by
      dsimp [y₀]
      split_ifs with hS
      · rcases hS with ⟨z, hz⟩
        exact le_trans (mem_Ioc.mp hz.1).1.le (le_csSup hS_bdd hz)
      · exact le_rfl
    have hy₀_le_L : y₀ ≤ L := by
      dsimp [y₀]
      split_ifs with hS
      · exact csSup_le hS fun _ hy ↦ (mem_Ioc.mp hy.1).2
      · exact hL_pos.le
    have hsign_Ioc : ∀ x ∈ Ioc 0 L, 0 ≤ (x - y₀) * (x - L) * (g x - H) := by
      intro x hx
      have hx_mem := mem_Ioc.mp hx
      rcases lt_trichotomy x y₀ with hlt | rfl | hgt
      · have hS : S.Nonempty := by
          by_contra hne
          have hy0 : y₀ = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hne
          linarith [hx_mem.1]
        have hy₀_eq : y₀ = sSup S := dite_eq_left_iff.mpr fun h ↦ absurd hS h
        obtain ⟨z, hzS, hxz⟩ := exists_lt_of_lt_csSup hS (hy₀_eq ▸ hlt)
        have hH_le_gx : H ≤ g x :=
          hzS.2.trans (hg_anti (le_of_lt hx_mem.1) (le_of_lt (mem_Ioc.mp hzS.1).1) hxz.le)
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hx_mem.2]))
          (sub_nonneg.mpr hH_le_gx)
      · simp
      · have hgx_lt : g x < H := by
          by_contra hge
          push Not at hge
          have hxS : x ∈ S := ⟨hx, hge⟩
          have hS : S.Nonempty := ⟨x, hxS⟩
          have hy₀_eq : y₀ = sSup S := dite_eq_left_iff.mpr fun h ↦ absurd hS h
          have hle := le_csSup hS_bdd hxS
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx_mem.2]))
          (sub_nonpos.mpr hgx_lt.le)
    have hsign_Ici : ∀ x ∈ Ici L, 0 ≤ (x - y₀) * (x - L) * g x := by
      intro x hx
      have hxL : L ≤ x := mem_Ici.mp hx
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (hg_nonneg x (le_trans hL_pos.le hxL))
    have hg_Ioc : IntegrableOn g (Ioc 0 L) volume :=
      (hg_int.congr_set_ae Ioi_ae_eq_Ici).mono_set Ioc_subset_Ioi_self
    have hg_lin_Ioc : IntegrableOn (fun x ↦ x * g x) (Ioc 0 L) volume :=
      (hg_lin.congr_set_ae Ioi_ae_eq_Ici).mono_set Ioc_subset_Ioi_self
    have hg_sq_Ioc : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ioc 0 L) volume :=
      (hg_sq.congr_set_ae Ioi_ae_eq_Ici).mono_set Ioc_subset_Ioi_self
    have hint_Ioc : 0 ≤ ∫ x in Ioc 0 L, (x - y₀) * (x - L) * (g x - H) :=
      setIntegral_nonneg measurableSet_Ioc hsign_Ioc
    have hint_Ici : 0 ≤ ∫ x in Ici L, (x - y₀) * (x - L) * g x :=
      setIntegral_nonneg measurableSet_Ici hsign_Ici
    have hexp_Ioc : ∀ x : ℝ, (x - y₀) * (x - L) * (g x - H) =
        (x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x) -
          (H * x ^ 2 - H * (y₀ + L) * x + H * y₀ * L) := fun x ↦ by ring
    have hexp_Ici : ∀ x : ℝ, (x - y₀) * (x - L) * g x =
        x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x := fun x ↦ by ring
    have heval_Ioc :
        ∫ x in Ioc 0 L, (x - y₀) * (x - L) * (g x - H) =
          (∫ x in Ioc 0 L, x ^ 2 * g x) - (y₀ + L) * (∫ x in Ioc 0 L, x * g x) +
            y₀ * L * (∫ x in Ioc 0 L, g x) -
              (H * L ^ 3 / 3 - H * (y₀ + L) * (L ^ 2 / 2) + H * y₀ * L * L) := by
      simp_rw [hexp_Ioc]
      have hconst_HyL : IntegrableOn (fun _ : ℝ ↦ H * y₀ * L) (Ioc 0 L) volume :=
        integrableOn_const (by simp)
      have ha1 : IntegrableOn (fun x ↦ x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x)
          (Ioc 0 L) volume :=
        (hg_sq_Ioc.sub (hg_lin_Ioc.const_mul (y₀ + L))).add (hg_Ioc.const_mul (y₀ * L))
      have ha2 : IntegrableOn (fun x ↦ H * x ^ 2 - H * (y₀ + L) * x + H * y₀ * L)
          (Ioc 0 L) volume :=
        (((integrableOn_pow_two_Ioc 0 L).const_mul H).sub
          ((integrableOn_id_Ioc 0 L).const_mul (H * (y₀ + L)))).add hconst_HyL
      have hs1 : ∫ x in Ioc 0 L,
          ((x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x) -
            (H * x ^ 2 - H * (y₀ + L) * x + H * y₀ * L)) =
          (∫ x in Ioc 0 L, (x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x)) -
            ∫ x in Ioc 0 L, (H * x ^ 2 - H * (y₀ + L) * x + H * y₀ * L) :=
        integral_sub ha1 ha2
      have hs2 : ∫ x in Ioc 0 L, (x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x) =
          (∫ x in Ioc 0 L, (x ^ 2 * g x - (y₀ + L) * (x * g x))) +
            ∫ x in Ioc 0 L, y₀ * L * g x :=
        integral_add (hg_sq_Ioc.sub (hg_lin_Ioc.const_mul (y₀ + L)))
          (hg_Ioc.const_mul (y₀ * L))
      have hs3 : ∫ x in Ioc 0 L, (x ^ 2 * g x - (y₀ + L) * (x * g x)) =
          (∫ x in Ioc 0 L, x ^ 2 * g x) - ∫ x in Ioc 0 L, (y₀ + L) * (x * g x) :=
        integral_sub hg_sq_Ioc (hg_lin_Ioc.const_mul (y₀ + L))
      have hs4 : ∫ x in Ioc 0 L, (H * x ^ 2 - H * (y₀ + L) * x + H * y₀ * L) =
          (∫ x in Ioc 0 L, (H * x ^ 2 - H * (y₀ + L) * x)) +
            ∫ _ in Ioc 0 L, (H * y₀ * L) :=
        integral_add (((integrableOn_pow_two_Ioc 0 L).const_mul H).sub
          ((integrableOn_id_Ioc 0 L).const_mul (H * (y₀ + L)))) hconst_HyL
      have hs5 : ∫ x in Ioc 0 L, (H * x ^ 2 - H * (y₀ + L) * x) =
          (∫ x in Ioc 0 L, H * x ^ 2) - ∫ x in Ioc 0 L, H * (y₀ + L) * x :=
        integral_sub ((integrableOn_pow_two_Ioc 0 L).const_mul H)
          ((integrableOn_id_Ioc 0 L).const_mul (H * (y₀ + L)))
      rw [hs1, hs2, hs3, hs4, hs5, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul,
        setIntegral_pow_two_Ioc hL_pos.le, setIntegral_id_Ioc hL_pos.le,
        setIntegral_const, Real.volume_real_Ioc_of_le hL_pos.le, smul_eq_mul]
      ring
    have heval_Ici :
        ∫ x in Ici L, (x - y₀) * (x - L) * g x =
          (∫ x in Ici L, x ^ 2 * g x) - (y₀ + L) * (∫ x in Ici L, x * g x) +
            y₀ * L * (∫ x in Ici L, g x) := by
      simp_rw [hexp_Ici]
      have hg_Ici : IntegrableOn g (Ici L) volume := hg_int.mono_set (Ici_subset_Ici.mpr hL_pos.le)
      have hg_lin_Ici : IntegrableOn (fun x ↦ x * g x) (Ici L) volume :=
        hg_lin.mono_set (Ici_subset_Ici.mpr hL_pos.le)
      have hg_sq_Ici : IntegrableOn (fun x ↦ x ^ 2 * g x) (Ici L) volume :=
        hg_sq.mono_set (Ici_subset_Ici.mpr hL_pos.le)
      have hs1 : ∫ x in Ici L, (x ^ 2 * g x - (y₀ + L) * (x * g x) + y₀ * L * g x) =
          (∫ x in Ici L, (x ^ 2 * g x - (y₀ + L) * (x * g x))) +
            ∫ x in Ici L, y₀ * L * g x :=
        integral_add (hg_sq_Ici.sub (hg_lin_Ici.const_mul (y₀ + L)))
          (hg_Ici.const_mul (y₀ * L))
      have hs2 : ∫ x in Ici L, (x ^ 2 * g x - (y₀ + L) * (x * g x)) =
          (∫ x in Ici L, x ^ 2 * g x) - ∫ x in Ici L, (y₀ + L) * (x * g x) :=
        integral_sub hg_sq_Ici (hg_lin_Ici.const_mul (y₀ + L))
      rw [hs1, hs2, integral_const_mul, integral_const_mul]
    rw [heval_Ioc] at hint_Ioc
    rw [heval_Ici] at hint_Ici
    have hsp0 : (∫ x in Ioc 0 L, g x) + ∫ x in Ici L, g x = P :=
      setIntegral_Ioc_add_Ioi hL_pos.le hg_int
    have hsp1 : (∫ x in Ioc 0 L, x * g x) + ∫ x in Ici L, x * g x = M₁ :=
      setIntegral_Ioc_add_Ioi hL_pos.le hg_lin
    have hsp2 : (∫ x in Ioc 0 L, x ^ 2 * g x) + ∫ x in Ici L, x ^ 2 * g x = M₂ :=
      setIntegral_Ioc_add_Ioi hL_pos.le hg_sq
    have hpoly_u : H * L ^ 3 / 3 - H * (y₀ + L) * (L ^ 2 / 2) + H * y₀ * L * L =
        H * L ^ 3 / 3 - (y₀ + L) * (H * L ^ 2 / 2) + y₀ * L * (H * L) := by ring
    rw [hpoly_u, hHL, hHL2, hHL3] at hint_Ioc
    have htot_eq :
        (((∫ x in Ioc 0 L, x ^ 2 * g x) - (y₀ + L) * (∫ x in Ioc 0 L, x * g x) +
            y₀ * L * (∫ x in Ioc 0 L, g x)) -
          (4 * M₁ ^ 2 / (3 * P) - (y₀ + L) * M₁ + y₀ * L * P)) +
        ((∫ x in Ici L, x ^ 2 * g x) - (y₀ + L) * (∫ x in Ici L, x * g x) +
            y₀ * L * (∫ x in Ici L, g x)) =
        M₂ - 4 * M₁ ^ 2 / (3 * P) := by
      linear_combination hsp2 - (y₀ + L) * hsp1 + (y₀ * L) * hsp0
    have hcomb : 4 * M₁ ^ 2 / (3 * P) ≤ M₂ := by linarith
    rw [div_le_iff₀ (by positivity)] at hcomb
    linarith

private lemma setIntegral_Iic_zero_eq_Ici_zero_of_even {f : ℝ → ℝ}
    (hf_even : ∀ x : ℝ, f (-x) = f x) :
    ∫ x in Iic (0 : ℝ), f x = ∫ x in Ici (0 : ℝ), f x := by
  have h1 : ∫ x in Iic (0 : ℝ), f x = ∫ x, (Iic (0 : ℝ)).indicator f x :=
    (integral_indicator measurableSet_Iic).symm
  have h2 : ∫ x in Ici (0 : ℝ), f x = ∫ x, (Ici (0 : ℝ)).indicator f x :=
    (integral_indicator measurableSet_Ici).symm
  have hcomp : (fun x : ℝ ↦ (Iic (0 : ℝ)).indicator f (-x)) = (Ici (0 : ℝ)).indicator f := by
    ext x
    by_cases hx : 0 ≤ x
    · have hnx : -x ≤ 0 := neg_nonpos.mpr hx
      simp [indicator, hx, hnx, hf_even x]
    · have hnx : ¬ (-x ≤ 0) := by linarith
      simp [indicator, hx, hnx]
  rw [h1, h2, ← integral_neg_eq_self (fun x ↦ (Iic (0 : ℝ)).indicator f x) volume, hcomp]

private lemma setIntegral_Iic_add_Ici_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ici (0 : ℝ), f x = ∫ x, f x := by
  have huniv : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [setIntegral_Ici_eq_Ioi 0,
    ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn,
    huniv, setIntegral_univ]

/-- **Symmetric unimodal one-sided CDF coverage (Gauss)**: if `g : ℝ → ℝ` is nonnegative, even,
and unimodal at `0` so that `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))` is a
probability measure with `id ∈ L²(μ)`, then for every `ε ∈ (0, 1]`,
`1 - ε ≤ μ.real (Iic (√(variance id μ) * symmetricUnimodalQuantileBound ε))`. -/
theorem measureReal_Iic_ge_of_isUnimodalAt_zero_of_even {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_unim : IsUnimodalAt g 0) (hg_even : Function.Even g)
    {μ : Measure ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    [IsProbabilityMeasure μ] (hX : MemLp id 2 μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ μ.real (Iic (√(variance id μ) * symmetricUnimodalQuantileBound ε)) := by
  have hg_aem : AEMeasurable g volume := aemeasurable_of_isUnimodalAt hg_unim volume
  have hg_nn_ae : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall hg_nonneg
  have hg_int : Integrable g volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hμ hg_aem hg_nn_ae
  have hg_tot : ∫ x, g x = 1 := by
    have h1 :=
      TauCeti.MeasureTheory.integral_withDensity_ofReal hg_aem hg_nn_ae (fun _ : ℝ ↦ (1 : ℝ))
    rw [← hμ] at h1
    simpa only [smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] using h1.symm
  have hneg_inv : μ.IsNegInvariant := ⟨Measure.ext fun s hs ↦ by
    rw [Measure.neg_def, Measure.map_apply measurable_neg hs, hμ,
      withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
    have hcomp :
        (fun x : ℝ ↦ (Neg.neg ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (g y)) (-x)) =
        s.indicator (fun y ↦ ENNReal.ofReal (g y)) := by
      ext x
      by_cases hx : x ∈ s
      · simp [indicator, hx, hg_even x]
      · simp [indicator, hx]
    rw [← hcomp]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x ↦ (Neg.neg ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (g y)) x)).symm⟩
  have hhalf_g : ∫ x in Ici (0 : ℝ), g x = 1 / 2 := by
    have h1 := setIntegral_Iic_zero_eq_Ici_zero_of_even hg_even
    have huniv := setIntegral_Iic_add_Ici_zero hg_int
    linarith
  have hsq_int : Integrable (fun x ↦ x ^ 2 * g x) volume := by
    have h1 := (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (g := fun x ↦ x ^ 2)
      hg_aem hg_nn_ae).1 (by rw [← hμ]; exact hX.integrable_sq)
    simpa only [smul_eq_mul, mul_comm] using h1
  have hmean : ∫ x, x ∂μ = 0 := MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ fun _ ↦ rfl)
  have hvar : variance id μ = ∫ x, x ^ 2 * g x := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmean, sub_zero]
    have h1 := TauCeti.MeasureTheory.integral_withDensity_ofReal hg_aem hg_nn_ae (fun x : ℝ ↦ x ^ 2)
    rw [← hμ] at h1
    simpa only [smul_eq_mul, mul_comm] using h1
  have hhalf_sq : ∫ x in Ici (0 : ℝ), x ^ 2 * g x = variance id μ / 2 := by
    have h1 := setIntegral_Iic_zero_eq_Ici_zero_of_even (f := fun x ↦ x ^ 2 * g x) fun x ↦ by
      rw [neg_sq, hg_even x]
    have huniv := setIntegral_Iic_add_Ici_zero hsq_int
    linarith
  set v : ℝ := variance id μ
  have hv_nn : 0 ≤ v := variance_nonneg id μ
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have h0 : ∫ x, x ^ 2 ∂μ = 0 := by
      have hv_eq := variance_eq_integral measurable_id.aemeasurable (μ := μ)
      simp only [id_eq, hmean, sub_zero] at hv_eq
      linarith
    have hae : (fun x : ℝ ↦ x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hX.integrable_sq).1 h0
    have hset : (Iic (√v * symmetricUnimodalQuantileBound ε) : Set ℝ) =ᵐ[μ] univ := by
      filter_upwards [hae] with x hx
      have hx0 : x = 0 := sq_eq_zero_iff.mp hx
      have hnn : 0 ≤ √v * symmetricUnimodalQuantileBound ε :=
        mul_nonneg (Real.sqrt_nonneg _) (symmetricUnimodalQuantileBound_nonneg ε)
      rw [mem_Iic, hx0]
      exact iff_of_true hnn (mem_univ _)
    rw [measureReal_def, measure_congr hset, ← measureReal_def, probReal_univ]
    linarith
  · by_cases hε_sixth : ε ≤ 1 / 6
    · set q : ℝ := symmetricUnimodalQuantileBound ε
      have hq_eq : q = Real.sqrt (2 / (9 * ε)) := by
        dsimp only [q]
        rw [symmetricUnimodalQuantileBound_def]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hε_sixth h
      have hq_pos : 0 < q := by
        rw [hq_eq]
        exact Real.sqrt_pos.mpr (by positivity)
      set t : ℝ := √v * q
      have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hv_pos) hq_pos
      have ht_sq : t ^ 2 = v * (2 / (9 * ε)) := by
        simp only [t, hq_eq, mul_pow, Real.sq_sqrt hv_nn,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (9 * ε))]
      have htail_Ici : ∫ x in Ici t, g x ≤ ε := by
        have hg_gauss := gauss_antitoneOn_Ici_tail_le_four_ninths_div_sq
          (fun x _ ↦ hg_nonneg x) ((isUnimodalAt_iff _ _).mp hg_unim).2
          hg_int.integrableOn hsq_int.integrableOn ht_pos
        rw [hhalf_sq, ht_sq] at hg_gauss
        have hcalc : (4 / (9 * (v * (2 / (9 * ε))))) * (v / 2) = ε := by
          field_simp [hv_pos.ne', hε0.ne']
          norm_num
        linarith
      have htail_μ : μ.real (Ioi t) ≤ ε := by
        rw [hμ, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
          (Filter.Eventually.of_forall hg_nonneg) measurableSet_Ioi.nullMeasurableSet
          hg_int.aemeasurable.restrict, ← setIntegral_Ici_eq_Ioi t]
        exact htail_Ici
      have hcompl : Iic t = (Ioi t)ᶜ := compl_Ioi.symm
      rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioi]
      linarith
    · by_cases hε_half : ε ≤ 1 / 2
      · set q : ℝ := symmetricUnimodalQuantileBound ε
        have hq_eq : q = Real.sqrt 3 * (1 - 2 * ε) := by
          dsimp only [q]
          rw [symmetricUnimodalQuantileBound_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hε_sixth)]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hε_half h
        have hq_nn : 0 ≤ q := by
          rw [hq_eq]
          exact mul_nonneg (Real.sqrt_nonneg 3) (by linarith)
        set t : ℝ := √v * q
        have ht_nn : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) hq_nn
        have htail_Ici : ∫ x in Ici t, g x ≤ ε := by
          have hg_gauss := gauss_antitoneOn_Ici_tail_le_linear
            (fun x _ ↦ hg_nonneg x) ((isUnimodalAt_iff _ _).mp hg_unim).2
            hg_int.integrableOn hsq_int.integrableOn
            (by linarith) (by linarith) ht_nn
          rw [hhalf_g, hhalf_sq] at hg_gauss
          have hratio : (1 / 2 : ℝ) / (3 * (v / 2)) = 1 / (3 * v) := by
            field_simp [hv_pos.ne']
          rw [hratio] at hg_gauss
          have hprod : t * Real.sqrt (1 / (3 * v)) = 1 - 2 * ε := by
            have h3v : Real.sqrt (3 * v) = Real.sqrt 3 * √v :=
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) v
            have hsqrt_inv : Real.sqrt (1 / (3 * v)) = 1 / Real.sqrt (3 * v) := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
            rw [hsqrt_inv, h3v]
            dsimp only [t]
            rw [hq_eq]
            have hv_ne : √v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
            have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hv_ne, h3_ne]
          rw [hprod] at hg_gauss
          exact hg_gauss.trans (max_le (by linarith) (by linarith))
        have htail_μ : μ.real (Ioi t) ≤ ε := by
          rw [hμ, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
            (Filter.Eventually.of_forall hg_nonneg) measurableSet_Ioi.nullMeasurableSet
            hg_int.aemeasurable.restrict, ← setIntegral_Ici_eq_Ioi t]
          exact htail_Ici
        have hcompl : Iic t = (Ioi t)ᶜ := compl_Ioi.symm
        rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioi]
        linarith
      · have hq0 : symmetricUnimodalQuantileBound ε = symmetricChebyshevQuantileBound ε := by
          rw [symmetricUnimodalQuantileBound_def, symmetricChebyshevQuantileBound_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hε_sixth),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hε_half),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hε_half)]
        rw [hq0]
        exact measureReal_Iic_ge_of_isNegInvariant hX hε0 hε1

/-- **Uniform-law sharpness of symmetric unimodal coverage on `(1/6, 1/2]`**: for every
`ε ∈ (1/6, 1/2]`, the uniform density on `[-√3, √3]` is even, unimodal at `0`, has mean `0` and
variance `1`, and attains
`μ.real (Iic (√(variance id μ) * symmetricUnimodalQuantileBound ε)) = 1 - ε` with equality. -/
theorem exists_symmetric_unimodal_sharp_Ioc {ε : ℝ} (hε_lo : 1 / 6 < ε) (hε_hi : ε ≤ 1 / 2) :
    ∃ g : ℝ → ℝ,
      IsUnimodalAt g 0 ∧ Function.Even g ∧ (∀ x, 0 ≤ g x) ∧
        let μ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
        IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
          (∫ x, x ∂μ = 0) ∧ variance id μ = 1 ∧
          μ.real (Iic (√(variance id μ) * symmetricUnimodalQuantileBound ε)) = 1 - ε := by
  let a : ℝ := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : a ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let c : ℝ := 1 / (2 * a)
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℝ := (Icc (-a) a).indicator (fun _ ↦ c)
  have hg_unim : IsUnimodalAt g 0 := by
    rw [isUnimodalAt_iff]
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · by_cases hx_mem : x ∈ Icc (-a) a
      · have hy_mem : y ∈ Icc (-a) a := ⟨hx_mem.1.trans hxy, (mem_Iic.mp hy).trans ha_pos.le⟩
        simp [g, hx_mem, hy_mem]
      · simp [g, hx_mem, indicator_nonneg (fun _ _ ↦ hc_pos.le)]
    · by_cases hy_mem : y ∈ Icc (-a) a
      · have hx_mem : x ∈ Icc (-a) a := ⟨(neg_nonpos.mpr ha_pos.le).trans (mem_Ici.mp hx),
          hxy.trans hy_mem.2⟩
        simp [g, hx_mem, hy_mem]
      · simp [g, hy_mem, indicator_nonneg (fun _ _ ↦ hc_pos.le)]
  have hg_even : Function.Even g := by
    intro x
    have hmem : -x ∈ Icc (-a) a ↔ x ∈ Icc (-a) a := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ Icc (-a) a
    · have hnx : -x ∈ Icc (-a) a := hmem.mpr hx
      simp [g, hx, hnx]
    · have hnx : -x ∉ Icc (-a) a := fun h ↦ hx (hmem.mp h)
      simp [g, hx, hnx]
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun _ _ ↦ hc_pos.le) x
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hg_int : Integrable g volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hg_tot : ∫ x, g x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    dsimp [c]
    field_simp [ha_pos.ne']
    norm_num
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
      hg_tot, ENNReal.ofReal_one]⟩
  have hsq_int : Integrable (fun x ↦ x ^ 2 * g x) volume := by
    have heq : (fun x ↦ x ^ 2 * g x) = (Icc (-a) a).indicator (fun x ↦ x ^ 2 * c) := by
      ext x
      by_cases hx : x ∈ Icc (-a) a <;> simp [g, hx]
    rw [heq]
    have hsq_Icc : IntegrableOn (fun x ↦ x ^ 2 * c) (Icc (-a) a) volume :=
      ((integrableOn_pow_two_Ioc (-a) a).congr_set_ae Ioc_ae_eq_Icc.symm).mul_const c
    exact hsq_Icc.integrable_indicator measurableSet_Icc
  have hLp : MemLp id 2 μ := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hg_meas.aemeasurable
        (Filter.Eventually.of_forall hg_nonneg)]
    simpa only [id_eq, smul_eq_mul, mul_comm] using hsq_int
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hg_meas.aemeasurable
      (Filter.Eventually.of_forall hg_nonneg)]
    exact MeasureTheory.integral_eq_zero_of_odd (ae_of_all _ fun x ↦ by
      simp only [smul_eq_mul, hg_even x]
      ring)
  have hvar : variance id μ = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmean, sub_zero]
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hg_meas.aemeasurable
      (Filter.Eventually.of_forall hg_nonneg)]
    have heq : (fun x ↦ g x • x ^ 2) = (Icc (-a) a).indicator (fun x ↦ x ^ 2 * c) := by
      ext x
      by_cases hx : x ∈ Icc (-a) a <;> simp [g, hx, smul_eq_mul, mul_comm]
    rw [heq, integral_indicator measurableSet_Icc,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, integral_mul_const,
      setIntegral_pow_two_Ioc (by linarith)]
    have hcube : (a ^ 3 - (-a) ^ 3) / 3 * c = 1 := by
      have ha3 : a ^ 3 = 3 * a := by calc a ^ 3 = a ^ 2 * a := by ring
        _ = 3 * a := by rw [ha_sq]
      have hneg3 : (-a) ^ 3 = -(3 * a) := by linarith [show (-a) ^ 3 = -(a ^ 3) by ring]
      rw [ha3, hneg3]
      dsimp [c]
      field_simp [ha_pos.ne']
      norm_num
    exact hcube
  set t : ℝ := √(variance id μ) * symmetricUnimodalQuantileBound ε
  have ht_eq : t = a * (1 - 2 * ε) := by
    dsimp only [t]
    rw [hvar, Real.sqrt_one, one_mul, symmetricUnimodalQuantileBound_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hε_lo)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hε_hi h)]
  have ht_ge : -a ≤ t := by
    rw [ht_eq]
    nlinarith
  have ht_le : t ≤ a := by
    rw [ht_eq]
    nlinarith
  have hIic : μ.real (Iic t) = 1 - ε := by
    rw [TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (Filter.Eventually.of_forall hg_nonneg) measurableSet_Iic.nullMeasurableSet
      hg_int.aemeasurable.restrict]
    have heq : EqOn g ((Icc (-a) t).indicator (fun _ ↦ c)) (Iic t) := by
      intro x hx
      have hxt : x ≤ t := mem_Iic.mp hx
      by_cases hxa : -a ≤ x
      · have h1 : x ∈ Icc (-a) a := ⟨hxa, hxt.trans ht_le⟩
        have h2 : x ∈ Icc (-a) t := ⟨hxa, hxt⟩
        simp [g, h1, h2]
      · have h1 : x ∉ Icc (-a) a := fun h ↦ hxa h.1
        have h2 : x ∉ Icc (-a) t := fun h ↦ hxa h.1
        simp [g, h1, h2]
    rw [setIntegral_congr_fun measurableSet_Iic heq,
      ← integral_indicator measurableSet_Iic]
    have hinter : (Iic t).indicator ((Icc (-a) t).indicator (fun _ ↦ c)) =
        (Icc (-a) t).indicator (fun _ ↦ c) := by
      ext x
      by_cases hx : x ∈ Icc (-a) t
      · have hx2 : x ∈ Iic t := mem_Iic.mpr hx.2
        simp [hx, hx2]
      · simp [hx]
    rw [hinter, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le ht_ge, smul_eq_mul, ht_eq]
    dsimp [c]
    field_simp [ha_pos.ne']
    ring
  exact ⟨g, hg_unim, hg_even, hg_nonneg, hprob, hLp, hmean, hvar, hIic⟩

end GaussAndUnimodal

end ProbabilityTheory
