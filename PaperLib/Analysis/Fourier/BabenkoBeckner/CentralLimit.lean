/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral
public import PaperLib.Analysis.Fourier.BecknerHardy.BecknerHypercontractivity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import PaperLib.Analysis.BooleanFunction.ComplexHypercontractivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Babenko–Beckner Constant and Polynomial–Hermite Central Limit Passage

This module develops the discrete-to-Gaussian half of Beckner's (1975) proof of the sharp
one-dimensional Hausdorff–Young inequality:

1. **Sharp Babenko–Beckner constant**: `MeasureTheory.babenkoBecknerConst`
   $A_p = \bigl(p^{1/p} / (p')^{1/p'}\bigr)^{1/2}$ ($1/p + 1/p' = 1$), defined directly via the
   canonical `MeasureTheory.becknerConst (ENNReal.ofReal p)` from
   `PaperLib.Analysis.Fourier.BecknerHardy.BecknerHypercontractivity`, together with bridge
   identities, positivity, endpoint values at $p = 1, 2$, strict inequality $A_p < 1$ for
   $1 < p < 2$, and conjugate-exponent formulas.
2. **De Moivre–Laplace weak convergence & uniform sub-Gaussian moments**:
   `MeasureTheory.rademacherSum`, characteristic function `(cos (t / √n)) ^ n`, convergence in
   distribution to `ProbabilityTheory.gaussianReal 0 1`, and uniform exponential and polynomial
   moment bounds across all dimensions $n$.
3. **Symmetric Walsh polynomials & Krawtchouk recurrence**: `MeasureTheory.elemSymWalsh`,
   `MeasureTheory.symWalsh`, and `MeasureTheory.krawtchoukPoly`, Walsh homogeneity, the three-term
   multiplication recurrence, exact evaluation `(krawtchoukPoly n m).eval (rademacherSum n ω)`, and
   uniform convergence on compact intervals to `TauCeti.hermiteℝ m`.
4. **Gaussian Hermite dual inequality**: central limit passage from
   `BooleanFunction.cubeLpNormC_complexNoiseOp_beckner_dual_le` to the dual $L^p(\gamma_1) \to
   L^{p'}(\gamma_1)$ bound `MeasureTheory.rpow_integral_hermite_gaussianReal_le` for finite Hermite
   expansions at the imaginary parameter $i\sqrt{p - 1}$.

## Main declarations

* `MeasureTheory.babenkoBecknerConst`, `MeasureTheory.babenkoBecknerConst_eq_becknerConst`,
  `MeasureTheory.becknerConst_eq_babenkoBecknerConst`, `MeasureTheory.babenkoBecknerConst_pos`,
  `MeasureTheory.babenkoBecknerConst_le_one`, `MeasureTheory.babenkoBecknerConst_lt_one`,
  `MeasureTheory.babenkoBecknerConst_eq_of_conjExponent`,
  `MeasureTheory.babenkoBecknerConst_mul_conjExponent`.
* `MeasureTheory.rademacherSum`, `MeasureTheory.charFun_map_rademacherSum`,
  `MeasureTheory.tendsto_probabilityMeasure_map_rademacherSum`,
  `MeasureTheory.integral_exp_mul_rademacherSum_le`,
  `MeasureTheory.integral_abs_rademacherSum_pow_le`.
* `MeasureTheory.elemSymWalsh`, `MeasureTheory.symWalsh`, `MeasureTheory.krawtchoukPoly`,
  `MeasureTheory.isWalshHomogeneous_symWalsh`, `MeasureTheory.symWalsh_eq_eval_krawtchoukPoly`,
  `MeasureTheory.tendstoUniformlyOn_eval_krawtchoukPoly`.
* `MeasureTheory.rpow_integral_hermite_gaussianReal_le`.

## References

* Iñaki Garrido, Filippo Persico, Denis Zelent, *A Note on the Norm of the Embedding of
  $\text{PW}^2$ into $\text{PW}^q$*, arXiv:2609.02541 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory

/-! ### 1. Sharp Babenko–Beckner Constant -/

section BabenkoBecknerConst

/-- The sharp Babenko–Beckner constant $A_p = \bigl(p^{1/p} / (p')^{1/p'}\bigr)^{1/2}$
for $p > 1$ ($p' = p / (p - 1)$), extended continuously to $1$ for $p \le 1$, unified with
`MeasureTheory.becknerConst (ENNReal.ofReal p)`. -/
@[expose] def babenkoBecknerConst (p : ℝ) : ℝ :=
  becknerConst (ENNReal.ofReal p)

/-- Bridge identifying `MeasureTheory.babenkoBecknerConst p` with
`MeasureTheory.becknerConst (ENNReal.ofReal p)`. -/
theorem babenkoBecknerConst_eq_becknerConst (p : ℝ) :
    babenkoBecknerConst p = becknerConst (ENNReal.ofReal p) := rfl

/-- Bridge identifying `MeasureTheory.becknerConst p` with
`MeasureTheory.babenkoBecknerConst p.toReal` for every `p : ℝ≥0∞`. -/
theorem becknerConst_eq_babenkoBecknerConst (p : ℝ≥0∞) :
    becknerConst p = babenkoBecknerConst p.toReal := by
  rw [babenkoBecknerConst_eq_becknerConst]
  rcases le_or_gt p 1 with hp1 | hp1
  · have hp_r : p.toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp1
    simp only [becknerConst_def, becknerRatio_def, hp1, true_or, ↓reduceIte,
      ENNReal.ofReal_le_one.mpr hp_r]
  · rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp only [becknerConst_top, ENNReal.toReal_top, ENNReal.ofReal_zero]
      simp only [becknerConst_def, becknerRatio_def, zero_le_one, true_or, ↓reduceIte,
        Real.sqrt_one]
    · rw [ENNReal.ofReal_toReal hp_top]

/-- Definitional unfolding of `MeasureTheory.babenkoBecknerConst`. -/
lemma babenkoBecknerConst_def (p : ℝ) : babenkoBecknerConst p =
    if 1 < p then Real.sqrt (p ^ (1 / p) / (p / (p - 1)) ^ (1 / (p / (p - 1)))) else 1 := by
  rw [babenkoBecknerConst_eq_becknerConst]
  split_ifs with hlt
  · have hp0 : 0 < p := zero_lt_one.trans hlt
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hlt
    have hconj : (ENNReal.ofReal p).conjExponent.toReal = p / (p - 1) := by
      have : Fact (1 ≤ ENNReal.ofReal p) := ⟨h1.le⟩
      have htop : (ENNReal.ofReal p).conjExponent ≠ ⊤ :=
        ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ _).mpr h1).ne
      have hq := (ENNReal.HolderConjugate.toReal_of_ne_top
        (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top htop)
      rw [ENNReal.toReal_ofReal hp0.le] at hq
      exact (Real.holderConjugate_iff_eq_conjExponent hlt).mp hq
    rw [becknerConst_def, becknerRatio_of_one_lt h1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, hconj]
  · have hle : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr (not_lt.mp hlt)
    simp only [becknerConst_def, becknerRatio_def, hle, true_or, ↓reduceIte, Real.sqrt_one]

@[simp, grind =] lemma babenkoBecknerConst_one : babenkoBecknerConst 1 = 1 := by
  rw [babenkoBecknerConst_eq_becknerConst, ENNReal.ofReal_one, becknerConst_one]

@[simp, grind =] lemma babenkoBecknerConst_two : babenkoBecknerConst 2 = 1 := by
  rw [babenkoBecknerConst_eq_becknerConst, ENNReal.ofReal_ofNat, becknerConst_two]

/-- Positivity of `babenkoBecknerConst p` for `1 ≤ p`. -/
theorem babenkoBecknerConst_pos {p : ℝ} (_hp : 1 ≤ p) : 0 < babenkoBecknerConst p := by
  rw [babenkoBecknerConst_eq_becknerConst]
  exact becknerConst_pos _

/-- Strict Babenko–Beckner bound `babenkoBecknerConst p < 1` for `1 < p < 2`. -/
theorem babenkoBecknerConst_lt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    babenkoBecknerConst p < 1 := by
  rw [babenkoBecknerConst_eq_becknerConst]
  refine becknerConst_lt_one ?_ ?_
  · simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp1)).mpr hp1
  · simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr hp2

/-- Non-strict Babenko–Beckner bound `babenkoBecknerConst p ≤ 1` for `1 ≤ p ≤ 2`. -/
theorem babenkoBecknerConst_le_one {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    babenkoBecknerConst p ≤ 1 := by
  rcases hp1.eq_or_lt with rfl | hp1'; · simp
  rcases hp2.eq_or_lt with rfl | hp2'; · simp
  exact (babenkoBecknerConst_lt_one hp1' hp2').le

/-- Conjugate-exponent formula for `babenkoBecknerConst`: when `1 < p` and `1 / p + 1 / p' = 1`,
`babenkoBecknerConst p = Real.sqrt (p ^ (1 / p) / p' ^ (1 / p'))`. -/
theorem babenkoBecknerConst_eq_of_conjExponent {p p' : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / p' = 1) :
    babenkoBecknerConst p = Real.sqrt (p ^ (1 / p) / p' ^ (1 / p')) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : 1 / p' = (p - 1) / p := by rw [eq_sub_of_add_eq' hpq]; field_simp [hp0.ne']
  rw [babenkoBecknerConst_def]
  simp only [hp, ↓reduceIte,
    (by simpa [one_div, inv_div] using congrArg Inv.inv h1 : p' = p / (p - 1))]

/-- Product identity for conjugate exponents: `babenkoBecknerConst p * babenkoBecknerConst p' = 1`
whenever `1 < p` and `1 / p + 1 / p' = 1`. -/
theorem babenkoBecknerConst_mul_conjExponent {p p' : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / p' = 1) :
    babenkoBecknerConst p * babenkoBecknerConst p' = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : 1 / p' = (p - 1) / p := by rw [eq_sub_of_add_eq' hpq]; field_simp [hp0.ne']
  have hp' : p' = p / (p - 1) := by simpa [one_div, inv_div] using congrArg Inv.inv h1
  rw [babenkoBecknerConst_eq_becknerConst, babenkoBecknerConst_eq_becknerConst]
  have h1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨h1e⟩
  have htop : (ENNReal.ofReal p).conjExponent ≠ ⊤ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ _).mpr hlt).ne
  have hr := ENNReal.HolderConjugate.toReal_of_ne_top
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top htop
  rw [ENNReal.toReal_ofReal hp0.le] at hr
  have hconj : (ENNReal.ofReal p).conjExponent = ENNReal.ofReal p' := by
    rw [← ENNReal.ofReal_toReal htop, (Real.holderConjugate_iff_eq_conjExponent hp).mp hr, hp']
  rw [← hconj]
  exact becknerConst_mul_conjExponent h1e

end BabenkoBecknerConst

/-! ### 2. De Moivre–Laplace Central Limit Theorem and Uniform Sub-Gaussian Moments -/

section DeMoivreLaplace

/-- Normalized Rademacher sum $S_n(\omega) := n^{-1/2} \sum_{k=0}^{n-1} \varepsilon_k(\omega)$ on
the Boolean hypercube $\mathrm{Fin}\, n \to \mathrm{Bool}$. -/
@[expose] def rademacherSum (n : ℕ) (ω : Fin n → Bool) : ℝ :=
  ((n : ℝ).sqrt)⁻¹ * ∑ k : Fin n, if ω k then (1 : ℝ) else -1

/-- Definitional unfolding of `MeasureTheory.rademacherSum`. -/
lemma rademacherSum_def (n : ℕ) (ω : Fin n → Bool) :
    rademacherSum n ω = ((n : ℝ).sqrt)⁻¹ * ∑ k : Fin n, if ω k then (1 : ℝ) else -1 := rfl

lemma measurable_rademacherSum (n : ℕ) : Measurable (rademacherSum n) := Measurable.of_discrete

private lemma sum_boolCube_prod_eq {F : Type*} [CommRing F] :
    ∀ (n : ℕ) (g : Bool → F), (∑ ω : Fin n → Bool, ∏ k : Fin n, g (ω k)) = (g false + g true) ^ n
  | 0, g => by rw [pow_zero, Fintype.sum_unique]; simp
  | n + 1, g => by
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun ω ↦ (ω 0, Fin.tail ω),
        fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl), Fin.cons_self_tail⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [show ∀ (b : Bool) (ω : Fin n → Bool),
        (∏ k : Fin (n + 1), g (e (b, ω) k)) = g b * ∏ k : Fin n, g (ω k) from
      fun b ω ↦ by simp [e, Fin.prod_univ_succ],
      ← Finset.mul_sum, ← Finset.sum_mul, sum_boolCube_prod_eq n g, pow_succ', Fintype.sum_bool,
      add_comm (g true) (g false)]

private lemma cubeExpect_prod_eq {n : ℕ} (g : Bool → ℝ) :
    BooleanFunction.cubeExpect (fun ω : Fin n → Bool ↦ ∏ k : Fin n, g (ω k)) =
      ((g false + g true) / 2) ^ n := by
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin,
    show (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) from by
      ext; simp [@Finset.mem_univ _ Pi.instFintype], sum_boolCube_prod_eq n g, div_pow]

private lemma cubeExpectC_prod_eq {n : ℕ} (g : Bool → ℂ) :
    BooleanFunction.cubeExpectC (fun ω : Fin n → Bool ↦ ∏ k : Fin n, g (ω k)) =
      ((g false + g true) / 2) ^ n := by
  rw [BooleanFunction.cubeExpectC_def, Fintype.card_fin,
    show (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) from by
      ext; simp [@Finset.mem_univ _ Pi.instFintype], sum_boolCube_prod_eq n g, div_pow]

/-- Exact characteristic function of `rademacherSum n` under
`BooleanFunction.uniformCubeMeasure (Fin n)`: `(cos (t / √n)) ^ n` for `n ≥ 1`. -/
theorem charFun_map_rademacherSum {n : ℕ} (_hn : 1 ≤ n) (t : ℝ) :
    charFun ((BooleanFunction.uniformCubeMeasure (Fin n)).map (rademacherSum n)) t =
      (Complex.ofReal (Real.cos (t / Real.sqrt n))) ^ n := by
  rw [charFun_apply_real, integral_map (measurable_rademacherSum n).aemeasurable (by fun_prop),
    BooleanFunction.integral_uniformCubeMeasure_eq_cubeExpectC]
  simp_rw [show ∀ ω : Fin n → Bool, Complex.exp ((t : ℂ) * (rademacherSum n ω : ℂ) * Complex.I) =
      ∏ k : Fin n, Complex.exp (((t / Real.sqrt n *
        if ω k then (1 : ℝ) else -1 : ℝ) : ℂ) * Complex.I) from fun ω ↦ by
    rw [(Complex.exp_sum Finset.univ _).symm, rademacherSum_def]
    congr 1; push_cast; simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]
  rw [cubeExpectC_prod_eq (fun b : Bool ↦ Complex.exp
    (((t / Real.sqrt n * if b then (1 : ℝ) else -1 : ℝ) : ℂ) * Complex.I))]
  congr 1; simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Complex.ofReal_neg,
    Complex.ofReal_div]
  rw [show (-(t / Real.sqrt n : ℂ)) * Complex.I = -((t / Real.sqrt n : ℂ) * Complex.I) by ring,
    add_comm, Complex.exp_mul_I, show -((t / Real.sqrt n : ℂ) * Complex.I) =
      (-(t / Real.sqrt n : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; push_cast; ring

/-- Pointwise convergence of the characteristic function of `rademacherSum n`
to `gaussianReal 0 1`. -/
theorem tendsto_charFun_map_rademacherSum (t : ℝ) :
    Tendsto (fun n : ℕ ↦
        charFun ((BooleanFunction.uniformCubeMeasure (Fin n)).map (rademacherSum n)) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  have hlim : Tendsto (fun n : ℕ ↦ (Real.cos (t / Real.sqrt n)) ^ n) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
    by_cases ht : t = 0
    · subst ht; simp
    · let g : ℕ → ℝ := fun n ↦ Real.cos (t / Real.sqrt n) - 1
      have hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 (-(t ^ 2 / 2))) := by
        have harg : Tendsto (fun n : ℕ ↦ t / (2 * Real.sqrt n)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
              (tendsto_const_nhds (x := t)).mul (tendsto_inv_atTop_zero.comp
                (Tendsto.const_mul_atTop zero_lt_two
                  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))), by
            filter_upwards [eventually_ge_atTop 1] with n hn
            exact div_ne_zero ht
              (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')⟩
        have hsin : Tendsto (fun n : ℕ ↦ Real.sin (t / (2 * Real.sqrt n)) /
            (t / (2 * Real.sqrt n))) atTop (𝓝 1) := by
          simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using
            (Real.hasDerivAt_sin 0).tendsto_slope_zero.comp harg
        have hsq := (hsin.pow 2).const_mul (-(t ^ 2 / 2))
        rw [one_pow, mul_one] at hsq
        refine hsq.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hcos : Real.cos (t / Real.sqrt n) - 1 = -2 * Real.sin (t / (2 * Real.sqrt n)) ^ 2 := by
          have hs := Real.sin_sq_eq_half_sub (t / (2 * Real.sqrt n))
          rw [show 2 * (t / (2 * Real.sqrt n)) = t / Real.sqrt n by ring] at hs; linarith
        dsimp only [g]; rw [hcos, div_pow, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), ht]; ring
      simpa only [g, add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto hg
  have hc := (Complex.continuous_ofReal.tendsto (Real.exp (-(t ^ 2 / 2)))).comp hlim
  rw [Complex.ofReal_exp, show ((-(t ^ 2 / 2) : ℝ) : ℂ) = -((t : ℂ) ^ 2 / 2) by
    push_cast; ring] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, Complex.ofReal_pow, charFun_map_rademacherSum hn t]

/-- **De Moivre–Laplace weak convergence**: the law of `rademacherSum n` under
`BooleanFunction.uniformCubeMeasure (Fin n)` converges weakly to `gaussianReal 0 1`. -/
theorem tendsto_probabilityMeasure_map_rademacherSum :
    Tendsto (fun n : ℕ ↦
        ((BooleanFunction.uniformCubeMeasure (Fin n)).map (rademacherSum n)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun tendsto_charFun_map_rademacherSum

/-- Uniform sub-Gaussian moment-generating bound $\mathbb{E}_{\omega}[\exp(t S_n(\omega))] \le
\exp(t^2 / 2)$. -/
theorem integral_exp_mul_rademacherSum_le (n : ℕ) (t : ℝ) :
    ∫ ω : Fin n → Bool, Real.exp (t * rademacherSum n ω)
        ∂BooleanFunction.uniformCubeMeasure (Fin n) ≤ Real.exp (t ^ 2 / 2) := by
  rw [BooleanFunction.integral_uniformCubeMeasure_eq_cubeExpect]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rademacherSum_def, Real.one_le_exp (by positivity : 0 ≤ t ^ 2 / 2)]
  simp_rw [show ∀ ω : Fin n → Bool, Real.exp (t * rademacherSum n ω) =
      ∏ k : Fin n, Real.exp (t / Real.sqrt n * if ω k then (1 : ℝ) else -1) from fun ω ↦ by
    rw [(Real.exp_sum Finset.univ _).symm, rademacherSum_def]; congr 1; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, div_eq_mul_inv]]
  rw [cubeExpect_prod_eq (fun b : Bool ↦ Real.exp (t / Real.sqrt n * if b then (1 : ℝ) else -1))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (Real.exp (t / Real.sqrt n * -1) + Real.exp (t / Real.sqrt n * 1)) / 2 =
      Real.cosh (t / Real.sqrt n) by rw [Real.cosh_eq, mul_one, mul_neg_one, add_comm]]
  exact (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n).trans_eq (by
    rw [← Real.exp_natCast_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 1; field_simp [Nat.cast_ne_zero.mpr hn.ne'])

/-- Uniform $K$-th absolute moment bound $\mathbb{E}_{\omega}[|S_n(\omega)|^K] \le 2 K! e^{1/2}$. -/
theorem integral_abs_rademacherSum_pow_le (n K : ℕ) :
    ∫ ω : Fin n → Bool, |rademacherSum n ω| ^ K ∂BooleanFunction.uniformCubeMeasure (Fin n) ≤
      2 * (K.factorial : ℝ) * Real.exp (1 / 2) := by
  have hpt : ∀ ω : Fin n → Bool, |rademacherSum n ω| ^ K ≤ (K.factorial : ℝ) *
      (Real.exp (1 * rademacherSum n ω) + Real.exp ((-1) * rademacherSum n ω)) := fun ω ↦ by
    have hfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr K.factorial_pos
    refine ((div_le_iff₀' hfac).mp
      (Real.pow_div_factorial_le_exp |rademacherSum n ω| (abs_nonneg _) K)).trans
      (mul_le_mul_of_nonneg_left ?_ hfac.le)
    rcases le_total 0 (rademacherSum n ω) with h0 | h0
    · rw [abs_of_nonneg h0, one_mul]; linarith [Real.exp_pos ((-1) * rademacherSum n ω)]
    · rw [abs_of_nonpos h0, neg_one_mul]; linarith [Real.exp_pos (1 * rademacherSum n ω)]
  calc ∫ ω : Fin n → Bool, |rademacherSum n ω| ^ K ∂BooleanFunction.uniformCubeMeasure (Fin n)
      ≤ ∫ ω : Fin n → Bool, (K.factorial : ℝ) *
          (Real.exp (1 * rademacherSum n ω) + Real.exp ((-1) * rademacherSum n ω))
          ∂BooleanFunction.uniformCubeMeasure (Fin n) :=
        integral_mono Integrable.of_finite
          ((Integrable.of_finite.add Integrable.of_finite).const_mul _) hpt
    _ ≤ (K.factorial : ℝ) * (Real.exp (1 ^ 2 / 2) + Real.exp ((-1) ^ 2 / 2)) := by
        rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
        gcongr
        exacts [integral_exp_mul_rademacherSum_le n 1, integral_exp_mul_rademacherSum_le n (-1)]
    _ = 2 * (K.factorial : ℝ) * Real.exp (1 / 2) := by norm_num; ring

end DeMoivreLaplace

/-! ### 3. Symmetric Walsh Polynomials and Krawtchouk Recurrence -/

section SymmetricWalshAndKrawtchouk

/-- Degree-$m$ elementary symmetric Walsh polynomial on $\mathrm{Fin}\, n \to \mathrm{Bool}$. -/
@[expose] def elemSymWalsh (n m : ℕ) (ω : Fin n → Bool) : ℝ :=
  ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
    ∏ k ∈ s, if ω k then (1 : ℝ) else -1

/-- Definitional unfolding of `MeasureTheory.elemSymWalsh`. -/
lemma elemSymWalsh_def (n m : ℕ) (ω : Fin n → Bool) : elemSymWalsh n m ω =
    ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      ∏ k ∈ s, if ω k then (1 : ℝ) else -1 := rfl

@[simp, grind =] lemma elemSymWalsh_zero (n : ℕ) (ω : Fin n → Bool) : elemSymWalsh n 0 ω = 1 := by
  simp [elemSymWalsh_def]

@[simp, grind =] lemma elemSymWalsh_one (n : ℕ) (ω : Fin n → Bool) :
    elemSymWalsh n 1 ω = ∑ k : Fin n, if ω k then (1 : ℝ) else -1 := by
  rw [elemSymWalsh_def, Finset.powersetCard_one, Finset.sum_map]; simp

private lemma elemSymWalsh_of_lt {n m : ℕ} (hnm : n < m) (ω : Fin n → Bool) :
    elemSymWalsh n m ω = 0 := by
  rw [elemSymWalsh_def, Finset.powersetCard_eq_empty.mpr (by simpa using hnm), Finset.sum_empty]

/-- Normalized degree-$m$ elementary symmetric Walsh polynomial
$w_m^n(\omega) := n^{-m/2} m!\, e_m^n(\omega)$. -/
@[expose] def symWalsh (n m : ℕ) (ω : Fin n → Bool) : ℝ :=
  (n : ℝ) ^ (-(m : ℝ) / 2) * (m.factorial : ℝ) * elemSymWalsh n m ω

/-- Definitional unfolding of `MeasureTheory.symWalsh`. -/
lemma symWalsh_def (n m : ℕ) (ω : Fin n → Bool) :
    symWalsh n m ω = (n : ℝ) ^ (-(m : ℝ) / 2) * (m.factorial : ℝ) * elemSymWalsh n m ω := rfl

@[simp, grind =] lemma symWalsh_zero (n : ℕ) (ω : Fin n → Bool) : symWalsh n 0 ω = 1 := by
  simp [symWalsh_def]

private lemma symWalsh_eq_inv_sqrt_pow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (ω : Fin n → Bool) :
    symWalsh n m ω = ((Real.sqrt n)⁻¹) ^ m * (m.factorial : ℝ) * elemSymWalsh n m ω := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [symWalsh_def, Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le,
    ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) m, ← Real.rpow_mul hn0.le]; congr 3; ring

/-- `symWalsh n m`, viewed in `ℂ`, is a homogeneous degree-$m$ Walsh polynomial. -/
theorem isWalshHomogeneous_symWalsh (n m : ℕ) :
    BooleanFunction.IsWalshHomogeneous m (fun ω ↦ (symWalsh n m ω : ℂ)) := by
  rw [BooleanFunction.isWalshHomogeneous_iff_exists_sum_powersetCard]
  refine ⟨fun _ ↦
    (((n : ℝ) ^ (-(m : ℝ) / 2) * (m.factorial : ℝ) * (-1 : ℝ) ^ m : ℝ) : ℂ), fun ω ↦ ?_⟩
  rw [symWalsh_def, elemSymWalsh_def]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsign : ∀ k ∈ s, ((if ω k then (1 : ℝ) else -1 : ℝ) : ℂ) =
      (-1 : ℂ) * (CommunicationComplexity.boolSign (ω k) : ℂ) := fun k _ ↦ by
    cases ω k <;>
      simp [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]
  rw [Finset.prod_congr rfl hsign, Finset.prod_mul_distrib, Finset.prod_const,
    (Finset.mem_powersetCard.mp hs).2, BooleanFunction.walshChar_def, Complex.ofReal_prod]
  ring

private lemma complexNoiseOp_symWalsh (n m : ℕ) (z : ℂ) :
    BooleanFunction.complexNoiseOp z (fun ω ↦ (symWalsh n m ω : ℂ)) =
      z ^ m • fun ω ↦ (symWalsh n m ω : ℂ) :=
  (isWalshHomogeneous_symWalsh n m).complexNoiseOp_eq z

/-- Exact three-term multiplication recurrence for `elemSymWalsh`:
$\bigl(\sum_k \varepsilon_k\bigr) e_m^n = (m + 1) e_{m+1}^n + (n - (m - 1)) e_{m-1}^n$. -/
lemma elemSymWalsh_mul_sum {n m : ℕ} (hm : 1 ≤ m) (ω : Fin n → Bool) :
    (∑ k : Fin n, if ω k then (1 : ℝ) else -1) * elemSymWalsh n m ω =
      ((m + 1 : ℕ) : ℝ) * elemSymWalsh n (m + 1) ω +
        ((n - (m - 1) : ℕ) : ℝ) * elemSymWalsh n (m - 1) ω := by
  let ε : Fin n → ℝ := fun k ↦ if ω k then (1 : ℝ) else -1
  have hε_sq : ∀ k : Fin n, ε k * ε k = 1 := fun k ↦ by dsimp only [ε]; cases ω k <;> norm_num
  let P := (Finset.univ : Finset (Fin n)).powersetCard m
  let S_prod := (Finset.univ : Finset (Fin n)) ×ˢ P
  change (∑ k : Fin n, ε k) * (∑ s ∈ P, ∏ j ∈ s, ε j) = _
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not S_prod (fun p ↦ p.1 ∈ p.2)]
  have h_notMem : (∑ p ∈ S_prod.filter (fun p ↦ p.1 ∉ p.2), ε p.1 * ∏ j ∈ p.2, ε j) =
      ((m + 1 : ℕ) : ℝ) * elemSymWalsh n (m + 1) ω := by
    let T := ((Finset.univ : Finset (Fin n)).powersetCard (m + 1)).sigma fun t ↦ t
    have hbij : (∑ p ∈ S_prod.filter (fun p ↦ p.1 ∉ p.2), ε p.1 * ∏ j ∈ p.2, ε j) =
        ∑ q ∈ T, ∏ j ∈ q.1, ε j := by
      refine Finset.sum_bij (fun p _ ↦ ⟨insert p.1 p.2, p.1⟩) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
          true_and, S_prod, P, Finset.mem_sigma, Finset.subset_univ, T] at hp ⊢
        exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self p.1 p.2⟩
      · simp only [Finset.mem_filter, S_prod] at hp₁ hp₂
        have hk : p₁.1 = p₂.1 := congrArg Sigma.snd heq
        have h_er := congrArg (fun s : Finset (Fin n) ↦ s.erase p₁.1) (congrArg Sigma.fst heq)
        rw [Finset.erase_insert hp₁.2, hk, Finset.erase_insert hp₂.2] at h_er
        exact Prod.ext hk h_er
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and, T] at hq
        refine ⟨(q.2, q.1.erase q.2), ?_, Sigma.ext (Finset.insert_erase hq.2) (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, S_prod, P]
        exact ⟨by rw [Finset.card_erase_of_mem hq.2, hq.1]; omega, Finset.notMem_erase q.2 q.1⟩
      · simp only [Finset.mem_filter] at hp; rw [Finset.prod_insert hp.2]
    rw [hbij, (Finset.sum_sigma' _ (fun t ↦ t) (fun t _ ↦ ∏ j ∈ t, ε j)).symm,
      elemSymWalsh_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp ht).2]
  have h_mem : (∑ p ∈ S_prod.filter (fun p ↦ p.1 ∈ p.2), ε p.1 * ∏ j ∈ p.2, ε j) =
      ((n - (m - 1) : ℕ) : ℝ) * elemSymWalsh n (m - 1) ω := by
    let R := ((Finset.univ : Finset (Fin n)).powersetCard (m - 1)).sigma fun r ↦ Finset.univ \ r
    have hbij : (∑ p ∈ S_prod.filter (fun p ↦ p.1 ∈ p.2), ε p.1 * ∏ j ∈ p.2, ε j) =
        ∑ q ∈ R, ∏ j ∈ q.1, ε j := by
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2.erase p.1, p.1⟩) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, S_prod, P, Finset.mem_sigma, Finset.mem_sdiff, R] at hp ⊢
        exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1], Finset.notMem_erase p.1 p.2⟩
      · simp only [Finset.mem_filter, S_prod] at hp₁ hp₂
        have hk : p₁.1 = p₂.1 := congrArg Sigma.snd heq
        have h_ins := congrArg (insert p₁.1) (congrArg Sigma.fst heq)
        rw [Finset.insert_erase hp₁.2, hk, Finset.insert_erase hp₂.2] at h_ins
        exact Prod.ext hk h_ins
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_sdiff,
          Finset.mem_univ, true_and, R] at hq
        refine ⟨(q.2, insert q.2 q.1), ?_, Sigma.ext (Finset.erase_insert hq.2) (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, S_prod, P]
        exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1]; omega,
          Finset.mem_insert_self q.2 q.1⟩
      · simp only [Finset.mem_filter] at hp
        rw [← Finset.mul_prod_erase p.2 (fun j ↦ ε j) hp.2, ← mul_assoc, hε_sq p.1, one_mul]
    rw [hbij, (Finset.sum_sigma' _ (fun r ↦ Finset.univ \ r) (fun r _ ↦ ∏ j ∈ r, ε j)).symm,
      elemSymWalsh_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, (Finset.mem_powersetCard.mp hr).2]
  rw [h_mem, h_notMem, add_comm]

/-- Krawtchouk polynomials `krawtchoukPoly n m ∈ ℝ[X]` matching `symWalsh n m`
on `rademacherSum n`. -/
@[expose] def krawtchoukPoly (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * krawtchoukPoly n (m + 1) -
      Polynomial.C (((m : ℝ) + 1) * (1 - (m : ℝ) / n)) * krawtchoukPoly n m

/-- Definitional unfolding of `MeasureTheory.krawtchoukPoly` at `0`. -/
@[simp, grind =] lemma krawtchoukPoly_zero (n : ℕ) : krawtchoukPoly n 0 = 1 := rfl

/-- Definitional unfolding of `MeasureTheory.krawtchoukPoly` at `1`. -/
@[simp, grind =] lemma krawtchoukPoly_one (n : ℕ) : krawtchoukPoly n 1 = Polynomial.X := rfl

/-- Three-term recurrence for `MeasureTheory.krawtchoukPoly`. -/
@[simp, grind =] lemma krawtchoukPoly_add_two (n m : ℕ) :
    krawtchoukPoly n (m + 2) = Polynomial.X * krawtchoukPoly n (m + 1) -
      Polynomial.C (((m : ℝ) + 1) * (1 - (m : ℝ) / n)) * krawtchoukPoly n m := rfl

/-- Exact polynomial representation of `symWalsh n m`: for every `n ≥ 1` and `m : ℕ`,
`symWalsh n m ω = (krawtchoukPoly n m).eval (rademacherSum n ω)`. -/
theorem symWalsh_eq_eval_krawtchoukPoly {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (ω : Fin n → Bool) :
    symWalsh n m ω = (krawtchoukPoly n m).eval (rademacherSum n ω) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [symWalsh_def]
    | 1 =>
      rw [symWalsh_eq_inv_sqrt_pow hn 1, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
        elemSymWalsh_one, krawtchoukPoly_one, Polynomial.eval_X, rademacherSum_def]
    | m + 2 =>
      rw [krawtchoukPoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, ← ih (m + 1) (by omega), ← ih m (by omega)]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrec' : ((m + 1 + 1 : ℕ) : ℝ) * elemSymWalsh n (m + 1 + 1) ω =
          (∑ k : Fin n, if ω k then (1 : ℝ) else -1) * elemSymWalsh n (m + 1) ω -
            ((n - m : ℕ) : ℝ) * elemSymWalsh n m ω := by
        simpa only [Nat.add_sub_cancel] using
          eq_sub_of_add_eq (elemSymWalsh_mul_sum (n := n) (m := m + 1) (by omega) ω).symm
      rw [symWalsh_eq_inv_sqrt_pow hn (m + 2), symWalsh_eq_inv_sqrt_pow hn (m + 1),
        symWalsh_eq_inv_sqrt_pow hn m, Nat.factorial_succ (m + 1), Nat.cast_mul,
        mul_assoc (((Real.sqrt n)⁻¹) ^ (m + 2)),
        show ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) * elemSymWalsh n (m + 2) ω =
          ((m + 1).factorial : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) * elemSymWalsh n (m + 1 + 1) ω) by
          push_cast; ring, hrec', rademacherSum_def]
      have htail : ((n - m : ℕ) : ℝ) / n * elemSymWalsh n m ω =
          (1 - (m : ℝ) / n) * elemSymWalsh n m ω := by
        rcases le_or_gt m n with hmn | hnm
        · rw [Nat.cast_sub hmn]; field_simp [hn0]
        · rw [elemSymWalsh_of_lt hnm, mul_zero, mul_zero]
      have hinv2 : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ((Real.sqrt n)⁻¹) ^ (m + 2) * (((m + 1).factorial : ℝ) *
              ((∑ k : Fin n, if ω k then (1 : ℝ) else -1) * elemSymWalsh n (m + 1) ω -
                ((n - m : ℕ) : ℝ) * elemSymWalsh n m ω))
          = ((Real.sqrt n)⁻¹ * ∑ k : Fin n, if ω k then (1 : ℝ) else -1) *
              (((Real.sqrt n)⁻¹) ^ (m + 1) * ((m + 1).factorial : ℝ) * elemSymWalsh n (m + 1) ω) -
            ((m : ℝ) + 1) * (((n - m : ℕ) : ℝ) / n * elemSymWalsh n m ω) *
              (((Real.sqrt n)⁻¹) ^ m * (m.factorial : ℝ)) := by
            rw [Nat.factorial_succ m, Nat.cast_mul, pow_succ', pow_succ']; push_cast
            linear_combination -((m : ℝ) + 1) * (m.factorial : ℝ) * ((Real.sqrt n)⁻¹) ^ m *
              (((n - m : ℕ) : ℝ) * elemSymWalsh n m ω) * hinv2
        _ = _ := by rw [htail]; ring

private lemma exists_abs_eval_krawtchoukPoly_le (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
      |(krawtchoukPoly n m).eval x| ≤ A * (1 + |x|) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact ⟨1, zero_le_one, fun _ _ _ ↦ by simp⟩
    | 1 => exact ⟨1, zero_le_one, fun _ _ _ ↦ by simp⟩
    | m + 2 =>
      obtain ⟨A₁, _, h1⟩ := ih (m + 1) (by omega)
      obtain ⟨A₀, _, h0⟩ := ih m (by omega)
      refine ⟨A₁ + ((m : ℝ) + 1) * (1 + (m : ℝ)) * A₀, by positivity, fun n hn x ↦ ?_⟩
      have hcoeff : |1 - (m : ℝ) / n| ≤ 1 + (m : ℝ) := (abs_sub _ _).trans (by
        rw [abs_one, abs_div, abs_of_nonneg (Nat.cast_nonneg m),
          abs_of_pos (by positivity : (0 : ℝ) < n)]
        linarith [div_le_self (Nat.cast_nonneg m) ((Nat.one_le_cast (α := ℝ)).mpr hn)])
      have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      rw [krawtchoukPoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      have htri := abs_sub (x * (krawtchoukPoly n (m + 1)).eval x)
        (((m : ℝ) + 1) * (1 - (m : ℝ) / n) * (krawtchoukPoly n m).eval x)
      simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)] at htri
      have h1' : |x| * |(krawtchoukPoly n (m + 1)).eval x| ≤ A₁ * (1 + |x|) ^ (m + 2) :=
        (mul_le_mul (by linarith : |x| ≤ 1 + |x|) (h1 n hn x) (abs_nonneg _)
          (by positivity)).trans_eq (by rw [pow_succ']; ring)
      have h2' : ((m : ℝ) + 1) * |1 - (m : ℝ) / n| * |(krawtchoukPoly n m).eval x| ≤
          ((m : ℝ) + 1) * (1 + (m : ℝ)) * A₀ * (1 + |x|) ^ (m + 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity)) (h0 n hn x)
          (abs_nonneg _) (by positivity)).trans (by
            rw [mul_assoc (((m : ℝ) + 1) * (1 + (m : ℝ))) A₀]; gcongr; omega)
      linarith

private lemma exists_abs_eval_krawtchoukPoly_sub_hermite_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Set.Icc (-R) R,
      |(krawtchoukPoly n m).eval x - (TauCeti.hermiteℝ m).eval x| ≤ C / n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [TauCeti.eval_hermiteℝ]⟩
    | 1 => exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [TauCeti.eval_hermiteℝ]⟩
    | m + 2 =>
      obtain ⟨C₁, _, h1⟩ := ih (m + 1) (by omega)
      obtain ⟨C₀, _, h0⟩ := ih m (by omega)
      obtain ⟨A₀, hA₀, hbound⟩ := exists_abs_eval_krawtchoukPoly_le m
      let B₀ : ℝ := A₀ * (1 + R) ^ m
      refine ⟨R * C₁ + ((m : ℝ) + 1) * (C₀ + (m : ℝ) * B₀), by positivity, fun n hn x hx ↦ ?_⟩
      have hx_abs : |x| ≤ R := abs_le.mpr hx
      have hk_bound : |(krawtchoukPoly n m).eval x| ≤ B₀ :=
        (hbound n hn x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) m) hA₀)
      have hh2 : (TauCeti.hermiteℝ (m + 2)).eval x =
          x * (TauCeti.hermiteℝ (m + 1)).eval x - ((m : ℝ) + 1) * (TauCeti.hermiteℝ m).eval x := by
        simp only [TauCeti.eval_hermiteℝ, Polynomial.aeval_hermite_add_two]
      rw [krawtchoukPoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, hh2, show x * (krawtchoukPoly n (m + 1)).eval x -
          ((m : ℝ) + 1) * (1 - (m : ℝ) / n) * (krawtchoukPoly n m).eval x -
          (x * (TauCeti.hermiteℝ (m + 1)).eval x - ((m : ℝ) + 1) * (TauCeti.hermiteℝ m).eval x) =
        x * ((krawtchoukPoly n (m + 1)).eval x - (TauCeti.hermiteℝ (m + 1)).eval x) -
          ((m : ℝ) + 1) * ((krawtchoukPoly n m).eval x - (TauCeti.hermiteℝ m).eval x) +
          ((m : ℝ) + 1) * ((m : ℝ) / n) * (krawtchoukPoly n m).eval x by ring]
      have htri : |x * ((krawtchoukPoly n (m + 1)).eval x - (TauCeti.hermiteℝ (m + 1)).eval x) -
            ((m : ℝ) + 1) * ((krawtchoukPoly n m).eval x - (TauCeti.hermiteℝ m).eval x) +
            ((m : ℝ) + 1) * ((m : ℝ) / n) * (krawtchoukPoly n m).eval x| ≤
          |x| * |(krawtchoukPoly n (m + 1)).eval x - (TauCeti.hermiteℝ (m + 1)).eval x| +
            ((m : ℝ) + 1) * |(krawtchoukPoly n m).eval x - (TauCeti.hermiteℝ m).eval x| +
            ((m : ℝ) + 1) * ((m : ℝ) / n) * |(krawtchoukPoly n m).eval x| := by
        refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl) |>.trans_eq ?_
        simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
          abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / n)]
      have ht1 := mul_le_mul hx_abs (h1 n hn x hx) (abs_nonneg _) hR
      have ht2 := mul_le_mul_of_nonneg_left (h0 n hn x hx) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      have ht3 := mul_le_mul_of_nonneg_left hk_bound
        (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) / n))
      calc _ ≤ R * (C₁ / n) + ((m : ℝ) + 1) * (C₀ / n) +
              ((m : ℝ) + 1) * ((m : ℝ) / n) * B₀ := by linarith [htri, ht1, ht2, ht3]
        _ = (R * C₁ + ((m : ℝ) + 1) * (C₀ + (m : ℝ) * B₀)) / n := by ring

/-- Uniform convergence of `krawtchoukPoly n m` to `TauCeti.hermiteℝ m` on every compact
interval `[-R, R]`. -/
theorem tendstoUniformlyOn_eval_krawtchoukPoly (m : ℕ) (R : ℝ) :
    TendstoUniformlyOn (fun n x ↦ (krawtchoukPoly n m).eval x)
      (fun x ↦ (TauCeti.hermiteℝ m).eval x) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  rcases lt_or_ge R 0 with hR | hR
  · exact Eventually.of_forall fun _ _ hx ↦ False.elim (by linarith [hx.1, hx.2])
  obtain ⟨C, _, hbound⟩ := exists_abs_eval_krawtchoukPoly_sub_hermite_le m hR
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0)).eventually (gt_mem_nhds hε)] with n hn hCn x hx
  rw [Real.dist_eq, abs_sub_comm]; exact (hbound n hn x hx).trans_lt hCn

end SymmetricWalshAndKrawtchouk

/-! ### 4. Gaussian Hermite Dual Inequality via Central Limit Passage -/

section GaussianHermiteDual

private lemma tendsto_integral_rademacherSum
    (F : ℕ → ℝ → ℝ) (F_lim : ℝ → ℝ) (hF_lim_cont : Continuous F_lim)
    (hF_unif : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn F F_lim atTop (Set.Icc (-R) R))
    (hF_bound : ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧
      (∀ n, 1 ≤ n → ∀ x : ℝ, |F n x| ≤ A * (1 + |x|) ^ K) ∧
      (∀ x : ℝ, |F_lim x| ≤ A * (1 + |x|) ^ K)) :
    Tendsto (fun n : ℕ ↦ ∫ ω : Fin n → Bool, F n (rademacherSum n ω)
        ∂BooleanFunction.uniformCubeMeasure (Fin n))
      atTop (𝓝 (∫ x : ℝ, F_lim x ∂gaussianReal 0 1)) := by
  obtain ⟨A, K, hA, hFn_bd, hFl_bd⟩ := hF_bound
  let M_rad : ℝ := 2 * ((K + 1).factorial : ℝ) * Real.exp (1 / 2)
  have hint_pow_gauss : Integrable (fun x : ℝ ↦ |x| ^ (K + 1)) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, norm_pow] using
      (TauCeti.integrable_pow_gaussianReal 0 1 (K + 1)).norm
  let M_gauss : ℝ := ∫ x : ℝ, |x| ^ (K + 1) ∂gaussianReal 0 1
  have hM_rad_nn : 0 ≤ M_rad := by positivity
  have hM_gauss_nn : 0 ≤ M_gauss := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) _
  have hint_Fl : Integrable F_lim (gaussianReal 0 1) := by
    have hpow : ∀ j : ℕ, Integrable (fun x : ℝ ↦ |x| ^ j) (gaussianReal 0 1) := fun j ↦ by
      simpa only [Real.norm_eq_abs, norm_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 j).norm
    have hdom : Integrable (fun x : ℝ ↦ A * (1 + |x|) ^ K) (gaussianReal 0 1) := by
      rw [show (fun x : ℝ ↦ A * (1 + |x|) ^ K) = fun x ↦
          A * ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * |x| ^ j from funext fun x ↦ by
        rw [add_comm 1 |x|, add_pow]; simp only [one_pow, mul_one]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      exact (integrable_finsetSum _ fun j _ ↦ (hpow j).const_mul _).const_mul A
    exact hdom.mono' hF_lim_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hFl_bd x)
  rw [Metric.tendsto_atTop]; intro ε hε
  let M_tot : ℝ := A * 2 ^ K * (M_rad + M_gauss + 1)
  let R : ℝ := max 2 (1 + 4 * M_tot / ε)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRm1_pos : 0 < R - 1 := by linarith
  have htail_div : M_tot / (R - 1) ≤ ε / 4 := by
    rw [div_le_iff₀ hRm1_pos]
    have h1 := mul_le_mul_of_nonneg_left (show 4 * M_tot / ε ≤ R - 1 by
      linarith [le_max_right 2 (1 + 4 * M_tot / ε)]) (by positivity : 0 ≤ ε / 4)
    rw [show ε / 4 * (4 * M_tot / ε) = M_tot by field_simp [hε.ne']] at h1; linarith
  have htail_ctrl : ∀ M : ℝ, 0 ≤ M → M < M_rad + M_gauss + 1 →
      A * 2 ^ K / (R - 1) * M < ε / 4 := fun M _ hlt ↦ by
    rcases eq_or_lt_of_le hA with rfl | hApos
    · simpa using by positivity
    · have h1 : A * 2 ^ K / (R - 1) * M < M_tot / (R - 1) := by
        dsimp only [M_tot]; rw [div_mul_eq_mul_div]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (by positivity)) hRm1_pos
      exact h1.trans_le htail_div
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (R - |x|))
  have hχ_01 : ∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ x : ℝ, |x| ≤ R - 1 → χ x = 1 := fun x hx ↦ by
    dsimp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_zero : ∀ x : ℝ, R ≤ |x| → χ x = 0 := fun x hx ↦ by
    dsimp only [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hbcf_bd : ∀ x : ℝ, |χ x * F_lim x| ≤ A * (1 + R) ^ K := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (hχ_01 x).1]
    rcases le_total |x| R with hx | hx
    · exact (mul_le_mul (hχ_01 x).2 (hFl_bd x) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; gcongr)
    · rw [hχ_zero x hx, zero_mul]; positivity
  let bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ χ x * F_lim x, (by fun_prop : Continuous χ).mul hF_lim_cont⟩
    (2 * (A * (1 + R) ^ K)) fun x y ↦ (dist_le_norm_add_norm _ _).trans (by
      change |χ x * F_lim x| + |χ y * F_lim y| ≤ 2 * (A * (1 + R) ^ K)
      linarith [hbcf_bd x, hbcf_bd y])
  obtain ⟨N_w, hNw⟩ := Metric.tendsto_atTop.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
      tendsto_probabilityMeasure_map_rademacherSum bcf) (ε / 4) (by positivity)
  obtain ⟨N_u, hNu⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (hF_unif R (by linarith))) (ε / 4) (by positivity))
  refine ⟨max 1 (max N_w N_u), fun n hn ↦ ?_⟩
  let μ_n := BooleanFunction.uniformCubeMeasure (Fin n)
  have htail_pt : ∀ (G : ℝ → ℝ), (∀ x, |G x| ≤ A * (1 + |x|) ^ K) → ∀ x : ℝ,
      |(1 - χ x) * G x| ≤ A * 2 ^ K / (R - 1) * |x| ^ (K + 1) := fun G hG x ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_01 x).2)]
    rcases lt_or_ge |x| (R - 1) with hx | hx
    · rw [hχ_one x hx.le, sub_self, zero_mul]; positivity
    · have hpow : (1 + |x|) ^ K ≤ 2 ^ K * |x| ^ K :=
        (pow_le_pow_left₀ (by positivity) (by linarith) K).trans_eq (mul_pow _ _ _)
      have hdiv : |x| ^ K ≤ |x| ^ (K + 1) / (R - 1) := by
        rw [le_div_iff₀ hRm1_pos, pow_succ]
        exact mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg x) K)
      calc (1 - χ x) * |G x| ≤ 1 * (A * (1 + |x|) ^ K) :=
            mul_le_mul (by linarith [(hχ_01 x).1]) (hG x) (abs_nonneg _) zero_le_one
        _ ≤ A * (2 ^ K * (|x| ^ (K + 1) / (R - 1))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (hpow.trans (by gcongr)) hA
        _ = A * 2 ^ K / (R - 1) * |x| ^ (K + 1) := by ring
  have hp1 : |∫ ω, (1 - χ (rademacherSum n ω)) * F n (rademacherSum n ω) ∂μ_n| < ε / 4 :=
    (abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite
      (Integrable.of_finite.const_mul _) (fun ω ↦ htail_pt (F n)
        (hFn_bd n ((le_max_left _ _).trans hn)) (rademacherSum n ω)))).trans_lt (by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (integral_abs_rademacherSum_pow_le n (K + 1))
          (by positivity)).trans_lt (htail_ctrl M_rad hM_rad_nn (by linarith)))
  have hp2 : |∫ ω, χ (rademacherSum n ω) *
      (F n (rademacherSum n ω) - F_lim (rademacherSum n ω)) ∂μ_n| ≤ ε / 4 :=
    (abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite (integrable_const _)
      fun ω ↦ by
        rw [abs_mul, abs_of_nonneg (hχ_01 _).1]
        rcases le_total |rademacherSum n ω| R with hx | hx
        · have hlt := hNu n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
            (rademacherSum n ω) (abs_le.mp hx)
          rw [Real.dist_eq, abs_sub_comm] at hlt
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_01 _).2).trans hlt.le
        · rw [hχ_zero _ hx, zero_mul]; positivity)).trans_eq (by simp [μ_n])
  have hp3 : |∫ ω, χ (rademacherSum n ω) * F_lim (rademacherSum n ω) ∂μ_n -
      ∫ x, χ x * F_lim x ∂gaussianReal 0 1| < ε / 4 := by
    have hw := hNw n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, Measure.coe_toProbabilityMeasure] at hw
    change |∫ ω, bcf ω ∂(μ_n.map (rademacherSum n)) -
        ∫ x, χ x * F_lim x ∂gaussianReal 0 1| < ε / 4 at hw
    rwa [integral_map (measurable_rademacherSum n).aemeasurable
      bcf.continuous.aestronglyMeasurable] at hw
  have h1mχ_int : Integrable (fun x : ℝ ↦ (1 - χ x) * F_lim x) (gaussianReal 0 1) :=
    hint_Fl.bdd_mul (c := 1)
      (continuous_const.sub (by fun_prop : Continuous χ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ_01 x).2)]; linarith [(hχ_01 x).1])
  have hχ_int : Integrable (fun x : ℝ ↦ χ x * F_lim x) (gaussianReal 0 1) :=
    hint_Fl.bdd_mul (c := 1) (by fun_prop : Continuous χ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2)
  have hp4 : |∫ x, (1 - χ x) * F_lim x ∂gaussianReal 0 1| < ε / 4 :=
    (abs_integral_le_integral_abs.trans (integral_mono h1mχ_int.abs (hint_pow_gauss.const_mul _)
      (fun x ↦ htail_pt F_lim hFl_bd x))).trans_lt (by
        rw [integral_const_mul]; exact htail_ctrl M_gauss hM_gauss_nn (by linarith))
  rw [Real.dist_eq, show (∫ ω, F n (rademacherSum n ω) ∂μ_n) = (∫ ω, (1 - χ (rademacherSum n ω)) *
        F n (rademacherSum n ω) ∂μ_n) + (∫ ω, χ (rademacherSum n ω) *
        (F n (rademacherSum n ω) - F_lim (rademacherSum n ω)) ∂μ_n) +
      (∫ ω, χ (rademacherSum n ω) * F_lim (rademacherSum n ω) ∂μ_n) from by
        rw [← integral_add Integrable.of_finite Integrable.of_finite,
          ← integral_add Integrable.of_finite Integrable.of_finite]; congr 1; ext; ring,
    show (∫ x, F_lim x ∂gaussianReal 0 1) = (∫ x, (1 - χ x) * F_lim x ∂gaussianReal 0 1) +
      (∫ x, χ x * F_lim x ∂gaussianReal 0 1) from by
        rw [← integral_add h1mχ_int hχ_int]; congr 1; ext; ring]
  set t1 := ∫ ω, (1 - χ (rademacherSum n ω)) * F n (rademacherSum n ω) ∂μ_n
  set t2 := ∫ ω, χ (rademacherSum n ω) * (F n (rademacherSum n ω) - F_lim (rademacherSum n ω)) ∂μ_n
  set t3 := ∫ ω, χ (rademacherSum n ω) * F_lim (rademacherSum n ω) ∂μ_n
  set s1 := ∫ x, (1 - χ x) * F_lim x ∂gaussianReal 0 1
  set s2 := ∫ x, χ x * F_lim x ∂gaussianReal 0 1
  calc |(t1 + t2 + t3) - (s1 + s2)| = |t1 + t2 + (t3 - s2) - s1| := by ring_nf
    _ ≤ ((|t1| + |t2|) + |t3 - s2|) + |s1| := (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ < ε := by linarith

private lemma rpow_norm_poly_le {r : ℝ} (hr : 0 < r) {M : ℕ} {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ A₀ * (1 + |x|) ^ M) :
    ‖z‖ ^ r ≤ A₀ ^ r * (1 + |x|) ^ (M * Nat.ceil r) := by
  have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  calc ‖z‖ ^ r ≤ (A₀ * (1 + |x|) ^ M) ^ r := Real.rpow_le_rpow (norm_nonneg _) hz hr.le
    _ = A₀ ^ r * (1 + |x|) ^ ((M : ℝ) * r) := by
        rw [Real.mul_rpow hA₀ (by positivity), ← Real.rpow_natCast (1 + |x|) M,
          ← Real.rpow_mul (by positivity)]
    _ ≤ A₀ ^ r * (1 + |x|) ^ (M * Nat.ceil r) := by
        gcongr; rw [← Real.rpow_natCast (1 + |x|) (M * Nat.ceil r)]
        exact Real.rpow_le_rpow_of_exponent_le h1x (by
          push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil r) (Nat.cast_nonneg M))

private lemma eventually_all_range {p : ℕ → ℕ → Prop} (M : ℕ)
    (h : ∀ m ∈ Finset.range M, ∀ᶠ n in atTop, p m n) :
    ∀ᶠ n in atTop, ∀ m ∈ Finset.range M, p m n := by
  induction M with
  | zero => exact Eventually.of_forall fun _ _ hm ↦ absurd hm (by simp)
  | succ M ih =>
    have hM := ih fun m hm ↦ h m (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))
    filter_upwards [hM, h M (Finset.mem_range.mpr (Nat.lt_succ_self M))] with n hnM hnlast m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hm) with hm' | rfl
    · exact hnM m (Finset.mem_range.mpr hm')
    · exact hnlast

private lemma tendsto_integral_rpow_sum_krawtchoukPoly {r : ℝ} (hr : 0 < r) (M : ℕ) (a : ℕ → ℂ) :
    Tendsto (fun n : ℕ ↦ ∫ ω : Fin n → Bool, ‖∑ m ∈ Finset.range M,
          a m * (((krawtchoukPoly n m).eval (rademacherSum n ω) : ℝ) : ℂ)‖ ^ r
        ∂BooleanFunction.uniformCubeMeasure (Fin n))
      atTop (𝓝 (∫ x : ℝ,
        ‖∑ m ∈ Finset.range M, a m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)‖ ^ r
        ∂gaussianReal 0 1)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Real.zero_rpow hr.ne']
  let P : ℕ → ℝ → ℂ := fun n x ↦
    ∑ m ∈ Finset.range M, a m * (((krawtchoukPoly n m).eval x : ℝ) : ℂ)
  let P_lim : ℝ → ℂ := fun x ↦
    ∑ m ∈ Finset.range M, a m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)
  have hPl_cont : Continuous P_lim := by dsimp only [P_lim]; fun_prop
  have hF_unif : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn (fun n x ↦ ‖P n x‖ ^ r)
      (fun x ↦ ‖P_lim x‖ ^ r) atTop (Set.Icc (-R) R) := by
    intro R hR
    have hP_unif : TendstoUniformlyOn P P_lim atTop (Set.Icc (-R) R) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hterm : ∀ m ∈ Finset.range M, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-R) R,
          ‖a m‖ * |(krawtchoukPoly n m).eval x - (TauCeti.hermiteℝ m).eval x| < ε / (M + 1) := by
        intro m _
        have hu := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_eval_krawtchoukPoly m R)
        rcases eq_or_lt_of_le (norm_nonneg (a m)) with ha0 | ha_pos
        · exact Eventually.of_forall fun n x _ ↦ by rw [← ha0, zero_mul]; positivity
        · filter_upwards [hu ((ε / (M + 1)) / ‖a m‖) (by positivity)] with n hn x hx
          have hlt := hn x hx; rw [Real.dist_eq, abs_sub_comm] at hlt
          simpa only [mul_div_cancel₀ _ ha_pos.ne'] using mul_lt_mul_of_pos_left hlt ha_pos
      filter_upwards [eventually_all_range M hterm] with n hn x hx
      rw [dist_comm, Complex.dist_eq]; dsimp only [P, P_lim]; rw [← Finset.sum_sub_distrib]
      calc ‖∑ m ∈ Finset.range M, (a m * (((krawtchoukPoly n m).eval x : ℝ) : ℂ) -
              a m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ))‖
          ≤ ∑ m ∈ Finset.range M,
              ‖a m‖ * |(krawtchoukPoly n m).eval x - (TauCeti.hermiteℝ m).eval x| :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
              rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs])
        _ < ∑ _m ∈ Finset.range M, (ε / (M + 1)) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hM.ne')
              fun m hm ↦ hn m hm x hx
        _ ≤ ε := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) ≤ M + 1)
              (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
    obtain ⟨x₀, _, hmax⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
      ⟨(0 : ℝ), ⟨by linarith, hR⟩⟩ hPl_cont.norm.continuousOn
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le :
        ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc 0 (max ‖P_lim x₀‖ 0 + 1)))
    rw [Metric.tendstoUniformlyOn_iff] at hP_unif ⊢; intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [hP_unif (min δ 1) (lt_min hδ zero_lt_one)] with n hn x hx
    have hnorm_sub : |‖P n x‖ - ‖P_lim x‖| < min δ 1 :=
      (abs_norm_sub_norm_le (P n x) (P_lim x)).trans_lt (by
        simpa only [Complex.dist_eq, norm_sub_rev] using hn x hx)
    have hmax_le : ‖P_lim x‖ ≤ ‖P_lim x₀‖ := hmax hx
    have hsub_le : ‖P n x‖ - ‖P_lim x‖ < 1 :=
      (le_abs_self _).trans_lt (hnorm_sub.trans_le (min_le_right _ _))
    simpa only [id_eq, Real.dist_eq, abs_sub_comm] using hδ_uc _
      ⟨norm_nonneg _, by linarith [le_max_left ‖P_lim x₀‖ 0]⟩ _
      ⟨norm_nonneg _, by linarith [le_max_left ‖P_lim x₀‖ 0]⟩
      (by simpa only [Real.dist_eq, abs_sub_comm] using hnorm_sub.trans_le (min_le_left _ _))
  choose A_k hA_k_nn hA_k_bd using exists_abs_eval_krawtchoukPoly_le
  have h_hermite_bd : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |(TauCeti.hermiteℝ m).eval x| ≤ C * (1 + |x|) ^ m := fun m ↦ by
    refine ⟨∑ k ∈ Finset.range (m + 1), |(TauCeti.hermiteℝ m).coeff k|,
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
      (le_of_eq (TauCeti.degree_hermiteℝ m)))), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_pow]
    have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    calc |(TauCeti.hermiteℝ m).coeff k| * |x| ^ k
        ≤ |(TauCeti.hermiteℝ m).coeff k| * (1 + |x|) ^ k := by gcongr; linarith
      _ ≤ |(TauCeti.hermiteℝ m).coeff k| * (1 + |x|) ^ m := by
          gcongr; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  choose C_h hC_h_nn hC_h_bd using h_hermite_bd
  let A₀ : ℝ := ∑ m ∈ Finset.range M, ‖a m‖ * max (A_k m) (C_h m)
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (norm_nonneg _) (le_trans (hA_k_nn m) (le_max_left _ _))
  have hsum_bd : ∀ (Q : ℕ → ℝ) (x : ℝ),
      (∀ m ∈ Finset.range M, |Q m| ≤ max (A_k m) (C_h m) * (1 + |x|) ^ M) →
      ‖∑ m ∈ Finset.range M, a m * ((Q m : ℝ) : ℂ)‖ ≤ A₀ * (1 + |x|) ^ M := fun Q x hQ ↦ by
    calc ‖∑ m ∈ Finset.range M, a m * ((Q m : ℝ) : ℂ)‖
        ≤ ∑ m ∈ Finset.range M, ‖a m‖ * |Q m| :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
      _ ≤ ∑ m ∈ Finset.range M, ‖a m‖ * (max (A_k m) (C_h m) * (1 + |x|) ^ M) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hQ m hm) (norm_nonneg _)
      _ = A₀ * (1 + |x|) ^ M := by
          dsimp only [A₀]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
  refine tendsto_integral_rademacherSum (fun n x ↦ ‖P n x‖ ^ r) (fun x ↦ ‖P_lim x‖ ^ r)
    (hPl_cont.norm.rpow_const fun _ ↦ Or.inr hr.le) hF_unif
    ⟨A₀ ^ r, M * Nat.ceil r, Real.rpow_nonneg hA₀ r, fun n hn x ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
    have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    exact rpow_norm_poly_le hr hA₀ (hsum_bd (fun m ↦ (krawtchoukPoly n m).eval x) x fun m hm ↦
      (hA_k_bd m n hn x).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_right₀ h1x (Finset.mem_range.mp hm).le) (by positivity)
        (le_trans (hA_k_nn m) (le_max_left _ _))))
  · rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
    have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    exact rpow_norm_poly_le hr hA₀ (hsum_bd (fun m ↦ (TauCeti.hermiteℝ m).eval x) x fun m hm ↦
      (hC_h_bd m x).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ h1x (Finset.mem_range.mp hm).le) (by positivity)
        (le_trans (hC_h_nn m) (le_max_right _ _))))

/-- **Gaussian Hermite dual inequality (Step C)**: for $1 < p \le 2$, $p' = p / (p - 1)$,
$\gamma = \sqrt{p - 1}$, and any finite linear combination of probabilists' Hermite polynomials,
$\bigl(\int \|\sum_m c_m (i\gamma)^m He_m(y)\|^{p'}\,d\gamma_1(y)\bigr)^{1/p'} \le
\bigl(\int \|\sum_m c_m He_m(x)\|^p\,d\gamma_1(x)\bigr)^{1/p}$. -/
theorem rpow_integral_hermite_gaussianReal_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (M : ℕ) (c : ℕ → ℂ) :
    (∫ y : ℝ, ‖∑ m ∈ Finset.range M,
        c m * (Complex.I * (Real.sqrt (p - 1) : ℂ)) ^ m *
          (((TauCeti.hermiteℝ m).eval y : ℝ) : ℂ)‖ ^ (p / (p - 1)) ∂gaussianReal 0 1) ^
        (1 / (p / (p - 1))) ≤
      (∫ x : ℝ, ‖∑ m ∈ Finset.range M,
          c m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)‖ ^ p ∂gaussianReal 0 1) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  set γ : ℝ := Real.sqrt (p - 1)
  have hlim (r : ℝ) (hr : 0 < r) (a : ℕ → ℂ) (f : ∀ n, (Fin n → Bool) → ℂ)
      (hf : ∀ n, 1 ≤ n → ∀ ω, f n ω = ∑ m ∈ Finset.range M,
        a m * (((krawtchoukPoly n m).eval (rademacherSum n ω) : ℝ) : ℂ)) :
      Tendsto (fun n ↦ BooleanFunction.cubeLpNormC r (f n)) atTop
        (𝓝 ((∫ x : ℝ, ‖∑ m ∈ Finset.range M,
          a m * (((TauCeti.hermiteℝ m).eval x : ℝ) : ℂ)‖ ^ r ∂gaussianReal 0 1) ^ (1 / r))) := by
    refine ((tendsto_integral_rpow_sum_krawtchoukPoly hr M a).rpow_const
      (p := 1 / r) (Or.inr (by positivity))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [BooleanFunction.cubeLpNormC_eq_integral_rpow]; congr 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hf n hn ω])
  refine le_of_tendsto_of_tendsto
    (hlim (p / (p - 1)) hp'0 (fun m ↦ c m * (Complex.I * (γ : ℂ)) ^ m)
      (fun n ↦ BooleanFunction.complexNoiseOp (Complex.I * (γ : ℂ))
        (fun ω ↦ ∑ m ∈ Finset.range M, c m * (symWalsh n m ω : ℂ))) fun n hn ω ↦ by
          rw [BooleanFunction.complexNoiseOp_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [BooleanFunction.complexNoiseOp_smul, complexNoiseOp_symWalsh]
          dsimp only [Pi.smul_apply]; rw [smul_eq_mul, symWalsh_eq_eval_krawtchoukPoly hn m ω]
          ring)
    (hlim p hp0 c (fun n ω ↦ ∑ m ∈ Finset.range M, c m * (symWalsh n m ω : ℂ)) fun n hn ω ↦
      Finset.sum_congr rfl fun m _ ↦ by rw [symWalsh_eq_eval_krawtchoukPoly hn m ω])
    (Eventually.of_forall fun n ↦
      BooleanFunction.cubeLpNormC_complexNoiseOp_beckner_dual_le hp1 hp2 _)

end GaussianHermiteDual

end MeasureTheory
