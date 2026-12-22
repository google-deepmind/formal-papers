module

public import Mathlib.Analysis.Fourier.FourierTransform
public import PaperLib.Probability.Distributions.HermiteLpNorm

import PaperLib.Analysis.BooleanFunction.ChaosAsymptotics
import PaperLib.Analysis.BooleanFunction.ComplexHypercontractivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval

/-!
# Beckner's Constant and Gaussian Complex Mehler Hypercontractivity

Defines the sharp one-dimensional Beckner Hausdorff–Young constant `MeasureTheory.becknerConst`
(and ratio `MeasureTheory.becknerRatio`), proves its contraction and duality properties including
strict sub-unitarity `becknerConst p < 1` for `1 < p < 2`, and establishes two key Gaussian lemmas
supporting Beckner's sharp Hausdorff–Young theorem:

* `MeasureTheory.gaussian_complex_mehler_hypercontractivity`: Gaussian complex Mehler
  hypercontractivity on `gaussianReal 0 1` at imaginary correlation `-I * √(p - 1)` for
  `1 < p ≤ 2`, obtained via central-limit chaos convergence from Boolean hypercontractivity.
* `MeasureTheory.fourier_normHermite_gaussian`: asymmetric Hermite–Gaussian Fourier scaling
  identity `𝓕 (u ↦ h_k(√(2πp) u) e^{-π u²})(ξ) = (-I √(p - 1))^k h_k(√(2πq) ξ) e^{-π ξ²}`
  on `ℝ`.

All declarations are proved under standard Lean axioms.

## References

* Nicola Garofalo, *Dispersive equations with invariant measures*, arXiv:2509.23466 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set SchwartzMap Topology
open scoped ENNReal NNReal FourierTransform

namespace MeasureTheory

/-! ### Section 1: Sharp One-Dimensional Beckner Ratio and Constant -/

/-- The sharp one-dimensional Beckner ratio `R_p`, equal to `1` for `p ≤ 1` or `p = ⊤` and to
`p ^ (1 / p) / (p') ^ (1 / p')` for `1 < p < ⊤`. -/
@[expose] def becknerRatio (p : ℝ≥0∞) : ℝ :=
  if p ≤ 1 ∨ p = ⊤ then 1
  else p.toReal ^ (1 / p.toReal) / p.conjExponent.toReal ^ (1 / p.conjExponent.toReal)

/-- Definitional unfolding of `becknerRatio`. -/
theorem becknerRatio_def (p : ℝ≥0∞) :
    becknerRatio p = if p ≤ 1 ∨ p = ⊤ then 1
      else p.toReal ^ (1 / p.toReal) / p.conjExponent.toReal ^ (1 / p.conjExponent.toReal) := by
  rfl

/-- **Beckner's sharp one-dimensional Hausdorff–Young constant** `B_p = √R_p`, equal to `1` at
`p = 1` and `p = 2` and strictly less than `1` for `1 < p < 2`. -/
@[expose] def becknerConst (p : ℝ≥0∞) : ℝ :=
  Real.sqrt (becknerRatio p)

/-- Definitional unfolding of `becknerConst`. -/
theorem becknerConst_def (p : ℝ≥0∞) :
    becknerConst p = Real.sqrt (becknerRatio p) := by
  rfl

@[simp, grind =] theorem becknerRatio_one : becknerRatio 1 = 1 := by simp [becknerRatio_def]

@[simp, grind =] theorem becknerRatio_top : becknerRatio ⊤ = 1 := by simp [becknerRatio_def]

@[simp, grind =]
theorem becknerRatio_two : becknerRatio 2 = 1 := by
  have hc2 : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
  rw [becknerRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num), hc2,
    ENNReal.toReal_ofNat]
  exact div_self (by positivity)

@[simp, grind =] theorem becknerConst_one : becknerConst 1 = 1 := by simp [becknerConst_def]

@[simp, grind =] theorem becknerConst_top : becknerConst ⊤ = 1 := by simp [becknerConst_def]

@[simp, grind =] theorem becknerConst_two : becknerConst 2 = 1 := by simp [becknerConst_def]

private lemma conjExponent_lt_top_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) : p.conjExponent < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hp1)⟩

private lemma one_lt_toReal_of_Ioo {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1

private lemma holderConjugate_toReal_conjExponent {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    p.toReal.HolderConjugate p.conjExponent.toReal := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact ENNReal.HolderConjugate.toReal_of_ne_top hp_top (conjExponent_lt_top_of_one_lt hp1).ne

/-- Explicit formula for `becknerRatio p` on `(1, ⊤)`. -/
theorem becknerRatio_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    becknerRatio p =
      p.toReal ^ (1 / p.toReal) / p.conjExponent.toReal ^ (1 / p.conjExponent.toReal) := by
  rw [becknerRatio_def, ite_eq_right_iff.mpr]
  rintro (h1 | htop); · exact absurd hp1 (not_lt_of_ge h1)
  · exact absurd htop hp_top

/-- `becknerRatio p` is strictly positive for every `p : ℝ≥0∞`. -/
theorem becknerRatio_pos (p : ℝ≥0∞) : 0 < becknerRatio p := by
  rw [becknerRatio_def]; split_ifs with h; · exact zero_lt_one
  push Not at h; have hpq := holderConjugate_toReal_conjExponent h.1 h.2
  exact div_pos (Real.rpow_pos_of_pos hpq.pos _) (Real.rpow_pos_of_pos hpq.symm.pos _)

/-- `becknerConst p` is strictly positive for every `p : ℝ≥0∞`. -/
theorem becknerConst_pos (p : ℝ≥0∞) : 0 < becknerConst p := Real.sqrt_pos.mpr (becknerRatio_pos p)

/-- Squaring `becknerConst p` recovers `becknerRatio p`. -/
theorem sq_becknerConst (p : ℝ≥0∞) : becknerConst p ^ 2 = becknerRatio p :=
  Real.sq_sqrt (becknerRatio_pos p).le

/-- Conjugate-exponent duality: `becknerConst p * becknerConst p.conjExponent = 1` for `1 ≤ p`. -/
theorem becknerConst_mul_conjExponent {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    becknerConst p * becknerConst p.conjExponent = 1 := by
  rcases hp1.eq_or_lt with rfl | hp_lt
  · simp [ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp [ENNReal.HolderConjugate.conjExponent_eq (h := .top_one)]
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hq_top : p.conjExponent ≠ ⊤ := (conjExponent_lt_top_of_one_lt hp_lt).ne
  have hq1 : 1 < p.conjExponent :=
    ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.mpr (ENNReal.sub_ne_top hp_top)).ne'
  have hqq : p.conjExponent.conjExponent = p :=
    ENNReal.HolderConjugate.conjExponent_eq (h := (inferInstance : p.HolderConjugate _).symm)
  have hpq := holderConjugate_toReal_conjExponent hp_lt hp_top
  rw [becknerConst_def, becknerConst_def, ← Real.sqrt_mul (becknerRatio_pos p).le,
    becknerRatio_of_one_lt hp_lt hp_top, becknerRatio_of_one_lt hq1 hq_top, hqq,
    div_mul_div_cancel₀ (Real.rpow_pos_of_pos hpq.symm.pos _).ne',
    div_self (Real.rpow_pos_of_pos hpq.pos _).ne', Real.sqrt_one]

/-- Strict sub-unitarity in the open interior: `becknerConst p < 1` for `1 < p < 2`. -/
theorem becknerConst_lt_one {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p < 2) :
    becknerConst p < 1 := by
  have hp_top : p ≠ ⊤ := (hp2.trans ENNReal.ofNat_lt_top).ne
  have hp_real1 : 1 < p.toReal := one_lt_toReal_of_Ioo hp1 hp_top
  have hp_real2 : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hp_top ENNReal.ofNat_ne_top).mpr hp2
  have hpq := holderConjugate_toReal_conjExponent hp1 hp_top
  set c : ℝ := 1 / p.toReal
  have hc_half : 1 / 2 < c := one_div_lt_one_div_of_lt (by positivity) hp_real2
  have hc_one : c < 1 := (div_lt_one (zero_lt_one.trans hp_real1)).mpr hp_real1
  let φ : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) - t * Real.log t
  have hφ_cont : ContinuousOn φ (Icc (1 / 2) 1) :=
    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
      Real.continuous_mul_log).continuousOn
  have hφ_deriv1 : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt φ (-Real.log (1 - t) - Real.log t - 2) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        (-(Real.log (1 - t) + 1)) t := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        (Real.hasDerivAt_mul_log ht1.ne').comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    convert hd1.sub (Real.hasDerivAt_mul_log ht0.ne') using 1; ring
  have hφ_deriv2 : ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt (fun x ↦ -Real.log (1 - x) - Real.log x - 2) ((1 - t)⁻¹ - t⁻¹) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hl1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        (Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    convert (hl1.neg.sub (Real.hasDerivAt_log ht0.ne')).sub_const (2 : ℝ) using 1; ring
  have hstrict : StrictConvexOn ℝ (Icc (1 / 2) 1) φ := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc (1 / 2) 1) hφ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hloc : deriv φ =ᶠ[𝓝 t] fun x ↦ -Real.log (1 - x) - Real.log x - 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using (hφ_deriv1 x hx).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, hloc.deriv_eq, (hφ_deriv2 t ht).deriv,
      sub_pos]
    exact inv_strictAnti₀ (sub_pos.mpr ht.2) (by linarith [ht.1])
  have hφ_neg : φ c < 0 := by
    have hsc := hstrict.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
      (by norm_num) (show 0 < 2 - 2 * c by linarith) (show 0 < 2 * c - 1 by linarith) (by ring)
    simp only [smul_eq_mul] at hsc
    rw [show (2 - 2 * c) * (1 / 2 : ℝ) + (2 * c - 1) * 1 = c by ring,
      show φ (1 / 2) = 0 by dsimp [φ]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_self],
      show φ 1 = 0 by simp [φ]] at hsc
    linarith
  have hlog_ratio : Real.log (becknerRatio p) = φ c := by
    rw [becknerRatio_of_one_lt hp1 hp_top]
    have hp_eq : p.toReal = c⁻¹ := by dsimp [c]; rw [one_div, inv_inv]
    have hconj_sum : 1 / p.toReal + 1 / p.conjExponent.toReal = 1 := by
      simpa only [one_div] using hpq.inv_add_inv_eq_one
    have hq_inv : 1 / p.conjExponent.toReal = 1 - c := by dsimp [c]; linarith
    have hq_eq : p.conjExponent.toReal = (1 - c)⁻¹ := by
      rw [← inv_inv p.conjExponent.toReal, show (p.conjExponent.toReal)⁻¹ = 1 - c by
        simpa only [one_div] using hq_inv]
    rw [Real.log_div (Real.rpow_pos_of_pos hpq.pos _).ne'
        (Real.rpow_pos_of_pos hpq.symm.pos _).ne',
      Real.log_rpow hpq.pos, Real.log_rpow hpq.symm.pos, hq_inv,
      show 1 / p.toReal = c from rfl, hp_eq, hq_eq, Real.log_inv, Real.log_inv]
    dsimp [φ]; ring
  rw [becknerConst_def, Real.sqrt_lt' zero_lt_one, one_pow, ← Real.exp_log (becknerRatio_pos p),
    hlog_ratio]
  exact Real.exp_lt_one_iff.mpr hφ_neg

/-- Contraction property: `becknerConst p ≤ 1` for `1 ≤ p ≤ 2`. -/
theorem becknerConst_le_one {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : becknerConst p ≤ 1 := by
  rcases hp1.eq_or_lt with rfl | hp1_lt; · simp
  rcases hp2.eq_or_lt with rfl | hp2_lt; · simp
  exact (becknerConst_lt_one hp1_lt hp2_lt).le

/-! ### Section 2: Gaussian Complex Mehler Hypercontractivity via Rademacher Chaos -/

section GaussianHypercontractivity

open BooleanFunction

private lemma cubeLpNorm_sum_le_finset {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (s : Finset ℕ)
    (F : ℕ → (Fin n → Bool) → ℝ) :
    cubeLpNorm r (fun w ↦ ∑ j ∈ s, F j w) ≤ ∑ j ∈ s, cubeLpNorm r (F j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (cubeLpNorm_zero (zero_lt_one.trans_le hr)).le
  | @insert a s ha ih =>
    rw [show (fun w ↦ ∑ b ∈ insert a s, F b w) = F a + fun w ↦ ∑ b ∈ s, F b w from
      funext fun w ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cubeLpNorm_add_le hr (F a) _).trans (add_le_add le_rfl ih)

private lemma cubeLpNorm_rademacherSum_div_sqrt_pow_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    {r : ℝ} (hr : 0 < r) :
    cubeLpNorm r (fun w : Fin n → Bool ↦ (rademacherSum n w / Real.sqrt n) ^ j) ≤
      Real.sqrt (max 2 ((j : ℝ) * r) - 1) ^ j := by
  cases j with
  | zero => simp only [pow_zero, cubeLpNorm_const hr, abs_one, le_rfl]
  | succ j =>
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hpow_eq : cubeLpNorm r (fun w : Fin n → Bool ↦
          (rademacherSum n w / Real.sqrt n) ^ (j + 1)) =
        cubeLpNorm (((j + 1 : ℕ) : ℝ) * r)
          (fun w : Fin n → Bool ↦ rademacherSum n w / Real.sqrt n) ^ (j + 1) := by
      rw [cubeLpNorm_def, cubeLpNorm_def,
        show (fun w : Fin n → Bool ↦ |(rademacherSum n w / Real.sqrt n) ^ (j + 1)| ^ r) =
          fun w ↦ |rademacherSum n w / Real.sqrt n| ^ (((j + 1 : ℕ) : ℝ) * r) from funext fun w ↦
            by rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)],
        ← Real.rpow_natCast, ← Real.rpow_mul
          (cubeExpect_nonneg fun w ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; field_simp [hj_pos.ne', hr.ne']
    rw [hpow_eq]
    exact pow_le_pow_left₀ (cubeLpNorm_nonneg _ _)
      ((cubeLpNorm_mono (mul_pos hj_pos hr) (le_max_right 2 _) _).trans
        (cubeLpNorm_rademacherSum_div_sqrt_le hn (le_max_left 2 _))) (j + 1)

private lemma tendsto_cubeLpNormC_chaos_sub_normHermite (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ cubeLpNormC r (fun w : Fin n → Bool ↦
        elemSymmWalshChaos n k w - (normHermite k (rademacherSum n w / Real.sqrt n) : ℂ)))
      atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hcast : ∀ n : ℕ, cubeLpNormC r (fun w : Fin n → Bool ↦ elemSymmWalshChaos n k w -
        (normHermite k (rademacherSum n w / Real.sqrt n) : ℂ)) =
      cubeLpNorm r (fun w : Fin n → Bool ↦ elemSymmWalshChaosReal n k w -
        normHermite k (rademacherSum n w / Real.sqrt n)) := fun n ↦ by
    simpa only [elemSymmWalshChaos_def, ← Complex.ofReal_sub] using
      cubeLpNormC_ofReal_eq_cubeLpNorm r _
  simp_rw [hcast]
  let δ : ℕ → ℕ → ℝ := fun n j ↦
    (Real.sqrt ((n : ℝ) ^ k / ((k.factorial : ℝ) * (n.choose k : ℝ))) *
      (elemSymmPoly n k).coeff j - (TauCeti.hermiteℝ k).coeff j) /
      Real.sqrt (k.factorial : ℝ)
  have hδ : ∀ j, Tendsto (fun n ↦ |δ n j|) atTop (𝓝 0) := fun j ↦ by
    have hc := (Real.continuous_sqrt.tendsto 1).comp (tendsto_pow_div_factorial_mul_choose k)
    simpa only [δ, Function.comp_def, Real.sqrt_one, one_mul, sub_self, zero_div, abs_zero]
      using (((hc.mul (tendsto_coeff_elemSymmPoly k j)).sub
        (tendsto_const_nhds (x := (TauCeti.hermiteℝ k).coeff j))).div_const _).abs
  have hupper : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      |δ n j| * Real.sqrt (max 2 ((j : ℝ) * r) - 1) ^ j) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range (k + 1)) fun j _ ↦
      (by simpa using (hδ j).mul_const (Real.sqrt (max 2 ((j : ℝ) * r) - 1) ^ j) :
        Tendsto (fun n : ℕ ↦ |δ n j| * Real.sqrt (max 2 ((j : ℝ) * r) - 1) ^ j) atTop (𝓝 0))
    simpa only [Finset.sum_const_zero] using hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ cubeLpNorm_nonneg _ _) ?_ hupper
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  rw [show (fun w : Fin n → Bool ↦ elemSymmWalshChaosReal n k w -
        normHermite k (rademacherSum n w / Real.sqrt n)) =
      fun w ↦ ∑ j ∈ Finset.range (k + 1), δ n j * (rademacherSum n w / Real.sqrt n) ^ j from
    funext fun w ↦ elemSymmWalshChaosReal_sub_normHermite_eq_sum (le_of_max_le_right hn)
      (le_of_max_le_left hn) w]
  refine (cubeLpNorm_sum_le_finset hr (Finset.range (k + 1)) _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [cubeLpNorm_smul hr_pos]
  exact mul_le_mul_of_nonneg_left
    (cubeLpNorm_rademacherSum_div_sqrt_pow_le (le_of_max_le_right hn) j hr_pos) (abs_nonneg _)

private lemma tendsto_cubeLpNormC_sum_elemSymmWalshChaos {s : ℝ} (hs : 1 ≤ s) (D : ℕ)
    (a : ℕ → ℂ) :
    Tendsto (fun n : ℕ ↦ cubeLpNormC s
        (fun w : Fin n → Bool ↦ ∑ k ∈ Finset.range D, a k * elemSymmWalshChaos n k w))
      atTop (𝓝 ((∫ x : ℝ, ‖∑ k ∈ Finset.range D, a k * (normHermite k x : ℂ)‖ ^ s
        ∂gaussianReal 0 1) ^ (1 / s))) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  let A : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.range D, a k * (normHermite k x : ℂ)
  let An : (n : ℕ) → (Fin n → Bool) → ℂ :=
    fun n w ↦ ∑ k ∈ Finset.range D, a k * elemSymmWalshChaos n k w
  let Bn : (n : ℕ) → (Fin n → Bool) → ℂ := fun n w ↦ A (rademacherSum n w / Real.sqrt n)
  have hdiff : Tendsto (fun n : ℕ ↦ cubeLpNormC s (fun w ↦ An n w - Bn n w)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range D, ‖a k‖ *
        cubeLpNormC s (fun w : Fin n → Bool ↦
          elemSymmWalshChaos n k w - (normHermite k (rademacherSum n w / Real.sqrt n) : ℂ)))
        atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum (Finset.range D) fun k _ ↦
        (by simpa only [mul_zero] using
          (tendsto_cubeLpNormC_chaos_sub_normHermite k hs).const_mul ‖a k‖)
      simpa only [Finset.sum_const_zero] using hsum
    refine squeeze_zero (fun _ ↦ cubeLpNormC_nonneg s _) (fun n ↦ ?_) hupper
    rw [show (fun w : Fin n → Bool ↦ An n w - Bn n w) =
        fun w ↦ ∑ k ∈ Finset.range D, a k *
          (elemSymmWalshChaos n k w - (normHermite k (rademacherSum n w / Real.sqrt n) : ℂ)) from
      funext fun w ↦ by
        dsimp only [An, Bn, A]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (cubeLpNormC_sum_le hs (Finset.range D) _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [cubeLpNormC_smul hs_pos]
  have h2s_pos : 0 < 2 * s := by linarith
  have hBn_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      cubeExpect (fun w : Fin n → Bool ↦ (‖Bn n w‖ ^ s) ^ 2) ≤ C := by
    let Mk : ℕ → ℝ := fun k ↦ (Real.sqrt (k.factorial : ℝ))⁻¹ *
      ∑ j ∈ Finset.range (k + 1), |(TauCeti.hermiteℝ k).coeff j| *
        Real.sqrt (max 2 ((j : ℝ) * (2 * s)) - 1) ^ j
    let Mtot : ℝ := ∑ k ∈ Finset.range D, ‖a k‖ * Mk k
    have hMtot_nn : 0 ≤ Mtot := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    refine ⟨Mtot ^ (2 * s), Real.rpow_nonneg hMtot_nn _, fun n hn ↦ ?_⟩
    rw [show (fun w : Fin n → Bool ↦ (‖Bn n w‖ ^ s) ^ 2) = fun w ↦ ‖Bn n w‖ ^ (2 * s) from
        funext fun w ↦ by rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm],
      ← cubeLpNormC_rpow h2s_pos]
    refine Real.rpow_le_rpow (cubeLpNormC_nonneg _ _) ?_ h2s_pos.le
    refine (cubeLpNormC_sum_le (by linarith) (Finset.range D) _).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [cubeLpNormC_smul h2s_pos, cubeLpNormC_ofReal_eq_cubeLpNorm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hdeg := Polynomial.natDegree_le_iff_degree_le.mpr (TauCeti.degree_hermiteℝ k).le
    rw [show (fun w : Fin n → Bool ↦ normHermite k (rademacherSum n w / Real.sqrt n)) =
        fun w ↦ (Real.sqrt (k.factorial : ℝ))⁻¹ * ∑ j ∈ Finset.range (k + 1),
          (TauCeti.hermiteℝ k).coeff j * (rademacherSum n w / Real.sqrt n) ^ j from
        funext fun w ↦ by
          rw [normHermite_eq_eval_hermiteℝ,
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), div_eq_inv_mul],
      cubeLpNorm_smul h2s_pos, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left
      ((cubeLpNorm_sum_le_finset (by linarith) (Finset.range (k + 1)) _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
    rw [cubeLpNorm_smul h2s_pos]
    exact mul_le_mul_of_nonneg_left
      (cubeLpNorm_rademacherSum_div_sqrt_pow_le hn j h2s_pos) (abs_nonneg _)
  obtain ⟨C, hC_nn, hC⟩ := hBn_bound
  have hA_cont : Continuous A := by dsimp only [A]; fun_prop
  have hA_memLp : ∀ r : ℝ≥0∞, r ≠ ⊤ → MemLp A r (gaussianReal 0 1) := fun r hr_top ↦ by
    have hfin : ∀ u : Finset ℕ,
        MemLp (fun x : ℝ ↦ ∑ k ∈ u, a k * (normHermite k x : ℂ)) r (gaussianReal 0 1) := by
      intro u; induction u using Finset.induction_on with
      | empty => simp
      | @insert k u hk ih =>
        exact ((((memLp_normHermite_gaussianReal k hr_top).ofReal (K := ℂ)).const_mul
          (a k)).add ih).ae_eq (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hk])
    exact hfin (Finset.range D)
  have hg_int : Integrable (fun y : ℝ ↦ ‖A y‖ ^ s) (gaussianReal 0 1) := by
    have hm := hA_memLp (ENNReal.ofReal s) ENNReal.ofReal_ne_top
    rwa [← integrable_norm_rpow_iff hA_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs_pos.le] at hm
  have hg2_int : Integrable (fun y : ℝ ↦ (‖A y‖ ^ s) ^ 2) (gaussianReal 0 1) := by
    have hm := hA_memLp (ENNReal.ofReal (2 * s)) ENNReal.ofReal_ne_top
    rw [← integrable_norm_rpow_iff hA_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr h2s_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal h2s_pos.le] at hm
    exact hm.congr (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm])
  set G : ℝ := ∫ y : ℝ, (‖A y‖ ^ s) ^ 2 ∂gaussianReal 0 1
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ sq_nonneg _
  have htail_ineq : ∀ {u K : ℝ}, 0 ≤ u → 0 < K → 0 ≤ u - min u K ∧ u - min u K ≤ u ^ 2 / K :=
    fun {u K} _ hK ↦ ⟨sub_nonneg.mpr (min_le_left u K), by
      rcases le_or_gt u K with h | h
      · rw [min_eq_left h, sub_self]; positivity
      · rw [min_eq_right h.le, le_div_iff₀ hK]; nlinarith⟩
  have hmom_Bn : Tendsto (fun n : ℕ ↦ cubeExpect (fun w : Fin n → Bool ↦ ‖Bn n w‖ ^ s))
      atTop (𝓝 (∫ y : ℝ, ‖A y‖ ^ s ∂gaussianReal 0 1)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set K : ℝ := 2 * (C + G + 1) / ε
    have hK : 0 < K := div_pos (by linarith) hε
    have htail_lt : (C + G) / K < ε / 2 := by
      rw [div_lt_iff₀ hK]; dsimp [K]
      linarith [show ε / 2 * (2 * (C + G + 1) / ε) = C + G + 1 by field_simp [hε.ne']]
    let g : ℝ → ℝ := fun y ↦ ‖A y‖ ^ s
    let gK : ℝ → ℝ := fun y ↦ min (g y) K
    have hg_nn : ∀ y, 0 ≤ g y := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hgK_c : Continuous gK :=
      ((hA_cont.norm.rpow_const fun _ ↦ Or.inr hs_pos.le)).min continuous_const
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_cubeExpect_comp_rademacherSum_div_sqrt hgK_c
        ⟨K, fun y ↦ by rw [abs_of_nonneg (le_min (hg_nn y) hK.le)]; exact min_le_right _ _⟩)
      (ε / 2) (half_pos hε)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    let S : (Fin n → Bool) → ℝ := fun w ↦ rademacherSum n w / Real.sqrt n
    have hdistK : |cubeExpect (fun w ↦ gK (S w)) - ∫ y, gK y ∂gaussianReal 0 1| < ε / 2 := by
      simpa [Real.dist_eq, S] using hN₀ n (le_of_max_le_left hn)
    have hdisc : |cubeExpect (fun w ↦ g (S w)) - cubeExpect (fun w ↦ gK (S w))| ≤ C / K := by
      rw [← cubeExpect_sub, abs_of_nonneg
        (cubeExpect_nonneg fun w ↦ (htail_ineq (hg_nn (S w)) hK).1)]
      refine (cubeExpect_mono fun w ↦ (htail_ineq (hg_nn (S w)) hK).2).trans ?_
      simp_rw [div_eq_inv_mul]; rw [cubeExpect_smul]
      exact (mul_le_mul_of_nonneg_left (hC n (le_of_max_le_right hn)) (by positivity)).trans_eq
        (by ring)
    have hgK_int : Integrable gK (gaussianReal 0 1) :=
      hg_int.mono' hgK_c.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn y) hK.le)]; exact min_le_left _ _)
    have hcont : |∫ y, g y ∂gaussianReal 0 1 - ∫ y, gK y ∂gaussianReal 0 1| ≤ G / K := by
      rw [← integral_sub hg_int hgK_int, abs_of_nonneg
        (integral_nonneg fun y ↦ (htail_ineq (hg_nn y) hK).1)]
      exact (integral_mono (hg_int.sub hgK_int) (hg2_int.div_const K)
        fun y ↦ (htail_ineq (hg_nn y) hK).2).trans_eq (integral_div K _)
    rw [Real.dist_eq]
    have h1 := abs_sub_le (cubeExpect fun w ↦ g (S w)) (cubeExpect fun w ↦ gK (S w))
      (∫ y, g y ∂gaussianReal 0 1)
    have h2 := abs_sub_le (cubeExpect fun w ↦ gK (S w)) (∫ y, gK y ∂gaussianReal 0 1)
      (∫ y, g y ∂gaussianReal 0 1)
    rw [abs_sub_comm (∫ y, gK y ∂gaussianReal 0 1)] at h2
    change |cubeExpect (fun w ↦ g (S w)) - ∫ y, g y ∂gaussianReal 0 1| < ε
    linarith [show C / K + G / K = (C + G) / K by ring]
  have hBn_lim : Tendsto (fun n : ℕ ↦ cubeLpNormC s (Bn n)) atTop
      (𝓝 ((∫ x : ℝ, ‖A x‖ ^ s ∂gaussianReal 0 1) ^ (1 / s))) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ (1 / s)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
    exact (hc.tendsto _).comp hmom_Bn
  have hAn_sub_Bn : Tendsto (fun n : ℕ ↦ cubeLpNormC s (An n) - cubeLpNormC s (Bn n))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      have h1 := cubeLpNormC_add_le hs (Bn n) (fun w ↦ An n w - Bn n w)
      have h2 := cubeLpNormC_add_le hs (An n) (fun w ↦ -(An n w - Bn n w))
      rw [show Bn n + (fun w ↦ An n w - Bn n w) = An n from funext fun _ ↦ by simp] at h1
      rw [show An n + (fun w ↦ -(An n w - Bn n w)) = Bn n from funext fun _ ↦ by simp,
        cubeLpNormC_neg] at h2
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩) hdiff
  have hsum := hAn_sub_Bn.add hBn_lim; rw [zero_add] at hsum
  exact hsum.congr fun n ↦ by dsimp only [An, A]; ring

/-- **Gaussian complex Mehler hypercontractivity**: for `1 < p ≤ 2`, `q = p / (p - 1)`, and any
finite complex combination `P(x) = ∑ k < D, c_k h_k(x)` of normalized probabilists' Hermite
polynomials, the complex Mehler transform at `-I * √(p - 1)` satisfies
`‖T_{-I√(p-1)} P‖_{L^q(γ)} ≤ ‖P‖_{L^p(γ)}`. -/
theorem gaussian_complex_mehler_hypercontractivity {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (D : ℕ) (c : ℕ → ℂ) :
    (∫ x : ℝ, ‖∑ k ∈ Finset.range D,
        c k * (-Complex.I * (Real.sqrt (p - 1) : ℂ)) ^ k * (normHermite k x : ℂ)‖ ^
        (p / (p - 1)) ∂gaussianReal 0 1) ^ (1 / (p / (p - 1))) ≤
      (∫ x : ℝ, ‖∑ k ∈ Finset.range D, c k * (normHermite k x : ℂ)‖ ^ p
        ∂gaussianReal 0 1) ^ (1 / p) := by
  set q : ℝ := p / (p - 1)
  have hq1 : 1 ≤ q := by
    linarith [show 2 ≤ q from (le_div_iff₀ (sub_pos.mpr hp1)).mpr (by nlinarith)]
  set z : ℂ := Complex.I * (Real.sqrt (p - 1) : ℂ)
  let Pn : (n : ℕ) → (Fin n → Bool) → ℂ :=
    fun n w ↦ ∑ k ∈ Finset.range D, c k * elemSymmWalshChaos n k w
  let Qn : (n : ℕ) → (Fin n → Bool) → ℂ :=
    fun n w ↦ ∑ k ∈ Finset.range D, (c k * (-z) ^ k) * elemSymmWalshChaos n k w
  have hQn_eq : ∀ n : ℕ, Qn n = complexNoiseOp (-z) (Pn n) := fun n ↦ by
    dsimp only [Pn, Qn]; rw [complexNoiseOp_sum]; ext w
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [complexNoiseOp_smul, (isWalshHomogeneous_elemSymmWalshChaos n k).complexNoiseOp_eq (-z)]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hdisc : ∀ n : ℕ, cubeLpNormC q (Qn n) ≤ cubeLpNormC p (Pn n) := fun n ↦ by
    rw [hQn_eq n, show complexNoiseOp (-z) (Pn n) =
        fun w ↦ complexNoiseOp z (Pn n) (BooleanFunction.antipodal w) from
        funext fun w ↦ complexNoiseOp_neg z (Pn n) w, cubeLpNormC_antipodal]
    exact cubeLpNormC_complexNoiseOp_beckner_dual_le hp1 hp2 (Pn n)
  simpa only [show -z = -Complex.I * (Real.sqrt (p - 1) : ℂ) by dsimp [z]; ring, mul_assoc] using
    le_of_tendsto_of_tendsto
      (tendsto_cubeLpNormC_sum_elemSymmWalshChaos hq1 D (fun k ↦ c k * (-z) ^ k))
      (tendsto_cubeLpNormC_sum_elemSymmWalshChaos hp1.le D c) (Eventually.of_forall hdisc)

end GaussianHypercontractivity

/-! ### Section 3: Asymmetric Hermite–Gaussian Fourier Scaling Identity -/

section HermiteFourierScaling

private lemma hasTemperateGrowth_eval_poly (P : Polynomial ℝ) (α : ℝ) :
    Function.HasTemperateGrowth (fun u : ℝ ↦ ((Polynomial.eval (α * u) P : ℝ) : ℂ)) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C α * Polynomial.X)
  have hQ : Function.HasTemperateGrowth (fun u : ℝ ↦ Polynomial.eval u Q) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => convert hp.add hq using 1; ext x; simp
    | monomial k c =>
      convert (Function.HasTemperateGrowth.const c).mul
        (Function.HasTemperateGrowth.id'.pow k) using 1
      ext x; simp
  rw [show (fun u : ℝ ↦ ((Polynomial.eval (α * u) P : ℝ) : ℂ)) =
      Complex.ofReal ∘ fun u : ℝ ↦ Polynomial.eval u Q from
    funext fun _ ↦ by simp [Q, Polynomial.eval_comp]]
  exact Complex.hasTemperateGrowth_ofReal.comp hQ

private def polyGaussianSchwartz (P : Polynomial ℝ) (α : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ ((Polynomial.eval (α * u) P : ℝ) : ℂ))
    (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))

private lemma polyGaussianSchwartz_apply (P : Polynomial ℝ) (α u : ℝ) :
    polyGaussianSchwartz P α u =
      ((Polynomial.eval (α * u) P : ℝ) : ℂ) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
  rw [polyGaussianSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval_poly P α),
    SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
    Complex.ofReal_pow, smul_eq_mul]

lemma integrable_poly_mul_gaussian (P : Polynomial ℝ) (α : ℝ) :
    Integrable (fun u : ℝ ↦ ((Polynomial.eval (α * u) P : ℝ) : ℂ) *
      cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) :=
  (polyGaussianSchwartz P α).integrable.congr (ae_of_all _ (polyGaussianSchwartz_apply P α))

lemma memLp_poly_mul_gaussian (P : Polynomial ℝ) (α : ℝ) (r : ℝ≥0∞) (hr : r ≠ 0) :
    MemLp (fun u : ℝ ↦ ((Polynomial.eval (α * u) P : ℝ) : ℂ) *
      cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) r volume :=
  ((polyGaussianSchwartz P α).memLp r hr volume).ae_eq
    (ae_of_all _ (polyGaussianSchwartz_apply P α))

private lemma hasDerivAt_poly_mul_gaussian (P : Polynomial ℝ) (α u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Polynomial.eval (α * t) P : ℝ) : ℂ) *
        cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
      ((((α * Polynomial.eval (α * u) P.derivative : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * (u : ℂ) * ((Polynomial.eval (α * u) P : ℝ) : ℂ)) *
        cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) u := by
  have hd_poly : HasDerivAt (fun t : ℝ ↦ ((Polynomial.eval (α * t) P : ℝ) : ℂ))
      (((Polynomial.eval (α * u) P.derivative * α : ℝ) : ℂ)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Polynomial.eval (α * t) P)
        (Polynomial.eval (α * u) P.derivative * α) u := by
      simpa only [Function.comp_def, mul_one] using
        (P.hasDerivAt (α * u)).comp u ((hasDerivAt_id u).const_mul α)
    exact h1.ofReal_comp
  have hd_exp : HasDerivAt (fun t : ℝ ↦ cexp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
      (cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) * (-(2 * (Real.pi : ℂ) * (u : ℂ)))) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have hsq : HasDerivAt (fun t : ℝ ↦ -(Real.pi : ℂ) * (t : ℂ) ^ 2)
        (-(2 * (Real.pi : ℂ) * (u : ℂ))) u := by
      have h1 := (hlin.pow 2).const_mul (-(Real.pi : ℂ))
      convert h1 using 1
      ring
    exact hsq.cexp
  convert hd_poly.mul hd_exp using 1; push_cast; ring

private lemma fourier_hermite_gaussian_raw {p : ℝ} (hp1 : 1 < p) :
    ∀ (k : ℕ) (ξ : ℝ),
      𝓕 (fun u : ℝ ↦ ((Polynomial.eval (Real.sqrt (2 * Real.pi * p) * u)
            (TauCeti.hermiteℝ k) : ℝ) : ℂ) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) ξ =
        (-Complex.I * (Real.sqrt (p - 1) : ℂ)) ^ k *
          ((Polynomial.eval (Real.sqrt (2 * Real.pi * (p / (p - 1))) * ξ)
            (TauCeti.hermiteℝ k) : ℝ) : ℂ) * cexp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set q : ℝ := p / (p - 1)
  set α : ℝ := Real.sqrt (2 * Real.pi * p)
  set β : ℝ := Real.sqrt (2 * Real.pi * q)
  set lam : ℂ := -Complex.I * (Real.sqrt (p - 1) : ℂ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
  have hlam_sq : lam ^ 2 = -((p - 1 : ℝ) : ℂ) := by
    dsimp [lam]; rw [mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hp_sub.le]
    ring
  have hα_β : (Real.sqrt (p - 1) : ℂ) * (β : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hp_sub.le]; congr 1; dsimp [α, q]; congr 1
    field_simp [hp_sub.ne']
  have hlam_β : lam * (β : ℂ) = -Complex.I * (α : ℂ) := by dsimp [lam]; rw [mul_assoc, hα_β]
  let G : ℕ → ℝ → ℂ := fun k u ↦
    ((Polynomial.eval (α * u) (TauCeti.hermiteℝ k) : ℝ) : ℂ) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)
  have hG_int : ∀ k, Integrable (G k) := fun k ↦ integrable_poly_mul_gaussian _ α
  have hG_diff : ∀ k, Differentiable ℝ (G k) := fun k u ↦
    (hasDerivAt_poly_mul_gaussian (TauCeti.hermiteℝ k) α u).differentiableAt
  have hderiv_G : ∀ k, deriv (G k) = fun u ↦
      (((α * Polynomial.eval (α * u) (TauCeti.hermiteℝ k).derivative : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) * (u : ℂ) * ((Polynomial.eval (α * u) (TauCeti.hermiteℝ k) : ℝ) : ℂ)) *
        cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) :=
    fun k ↦ funext fun u ↦ (hasDerivAt_poly_mul_gaussian (TauCeti.hermiteℝ k) α u).deriv
  have hderiv_G_int : ∀ k, Integrable (deriv (G k)) := fun k ↦ by
    let Q : Polynomial ℝ :=
      Polynomial.C α * (TauCeti.hermiteℝ k).derivative.comp (Polynomial.C α * Polynomial.X) -
        Polynomial.C (2 * Real.pi) * Polynomial.X *
          (TauCeti.hermiteℝ k).comp (Polynomial.C α * Polynomial.X)
    refine (integrable_poly_mul_gaussian Q 1).congr (ae_of_all _ fun u ↦ ?_)
    rw [hderiv_G k]; simp only [Q, one_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]; push_cast; ring
  have h_hermite0 : TauCeti.hermiteℝ 0 = 1 :=
    Polynomial.funext fun _ ↦ by simp [TauCeti.eval_hermiteℝ]
  have h_hermite1 : TauCeti.hermiteℝ 1 = Polynomial.X :=
    Polynomial.funext fun _ ↦ by simp [TauCeti.eval_hermiteℝ]
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      intro ξ
      have hg0 : G 0 = fun u : ℝ ↦ cexp (-(Real.pi : ℂ) * (1 : ℂ) * (u : ℂ) ^ 2) := by
        ext u; dsimp only [G]; rw [h_hermite0]; simp
      change 𝓕 (G 0) ξ = _
      rw [hg0, congrFun (fourier_gaussian_pi (b := 1) zero_lt_one) ξ, h_hermite0]; simp
    | 1 =>
      intro ξ
      have hG1_eq : G 1 = (-(α / (2 * Real.pi) : ℂ)) • deriv (G 0) := by
        ext u; rw [Pi.smul_apply, smul_eq_mul, hderiv_G 0]
        simp only [G, h_hermite0, h_hermite1, Polynomial.derivative_one, Polynomial.eval_zero,
          Polynomial.eval_one, Polynomial.eval_X, mul_zero, Complex.ofReal_zero, zero_sub,
          Complex.ofReal_one, mul_one, Complex.ofReal_mul]
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      change 𝓕 (G 1) ξ = _
      rw [hG1_eq, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
        congrFun (Real.fourier_deriv (hG_int 0) (hG_diff 0) (hderiv_G_int 0)) ξ,
        ih 0 (by omega) ξ]
      simp only [h_hermite0, Polynomial.eval_one, Complex.ofReal_one, pow_zero, one_mul, pow_one,
        h_hermite1, Polynomial.eval_X, Complex.ofReal_mul, smul_eq_mul]
      have hcoeff1 : -(α / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) =
          lam * (β : ℂ) * (ξ : ℂ) := by
        rw [hlam_β]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [← mul_assoc (-(α / (2 * (Real.pi : ℂ)))), hcoeff1]; ring
    | m + 2 =>
      intro ξ
      have hrec_deriv : (TauCeti.hermiteℝ (m + 1)).derivative =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * TauCeti.hermiteℝ m := by
        apply Polynomial.funext; intro x
        have hd_eval : HasDerivAt (fun z : ℝ ↦ Polynomial.eval z (TauCeti.hermiteℝ (m + 1)))
            (((m + 1 : ℕ) : ℝ) * Polynomial.eval x (TauCeti.hermiteℝ m)) x := by
          rw [show (fun z : ℝ ↦ Polynomial.eval z (TauCeti.hermiteℝ (m + 1))) =
            fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite (m + 1)) from
            funext (TauCeti.eval_hermiteℝ (m + 1))]
          have hd_int := Polynomial.hasDerivAt_aeval (Polynomial.hermite (m + 1)) x
          rw [Polynomial.derivative_hermite_add_one, map_mul, map_add, map_natCast, map_one,
            ← TauCeti.eval_hermiteℝ] at hd_int
          simpa only [Nat.cast_add, Nat.cast_one] using hd_int
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          ((TauCeti.hermiteℝ (m + 1)).hasDerivAt x).unique hd_eval]
      have hrec_three : ∀ x : ℝ, Polynomial.eval x (TauCeti.hermiteℝ (m + 2)) =
          x * Polynomial.eval x (TauCeti.hermiteℝ (m + 1)) -
            ((m + 1 : ℕ) : ℝ) * Polynomial.eval x (TauCeti.hermiteℝ m) := fun x ↦ by
        rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_add_two]
        simp
      have hGm2_eq : G (m + 2) =
          ((((m + 1 : ℕ) : ℝ) * (p - 1) : ℝ) : ℂ) • G m +
            (-(p / α : ℝ) : ℂ) • deriv (G (m + 1)) := by
        ext u; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          hderiv_G (m + 1)]
        dsimp only [G]; rw [hrec_three (α * u), hrec_deriv, Polynomial.eval_mul, Polynomial.eval_C]
        have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        have hsq_c : (α : ℂ) ^ 2 = 2 * (Real.pi : ℂ) * (p : ℂ) := by exact_mod_cast hα_sq
        push_cast; field_simp [hα_c]
        linear_combination (u : ℂ) *
          ((Polynomial.eval (α * u) (TauCeti.hermiteℝ (m + 1)) : ℝ) : ℂ) * hsq_c
      change 𝓕 (G (m + 2)) ξ = _
      have hm_smul : Integrable (((((m + 1 : ℕ) : ℝ) * (p - 1) : ℝ) : ℂ) • G m) :=
        (hG_int m).smul _
      have hd_smul : Integrable ((-(p / α : ℝ) : ℂ) • deriv (G (m + 1))) :=
        (hderiv_G_int (m + 1)).smul _
      rw [hGm2_eq, congrFun (hm_smul.fourier_add hd_smul) ξ,
        Pi.add_apply, Real.fourier_const_smul, Real.fourier_const_smul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        congrFun (Real.fourier_deriv (hG_int (m + 1)) (hG_diff (m + 1)) (hderiv_G_int (m + 1))) ξ,
        ih m (by omega) ξ, ih (m + 1) (by omega) ξ]
      simp only [smul_eq_mul]
      have hcoeff2 : (-(p / α : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) =
          lam * ((β * ξ : ℝ) : ℂ) := by
        have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        have hsq_c : (α : ℂ) ^ 2 = 2 * (Real.pi : ℂ) * (p : ℂ) := by exact_mod_cast hα_sq
        push_cast; rw [← mul_assoc lam (β : ℂ), hlam_β]; field_simp [hα_c]; rw [hsq_c]; ring
      rw [← mul_assoc (-(p / α : ℝ) : ℂ) (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)), hcoeff2,
        show ((((m + 1 : ℕ) : ℝ) * (p - 1) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (-lam ^ 2) by
          rw [hlam_sq]; push_cast; ring,
        hrec_three (β * ξ)]
      push_cast; ring

/-- **Asymmetric Hermite–Gaussian Fourier scaling identity**: for `1 < p` and
`q = p / (p - 1)`, the Fourier transform on `ℝ` maps `u ↦ h_k(√(2πp) u) e^{-π u^2}` to
`ξ ↦ (-I √(p - 1))^k h_k(√(2πq) ξ) e^{-π ξ^2}`. -/
theorem fourier_normHermite_gaussian {p : ℝ} (hp1 : 1 < p) (k : ℕ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (normHermite k (Real.sqrt (2 * Real.pi * p) * u) : ℂ) *
        cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) ξ =
      (-Complex.I * (Real.sqrt (p - 1) : ℂ)) ^ k *
        (normHermite k (Real.sqrt (2 * Real.pi * (p / (p - 1))) * ξ) : ℂ) *
        cexp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  have hfun : (fun u : ℝ ↦ (normHermite k (Real.sqrt (2 * Real.pi * p) * u) : ℂ) *
        cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) =
      (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        fun u : ℝ ↦ ((Polynomial.eval (Real.sqrt (2 * Real.pi * p) * u)
          (TauCeti.hermiteℝ k) : ℝ) : ℂ) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
    ext u; rw [Pi.smul_apply, smul_eq_mul, normHermite_eq_eval_hermiteℝ, div_eq_mul_inv]
    push_cast; ring
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_hermite_gaussian_raw hp1 k ξ, normHermite_eq_eval_hermiteℝ, div_eq_mul_inv]
  push_cast; ring

end HermiteFourierScaling

end MeasureTheory
