module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.Airy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Modified Bessel Functions of the First Kind

Complex and real analytic theory of the modified Bessel function of the first kind `I_ν`, building
directly on `TauCeti.Analysis.SpecialFunctions.BesselI`.

## Main declarations

* `Complex.besselI`, `Complex.besselI_def`, `Complex.besselI_ofReal_re`,
  `Complex.besselI_intCast_ofReal_re`: complex modified Bessel function of the first kind
  `I_ν(z) = (z / 2)^ν ₀F̃₁(-; ν + 1; (z / 2)^2)` and real-part bridge to `Real.besselI`.
* `Complex.besselI_zero`, `Complex.hasSum_besselI`, `Complex.hasSum_besselI_natCast`,
  `Complex.analyticAt_besselI`, `Complex.analyticOnNhd_besselI`, `Complex.differentiableAt_besselI`,
  `Complex.besselI_int_neg`, `Complex.besselI_neg_int`, `Complex.analyticAt_besselI_int`,
  `Complex.analyticOnNhd_besselI_int`, `Complex.differentiable_besselI_int`: origin value, power
  series, holomorphy on `Complex.slitPlane`, entireness, and symmetries for integer orders.
* `Complex.two_mul_self_mul_besselI`, `Complex.hasDerivAt_cpow_neg_mul_besselI`,
  `Complex.hasDerivAt_besselI`, `Complex.hasDerivAt_besselI_div`, `Complex.deriv_besselI`,
  `Complex.deriv_besselI_eq_add_div`, `Complex.hasDerivAt_besselI_int`,
  `Complex.deriv_besselI_int_eq_add_div`, `Complex.sq_mul_deriv_deriv_besselI_sub`,
  `Complex.sq_mul_deriv_deriv_besselI_int_sub`: contiguous recurrence, derivatives, and the complex
  modified Bessel differential equation.
* `Real.ofReal_besselI_of_nonneg`, `Real.ofReal_besselI_of_pos`, `Real.ofReal_besselI_intCast`,
  `Real.besselI_neg_int`, `Real.besselI_int_neg`, `Real.contDiff_besselI_int`,
  `Real.two_mul_self_mul_besselI`, `Real.hasDerivAt_besselI_div`, `Real.deriv_besselI`,
  `Real.deriv_besselI_eq_add_div`, `Real.hasDerivAt_besselI_int`,
  `Real.deriv_besselI_int_eq_add_div`, `Real.sq_mul_deriv_deriv_besselI_sub`,
  `Real.sq_mul_deriv_deriv_besselI_int_sub`: real-complex compatibility, integer-order symmetries
  and global smoothness, contiguous recurrence, derivatives, and the real modified Bessel
  differential equation.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

/-! ### Complex modified Bessel function `Complex.besselI` and differential equation -/

namespace Complex

/-- The complex modified Bessel function of the first kind
`I_ν(z) = (z / 2)^ν * regularizedHGFun 0 {ν + 1} ((z / 2)^2)`. -/
@[pp_nodot]
def besselI (ν z : ℂ) : ℂ :=
  (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2)

/-- Unfolds `Complex.besselI` to `(z / 2)^ν * regularizedHGFun 0 {ν + 1} ((z / 2)^2)`. -/
theorem besselI_def (ν z : ℂ) :
    besselI ν z = (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by rfl

/-- Along the real axis, `(Complex.besselI ν x).re` coincides with `Real.besselI ν x`. -/
@[simp, grind =]
theorem besselI_ofReal_re (ν x : ℝ) : (besselI (ν : ℂ) (x : ℂ)).re = Real.besselI ν x := by
  rw [besselI_def, Real.besselI_def]

/-- Integer-order real-part compatibility `(Complex.besselI n x).re = Real.besselI n x`. -/
@[simp, grind =]
theorem besselI_intCast_ofReal_re (n : ℤ) (x : ℝ) :
    (besselI (n : ℂ) (x : ℂ)).re = Real.besselI n x := by
  simpa using besselI_ofReal_re (n : ℝ) x

/-- Origin evaluation `Complex.besselI ν 0 = if ν = 0 then 1 else 0`. -/
@[simp, grind =]
theorem besselI_zero (ν : ℂ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h <;> simp [besselI_def, h, regularizedHGFunCoeff]

/-- Power-series representation of `Complex.besselI ν z`. -/
theorem hasSum_besselI (ν z : ℂ) :
    HasSum (fun j : ℕ ↦ (z / 2) ^ (2 * (j : ℂ) + ν) /
      (j.factorial * Gamma (j + ν + 1))) (besselI ν z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [besselI_zero]
    split_ifs with hν
    · subst hν
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext j; rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; simp [hj.ne']]
    · refine hasSum_zero.congr_fun fun j ↦ ?_
      rw [zero_div]
      by_cases h : 2 * (j : ℂ) + ν = 0
      · have hj : (j : ℂ) + ν + 1 = -((j - 1 : ℕ) : ℂ) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd (by simpa using h) hν
          · have hj1 : 1 ≤ j := hj; push_cast [hj1]; linear_combination h
        rw [hj, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      · rw [zero_cpow h, zero_div]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [besselI_def]
  refine ((hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) ((z / 2) ^ 2)).mul_left
    ((z / 2) ^ ν)).congr_fun fun j ↦ ?_
  have hcast : 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, cpow_add _ _ hz2, cpow_natCast, pow_mul, regularizedHGFunCoeff_zero_singleton,
    show (j : ℂ) + ν + 1 = ν + 1 + j by ring]
  ring

/-- Factorial power-series representation of `Complex.besselI n z` for `n : ℕ`. -/
theorem hasSum_besselI_natCast (n : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ ↦ (z / 2) ^ (2 * j + n) /
      (j.factorial * (j + n).factorial)) (besselI n z) := by
  refine (hasSum_besselI (n : ℂ) z).congr_fun fun j ↦ ?_
  have hcast : ((2 * j + n : ℕ) : ℂ) = 2 * (j : ℂ) + n := by push_cast; ring
  have hgam : Gamma ((j : ℂ) + n + 1) = ((j + n).factorial : ℂ) := by
    rw [show (j : ℂ) + n + 1 = ((j + n : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  rw [← hcast, cpow_natCast, hgam]

/-- `Complex.besselI ν` is analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem analyticAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ (besselI ν) z := by
  have hz2 : z / 2 ∈ slitPlane := by simpa [slitPlane] using hz
  have h : AnalyticAt ℂ (fun w ↦ (w / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2)) z := by
    fun_prop (disch := exact hz2)
  have heq : besselI ν = fun w ↦ (w / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2) :=
    funext (besselI_def ν)
  rwa [heq]

/-- `Complex.besselI ν` is analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_besselI (ν : ℂ) : AnalyticOnNhd ℂ (besselI ν) slitPlane :=
  fun _ hz ↦ analyticAt_besselI ν hz

/-- `Complex.besselI ν` is complex-differentiable at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem differentiableAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (besselI ν) z :=
  (analyticAt_besselI ν hz).differentiableAt

/-- Integer-order parity `I_n(-z) = (-1)^n I_n(z)` for `n : ℤ` and `z : ℂ`. -/
theorem besselI_int_neg (n : ℤ) (z : ℂ) : besselI n (-z) = (-1) ^ n * besselI n z := by
  simp [besselI_def, ← mul_assoc, neg_div, ← mul_zpow]

/-- Integer-order symmetry `I_{-n}(z) = I_n(z)` for `n : ℤ` and `z : ℂ`. -/
theorem besselI_neg_int (n : ℤ) (z : ℂ) : besselI (-n) z = besselI n z := by
  wlog! hn : 0 ≤ n
  · specialize this (-n) z (by simpa using hn.le)
    simpa only [Int.cast_neg, neg_neg] using this.symm
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  push_cast
  have hpow : (z / 2) ^ (m : ℂ) = (z / 2) ^ (-m : ℂ) * ((z / 2) ^ 2) ^ m := by
    by_cases hz : z = 0
    · by_cases hm : m = 0 <;> simp [hz, hm]
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
    rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ hz2]
    congr 1; push_cast; ring
  rw [besselI_def, besselI_def, regularizedHGFun_zero_singleton_neg_nat_add_one, ← mul_assoc,
    ← hpow]

/-- For `n : ℤ`, `Complex.besselI n` is entire on `ℂ`. -/
@[fun_prop]
theorem analyticAt_besselI_int (n : ℤ) (z : ℂ) : AnalyticAt ℂ (besselI n) z := by
  wlog! hn : 0 ≤ n
  · specialize this (-n) z (by simpa using hn.le)
    have heq : besselI (n : ℂ) = besselI ((-n : ℤ) : ℂ) :=
      funext fun w ↦ by rw [Int.cast_neg, besselI_neg_int]
    rwa [heq]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h : AnalyticAt ℂ (fun w ↦ (w / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 1} ((w / 2) ^ 2)) z :=
    by fun_prop
  have heq : besselI ((m : ℤ) : ℂ) = fun w ↦
      (w / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 1} ((w / 2) ^ 2) := by
    ext w; rw [Int.cast_natCast, besselI_def, cpow_natCast]
  rwa [heq]

/-- For `n : ℤ`, `Complex.besselI n` is analytic on `Set.univ`. -/
@[fun_prop]
theorem analyticOnNhd_besselI_int (n : ℤ) : AnalyticOnNhd ℂ (besselI n) univ :=
  fun z _ ↦ analyticAt_besselI_int n z

/-- For `n : ℤ`, `Complex.besselI n` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_besselI_int (n : ℤ) : Differentiable ℂ (besselI n) :=
  fun z ↦ (analyticAt_besselI_int n z).differentiableAt

/-- Contiguous recurrence `2 ν I_ν(z) = z (I_{ν - 1}(z) - I_{ν + 1}(z))` for `ν, z : ℂ`. -/
theorem two_mul_self_mul_besselI (ν z : ℂ) :
    2 * ν * besselI ν z = z * (besselI (ν - 1) z - besselI (ν + 1) z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [besselI_zero]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hrec := regularizedHGFun_zero_singleton_eq_mul_add_mul ν ((z / 2) ^ 2)
  have hp_sub : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring, cpow_add _ _ hz2, cpow_one]
  have hp_add : (z / 2) ^ ν * (z / 2) ^ 2 = (z / 2) ^ (ν + 1) * (z / 2) := by
    conv_rhs => rw [cpow_add _ _ hz2, cpow_one]
    ring
  rw [besselI_def, besselI_def, besselI_def, sub_add_cancel, show ν + 1 + 1 = ν + 2 by ring]
  linear_combination -2 * (z / 2) ^ ν * hrec +
    2 * regularizedHGFun 0 {ν} ((z / 2) ^ 2) * hp_sub -
    2 * regularizedHGFun 0 {ν + 2} ((z / 2) ^ 2) * hp_add

/-- Derivative of `(z / 2)^(-ν) I_ν(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_cpow_neg_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (w / 2) ^ (-ν) * besselI ν w)
      ((z / 2) ^ (-ν) * besselI (ν + 1) z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hq : HasDerivAt (fun w : ℂ ↦ (w / 2) ^ 2) (z / 2) z :=
    (((hasDerivAt_id' z).div_const 2).pow 2).congr_deriv (by ring)
  have hF := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) ((z / 2) ^ 2)).comp z hq
  have hev : (regularizedHGFun 0 {ν + 1} ∘ fun w : ℂ ↦ (w / 2) ^ 2) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (w / 2) ^ (-ν) * besselI ν w := by
    filter_upwards [eventually_ne_nhds hz0] with w hw
    have hw2 : w / 2 ≠ 0 := div_ne_zero hw two_ne_zero
    dsimp only [Function.comp_apply]
    rw [besselI_def, ← mul_assoc, ← cpow_add _ _ hw2, neg_add_cancel, cpow_zero, one_mul]
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [besselI_def, ← mul_assoc, ← cpow_add _ _ hz2, show -ν + (ν + 1) = 1 by ring, cpow_one]
  ring

/-- Derivative `I_ν'(z) = I_{ν + 1}(z) + (ν / z) I_ν(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (besselI (ν + 1) z + ν / z * besselI ν z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hpow := ((hasDerivAt_id' z).div_const (2 : ℂ)).cpow_const (c := ν)
    (by simpa [slitPlane] using hz)
  have hq : HasDerivAt (fun w : ℂ ↦ (w / 2) ^ 2) (z / 2) z :=
    (((hasDerivAt_id' z).div_const 2).pow 2).congr_deriv (by ring)
  have hF := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) ((z / 2) ^ 2)).comp z hq
  refine ((hpow.mul hF).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [besselI_def])).congr_deriv ?_
  have hp1 : (z / 2) ^ (ν - 1) * (1 / 2) = z⁻¹ * (z / 2) ^ ν := by
    have h1 : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by ring, cpow_add _ _ hz2, cpow_one]
    rw [h1]; field_simp [hz0]
  have hp2 : (z / 2) ^ ν * (z / 2) = (z / 2) ^ (ν + 1) := by rw [cpow_add _ _ hz2, cpow_one]
  simp only [Function.comp_apply, one_div] at hp1 ⊢
  rw [besselI_def, besselI_def]
  linear_combination ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) * hp1 +
    regularizedHGFun 0 {ν + 1 + 1} ((z / 2) ^ 2) * hp2

/-- Symmetric derivative `I_ν'(z) = (I_{ν - 1}(z) + I_{ν + 1}(z)) / 2` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselI_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) ((besselI (ν - 1) z + besselI (ν + 1) z) / 2) z := by
  refine (hasDerivAt_besselI ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]; linear_combination two_mul_self_mul_besselI ν z

/-- Formula `deriv (Complex.besselI ν) z = I_{ν + 1}(z) + (ν / z) I_ν(z)` on `slitPlane`. -/
theorem deriv_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = besselI (ν + 1) z + ν / z * besselI ν z :=
  (hasDerivAt_besselI ν hz).deriv

/-- Formula `deriv (Complex.besselI ν) z = (I_{ν - 1}(z) + I_{ν + 1}(z)) / 2` on `slitPlane`. -/
theorem deriv_besselI_eq_add_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = (besselI (ν - 1) z + besselI (ν + 1) z) / 2 :=
  (hasDerivAt_besselI_div ν hz).deriv

/-- For `n : ℤ`, `Complex.besselI n` has derivative `(I_{n - 1}(z) + I_{n + 1}(z)) / 2` on `ℂ`. -/
theorem hasDerivAt_besselI_int (n : ℤ) (z : ℂ) :
    HasDerivAt (besselI n) ((besselI ((n : ℂ) - 1) z + besselI ((n : ℂ) + 1) z) / 2) z := by
  refine (analyticAt_besselI_int n z).differentiableAt.hasDerivAt.congr_deriv ?_
  by_cases hz : z ∈ slitPlane
  · exact deriv_besselI_eq_add_div n hz
  have him : z.im = 0 := by rw [mem_slitPlane_iff, not_or, not_ne_iff] at hz; exact hz.2
  have hcontL : ContinuousAt (deriv (besselI n)) z :=
    (analyticAt_besselI_int n z).deriv.continuousAt
  have hcontR : ContinuousAt
      (fun w : ℂ ↦ (besselI ((n : ℂ) - 1) w + besselI ((n : ℂ) + 1) w) / 2) z := by
    rw [show (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) by push_cast; ring,
      show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
    exact ((analyticAt_besselI_int (n - 1) z).continuousAt.add
      (analyticAt_besselI_int (n + 1) z).continuousAt).div_const 2
  let seq : ℕ → ℂ := fun k ↦ z + (((k : ℝ) + 1)⁻¹ : ℂ) * I
  have htend : Tendsto seq atTop (𝓝 z) := by
    simpa [seq] using tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I)
  have hmem (k : ℕ) : seq k ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (by simp [seq, him, Nat.cast_add_one_ne_zero]))
  exact tendsto_nhds_unique (hcontL.tendsto.comp htend)
    ((hcontR.tendsto.comp htend).congr fun k ↦ (deriv_besselI_eq_add_div (n : ℂ) (hmem k)).symm)

/-- Symmetric derivative formula for `Complex.besselI n` (`n : ℤ`) at every `z : ℂ`. -/
theorem deriv_besselI_int_eq_add_div (n : ℤ) (z : ℂ) :
    deriv (besselI n) z = (besselI ((n : ℂ) - 1) z + besselI ((n : ℂ) + 1) z) / 2 :=
  (hasDerivAt_besselI_int n z).deriv

/-- **Modified Bessel differential equation** for `Complex.besselI ν` on `Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_besselI_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselI ν)) z + z * deriv (besselI ν) z -
      (z ^ 2 + ν ^ 2) * besselI ν z = 0 := by
  have hev : deriv (besselI ν) =ᶠ[𝓝 z] fun w ↦ (besselI (ν - 1) w + besselI (ν + 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using deriv_besselI_eq_add_div ν hw
  have hd2 := (((hasDerivAt_besselI_div (ν - 1) hz).add
    (hasDerivAt_besselI_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselI ν z
  have hm := two_mul_self_mul_besselI (ν - 1) z
  have hp := two_mul_self_mul_besselI (ν + 1) z
  rw [hd2.deriv, deriv_besselI_eq_add_div ν hz]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -z / 4 * hm + z / 4 * hp - ν / 2 * h0

/-- **Modified Bessel differential equation** for integer order `n : ℤ` at every `z : ℂ`. -/
theorem sq_mul_deriv_deriv_besselI_int_sub (n : ℤ) (z : ℂ) :
    z ^ 2 * deriv (deriv (besselI n)) z + z * deriv (besselI n) z -
      (z ^ 2 + (n : ℂ) ^ 2) * besselI n z = 0 := by
  have hm_cast : (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) := by push_cast; ring
  have hp_cast : (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) := by push_cast; ring
  have hfun : deriv (besselI n) = fun w ↦
      (besselI ((n - 1 : ℤ) : ℂ) w + besselI ((n + 1 : ℤ) : ℂ) w) / 2 := by
    ext w; rw [deriv_besselI_int_eq_add_div, hm_cast, hp_cast]
  have hd2 : HasDerivAt (deriv (besselI n))
      (((besselI (((n - 1 : ℤ) : ℂ) - 1) z + besselI (((n - 1 : ℤ) : ℂ) + 1) z) / 2 +
        (besselI (((n + 1 : ℤ) : ℂ) - 1) z + besselI (((n + 1 : ℤ) : ℂ) + 1) z) / 2) / 2) z := by
    rw [hfun]
    exact ((hasDerivAt_besselI_int (n - 1) z).add (hasDerivAt_besselI_int (n + 1) z)).div_const 2
  have h0 := two_mul_self_mul_besselI (n : ℂ) z
  have hm := two_mul_self_mul_besselI ((n : ℂ) - 1) z
  have hp := two_mul_self_mul_besselI ((n : ℂ) + 1) z
  rw [hd2.deriv, deriv_besselI_int_eq_add_div n z, ← hm_cast, ← hp_cast]
  rw [show (n : ℂ) - 1 + 1 = n by ring] at hm ⊢
  rw [show (n : ℂ) + 1 - 1 = n by ring] at hp ⊢
  linear_combination -z / 4 * hm + z / 4 * hp - (n : ℂ) / 2 * h0

end Complex

/-! ### Real extensions for `Real.besselI`: compatibility, symmetries, and differential equation -/

namespace Real

/-- For `0 ≤ x`, `(Real.besselI ν x : ℂ) = Complex.besselI ν x`. -/
theorem ofReal_besselI_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (besselI ν x : ℂ) = Complex.besselI ν x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · by_cases h : ν = 0 <;> simp [h]
  have hx2 : 0 ≤ x / 2 := by positivity
  have hF_im := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) ((x / 2) ^ 2)
  rw [besselI_eq_rpow_mul, Complex.besselI_def, Complex.ofReal_mul, Complex.ofReal_cpow hx2]
  push_cast at hF_im ⊢; congr 1; exact Complex.ext rfl hF_im.symm

/-- For `0 < x`, `(Real.besselI ν x : ℂ) = Complex.besselI ν x`. -/
theorem ofReal_besselI_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselI ν x : ℂ) = Complex.besselI ν x :=
  ofReal_besselI_of_nonneg ν hx.le

/-- For `n : ℤ` and every `x : ℝ`, `(Real.besselI n x : ℂ) = Complex.besselI n x`. -/
theorem ofReal_besselI_intCast (n : ℤ) (x : ℝ) :
    (besselI n x : ℂ) = Complex.besselI n x := by
  have hF_im := Complex.regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) + 1) ((x / 2) ^ 2)
  have him : (Complex.besselI (n : ℂ) (x : ℂ)).im = 0 := by
    rw [Complex.besselI_def, Complex.cpow_intCast]
    have hzpow : (((x : ℂ) / 2) ^ n).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_zpow]
      exact Complex.ofReal_im _
    push_cast at hF_im; rw [Complex.mul_im, hF_im, hzpow, mul_zero, zero_mul, add_zero]
  exact Complex.ext (by simp) him.symm

/-- Integer-order symmetry `I_{-n}(x) = I_n(x)` for `n : ℤ` and `x : ℝ`. -/
theorem besselI_neg_int (n : ℤ) (x : ℝ) : besselI (-n) x = besselI n x := by
  have h := congrArg Complex.re (Complex.besselI_neg_int n (x : ℂ))
  simpa [← Complex.ofReal_intCast, ← Complex.ofReal_neg] using h

/-- Integer-order parity `I_n(-x) = (-1)^n I_n(x)` for `n : ℤ` and `x : ℝ`. -/
theorem besselI_int_neg (n : ℤ) (x : ℝ) : besselI n (-x) = (-1 : ℝ) ^ n * besselI n x := by
  have h := congrArg Complex.re (Complex.besselI_int_neg n (x : ℂ))
  rw [← ofReal_besselI_intCast, show (-1 : ℂ) ^ n * (besselI n x : ℂ) =
    (((-1 : ℝ) ^ n * besselI n x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h
  simpa [← Complex.ofReal_neg] using h

/-- For `n : ℤ`, `Real.besselI n` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselI_int (n : ℤ) : ContDiff ℝ ∞ (besselI n) := by
  have heq : besselI n = fun x : ℝ ↦
      Complex.reCLM (Complex.besselI (n : ℂ) (Complex.ofRealCLM x)) :=
    funext fun x ↦ by simp
  rw [heq]
  exact Complex.reCLM.contDiff.comp
    (((Complex.analyticOnNhd_besselI_int n).contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

/-- Contiguous recurrence `2 ν I_ν(x) = x (I_{ν - 1}(x) - I_{ν + 1}(x))` for `ν, x : ℝ`. -/
theorem two_mul_self_mul_besselI (ν x : ℝ) :
    2 * ν * besselI ν x = x * (besselI (ν - 1) x - besselI (ν + 1) x) := by
  have h := congrArg Complex.re (Complex.two_mul_self_mul_besselI (ν : ℂ) (x : ℂ))
  have hsub : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, hadd, show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.besselI_ofReal_re, Complex.besselI_ofReal_re, Complex.besselI_ofReal_re] at h
  exact h

/-- Symmetric derivative `I_ν'(x) = (I_{ν - 1}(x) + I_{ν + 1}(x)) / 2` for `x ≠ 0`. -/
theorem hasDerivAt_besselI_div (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselI ν) ((besselI (ν - 1) x + besselI (ν + 1) x) / 2) x := by
  refine (hasDerivAt_besselI ν hx).congr_deriv ?_
  linear_combination -(besselI_sub_besselI ν hx) / 2

/-- Formula `deriv (Real.besselI ν) x = I_{ν + 1}(x) + (ν / x) I_ν(x)` for `x ≠ 0`. -/
theorem deriv_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (besselI ν) x = besselI (ν + 1) x + ν / x * besselI ν x :=
  (hasDerivAt_besselI ν hx).deriv

/-- Formula `deriv (Real.besselI ν) x = (I_{ν - 1}(x) + I_{ν + 1}(x)) / 2` for `x ≠ 0`. -/
theorem deriv_besselI_eq_add_div (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (besselI ν) x = (besselI (ν - 1) x + besselI (ν + 1) x) / 2 :=
  (hasDerivAt_besselI_div ν hx).deriv

/-- For `n : ℤ` and `x : ℝ`, `Real.besselI n` has derivative `(I_{n - 1}(x) + I_{n + 1}(x)) / 2`. -/
theorem hasDerivAt_besselI_int (n : ℤ) (x : ℝ) :
    HasDerivAt (besselI n) ((besselI ((n : ℝ) - 1) x + besselI ((n : ℝ) + 1) x) / 2) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_besselI_int n (x : ℂ)).comp_ofReal
  have hsub : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  refine (hc.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp)).congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  rw [hsub, hadd, Complex.div_ofNat_re, Complex.add_re,
    Complex.besselI_ofReal_re, Complex.besselI_ofReal_re]

/-- Symmetric derivative formula for `Real.besselI n` (`n : ℤ`) at every `x : ℝ`. -/
theorem deriv_besselI_int_eq_add_div (n : ℤ) (x : ℝ) :
    deriv (besselI n) x = (besselI ((n : ℝ) - 1) x + besselI ((n : ℝ) + 1) x) / 2 :=
  (hasDerivAt_besselI_int n x).deriv

/-- **Modified Bessel differential equation** for `Real.besselI ν` at every `x ≠ 0`. -/
theorem sq_mul_deriv_deriv_besselI_sub (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x ^ 2 * deriv (deriv (besselI ν)) x + x * deriv (besselI ν) x -
      (x ^ 2 + ν ^ 2) * besselI ν x = 0 := by
  have hev : deriv (besselI ν) =ᶠ[𝓝 x] fun y ↦ (besselI (ν - 1) y + besselI (ν + 1) y) / 2 := by
    filter_upwards [eventually_ne_nhds hx] with y hy using deriv_besselI_eq_add_div ν hy
  have hd2 := (((hasDerivAt_besselI_div (ν - 1) hx).add
    (hasDerivAt_besselI_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselI ν x
  have hm := two_mul_self_mul_besselI (ν - 1) x
  have hp := two_mul_self_mul_besselI (ν + 1) x
  rw [hd2.deriv, deriv_besselI_eq_add_div ν hx]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -x / 4 * hm + x / 4 * hp - ν / 2 * h0

/-- **Modified Bessel differential equation** for integer order `n : ℤ` at every `x : ℝ`. -/
theorem sq_mul_deriv_deriv_besselI_int_sub (n : ℤ) (x : ℝ) :
    x ^ 2 * deriv (deriv (besselI n)) x + x * deriv (besselI n) x -
      (x ^ 2 + (n : ℝ) ^ 2) * besselI n x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · by_cases hn : (n : ℝ) = 0 <;> simp [hn]
  · exact sq_mul_deriv_deriv_besselI_sub (n : ℝ) hx

end Real

end
