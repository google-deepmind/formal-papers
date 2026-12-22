module

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Complex Modified Complementary Error Function and Sectorial Asymptotics

This module defines the `m`-th modified complementary error function `Complex.modifiedErfc m z`,
which subtracts the first `m` terms of the Poincar\'e asymptotic series from `Complex.erfc z`:
`modifiedErfc m z = erfc z - (exp (-z ^ 2) / √π) * ∑ r < m, (-1)^r * (1/2)_r / z^(2r + 1)`.
It establishes the algebraic, reflection, conjugation, and real-axis identities, derives the
telescoping complex derivative and holomorphy away from the origin, proves the rotated-ray
improper integral representation on the open sector `|z.arg| < 3 * π / 4`, deduces uniform
all-orders `O(exp (-z ^ 2) / z ^ (2 * m + 1))` remainder bounds and asymptotic equivalences on
closed subsectors `|z.arg| ≤ 3 * π / 4 - δ`, and provides concrete witnesses and Stokes-boundary
sharpness counterexamples along `arg z = π` and `arg z = 3 * π / 4`.

## Main declarations

* `Complex.ascPochhammer_half_eq_erfcAsympCoeff`: bridge between `(ascPochhammer ℂ r).eval
  (1 / 2 : ℂ)` and `TauCeti.Real.erfcAsympCoeff r`.
* `Complex.modifiedErfc`, `Complex.modifiedErfc_def`, `Complex.modifiedErfc_zero`,
  `Complex.modifiedErfc_zero_right`, `Complex.modifiedErfc_succ`, `Complex.modifiedErfc_neg`,
  `Complex.modifiedErfc_conj`, `Complex.modifiedErfc_conj_re`, `Complex.modifiedErfc_ofReal`:
  core definition, recurrence, reflection symmetry across `0`, Schwarz reflection, and real-axis
  compatibility.
* `Complex.hasDerivAt_modifiedErfc`, `Complex.deriv_modifiedErfc`,
  `Complex.differentiableAt_modifiedErfc`, `Complex.differentiableOn_modifiedErfc`,
  `Complex.analyticAt_modifiedErfc`, `Complex.analyticOnNhd_modifiedErfc`,
  `Complex.continuousAt_modifiedErfc`, `Complex.continuousOn_modifiedErfc`: telescoping
  derivative and holomorphy on `ℂ \ {0}`.
* `Complex.abs_arg_exp_neg_I_div_three_lt`, `Complex.re_sq_exp_neg_I_div_three_pos`,
  `Complex.abs_arg_mul_exp_neg_I_div_three_lt`, `Complex.re_mul_exp_neg_I_div_three_pos`,
  `Complex.add_mul_exp_neg_I_div_three_ne_zero`, `Complex.tendsto_modifiedErfc_ray_atTop`,
  `Complex.integrableOn_exp_neg_sq_div_ray`, `Complex.modifiedErfc_eq_integral_ray`: rotated-ray
  geometry, decay along `z + t * exp (-I * z.arg / 3)`, and improper ray integral representation
  on `|z.arg| < 3 * π / 4`.
* `Complex.exists_norm_add_mul_ray_ge`, `Complex.exists_re_mul_ray_ge`,
  `Complex.exists_norm_modifiedErfc_le`, `Complex.exists_norm_modifiedErfc_sub_leading_le`,
  `Complex.isBigO_modifiedErfc`, `Complex.isBigO_modifiedErfc_sub_leading`,
  `Complex.isEquivalent_modifiedErfc`, `Complex.isEquivalent_erfc`: closed-subsector uniform
  bounds, `IsBigO` remainders, and `IsEquivalent` asymptotics on `|z.arg| ≤ 3 * π / 4 - δ`.
* `Complex.modifiedErfc_one_zero`, `Complex.modifiedErfc_neg_one_pos`,
  `Complex.tendsto_modifiedErfc_neg_real`, `Complex.not_exists_uniform_bound_modifiedErfc_neg_real`,
  `Complex.tendsto_modifiedErfc_three_pi_div_four`,
  `Complex.not_exists_uniform_bound_modifiedErfc_closed_sector`: concrete evaluations and
  sharpness witnesses along the negative real axis and the Stokes ray `arg z = 3 * π / 4`.

## References

* R B Paris, *An asymptotic approximation for the Riemann zeta function revisited*,
  arXiv:2203.07863 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Definition, algebraic identities, symmetries, and real-axis compatibility -/

/-- Bridge between the complex rising factorial `(1 / 2)_r` and `TauCeti.Real.erfcAsympCoeff r`. -/
theorem ascPochhammer_half_eq_erfcAsympCoeff (r : ℕ) :
    (ascPochhammer ℂ r).eval (1 / 2 : ℂ) = (TauCeti.Real.erfcAsympCoeff r : ℂ) := by
  induction r with
  | zero =>
    simp [TauCeti.Real.erfcAsympCoeff_zero]
  | succ r ih =>
    rw [ascPochhammer_succ_eval, ih, TauCeti.Real.erfcAsympCoeff_succ]
    push_cast
    ring

/-- The `m`-th modified complementary error function:
`modifiedErfc m z = erfc z - exp (-z ^ 2) / √π * ∑ r < m, (-1) ^ r * (1 / 2)_r / z ^ (2 * r + 1)`.
-/
def modifiedErfc (m : ℕ) (z : ℂ) : ℂ :=
  erfc z - Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
    ∑ r ∈ Finset.range m,
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) / z ^ (2 * r + 1)

/-- Defining formula for `Complex.modifiedErfc`. -/
theorem modifiedErfc_def (m : ℕ) (z : ℂ) :
    modifiedErfc m z = erfc z - Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
      ∑ r ∈ Finset.range m,
        (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) / z ^ (2 * r + 1) := rfl

/-- At `m = 0`, `Complex.modifiedErfc 0 z` reduces to `Complex.erfc z`. -/
@[simp, grind =]
theorem modifiedErfc_zero (z : ℂ) : modifiedErfc 0 z = erfc z := by
  simp [modifiedErfc_def]

/-- Value of `Complex.modifiedErfc` at the origin under `/ 0 = 0` totalization:
`modifiedErfc m 0 = 1`. -/
@[simp, grind =]
theorem modifiedErfc_zero_right (m : ℕ) : modifiedErfc m 0 = 1 := by
  simp [modifiedErfc_def]

/-- One-step asymptotic recurrence for `Complex.modifiedErfc`. -/
theorem modifiedErfc_succ (m : ℕ) (z : ℂ) :
    modifiedErfc (m + 1) z = modifiedErfc m z -
      Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
        ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / z ^ (2 * m + 1)) := by
  simp only [modifiedErfc_def, Finset.sum_range_succ, mul_add]
  ring

/-- Global reflection symmetry of `Complex.modifiedErfc`:
`modifiedErfc m (-z) = 2 - modifiedErfc m z` for all `m : ℕ` and all `z : ℂ` (including `z = 0`).
-/
@[simp, grind =]
theorem modifiedErfc_neg (m : ℕ) (z : ℂ) : modifiedErfc m (-z) = 2 - modifiedErfc m z := by
  rw [modifiedErfc_def, modifiedErfc_def, erfc_neg, neg_sq]
  have hsum :
      ∑ r ∈ Finset.range m,
          (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) / (-z) ^ (2 * r + 1) =
        -∑ r ∈ Finset.range m,
          (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) / z ^ (2 * r + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Odd.neg_pow ⟨r, rfl⟩ z, div_neg]
  rw [hsum]
  ring

/-- Schwarz reflection for `Complex.modifiedErfc`:
`modifiedErfc m (conj z) = conj (modifiedErfc m z)`. -/
theorem modifiedErfc_conj (m : ℕ) (z : ℂ) :
    modifiedErfc m (starRingEnd ℂ z) = starRingEnd ℂ (modifiedErfc m z) := by
  rw [modifiedErfc_def, modifiedErfc_def, erfc_conj, map_sub, map_mul, map_div₀, ← Complex.exp_conj,
    map_neg, map_pow, Complex.conj_ofReal, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_div₀, map_mul, map_pow, map_neg, map_one, map_pow,
    ascPochhammer_half_eq_erfcAsympCoeff r, Complex.conj_ofReal]

/-- Real part invariance of `Complex.modifiedErfc` under conjugation. -/
theorem modifiedErfc_conj_re (m : ℕ) (z : ℂ) :
    (modifiedErfc m (starRingEnd ℂ z)).re = (modifiedErfc m z).re := by
  rw [modifiedErfc_conj, Complex.conj_re]

/-- Real-axis compatibility of `Complex.modifiedErfc`: on `ℝ`, `modifiedErfc m x` equals
`TauCeti.Real.erfc x - TauCeti.Real.erfcAsympSum m x`. -/
@[simp, grind =]
theorem modifiedErfc_ofReal (m : ℕ) (x : ℝ) :
    modifiedErfc m (x : ℂ) = (TauCeti.Real.erfc x - TauCeti.Real.erfcAsympSum m x : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [TauCeti.Real.erfcAsympSum_def]
  · rw [modifiedErfc_def, erfc_ofReal, TauCeti.Real.erfcAsympSum_def]
    push_cast
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ascPochhammer_half_eq_erfcAsympCoeff r, show 2 * r + 1 = 1 + 2 * r by ring, pow_add,
      pow_one]
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [hx_c]

/-! ### Telescoping derivative and holomorphy away from `0` -/

/-- Complex derivative of `Complex.modifiedErfc m` away from the origin:
`(d/dz) modifiedErfc m z = -(2 / √π) * (-1) ^ m * (1 / 2)_m * exp (-z ^ 2) / z ^ (2 * m)`. -/
theorem hasDerivAt_modifiedErfc (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedErfc m)
      (-(2 / Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m *
        (ascPochhammer ℂ m).eval (1 / 2 : ℂ) * Complex.exp (-z ^ 2) / z ^ (2 * m)) z := by
  induction m with
  | zero =>
    rw [funext modifiedErfc_zero]
    simpa using hasDerivAt_erfc z
  | succ m ih =>
    rw [funext (modifiedErfc_succ m)]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    let c : ℂ := (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / Real.sqrt Real.pi
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2))
        (Complex.exp (-z ^ 2) * -(2 * z)) z := by
      simpa using ((hasDerivAt_pow 2 z).neg).cexp
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (2 * m + 1))
        (((2 * m + 1 : ℕ) : ℂ) * z ^ (2 * m)) z := by
      simpa using hasDerivAt_pow (2 * m + 1) z
    have hq : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2) / Real.sqrt Real.pi *
        ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / w ^ (2 * m + 1)))
        (c * ((Complex.exp (-z ^ 2) * -(2 * z) * z ^ (2 * m + 1) -
          Complex.exp (-z ^ 2) * (((2 * m + 1 : ℕ) : ℂ) * z ^ (2 * m))) /
            (z ^ (2 * m + 1)) ^ 2)) z := by
      refine ((hexp.div hpow (pow_ne_zero _ hz)).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_)
      simp only [Pi.div_apply]
      dsimp [c]
      ring
    refine (ih.sub hq).congr_deriv ?_
    rw [ascPochhammer_succ_eval, pow_succ (-1 : ℂ) m, show 2 * (m + 1) = 2 * m + 2 by ring,
      pow_add z (2 * m) 2, show (2 * m + 1 : ℕ) = (2 * m : ℕ) + 1 by ring]
    dsimp [c]
    push_cast
    have hzpow1 : z ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hz
    have hzpow : z ^ (2 * m) ≠ 0 := pow_ne_zero _ hz
    rw [pow_add z (2 * m) 1, pow_one] at hzpow1 ⊢
    field_simp [hz, hpi, hzpow]
    ring

/-- Pointwise `deriv` formula for `Complex.modifiedErfc m` away from `0`. -/
theorem deriv_modifiedErfc (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (modifiedErfc m) z = -(2 / Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m *
      (ascPochhammer ℂ m).eval (1 / 2 : ℂ) * Complex.exp (-z ^ 2) / z ^ (2 * m) :=
  (hasDerivAt_modifiedErfc m hz).deriv

/-- `Complex.modifiedErfc m` is complex differentiable at every `z ≠ 0`. -/
theorem differentiableAt_modifiedErfc (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (modifiedErfc m) z :=
  (hasDerivAt_modifiedErfc m hz).differentiableAt

/-- `Complex.modifiedErfc m` is complex differentiable on `ℂ \ {0}`. -/
theorem differentiableOn_modifiedErfc (m : ℕ) :
    DifferentiableOn ℂ (modifiedErfc m) ({0}ᶜ : Set ℂ) :=
  fun _ hz ↦ (differentiableAt_modifiedErfc m hz).differentiableWithinAt

/-- `Complex.modifiedErfc m` is complex analytic at every `z ≠ 0`. -/
theorem analyticAt_modifiedErfc (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (modifiedErfc m) z :=
  (differentiableOn_modifiedErfc m).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- `Complex.modifiedErfc m` is holomorphic on `ℂ \ {0}`. -/
theorem analyticOnNhd_modifiedErfc (m : ℕ) :
    AnalyticOnNhd ℂ (modifiedErfc m) ({0}ᶜ : Set ℂ) :=
  (differentiableOn_modifiedErfc m).analyticOnNhd isOpen_compl_singleton

/-- `Complex.modifiedErfc m` is continuous at every `z ≠ 0`. -/
theorem continuousAt_modifiedErfc (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (modifiedErfc m) z :=
  (differentiableAt_modifiedErfc m hz).continuousAt

/-- `Complex.modifiedErfc m` is continuous on `ℂ \ {0}`. -/
theorem continuousOn_modifiedErfc (m : ℕ) : ContinuousOn (modifiedErfc m) ({0}ᶜ : Set ℂ) :=
  (differentiableOn_modifiedErfc m).continuousOn

/-! ### Rotated-ray geometry and improper integral representation -/

private lemma exp_neg_I_mul_div_three_eq (θ : ℝ) :
    Complex.exp (-I * ((θ / 3 : ℝ) : ℂ)) = Complex.exp (((-(θ / 3) : ℝ) : ℂ) * I) := by
  congr 1
  push_cast
  ring

/-- The rotated unit ray direction `u = exp (-I * z.arg / 3)` satisfies `|u.arg| < π / 4` whenever
`|z.arg| < 3 * π / 4`. -/
theorem abs_arg_exp_neg_I_div_three_lt {z : ℂ} (harg : |z.arg| < 3 * Real.pi / 4) :
    |(Complex.exp (-I * (z.arg / 3 : ℝ))).arg| < Real.pi / 4 := by
  have hmem : -(z.arg / 3) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_lt] at harg
    constructor <;> linarith [Real.pi_pos]
  rw [exp_neg_I_mul_div_three_eq, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hmem)]
  rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- On `|z.arg| < 3 * π / 4`, the square of the rotated unit direction `u = exp (-I * z.arg / 3)`
lies in the open right half-plane: `0 < (u ^ 2).re`. -/
theorem re_sq_exp_neg_I_div_three_pos {z : ℂ} (harg : |z.arg| < 3 * Real.pi / 4) :
    0 < (Complex.exp (-I * (z.arg / 3 : ℝ)) ^ 2).re := by
  have hsq : Complex.exp (-I * (z.arg / 3 : ℝ)) ^ 2 =
      Complex.exp (((-(2 * z.arg / 3) : ℝ) : ℂ) * I) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hsq, Complex.exp_re]
  simp only [mul_re, ofReal_re, ofReal_im, I_re, mul_zero, I_im, sub_zero, Real.exp_zero, one_mul,
    mul_im, mul_one, add_zero]
  rw [abs_lt] at harg
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- On `|z.arg| < 3 * π / 4` (`z ≠ 0`), `z * exp (-I * z.arg / 3)` lies in the open right
half-plane in argument: `|(z * exp (-I * z.arg / 3)).arg| < π / 2`. -/
theorem abs_arg_mul_exp_neg_I_div_three_lt {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) :
    |(z * Complex.exp (-I * (z.arg / 3 : ℝ))).arg| < Real.pi / 2 := by
  have hprod : z * Complex.exp (-I * (z.arg / 3 : ℝ)) =
      (‖z‖ : ℂ) * Complex.exp (((2 * z.arg / 3 : ℝ) : ℂ) * I) := by
    conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, exp_neg_I_mul_div_three_eq, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hmem : 2 * z.arg / 3 ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_lt] at harg
    constructor <;> linarith
  rw [hprod, Complex.arg_ofReal_mul (norm_pos_iff.mpr hz), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hmem)]
  rw [abs_div, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- On `|z.arg| < 3 * π / 4` (`z ≠ 0`), `0 < (z * exp (-I * z.arg / 3)).re`. -/
theorem re_mul_exp_neg_I_div_three_pos {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) :
    0 < (z * Complex.exp (-I * (z.arg / 3 : ℝ))).re := by
  have hprod : z * Complex.exp (-I * (z.arg / 3 : ℝ)) =
      (‖z‖ : ℂ) * Complex.exp (((2 * z.arg / 3 : ℝ) : ℂ) * I) := by
    conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, exp_neg_I_mul_div_three_eq, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_re]
  simp only [mul_re, ofReal_re, ofReal_im, I_re, mul_zero, I_im, sub_zero, Real.exp_zero, one_mul,
    mul_im, mul_one, add_zero]
  rw [abs_lt] at harg
  exact mul_pos (norm_pos_iff.mpr hz) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma ray_re_mul_cos_eq (z : ℂ) :
    (z * Complex.exp (-I * (z.arg / 3 : ℝ))).re = ‖z‖ * Real.cos (2 * z.arg / 3) := by
  have hprod : z * Complex.exp (-I * (z.arg / 3 : ℝ)) =
      (‖z‖ : ℂ) * Complex.exp (((2 * z.arg / 3 : ℝ) : ℂ) * I) := by
    conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, exp_neg_I_mul_div_three_eq, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_re]
  simp

private lemma ray_norm_add_eq (z : ℂ) (t : ℝ) :
    ‖z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))‖ =
      ‖z * Complex.exp (I * (z.arg / 3 : ℝ)) + (t : ℂ)‖ := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  let v : ℂ := Complex.exp (I * (z.arg / 3 : ℝ))
  have huv : u * v = 1 := by
    dsimp [u, v]
    rw [← Complex.exp_add]
    simp [neg_add_cancel]
  have hnorm_u : ‖u‖ = 1 := by
    rw [show u = Complex.exp (((-(z.arg / 3) : ℝ) : ℂ) * I) from exp_neg_I_mul_div_three_eq z.arg,
      Complex.norm_exp_ofReal_mul_I]
  have hsplit : z + (t : ℂ) * u = u * (z * v + (t : ℂ)) := by
    calc
      z + (t : ℂ) * u = (u * v) * z + (t : ℂ) * u := by rw [huv, one_mul]
      _ = u * (z * v + (t : ℂ)) := by ring
  rw [hsplit, norm_mul, hnorm_u, one_mul]

private lemma ray_back_re_eq (z : ℂ) :
    (z * Complex.exp (I * (z.arg / 3 : ℝ))).re = ‖z‖ * Real.cos (4 * z.arg / 3) ∧
      ‖z * Complex.exp (I * (z.arg / 3 : ℝ))‖ = ‖z‖ := by
  have hprod : z * Complex.exp (I * (z.arg / 3 : ℝ)) =
      (‖z‖ : ℂ) * Complex.exp (((4 * z.arg / 3 : ℝ) : ℂ) * I) := by
    conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, show I * ((z.arg / 3 : ℝ) : ℂ) = (((z.arg / 3 : ℝ) : ℂ) * I) by ring,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hprod, Complex.re_ofReal_mul, Complex.exp_re]
    simp
  · rw [hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Closed-subsector linear lower bound along the rotated ray: for `0 < δ`, there exists `c > 0`
such that `c * (‖z‖ + t) ≤ ‖z + t * exp (-I * z.arg / 3)‖` (and in particular
`c * ‖z‖ ≤ ‖z + t * exp (-I * z.arg / 3)‖`) for every `z` with `|z.arg| ≤ 3 * π / 4 - δ` and
every `t ≥ 0`. -/
theorem exists_norm_add_mul_ray_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ z : ℂ, |z.arg| ≤ 3 * Real.pi / 4 - δ → ∀ t : ℝ, 0 ≤ t →
      c * (‖z‖ + t) ≤ ‖z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))‖ := by
  by_cases hδπ : 3 * Real.pi / 4 < δ
  · refine ⟨1, one_pos, fun z harg _ _ ↦ ?_⟩
    exact absurd harg (not_le.mpr (by linarith [abs_nonneg z.arg]))
  · push Not at hδπ
    let c : ℝ := (1 - Real.cos (4 * δ / 3)) / 2
    have h4δ_pos : 0 < 4 * δ / 3 := by positivity
    have h4δ_le : 4 * δ / 3 ≤ Real.pi := by linarith
    have hc_pos : 0 < c := half_pos (TauCeti.one_sub_cos_pos h4δ_pos (by linarith))
    have hc_le : c ≤ 1 := by
      dsimp [c]
      linarith [Real.neg_one_le_cos (4 * δ / 3)]
    refine ⟨c, hc_pos, fun z harg t ht ↦ ?_⟩
    rw [ray_norm_add_eq]
    obtain ⟨hre, hnorm⟩ := ray_back_re_eq z
    have hcos : -Real.cos (4 * δ / 3) ≤ Real.cos (4 * z.arg / 3) := by
      have h1 : |4 * z.arg / 3| ≤ Real.pi - 4 * δ / 3 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (4 * z.arg / 3)) (by linarith) h1
      rwa [Real.cos_abs, Real.cos_pi_sub] at h2
    have hre_ge : (2 * c - 1) * ‖z * Complex.exp (I * (z.arg / 3 : ℝ))‖ ≤
        (z * Complex.exp (I * (z.arg / 3 : ℝ))).re := by
      rw [hnorm, hre, show 2 * c - 1 = -Real.cos (4 * δ / 3) by dsimp [c]; ring, mul_comm]
      exact mul_le_mul_of_nonneg_left hcos (norm_nonneg z)
    simpa only [hnorm] using Complex.mul_norm_add_le_norm_add_ofReal hc_pos.le hc_le hre_ge

/-- Closed-subsector lower bound for the rotated real part: for `0 < δ`, there exists `s > 0` such
that `s * ‖z‖ ≤ (z * exp (-I * z.arg / 3)).re` for every `z` with `|z.arg| ≤ 3 * π / 4 - δ`. -/
theorem exists_re_mul_ray_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > 0, ∀ z : ℂ, |z.arg| ≤ 3 * Real.pi / 4 - δ →
      s * ‖z‖ ≤ (z * Complex.exp (-I * (z.arg / 3 : ℝ))).re := by
  by_cases hδπ : 3 * Real.pi / 4 < δ
  · refine ⟨1, one_pos, fun z harg ↦ ?_⟩
    exact absurd harg (not_le.mpr (by linarith [abs_nonneg z.arg]))
  · push Not at hδπ
    let s : ℝ := Real.sin (2 * δ / 3)
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    refine ⟨s, hs_pos, fun z harg ↦ ?_⟩
    rw [ray_re_mul_cos_eq, mul_comm s ‖z‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    have h1 : |2 * z.arg / 3| ≤ Real.pi / 2 - 2 * δ / 3 := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2 * z.arg / 3))
      (by linarith [Real.pi_pos]) h1
    rwa [Real.cos_abs, Real.cos_pi_div_two_sub] at h2

/-- Nonvanishing along the entire rotated ray `t ↦ z + t * exp (-I * z.arg / 3)` (`t ≥ 0`) when
`z ≠ 0` and `|z.arg| < 3 * π / 4`. -/
theorem add_mul_exp_neg_I_div_three_ne_zero {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ)) ≠ 0 := by
  let δ : ℝ := (3 * Real.pi / 4 - |z.arg|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨c, hc_pos, hc⟩ := exists_norm_add_mul_ray_ge hδ
  have hle := hc z (by dsimp [δ]; linarith) t ht
  have hpos : 0 < ‖z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))‖ := by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    nlinarith
  exact norm_pos_iff.mp hpos

private lemma re_neg_sq_ray (z u : ℂ) (t : ℝ) :
    (-(z + (t : ℂ) * u) ^ 2).re = (-z ^ 2).re - 2 * (z * u).re * t - (u ^ 2).re * t ^ 2 := by
  have h : -(z + (t : ℂ) * u) ^ 2 =
      -z ^ 2 - (((2 * t : ℝ) : ℂ) * (z * u)) - ((t ^ 2 : ℝ) : ℂ) * u ^ 2 := by
    push_cast
    ring
  rw [h, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

private lemma tendsto_re_add_mul_ray_atTop {z : ℂ} (harg : |z.arg| < 3 * Real.pi / 4) :
    Tendsto (fun t : ℝ ↦ (z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))).re) atTop atTop := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  have hu_re : 0 < u.re := by
    dsimp [u]
    rw [exp_neg_I_mul_div_three_eq, Complex.exp_re]
    simp only [mul_re, ofReal_re, ofReal_im, I_re, mul_zero, I_im, sub_zero, Real.exp_zero,
      one_mul, mul_im, mul_one, add_zero]
    rw [abs_lt] at harg
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hfn : (fun t : ℝ ↦ (z + (t : ℂ) * u).re) = fun t : ℝ ↦ u.re * t + z.re := by
    ext t
    simp [mul_comm, add_comm]
  rw [hfn]
  exact (tendsto_id.const_mul_atTop hu_re).atTop_add tendsto_const_nhds

private lemma tendsto_exp_neg_sq_ray_atTop {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ 2))
      atTop (𝓝 0) := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  have hu2 : 0 < (u ^ 2).re := re_sq_exp_neg_I_div_three_pos harg
  have hzu : 0 < (z * u).re := re_mul_exp_neg_I_div_three_pos hz harg
  have hre_bot : Tendsto (fun t : ℝ ↦ (-(z + (t : ℂ) * u) ^ 2).re) atTop atBot := by
    refine tendsto_atBot_mono' atTop
        (f₁ := fun t : ℝ ↦ (-z ^ 2).re - (u ^ 2).re * t ^ 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [re_neg_sq_ray]
      nlinarith
    · have hsq : Tendsto (fun t : ℝ ↦ (u ^ 2).re * t ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hu2
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := (-z ^ 2).re)).add_atBot (tendsto_neg_atTop_atBot.comp hsq)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_exp]
  exact Real.tendsto_exp_atBot.comp hre_bot

/-- Ray limit at `+∞` for `Complex.modifiedErfc m`: along `t ↦ z + t * exp (-I * z.arg / 3)`,
`modifiedErfc m (z + t * exp (-I * z.arg / 3)) → 0` as `t → +∞` whenever `z ≠ 0` and
`|z.arg| < 3 * π / 4`. -/
theorem tendsto_modifiedErfc_ray_atTop (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) :
    Tendsto (fun t : ℝ ↦ modifiedErfc m (z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))))
      atTop (𝓝 0) := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  have hexp0 := tendsto_exp_neg_sq_ray_atTop hz harg
  have hre_top := tendsto_re_add_mul_ray_atTop harg
  have herfc0 : Tendsto (fun t : ℝ ↦ erfc (z + (t : ℂ) * u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_exp0 :
        Tendsto (fun t : ℝ ↦ Real.exp ((-(z + (t : ℂ) * u) ^ 2).re)) atTop (𝓝 0) := by
      simpa [u, Complex.norm_exp] using hexp0.norm
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_exp0
    filter_upwards [hre_top.eventually_gt_atTop 0,
      (hre_top.atTop_mul_const (Real.sqrt_pos.mpr Real.pi_pos)).eventually_ge_atTop 1] with
        t hre_pos hden_ge
    have hbd := norm_erfc_lt_exp_div_of_re_pos hre_pos
    have hre_sq : (z + (t : ℂ) * u).im ^ 2 - (z + (t : ℂ) * u).re ^ 2 =
        (-(z + (t : ℂ) * u) ^ 2).re := by
      rw [Complex.neg_re, pow_two (z + (t : ℂ) * u), Complex.mul_re]
      ring
    rw [hre_sq] at hbd
    exact hbd.le.trans (div_le_self (Real.exp_pos _).le hden_ge)
  have hnorm_ray_top : Tendsto (fun t : ℝ ↦ ‖z + (t : ℂ) * u‖) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Complex.re_le_norm _) hre_top
  have hsum0 : Tendsto (fun t : ℝ ↦
      ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) /
        (z + (t : ℂ) * u) ^ (2 * r + 1)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range m)
      (f := fun r (t : ℝ) ↦ (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) /
        (z + (t : ℂ) * u) ^ (2 * r + 1)) (a := fun _ ↦ (0 : ℂ)) fun r _ ↦ by
      have hpow_top : Tendsto (fun t : ℝ ↦ ‖(z + (t : ℂ) * u) ^ (2 * r + 1)‖) atTop atTop := by
        simpa [Function.comp_def, norm_pow] using
          (tendsto_pow_atTop (Nat.succ_ne_zero (2 * r))).comp hnorm_ray_top
      have hinv0 : Tendsto (fun t : ℝ ↦ ((z + (t : ℂ) * u) ^ (2 * r + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <| by
          simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hpow_top
      simpa [div_eq_mul_inv] using hinv0.const_mul
        ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ))
    simpa only [Finset.sum_const_zero] using h
  have htail0 : Tendsto (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ) * u) ^ 2) / Real.sqrt Real.pi *
      ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 / 2 : ℂ) /
        (z + (t : ℂ) * u) ^ (2 * r + 1)) atTop (𝓝 0) := by
    simpa [u] using (hexp0.div_const (Real.sqrt Real.pi : ℂ)).mul hsum0
  simpa [u, modifiedErfc_def] using herfc0.sub htail0

private lemma norm_ray_integrand_le_exp {m : ℕ} {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) {c s : ℝ} (hc : 0 < c)
    (hnorm : ∀ t : ℝ, 0 ≤ t → c * ‖z‖ ≤ ‖z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))‖)
    (hre : s * ‖z‖ ≤ (z * Complex.exp (-I * (z.arg / 3 : ℝ))).re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-(z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ 2) /
        (z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ (2 * m)‖ ≤
      (‖Complex.exp (-z ^ 2)‖ / (c * ‖z‖) ^ (2 * m)) * Real.exp (-2 * s * ‖z‖ * t) := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  have hu2 : 0 < (u ^ 2).re := re_sq_exp_neg_I_div_three_pos harg
  have hexp_le :
      Real.exp ((-(z + (t : ℂ) * u) ^ 2).re) ≤
        ‖Complex.exp (-z ^ 2)‖ * Real.exp (-2 * s * ‖z‖ * t) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [re_neg_sq_ray]
    nlinarith [sq_nonneg t]
  have hden_pos : 0 < (c * ‖z‖) ^ (2 * m) := pow_pos (mul_pos hc (norm_pos_iff.mpr hz)) _
  have hden_le : (c * ‖z‖) ^ (2 * m) ≤ ‖z + (t : ℂ) * u‖ ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) (hnorm t ht) (2 * m)
  rw [norm_div, Complex.norm_exp, norm_pow]
  calc
    Real.exp ((-(z + (t : ℂ) * u) ^ 2).re) / ‖z + (t : ℂ) * u‖ ^ (2 * m)
        ≤ (‖Complex.exp (-z ^ 2)‖ * Real.exp (-2 * s * ‖z‖ * t)) / (c * ‖z‖) ^ (2 * m) :=
          div_le_div₀ (by positivity) hexp_le hden_pos hden_le
    _ = (‖Complex.exp (-z ^ 2)‖ / (c * ‖z‖) ^ (2 * m)) * Real.exp (-2 * s * ‖z‖ * t) := by ring

/-- Improper integrability of the rotated-ray kernel along `(0, ∞)` when `z ≠ 0` and
`|z.arg| < 3 * π / 4`. -/
theorem integrableOn_exp_neg_sq_div_ray (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ 2) /
        (z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ (2 * m)) (Set.Ioi 0) := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  let δ : ℝ := (3 * Real.pi / 4 - |z.arg|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hargδ : |z.arg| ≤ 3 * Real.pi / 4 - δ := by dsimp [δ]; linarith
  obtain ⟨c, hc_pos, hc⟩ := exists_norm_add_mul_ray_ge hδ
  obtain ⟨s, hs_pos, hs⟩ := exists_re_mul_ray_ge hδ
  have hcont : ContinuousOn (fun t : ℝ ↦
      Complex.exp (-(z + (t : ℂ) * u) ^ 2) / (z + (t : ℂ) * u) ^ (2 * m)) (Set.Ioi 0) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : 0 < t) ↦ ?_
    exact pow_ne_zero _ (add_mul_exp_neg_I_div_three_ne_zero hz harg ht.le)
  have ha : -2 * s * ‖z‖ < 0 := by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    nlinarith
  have hmaj : IntegrableOn (fun t : ℝ ↦
      (‖Complex.exp (-z ^ 2)‖ / (c * ‖z‖) ^ (2 * m)) * Real.exp (-2 * s * ‖z‖ * t))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact norm_ray_integrand_le_exp hz harg hc_pos
    (fun r hr ↦ le_trans (by nlinarith) (hc z hargδ r hr)) (hs z hargδ) ht.le

/-- **Rotated-ray improper integral representation** of `Complex.modifiedErfc m`: for every
`z ≠ 0` with `|z.arg| < 3 * π / 4`, integrating `(d/dt) modifiedErfc m (z + t * u)` along
`u = exp (-I * z.arg / 3)` on `(0, ∞)` gives `modifiedErfc m z`. -/
theorem modifiedErfc_eq_integral_ray (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < 3 * Real.pi / 4) :
    modifiedErfc m z =
      (2 / Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m *
        (ascPochhammer ℂ m).eval (1 / 2 : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-(z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ 2) /
            (z + (t : ℂ) * Complex.exp (-I * (z.arg / 3 : ℝ))) ^ (2 * m) := by
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  let κ : ℂ := (2 / Real.sqrt Real.pi : ℂ) * (-1 : ℂ) ^ m *
    (ascPochhammer ℂ m).eval (1 / 2 : ℂ) * u
  let F : ℝ → ℂ := fun t ↦ modifiedErfc m (z + (t : ℂ) * u)
  let f : ℝ → ℂ := fun t ↦ -κ * (Complex.exp (-(z + (t : ℂ) * u) ^ 2) / (z + (t : ℂ) * u) ^ (2 * m))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t (ht : 0 ≤ t)
    have hlin : HasDerivAt (fun r : ℝ ↦ z + (r : ℂ) * u) u t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u).const_add z
    have hm := (hasDerivAt_modifiedErfc m
      (add_mul_exp_neg_I_div_three_ne_zero hz harg ht)).scomp t hlin
    refine hm.congr_deriv ?_
    simp only [smul_eq_mul, f, κ]
    ring
  have hint : IntegrableOn f (Set.Ioi 0) :=
    (integrableOn_exp_neg_sq_div_ray m hz harg).const_mul (-κ)
  have htop : Tendsto F atTop (𝓝 0) := tendsto_modifiedErfc_ray_atTop m hz harg
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  dsimp only [F, f] at heq
  rw [ofReal_zero, zero_mul, add_zero, zero_sub, MeasureTheory.integral_const_mul] at heq
  simpa [κ, u] using (congrArg Neg.neg heq).symm

/-! ### Uniform sectorial bounds, `IsBigO` remainders, and `IsEquivalent` asymptotics -/

/-- **Uniform closed-subsector bound** for `Complex.modifiedErfc m`: for every `m : ℕ` and
`δ > 0`, there exists `C > 0` such that
`‖modifiedErfc m z‖ ≤ C * ‖exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 1)` for all `z ≠ 0` with
`|z.arg| ≤ 3 * π / 4 - δ`. -/
theorem exists_norm_modifiedErfc_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ →
      ‖modifiedErfc m z‖ ≤ C * ‖Complex.exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 1) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_norm_add_mul_ray_ge hδ
  obtain ⟨s, hs_pos, hs⟩ := exists_re_mul_ray_ge hδ
  let C : ℝ := TauCeti.Real.erfcAsympCoeff m / (Real.sqrt Real.pi * s * c ^ (2 * m))
  have hC_pos : 0 < C := by
    have hcoeff := TauCeti.Real.erfcAsympCoeff_pos m
    positivity
  refine ⟨C, hC_pos, fun z hz hargδ ↦ ?_⟩
  have harg : |z.arg| < 3 * Real.pi / 4 := by linarith
  let u : ℂ := Complex.exp (-I * (z.arg / 3 : ℝ))
  have hu_norm : ‖u‖ = 1 := by
    rw [show u = Complex.exp (((-(z.arg / 3) : ℝ) : ℂ) * I) from exp_neg_I_mul_div_three_eq z.arg,
      Complex.norm_exp_ofReal_mul_I]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ray : ∀ t : ℝ, 0 ≤ t → c * ‖z‖ ≤ ‖z + (t : ℂ) * u‖ := fun t ht ↦
    le_trans (by nlinarith) (hc z hargδ t ht)
  have ha : -2 * s * ‖z‖ < 0 := by nlinarith
  let M : ℝ := ‖Complex.exp (-z ^ 2)‖ / (c * ‖z‖) ^ (2 * m)
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-2 * s * ‖z‖ * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul M
  have hint_le : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ) * u) ^ 2) /
      (z + (t : ℂ) * u) ^ (2 * m)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), M * Real.exp (-2 * s * ‖z‖ * t) := by
    refine MeasureTheory.norm_integral_le_of_norm_le hmaj_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact norm_ray_integrand_le_exp hz harg hc_pos hnorm_ray (hs z hargδ) ht.le
  have hint_eval : ∫ t in Set.Ioi (0 : ℝ), M * Real.exp (-2 * s * ‖z‖ * t) =
      M * (1 / (2 * s * ‖z‖)) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi ha 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [modifiedErfc_eq_integral_ray m hz harg, norm_mul, norm_mul, norm_mul, norm_mul,
    show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), norm_pow, norm_neg, norm_one, one_pow, mul_one,
    ascPochhammer_half_eq_erfcAsympCoeff m,
    Complex.norm_of_nonneg (TauCeti.Real.erfcAsympCoeff_pos m).le, hu_norm, mul_one]
  calc
    2 / Real.sqrt Real.pi * TauCeti.Real.erfcAsympCoeff m *
        ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ) * u) ^ 2) /
            (z + (t : ℂ) * u) ^ (2 * m)‖
        ≤ 2 / Real.sqrt Real.pi * TauCeti.Real.erfcAsympCoeff m * (M * (1 / (2 * s * ‖z‖))) :=
          mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval)
            (mul_nonneg (by positivity) (TauCeti.Real.erfcAsympCoeff_pos m).le)
    _ = C * ‖Complex.exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 1) := by
          dsimp [C, M]
          rw [mul_pow, pow_succ ‖z‖ (2 * m)]
          have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hpi_ne, hs_pos.ne', hc_pos.ne', hzn.ne']

/-- **Uniform closed-subsector leading-term error bound** for `Complex.modifiedErfc m`: for every
`m : ℕ` and `δ > 0`, there exists `C > 0` such that subtracting the `m`-th asymptotic term leaves
an error bounded by `C * ‖exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 3)` on `|z.arg| ≤ 3 * π / 4 - δ`
(`z ≠ 0`). -/
theorem exists_norm_modifiedErfc_sub_leading_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ 3 * Real.pi / 4 - δ →
      ‖modifiedErfc m z - Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / z ^ (2 * m + 1))‖ ≤
        C * ‖Complex.exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 3) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_modifiedErfc_le (m + 1) hδ
  refine ⟨C, hC, fun z hz harg ↦ ?_⟩
  rw [← modifiedErfc_succ m z]
  simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using hbound z hz harg

/-- Filter `IsBigO` remainder bound for `Complex.modifiedErfc m` as `z → ∞` in the closed
subsector `{z : ℂ | |z.arg| ≤ 3 * π / 4 - δ}` (`0 < δ`). -/
theorem isBigO_modifiedErfc (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    modifiedErfc m =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}]
      fun z : ℂ ↦ Complex.exp (-z ^ 2) / z ^ (2 * m + 1) := by
  obtain ⟨C, _, hC⟩ := exists_norm_modifiedErfc_le m hδ
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hzn harg
  have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hzn)
  rw [norm_div, norm_pow]
  exact (hC z hz harg).trans_eq (mul_div_assoc _ _ _)

/-- Filter `IsBigO` leading-term error bound for `Complex.modifiedErfc m` as `z → ∞` in the
closed subsector `{z : ℂ | |z.arg| ≤ 3 * π / 4 - δ}` (`0 < δ`). -/
theorem isBigO_modifiedErfc_sub_leading (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ ↦ modifiedErfc m z - Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
        ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / z ^ (2 * m + 1)))
      =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}]
        fun z : ℂ ↦ Complex.exp (-z ^ 2) / z ^ (2 * m + 3) := by
  obtain ⟨C, _, hC⟩ := exists_norm_modifiedErfc_sub_leading_le m hδ
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hzn harg
  have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hzn)
  rw [norm_div, norm_pow]
  exact (hC z hz harg).trans_eq (mul_div_assoc _ _ _)

/-- **Sectorial asymptotic equivalence** for `Complex.modifiedErfc m` as `z → ∞` in
`{z : ℂ | |z.arg| ≤ 3 * π / 4 - δ}` (`0 < δ`). -/
theorem isEquivalent_modifiedErfc (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    modifiedErfc m ~[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}]
      fun z : ℂ ↦ Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
        ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / z ^ (2 * m + 1)) := by
  let l := cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}
  let L : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2) / Real.sqrt Real.pi *
    ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 : ℂ) / z ^ (2 * m + 1))
  have hbig := isBigO_modifiedErfc_sub_leading m hδ
  have hinv_tend : Tendsto (fun z : ℂ ↦ Real.sqrt Real.pi /
      TauCeti.Real.erfcAsympCoeff m * ‖z‖⁻¹ ^ 2) l (𝓝 0) := by
    have h0 : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
    have h1 : Tendsto (fun z : ℂ ↦ Real.sqrt Real.pi /
        TauCeti.Real.erfcAsympCoeff m * ‖z‖⁻¹ ^ 2) (cobounded ℂ) (𝓝 0) := by
      simpa using (h0.pow 2).const_mul (Real.sqrt Real.pi / TauCeti.Real.erfcAsympCoeff m)
    exact h1.mono_left inf_le_left
  have hlittle : (fun z : ℂ ↦ Complex.exp (-z ^ 2) / z ^ (2 * m + 3)) =o[l] L := by
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    have hev : ∀ᶠ z : ℂ in l,
        Real.sqrt Real.pi / TauCeti.Real.erfcAsympCoeff m * ‖z‖⁻¹ ^ 2 ≤ ε :=
      hinv_tend.eventually (eventually_le_nhds hε)
    have hnorm1 : ∀ᶠ z : ℂ in l, 1 ≤ ‖z‖ :=
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1).filter_mono inf_le_left
    filter_upwards [hev, hnorm1] with z hle hzn
    have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hzn)
    have hcoeff : 0 < TauCeti.Real.erfcAsympCoeff m := TauCeti.Real.erfcAsympCoeff_pos m
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hLz : ‖L z‖ = ‖Complex.exp (-z ^ 2)‖ / Real.sqrt Real.pi *
        (TauCeti.Real.erfcAsympCoeff m / ‖z‖ ^ (2 * m + 1)) := by
      dsimp [L]
      rw [norm_mul, norm_div, Complex.norm_of_nonneg hpi.le, norm_div, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, ascPochhammer_half_eq_erfcAsympCoeff m,
        Complex.norm_of_nonneg hcoeff.le, norm_pow]
    rw [norm_div, norm_pow, hLz, show 2 * m + 3 = (2 * m + 1) + 2 by ring, pow_add]
    have hzn_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hzn
    have hid : ‖Complex.exp (-z ^ 2)‖ / (‖z‖ ^ (2 * m + 1) * ‖z‖ ^ 2) =
        (Real.sqrt Real.pi / TauCeti.Real.erfcAsympCoeff m * ‖z‖⁻¹ ^ 2) *
          (‖Complex.exp (-z ^ 2)‖ / Real.sqrt Real.pi *
            (TauCeti.Real.erfcAsympCoeff m / ‖z‖ ^ (2 * m + 1))) := by
      rw [inv_pow]
      field_simp [hpi.ne', hcoeff.ne', hzn_pos.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  exact hbig.trans_isLittleO hlittle

/-- **Leading sectorial asymptotic equivalence** of `Complex.erfc`:
`erfc z ~ exp (-z ^ 2) / (√π * z)` as `z → ∞` in `{z : ℂ | |z.arg| ≤ 3 * π / 4 - δ}` (`0 < δ`).
-/
theorem isEquivalent_erfc {δ : ℝ} (hδ : 0 < δ) :
    erfc ~[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ 3 * Real.pi / 4 - δ}]
      fun z : ℂ ↦ Complex.exp (-z ^ 2) / (Real.sqrt Real.pi * z) := by
  have h := isEquivalent_modifiedErfc 0 hδ
  refine (h.congr_left (Eventually.of_forall fun z ↦ modifiedErfc_zero z)).congr_right
    (Eventually.of_forall fun z ↦ ?_)
  simp only [pow_zero, mul_zero, zero_add, pow_one, one_mul, ascPochhammer_zero,
    Polynomial.eval_one]
  ring

/-! ### Concrete witnesses and boundary sharpness -/

/-- Concrete evaluation witness at the origin: `modifiedErfc 1 0 = 1`. -/
theorem modifiedErfc_one_zero : modifiedErfc 1 0 = 1 :=
  modifiedErfc_zero_right 1

/-- Concrete evaluation witness on the negative real axis: `1 < (modifiedErfc 1 (-1)).re`. -/
theorem modifiedErfc_neg_one_pos : 1 < (modifiedErfc 1 (-1)).re := by
  rw [modifiedErfc_neg, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, modifiedErfc_ofReal]
  have hlt := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 one_pos
  simp only [mul_zero, zero_add] at hlt
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat]
  linarith

/-- Limit along the negative real axis: `modifiedErfc m (-r) → 2` as `r → +∞`. -/
theorem tendsto_modifiedErfc_neg_real (m : ℕ) :
    Tendsto (fun r : ℝ ↦ modifiedErfc m (-(r : ℂ))) atTop (𝓝 2) := by
  obtain ⟨C, _, hC⟩ := exists_norm_modifiedErfc_le m (δ := Real.pi / 4) (by positivity)
  have hpos_zero : Tendsto (fun r : ℝ ↦ modifiedErfc m (r : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd_zero : Tendsto (fun r : ℝ ↦ C * Real.exp (-r ^ 2) / r ^ (2 * m + 1)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      have hpow0 : Tendsto (fun r : ℝ ↦ (r ^ (2 * m + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero (2 * m)))
      simpa [div_eq_mul_inv, mul_assoc] using (hexp0.const_mul C).mul hpow0
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have harg : |(r : ℂ).arg| ≤ 3 * Real.pi / 4 - Real.pi / 4 := by
      rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]
      linarith [Real.pi_pos]
    have hle := hC (r : ℂ) hrc harg
    have hnorm_r : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hnorm_exp : ‖Complex.exp (-((r : ℂ) ^ 2))‖ = Real.exp (-r ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rwa [hnorm_r, hnorm_exp] at hle
  have hneg : (fun r : ℝ ↦ modifiedErfc m (-(r : ℂ))) =
      fun r : ℝ ↦ 2 - modifiedErfc m (r : ℂ) := funext fun r ↦ modifiedErfc_neg m (r : ℂ)
  rw [hneg]
  simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub hpos_zero

/-- Negative-real-axis sharpness: no constant `C` satisfies
`‖modifiedErfc m (-r)‖ ≤ C * ‖exp (-(-r) ^ 2)‖ / ‖-r‖ ^ (2 * m + 1)` for all `r ≥ 1`. -/
theorem not_exists_uniform_bound_modifiedErfc_neg_real (m : ℕ) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ‖modifiedErfc m (-(r : ℂ))‖ ≤
        C * ‖Complex.exp (-(-(r : ℂ)) ^ 2)‖ / ‖-(r : ℂ)‖ ^ (2 * m + 1) := by
  rintro ⟨C, hbound⟩
  have h2 : Tendsto (fun r : ℝ ↦ ‖modifiedErfc m (-(r : ℂ))‖) atTop (𝓝 2) := by
    simpa [Complex.norm_ofNat] using (tendsto_modifiedErfc_neg_real m).norm
  have h0 : Tendsto (fun r : ℝ ↦
      C * ‖Complex.exp (-(-(r : ℂ)) ^ 2)‖ / ‖-(r : ℂ)‖ ^ (2 * m + 1)) atTop (𝓝 0) := by
    have hrew : (fun r : ℝ ↦
        C * ‖Complex.exp (-(-(r : ℂ)) ^ 2)‖ / ‖-(r : ℂ)‖ ^ (2 * m + 1)) =ᶠ[atTop]
        fun r : ℝ ↦ C * Real.exp (-r ^ 2) / r ^ (2 * m + 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [neg_sq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp0 : Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have hpow0 : Tendsto (fun r : ℝ ↦ (r ^ (2 * m + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero (2 * m)))
    refine Tendsto.congr' hrew.symm ?_
    simpa [div_eq_mul_inv, mul_assoc] using (hexp0.const_mul C).mul hpow0
  have hle : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto h2 h0 (eventually_ge_atTop 1 |>.mono hbound)
  linarith

/-- Stokes-boundary limit along `arg z = 3 * π / 4`:
`modifiedErfc m (r * exp (3 * π / 4 * I)) → 2` as `r → +∞`. -/
theorem tendsto_modifiedErfc_three_pi_div_four (m : ℕ) :
    Tendsto (fun r : ℝ ↦ modifiedErfc m ((r : ℂ) * Complex.exp (3 * Real.pi / 4 * I)))
      atTop (𝓝 2) := by
  let ω : ℂ := Complex.exp (3 * Real.pi / 4 * I)
  let ω' : ℂ := Complex.exp (-(Real.pi / 4) * I)
  have hω_neg : -ω = ω' := by
    dsimp [ω, ω']
    rw [show (3 * Real.pi / 4 : ℂ) * I = (-(Real.pi / 4 : ℂ)) * I + (Real.pi : ℂ) * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hω'_norm : ‖ω'‖ = 1 := by
    dsimp [ω']
    rw [show (-(Real.pi / 4 : ℂ)) * I = (((-(Real.pi / 4) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hω'_sq_re : (-(ω' ^ 2)).re = 0 := by
    dsimp [ω']
    rw [← exp_natCast_mul, show (2 : ℕ) * (-(Real.pi / 4 : ℂ) * I) =
      (((-(Real.pi / 2) : ℝ) : ℂ) * I) by push_cast; ring, Complex.exp_re]
    simp [Real.cos_pi_div_two]
  obtain ⟨C, _, hC⟩ := exists_norm_modifiedErfc_le m (δ := Real.pi / 2) (by positivity)
  have hneg_zero : Tendsto (fun r : ℝ ↦ modifiedErfc m (-((r : ℂ) * ω))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd0 : Tendsto (fun r : ℝ ↦ C / r ^ (2 * m + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero (2 * m)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hneg_eq : -((r : ℂ) * ω) = (r : ℂ) * ω' := by rw [← mul_neg, hω_neg]
    rw [hneg_eq]
    have hnz : (r : ℂ) * ω' ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) (Complex.exp_ne_zero _)
    have harg : |((r : ℂ) * ω').arg| ≤ 3 * Real.pi / 4 - Real.pi / 2 := by
      have hmem : -(Real.pi / 4) ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith [Real.pi_pos]
      rw [Complex.arg_ofReal_mul (by linarith),
        show ω' = Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I) by
          dsimp [ω']; push_cast; ring,
        Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hmem)]
      rw [abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
      linarith
    have hle := hC ((r : ℂ) * ω') hnz harg
    have hnorm_z : ‖(r : ℂ) * ω'‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω'_norm, mul_one]
    have hnorm_exp : ‖Complex.exp (-((r : ℂ) * ω') ^ 2)‖ = 1 := by
      rw [Complex.norm_exp, show -((r : ℂ) * ω') ^ 2 = ((r ^ 2 : ℝ) : ℂ) * (-(ω' ^ 2)) by
        push_cast; ring, Complex.re_ofReal_mul, hω'_sq_re, mul_zero, Real.exp_zero]
    rwa [hnorm_z, hnorm_exp, mul_one] at hle
  have hrew : (fun r : ℝ ↦ modifiedErfc m ((r : ℂ) * ω)) =
      fun r : ℝ ↦ 2 - modifiedErfc m (-((r : ℂ) * ω)) := funext fun r ↦ by
    rw [modifiedErfc_neg, sub_sub_cancel]
  rw [hrew]
  simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub hneg_zero

/-- **Open-sector sharpness** at `|z.arg| = 3 * π / 4`: the angular margin `0 < δ` in
`exists_norm_modifiedErfc_le` cannot be relaxed to the closed sector `|z.arg| ≤ 3 * π / 4`, even
for arbitrarily large radii `R₀ ≤ ‖z‖`. -/
theorem not_exists_uniform_bound_modifiedErfc_closed_sector (m : ℕ) :
    ¬ ∃ R₀ : ℝ, ∃ C : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → |z.arg| ≤ 3 * Real.pi / 4 →
      ‖modifiedErfc m z‖ ≤ C * ‖Complex.exp (-z ^ 2)‖ / ‖z‖ ^ (2 * m + 1) := by
  rintro ⟨R₀, C, hbound⟩
  let ω : ℂ := Complex.exp (3 * Real.pi / 4 * I)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [show (3 * Real.pi / 4 : ℂ) * I = (((3 * Real.pi / 4 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hω_sq_re : (-(ω ^ 2)).re = 0 := by
    dsimp [ω]
    rw [← exp_natCast_mul, show (2 : ℕ) * (3 * Real.pi / 4 * I) =
      (((3 * Real.pi / 2 : ℝ) : ℂ) * I) by push_cast; ring, Complex.exp_re]
    simp [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring]
  have h2 : Tendsto (fun r : ℝ ↦ ‖modifiedErfc m ((r : ℂ) * ω)‖) atTop (𝓝 2) := by
    simpa [Complex.norm_ofNat] using (tendsto_modifiedErfc_three_pi_div_four m).norm
  have h0 : Tendsto (fun r : ℝ ↦ C / r ^ (2 * m + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero (2 * m)))
  have hev : ∀ᶠ r : ℝ in atTop,
      ‖modifiedErfc m ((r : ℂ) * ω)‖ ≤ C / r ^ (2 * m + 1) := by
    filter_upwards [eventually_ge_atTop (max R₀ 1)] with r hr
    have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
    have hrR : R₀ ≤ r := (le_max_left R₀ 1).trans hr
    have hnorm_z : ‖(r : ℂ) * ω‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω_norm, mul_one]
    have harg_z : |((r : ℂ) * ω).arg| ≤ 3 * Real.pi / 4 := by
      have hmem : 3 * Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith [Real.pi_pos]
      rw [Complex.arg_ofReal_mul (by linarith),
        show ω = Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * I) by dsimp [ω]; push_cast; ring,
        Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hmem),
        abs_of_pos (by positivity)]
    have hnorm_exp : ‖Complex.exp (-((r : ℂ) * ω) ^ 2)‖ = 1 := by
      rw [Complex.norm_exp, show -((r : ℂ) * ω) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * (-(ω ^ 2)) by
        push_cast; ring, Complex.re_ofReal_mul, hω_sq_re, mul_zero, Real.exp_zero]
    have hbd := hbound ((r : ℂ) * ω) (by rwa [hnorm_z]) harg_z
    rwa [hnorm_z, hnorm_exp, mul_one] at hbd
  have hle : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto h2 h0 hev
  linarith

end Complex

end
