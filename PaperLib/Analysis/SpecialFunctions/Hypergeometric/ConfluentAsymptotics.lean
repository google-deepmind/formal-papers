module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Large-Argument Asymptotics of Confluent Hypergeometric Functions and Tricomi's `U`

This module develops large-argument asymptotic theory for the confluent hypergeometric limit
function `₀F₁`, Kummer's confluent hypergeometric function `₁F₁`, and Tricomi's confluent
hypergeometric function `U(a, b, z)`:

1. **Large-argument asymptotic of `₀F₁(; b; x)`**: via `Real.besselI` and
   `Real.tendsto_sqrt_mul_exp_neg_mul_besselI`, for every real `b` with `∀ n : ℕ, b + n ≠ 0`,
   `₀F₁(; b; x) ~ (Γ(b) / (2 * √π)) * x ^ (1 / 4 - b / 2) * exp (2 * √x)` as `x → +∞`.
2. **Tricomi's confluent hypergeometric function `Complex.kummerU`**: defined by Tricomi's Laplace
   integral `(Γ a)⁻¹ * ∫ t in Ioi 0, exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)` on the
   right half-plane `0 < a.re`, `0 < z.re`, together with exact witness `kummerU a (a + 1) z =
   z ^ (-a)`, real-axis positivity, complex derivative, Kummer's differential equation, closed
   right-half-plane sectorial asymptotic `z ^ a * kummerU a b z → 1`, origin blowup at `0⁺`, and
   `ℂ`-linear independence of `kummerM a b` and `kummerU a b` on `{z : ℂ | 0 < z.re}`.
3. **Large-argument asymptotic expansion of `Complex.kummerM`**: for real `0 < a ≤ b`,
   `₁F₁(a; b; x) = (Γ(b) / Γ(a)) * exp x * x ^ (a - b) * (1 + (b - a) * (1 - a) / x + O(x⁻²))`
   as `x → +∞`, with leading-order ratio limit and `~[atTop]` equivalence.

## Main declarations

* `Real.tendsto_hypergeometric0F1_re_div_asymptotic`,
  `Real.hypergeometric0F1_re_isEquivalent_atTop`,
  `Complex.hypergeometric0F1_ofReal_isEquivalent_atTop`.
* `Complex.kummerU`, `Complex.kummerU_def`, `Complex.kummerU_add_one_middle`,
  `Complex.kummerU_ofReal_im`, `Complex.kummerU_ofReal_re_pos`,
  `Complex.hasDerivAt_kummerU`, `Complex.deriv_kummerU`, `Complex.kummerU_ode`.
* `Complex.tendsto_cpow_mul_kummerU_sector`, `Complex.tendsto_cpow_mul_kummerU_ofReal_atTop`,
  `Complex.kummerU_ofReal_isEquivalent_atTop`,
  `Real.tendsto_rpow_mul_kummerU_re_nhdsGT`, `Real.tendsto_kummerU_re_nhdsGT_atTop`,
  `Complex.linearIndependent_kummerM_kummerU`.
* `Complex.kummerM_ofReal_asymptotic_isBigO`, `Complex.tendsto_kummerM_ofReal_div_asymptotic`,
  `Complex.kummerM_ofReal_isEquivalent_atTop`.

## References

* Menahem Krief, Ryan G. McClarren, *A unified theory of the self-similar supersonic Marshak
  wave problem*, arXiv:2405.04981 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

/-! ### Part 1: Large-argument asymptotic of `₀F₁(; b; x)` -/

section Hypergeometric0F1Asymptotics

private lemma ofReal_add_nat_ne_zero_of_real {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (b : ℂ) + n ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (hb n)

private lemma hypergeometric0F1_re_eq_Gamma_mul_besselI {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    (Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)).re =
      Real.Gamma b * (Real.sqrt x) ^ (1 - b) * Real.besselI (b - 1) (2 * Real.sqrt x) := by
  have hreg := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI b
    (by positivity : 0 < 2 * Real.sqrt x)
  rw [show (2 * Real.sqrt x) ^ 2 / 4 = x by rw [mul_pow, Real.sq_sqrt hx.le]; ring,
    show 2 * Real.sqrt x / 2 = Real.sqrt x by ring] at hreg
  rw [Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun (ofReal_add_nat_ne_zero_of_real hb)
      (x : ℂ),
    Complex.Gamma_ofReal, Complex.re_ofReal_mul, hreg, mul_assoc]

/-- Large-argument ratio limit for the real confluent hypergeometric limit function `₀F₁`:
for every real `b` with `b + n ≠ 0` for all `n : ℕ`,
`(₀F₁(; b; x)).re / ((Γ(b) / (2 * √π)) * x ^ (1 / 4 - b / 2) * exp (2 * √x)) → 1` as `x → ∞`. -/
theorem Real.tendsto_hypergeometric0F1_re_div_asymptotic {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    Tendsto (fun x : ℝ ↦ (Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)).re /
        ((Real.Gamma b / (2 * Real.sqrt π)) * x ^ (1 / 4 - b / 2) * Real.exp (2 * Real.sqrt x)))
      atTop (𝓝 1) := by
  have hΓ : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  refine ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI (b - 1)).comp
    (Filter.Tendsto.const_mul_atTop zero_lt_two Real.tendsto_sqrt_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [hypergeometric0F1_re_eq_Gamma_mul_besselI hb hx]
  have hpow1 : (Real.sqrt x) ^ (1 - b) = x ^ ((1 - b) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
  have hsqrt_prod : Real.sqrt (2 * π * (2 * Real.sqrt x)) =
      2 * Real.sqrt π * x ^ (1 / 4 : ℝ) := by
    rw [show 2 * π * (2 * Real.sqrt x) = 2 ^ 2 * π * Real.sqrt x by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two,
      Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx.le]
    norm_num
  have hpow2 : x ^ ((1 - b) / 2) / x ^ (1 / 4 - b / 2) = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hx]; congr 1; ring
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hxp : x ^ (1 / 4 - b / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hexp : Real.exp (2 * Real.sqrt x) ≠ 0 := (Real.exp_pos _).ne'
  rw [hsqrt_prod, hpow1, Real.exp_neg, ← hpow2]
  field_simp [hΓ, hpi, hxp, hexp]

/-- Large-argument asymptotic equivalence for the real confluent hypergeometric limit function
`₀F₁`: when `b + n ≠ 0` for all `n : ℕ`,
`(₀F₁(; b; x)).re ~ (Γ(b) / (2 * √π)) * x ^ (1 / 4 - b / 2) * exp (2 * √x)` as `x → ∞`. -/
theorem Real.hypergeometric0F1_re_isEquivalent_atTop {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    (fun x : ℝ ↦ (Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)).re) ~[atTop]
      fun x : ℝ ↦
        (Real.Gamma b / (2 * Real.sqrt π)) * x ^ (1 / 4 - b / 2) * Real.exp (2 * Real.sqrt x) := by
  have hΓ : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  refine (isEquivalent_iff_tendsto_one ?_).mpr (Real.tendsto_hypergeometric0F1_re_div_asymptotic hb)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact mul_ne_zero
    (mul_ne_zero (div_ne_zero hΓ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'))
      (Real.rpow_pos_of_pos hx _).ne')
    (Real.exp_pos _).ne'

/-- Large-argument asymptotic equivalence for `Complex.hypergeometric0F1` along the positive real
axis: when `b + n ≠ 0` for all `n : ℕ`,
`₀F₁(; b; x) ~ (Γ(b) / (2 * √π)) * x ^ (1 / 4 - b / 2) * exp (2 * √x)` as `x → ∞`. -/
theorem Complex.hypergeometric0F1_ofReal_isEquivalent_atTop {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    (fun x : ℝ ↦ Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)) ~[atTop]
      fun x : ℝ ↦ (((Real.Gamma b / (2 * Real.sqrt π)) * x ^ (1 / 4 - b / 2) *
        Real.exp (2 * Real.sqrt x) : ℝ) : ℂ) := by
  have h : (fun x : ℝ ↦ (Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)).re -
        (Real.Gamma b / (2 * Real.sqrt π)) * x ^ (1 / 4 - b / 2) * Real.exp (2 * Real.sqrt x))
      =o[atTop] fun x : ℝ ↦
        (Real.Gamma b / (2 * Real.sqrt π)) * x ^ (1 / 4 - b / 2) * Real.exp (2 * Real.sqrt x) :=
    Real.hypergeometric0F1_re_isEquivalent_atTop hb
  rw [Asymptotics.IsEquivalent, ← isLittleO_norm_left, ← isLittleO_norm_right]
  refine (h.norm_left.norm_right).congr' (Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun _ ↦ (Complex.norm_real _).symm)
  have heq : Complex.hypergeometric0F1 (b : ℂ) (x : ℂ) =
      (((Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using Complex.hypergeometric0F1_ofReal_im hb x)
  change ‖(Complex.hypergeometric0F1 (b : ℂ) (x : ℂ)).re - _‖ =
    ‖Complex.hypergeometric0F1 (b : ℂ) (x : ℂ) - _‖
  conv_rhs => rw [heq, ← Complex.ofReal_sub, Complex.norm_real]

end Hypergeometric0F1Asymptotics

/-! ### Part 2: Tricomi's confluent hypergeometric function `U(a, b, z)` -/

section TricomiFunction

namespace Complex

/-- **Tricomi's confluent hypergeometric function** `U(a, b, z)`, defined by Tricomi's Laplace
integral representation
`U(a, b, z) = (Γ a)⁻¹ * ∫ t in Ioi 0, exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)`,
valid for `0 < a.re` and `0 < z.re`. -/
def kummerU (a b z : ℂ) : ℂ :=
  (Gamma a)⁻¹ *
    ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)

/-- Defining Laplace integral formula for `Complex.kummerU`. -/
theorem kummerU_def (a b z : ℂ) :
    kummerU a b z =
      (Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) :=
  (rfl)

private lemma norm_exp_neg_mul_real (z : ℂ) (t : ℝ) :
    ‖exp (-z * (t : ℂ))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]; simp

private lemma norm_one_add_ofReal_cpow {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ‖(1 + (t : ℂ)) ^ c‖ = (1 + t) ^ c.re := by
  rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

private lemma continuousOn_tricomi_kernel (w p q : ℂ) :
    ContinuousOn (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ p * (1 + (t : ℂ)) ^ q) (Ioi 0) :=
  (((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn).mul
    (continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
      Or.inl (by simpa using ht))).mul
    ((continuousOn_const.add continuous_ofReal.continuousOn).cpow_const fun _ (ht : 0 < _) ↦
      Or.inl (by simp; linarith))

private lemma one_add_rpow_le_const_mul_exp {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → (1 + t) ^ c ≤ C * Real.exp (r * t) := by
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + t) hc,
      Real.one_le_exp (by positivity : (0 : ℝ) ≤ r * t)]
  · let n : ℕ := Nat.ceil c
    refine ⟨(2 : ℝ) ^ n * (1 + (n ! : ℝ) * r⁻¹ ^ n), by positivity, fun t ht ↦ ?_⟩
    have h1t : (1 + t) ^ c ≤ (1 + t) ^ n :=
      (Real.rpow_natCast (1 + t) n) ▸
        Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil c)
    have hpow_le : (1 + t) ^ n ≤ (2 : ℝ) ^ n * (1 + t ^ n) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · calc (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
          _ ≤ 2 ^ n * (1 + t ^ n) := by
            nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n, pow_nonneg ht.le n]
      · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
          _ = 2 ^ n * t ^ n := mul_pow 2 t n
          _ ≤ 2 ^ n * (1 + t ^ n) := by gcongr; linarith
    have hexp_ge : 1 ≤ Real.exp (r * t) := Real.one_le_exp (by positivity)
    have htn : t ^ n ≤ (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by
      have h := Real.pow_div_factorial_le_exp (r * t) (by positivity) n
      rw [mul_pow, div_le_iff₀ (by positivity)] at h
      have hrn : 0 < r ^ n := pow_pos hr n
      calc t ^ n = (r ^ n * t ^ n) * r⁻¹ ^ n := by rw [inv_pow]; field_simp [hrn.ne']
        _ ≤ (Real.exp (r * t) * (n ! : ℝ)) * r⁻¹ ^ n := by gcongr
        _ = (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t) := by ring
    calc (1 + t) ^ c ≤ (2 : ℝ) ^ n * (1 + t ^ n) := h1t.trans hpow_le
      _ ≤ (2 : ℝ) ^ n * (Real.exp (r * t) + (n ! : ℝ) * r⁻¹ ^ n * Real.exp (r * t)) := by gcongr
      _ = (2 : ℝ) ^ n * (1 + (n ! : ℝ) * r⁻¹ ^ n) * Real.exp (r * t) := by ring

private lemma integrableOn_tricomi_integrand {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
      (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hz) (b - a - 1).re
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha (half_pos hz)).const_mul C).mono'
    ((continuousOn_tricomi_kernel z (a - 1) (b - a - 1)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, norm_exp_neg_mul_real,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht]
  simp only [sub_re, one_re]
  calc Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1)
      ≤ Real.exp (-(z.re * t)) * t ^ (a.re - 1) * (C * Real.exp (z.re / 2 * t)) := by
        gcongr; simpa [sub_re, one_re] using hbound t ht
    _ = C * (t ^ (a.re - 1) * (Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t))) := by ring
    _ = C * (t ^ (a.re - 1) * Real.exp (-(z.re / 2 * t))) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma integral_exp_neg_mul_cpow_Ioi {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) = Gamma a * z ^ (-a) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ t in Ioi (0 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1)
  let G : ℂ → ℂ := fun w ↦ Gamma a * w ^ (-a)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w₀ (hw₀ : 0 < w₀.re)
    let r : ℝ := w₀.re / 2
    have hr : 0 < r := half_pos hw₀
    have hre_ge : ∀ w ∈ Metric.ball w₀ r, r ≤ w.re := fun w hw ↦ by
      have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h1 := (abs_le.mp (by simpa [sub_re] using abs_re_le_norm (w - w₀))).1
      dsimp [r] at hdist ⊢; linarith
    have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ a.re * Real.exp (-(r * t))) (Ioi 0) := by
      simpa only [add_sub_cancel_right] using
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a.re + 1) (by linarith) hr
    have hF_int : IntegrableOn (fun t : ℝ ↦ exp (-w₀ * t) * (t : ℂ) ^ (a - 1)) (Ioi 0) := by
      simpa using integrableOn_tricomi_integrand (b := a + 1) ha hw₀
    have hmeas : ∀ w, AEStronglyMeasurable
        (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ (a - 1)) (volume.restrict (Ioi 0)) := fun w ↦ by
      simpa using (continuousOn_tricomi_kernel w (a - 1) 0).aestronglyMeasurable measurableSet_Ioi
    have hmeas' : AEStronglyMeasurable
        (fun t : ℝ ↦ -(t : ℂ) * exp (-w₀ * t) * (t : ℂ) ^ (a - 1)) (volume.restrict (Ioi 0)) :=
      (((continuous_neg.comp continuous_ofReal).continuousOn.mul
        (continuousOn_tricomi_kernel w₀ (a - 1) 0)).aestronglyMeasurable measurableSet_Ioi).congr
        (Eventually.of_forall fun _ ↦ by simp [mul_assoc])
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun w t ↦ exp (-w * t) * (t : ℂ) ^ (a - 1))
      (F' := fun w t ↦ -(t : ℂ) * exp (-w * t) * (t : ℂ) ^ (a - 1))
      (bound := fun t ↦ t ^ a.re * Real.exp (-(r * t)))
      (Metric.ball_mem_nhds w₀ hr) (Eventually.of_forall hmeas) hF_int hmeas' ?_ hdom_int
      ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
        norm_exp_neg_mul_real, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
      have hta : t * t ^ (a.re - 1) = t ^ a.re := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht, add_sub_cancel]
      calc t * Real.exp (-(w.re * t)) * t ^ (a.re - 1)
          = t ^ a.re * Real.exp (-(w.re * t)) := by rw [← hta]; ring
        _ ≤ t ^ a.re * Real.exp (-(r * t)) := by gcongr; exact hre_ge w hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
        simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
      exact ((hd1.cexp).mul_const ((t : ℂ) ^ (a - 1))).congr_deriv (by ring)
  have hG_diff : DifferentiableOn ℂ G U := fun _ (hw : 0 < _) ↦
    ((differentiableAt_id.cpow_const (Or.inl hw)).const_mul (Gamma a)).differentiableWithinAt
  have heq_pos : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := fun x hx ↦ by
    dsimp only [F, G]
    have hcongr : ∫ t in Ioi (0 : ℝ), exp (-(x : ℂ) * t) * (t : ℂ) ^ (a - 1) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * exp (-((x : ℂ) * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_comm, neg_mul]
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hx, mul_comm, one_div,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨u, hu_open, h1u, hus⟩ := mem_nhdsWithin.mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu_open 1 h1u
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hus ⟨hball ?_, ?_⟩, heq_pos (1 + ε / 2) (by positivity)⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_iff_differentiableOn hU_open).mpr hF_diff)
    ((analyticOnNhd_iff_differentiableOn hU_open).mpr hG_diff)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hz

/-- Exact closed-form evaluation witness: for `0 < a.re` and `0 < z.re`,
`Complex.kummerU a (a + 1) z = z ^ (-a)`. -/
theorem kummerU_add_one_middle {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    kummerU a (a + 1) z = z ^ (-a) := by
  rw [kummerU_def]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (a + 1 - a - 1) =
      ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [show a + 1 - a - 1 = 0 by ring, cpow_zero, mul_one]
  rw [hcongr, integral_exp_neg_mul_cpow_Ioi ha hz,
    inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos ha)]

private lemma tricomi_integrand_ofReal_eq (a b x : ℝ) {t : ℝ} (ht : 0 < t) :
    exp (-(x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) * (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) =
      ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
  have h1 : exp (-(x : ℂ) * t) = ((Real.exp (-x * t) : ℝ) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; ring
  have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow ht.le]; push_cast; rfl
  have h3 : (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1) = (((1 + t) ^ (b - a - 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by linarith : 0 ≤ 1 + t)]; push_cast; rfl
  rw [h1, h2, h3]; push_cast; rfl

/-- For real `a`, `b`, and `x`, `Complex.kummerU a b x` is real. -/
theorem kummerU_ofReal_im (a b x : ℝ) : (kummerU (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  have h : ∫ t in Ioi (0 : ℝ),
      ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [kummerU_def, Gamma_ofReal, ← ofReal_inv, mul_im, ofReal_im, zero_mul, add_zero,
    setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ tricomi_integrand_ofReal_eq a b x ht),
    h, ofReal_im, mul_zero]

private lemma kummerU_ofReal_re_eq_integral (a b x : ℝ) :
    (kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re =
      (Real.Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) := by
  have h : ∫ t in Ioi (0 : ℝ),
      ((Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [kummerU_def, Gamma_ofReal, ← ofReal_inv, re_ofReal_mul,
    setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ tricomi_integrand_ofReal_eq a b x ht),
    h, ofReal_re]

/-- Positivity witness: for real `0 < a`, any `b : ℝ`, and `0 < x`,
`0 < (Complex.kummerU a b x).re`. -/
theorem kummerU_ofReal_re_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < (kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re := by
  rw [kummerU_ofReal_re_eq_integral]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos ha)) ?_
  have hintC := integrableOn_tricomi_integrand (a := (a : ℂ)) (b := (b : ℂ)) (z := (x : ℂ))
    (by simpa using ha) (by simpa using hx)
  have hintR : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) (Ioi 0) :=
    hintC.re.congr_fun (fun t (ht : 0 < t) ↦ by
      change (exp (-(x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((b : ℂ) - a - 1)).re = _
      rw [tricomi_integrand_ofReal_eq a b x ht, ofReal_re]) measurableSet_Ioi
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hintR]
  · have hsup : (Function.support
        (fun t : ℝ ↦ Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1))) ∩ Ioi 0 =
        Ioi 0 := inter_eq_right.mpr fun t (ht : 0 < t) ↦
      (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _))
        (Real.rpow_pos_of_pos (by linarith) _)).ne'
    rw [hsup, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg (by linarith) _)

/-- Derivative of Tricomi's function `Complex.kummerU a b` for `0 < a.re` and `0 < z.re`:
`HasDerivAt (kummerU a b) (-a * kummerU (a + 1) (b + 1) z) z`. -/
theorem hasDerivAt_kummerU {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (kummerU a b) (-a * kummerU (a + 1) (b + 1) z) z := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz
  have hre_ge : ∀ w ∈ Metric.ball z r, r ≤ w.re := fun w hw ↦ by
    have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h1 := (abs_le.mp (by simpa [sub_re] using abs_re_le_norm (w - z))).1
    dsimp [r] at hdist ⊢; linarith
  obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hr) (b - a - 1).re
  have hdom_base : IntegrableOn (fun t : ℝ ↦ t ^ a.re * Real.exp (-(r / 2 * t))) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a.re + 1) (by linarith) (half_pos hr)
  have hdom_int := hdom_base.const_mul C
  have hF_meas : ∀ w, AEStronglyMeasurable
      (fun t : ℝ ↦ exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
      (volume.restrict (Ioi 0)) := fun w ↦
    (continuousOn_tricomi_kernel w (a - 1) (b - a - 1)).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ -(t : ℂ) * exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
      (volume.restrict (Ioi 0)) :=
    (((continuous_neg.comp continuous_ofReal).continuousOn.mul
      (continuousOn_tricomi_kernel z (a - 1) (b - a - 1))).aestronglyMeasurable
        measurableSet_Ioi).congr (Eventually.of_forall fun _ ↦ by simp [mul_assoc])
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w t ↦ exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
    (F' := fun w t ↦ -(t : ℂ) * exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))
    (bound := fun t ↦ C * (t ^ a.re * Real.exp (-(r / 2 * t))))
    (Metric.ball_mem_nhds z hr) (Eventually.of_forall hF_meas)
    (integrableOn_tricomi_integrand ha hz) hF'_meas ?_ hdom_int ?_
  · have hmul := hder.2.const_mul (Gamma a)⁻¹
    rw [show (fun w ↦ (Gamma a)⁻¹ *
        ∫ t in Ioi (0 : ℝ), exp (-w * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) =
        kummerU a b from funext fun w ↦ (kummerU_def a b w).symm] at hmul
    refine hmul.congr_deriv ?_
    have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
    have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
    have hcongr : ∫ t in Ioi (0 : ℝ),
          -(t : ℂ) * exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) =
        -(∫ t in Ioi (0 : ℝ),
          exp (-z * t) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (b + 1 - (a + 1) - 1)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hpow : (t : ℂ) * (t : ℂ) ^ (a - 1) = (t : ℂ) ^ (a + 1 - 1) := by
        nth_rw 1 [← cpow_one (t : ℂ)]
        rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]; congr 1; ring
      rw [show b + 1 - (a + 1) - 1 = b - a - 1 by ring, ← hpow]; ring
    rw [hcongr, kummerU_def, Gamma_add_one a ha0]; field_simp [ha0, hΓ]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
      norm_exp_neg_mul_real, Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht,
      sub_re, sub_re, one_re]
    have hta : t * t ^ (a.re - 1) = t ^ a.re := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht, add_sub_cancel]
    calc t * Real.exp (-(w.re * t)) * t ^ (a.re - 1) * (1 + t) ^ (b.re - a.re - 1)
        ≤ t * Real.exp (-(r * t)) * t ^ (a.re - 1) * (C * Real.exp (r / 2 * t)) := by
          gcongr; · exact hre_ge w hw
          · simpa [sub_re, one_re] using hbound t ht
      _ = C * ((t * t ^ (a.re - 1)) * (Real.exp (-(r * t)) * Real.exp (r / 2 * t))) := by ring
      _ = C * (t ^ a.re * Real.exp (-(r / 2 * t))) := by rw [hta, ← Real.exp_add]; congr 3; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
    have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
    exact (((hd1.cexp).mul_const ((t : ℂ) ^ (a - 1))).mul_const
      ((1 + (t : ℂ)) ^ (b - a - 1))).congr_deriv (by ring)

/-- Derivative formula `deriv (Complex.kummerU a b) z = -a * Complex.kummerU (a + 1) (b + 1) z`
for `0 < a.re` and `0 < z.re`. -/
theorem deriv_kummerU {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (kummerU a b) z = -a * kummerU (a + 1) (b + 1) z :=
  (hasDerivAt_kummerU ha b hz).deriv

private lemma integral_tricomi_ibp {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    (-z) * (∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a + 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (b - z) * (∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) +
      a * (∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) = 0 := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have ha2 : 0 < (a + 1 + 1).re := by simp; linarith
  let g : ℝ → ℂ := fun t ↦
    if t ≤ 0 then 0 else exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a)
  let g' : ℝ → ℂ := fun t ↦
    (-z * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a) + a * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a) +
      (b - a) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) * exp (-z * t)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(z.re * t)) * t ^ a.re * (1 + t) ^ (b - a).re)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(z.re * t))) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(z.re * t))).tendsto
          (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ t ^ a.re) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow ha.ne'] using
          (Real.continuousAt_rpow_const 0 a.re (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (b - a).re) (𝓝[>] 0) (𝓝 1) := by
        simpa using (((continuous_const.add continuous_id).continuousAt.rpow continuousAt_const
          (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (h1.mul h2).mul h3
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun t (ht : 0 ≤ t) hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa [g] using hε
    · have hnorm : ‖g t‖ = Real.exp (-(z.re * t)) * t ^ a.re * (1 + t) ^ (b - a).re := by
        simp only [g, not_le.mpr ht0, ↓reduceIte, norm_mul, norm_exp_neg_mul_real,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, norm_one_add_ofReal_cpow ht0]
      rw [dist_zero_right, hnorm]
      have hlt := hδ_bd ht0 hdist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
        (Real.rpow_nonneg (by linarith) _))] at hlt
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t (ht : 0 < t) ↦ by
    have hev : g =ᶠ[𝓝 t] fun s : ℝ ↦
        exp (-z * (s : ℂ)) * (s : ℂ) ^ a * (1 + (s : ℂ)) ^ (b - a) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      simp only [g, not_le.mpr hs, ↓reduceIte]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_exp : HasDerivAt (fun s : ℝ ↦ exp (-z * (s : ℂ))) (-z * exp (-z * t)) t :=
      ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z) :
        HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t).cexp).congr_deriv (by ring)
    have hd_ta : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ a) (a * (t : ℂ) ^ (a - 1)) t := by
      simpa [Function.comp_def] using ((hasDerivAt_id (t : ℂ)).cpow_const (c := a)
        (Or.inl (by simpa using ht))).comp_ofReal
    have hd_1t : HasDerivAt (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (b - a))
        ((b - a) * (1 + (t : ℂ)) ^ (b - a - 1)) t := by
      simpa [Function.comp_def] using (((hasDerivAt_id (t : ℂ)).const_add 1).cpow_const
        (c := b - a) (Or.inl (by simp; linarith))).comp_ofReal
    exact ((hd_exp.mul hd_ta).mul hd_1t).congr_deriv (by dsimp [g']; ring)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, _, hbound⟩ := one_add_rpow_le_const_mul_exp (half_pos hz) (b - a).re
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re (z.re / 2)
        (half_pos hz)).const_mul C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    simp only [g, not_le.mpr ht, ↓reduceIte, norm_mul, norm_exp_neg_mul_real,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_one_add_ofReal_cpow ht]
    calc Real.exp (-(z.re * t)) * t ^ a.re * (1 + t) ^ (b - a).re
        ≤ Real.exp (-(z.re * t)) * t ^ a.re * (C * Real.exp (z.re / 2 * t)) := by
          gcongr; exact hbound t ht
      _ = C * (t ^ a.re * (Real.exp (-(z.re * t)) * Real.exp (z.re / 2 * t))) := by ring
      _ = C * (t ^ a.re * Real.exp (-(z.re / 2 * t))) := by rw [← Real.exp_add]; congr 3; ring
  have hI0 := integrableOn_tricomi_integrand (a := a) (b := b) ha hz
  have hI1 : IntegrableOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) (Ioi 0) := by
    simpa [add_sub_cancel_right] using
      integrableOn_tricomi_integrand (a := a + 1) (b := b + 1) ha1 hz
  have hI2 : IntegrableOn
      (fun t : ℝ ↦ exp (-z * t) * (t : ℂ) ^ (a + 1) * (1 + (t : ℂ)) ^ (b - a - 1)) (Ioi 0) := by
    simpa [show b + 1 + 1 - (a + 1 + 1) - 1 = b - a - 1 by ring] using
      integrableOn_tricomi_integrand (a := a + 1 + 1) (b := b + 1 + 1) ha2 hz
  have hg'_eq : ∀ t ∈ Ioi (0 : ℝ), g' t =
      (-z) * (exp (-z * t) * (t : ℂ) ^ (a + 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (b - z) * (exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) +
      a * (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) := by
    intro t (ht : 0 < t)
    have htp : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h1tp : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    have h1t_pow : (1 + (t : ℂ)) ^ (b - a) = (1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - a - 1) := by
      nth_rw 2 [← cpow_one (1 + (t : ℂ))]; rw [← cpow_add _ _ h1tp]; congr 1; ring
    have hta1 : (t : ℂ) ^ (a + 1) = (t : ℂ) * (t : ℂ) ^ a := by
      rw [cpow_add _ _ htp, cpow_one, mul_comm]
    have hta0 : (t : ℂ) ^ a = (t : ℂ) * (t : ℂ) ^ (a - 1) := by
      nth_rw 2 [← cpow_one (t : ℂ)]; rw [← cpow_add _ _ htp]; congr 1; ring
    dsimp [g']; rw [h1t_pow, hta1]
    have hstep : (t : ℂ) ^ (a - 1) * ((1 + (t : ℂ)) * (1 + (t : ℂ)) ^ (b - a - 1)) =
        (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) +
        (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1) := by rw [hta0]; ring
    linear_combination a * exp (-z * t) * hstep
  have hcomb_int : IntegrableOn (fun t : ℝ ↦
      (-z) * (exp (-z * t) * (t : ℂ) ^ (a + 1) * (1 + (t : ℂ)) ^ (b - a - 1)) +
      (b - z) * (exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)) +
      a * (exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1))) (Ioi 0) :=
    ((hI2.const_mul (-z)).add (hI1.const_mul (b - z))).add (hI0.const_mul a)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv
    (hcomb_int.congr_fun (fun t ht ↦ (hg'_eq t ht).symm) measurableSet_Ioi) hg_top
  simp only [g, le_refl, ↓reduceIte, sub_zero] at hftc
  have h1 := integral_add ((hI2.const_mul (-z)).add (hI1.const_mul (b - z))) (hI0.const_mul a)
  have h2 := integral_add (hI2.const_mul (-z)) (hI1.const_mul (b - z))
  have h3 := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hg'_eq
  simp only [Pi.add_apply, integral_const_mul] at h1 h2
  rw [← h2, ← h1, ← h3, hftc]

/-- **Kummer's confluent differential equation** for Tricomi's function: for `0 < a.re`, any
`b : ℂ`, and `0 < z.re`, `z * U''(z) + (b - z) * U'(z) - a * U(z) = 0`. -/
theorem kummerU_ode {a : ℂ} (ha : 0 < a.re) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z * deriv (deriv (kummerU a b)) z + (b - z) * deriv (kummerU a b) z -
      a * kummerU a b z = 0 := by
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have hd1_ev : deriv (kummerU a b) =ᶠ[𝓝 z] fun w ↦ -a * kummerU (a + 1) (b + 1) w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact deriv_kummerU ha b hw
  have hd2 : deriv (deriv (kummerU a b)) z = a * (a + 1) * kummerU (a + 1 + 1) (b + 1 + 1) z := by
    rw [hd1_ev.deriv_eq, ((hasDerivAt_kummerU ha1 (b + 1) hz).const_mul (-a)).deriv]; ring
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have ha1_ne : a + 1 ≠ 0 := fun h ↦ by simp [h] at ha1
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  rw [hd2, deriv_kummerU ha b hz, kummerU_def, kummerU_def, kummerU_def,
    Gamma_add_one (a + 1) ha1_ne, Gamma_add_one a ha0]
  simp only [show b + 1 - (a + 1) - 1 = b - a - 1 by ring,
    show b + 1 + 1 - (a + 1 + 1) - 1 = b - a - 1 by ring, add_sub_cancel_right]
  let J2 := ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a + 1) * (1 + (t : ℂ)) ^ (b - a - 1)
  let J1 := ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ a * (1 + (t : ℂ)) ^ (b - a - 1)
  let J0 := ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)
  have hscale : z * (a * (a + 1) * (((a + 1) * (a * Gamma a))⁻¹ * J2)) +
      (b - z) * (-a * ((a * Gamma a)⁻¹ * J1)) - a * ((Gamma a)⁻¹ * J0) =
      -(Gamma a)⁻¹ * ((-z) * J2 + (b - z) * J1 + a * J0) := by
    field_simp [ha0, ha1_ne, hΓ]; ring
  change z * (a * (a + 1) * (((a + 1) * (a * Gamma a))⁻¹ * J2)) +
    (b - z) * (-a * ((a * Gamma a)⁻¹ * J1)) - a * ((Gamma a)⁻¹ * J0) = 0
  rw [hscale, integral_tricomi_ibp ha b hz, mul_zero]

/-! #### Large-argument asymptotics of Tricomi's `U(a, b, z)` -/

private lemma kummerU_sector_error_le {a : ℂ} (ha : 0 < a.re) (b : ℂ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hsec : δ * ‖z‖ ≤ z.re) (hre1 : 1 ≤ z.re) :
    ‖z ^ a * kummerU a b z - 1‖ ≤
      (Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) / ‖Gamma a‖) *
        ∫ s in Ioi (0 : ℝ),
          Real.exp (-s) * s ^ (a.re - 1) * ‖(1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1‖ := by
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hzr : 0 < z.re := by linarith
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzr
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let w : ℂ := z / (z.re : ℂ)
  have hw_re : w.re = 1 := by dsimp [w]; rw [div_ofReal_re, div_self hzr.ne']
  have hzrc : (z.re : ℂ) ≠ 0 := ofReal_ne_zero.mpr hzr.ne'
  have hscale : ∫ t in Ioi (0 : ℝ),
        exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) =
      ((z.re : ℂ) ^ (-a)) * ∫ s in Ioi (0 : ℝ),
        exp (-w * s) * (s : ℂ) ^ (a - 1) * (1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ exp (-w * s) * (s : ℂ) ^ (a - 1) *
        (1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1)) (0 : ℝ) hzr
    rw [mul_zero] at hcomp
    have hcongr : ∫ t in Ioi (0 : ℝ),
          exp (-z * t) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) =
        (z.re : ℂ) ^ (1 - a) * ∫ t in Ioi (0 : ℝ),
          exp (-w * (z.re * t : ℝ)) * ((z.re * t : ℝ) : ℂ) ^ (a - 1) *
            (1 + (((z.re * t) / z.re : ℝ) : ℂ)) ^ (b - a - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hexp_arg : -w * ((z.re * t : ℝ) : ℂ) = -z * (t : ℂ) := by
        dsimp [w]; push_cast; field_simp [hzrc]
      have hpow_cancel : (z.re : ℂ) ^ (1 - a) * (z.re : ℂ) ^ (a - 1) = 1 := by
        rw [← cpow_add _ _ hzrc, show 1 - a + (a - 1) = 0 by ring, cpow_zero]
      rw [hexp_arg, mul_div_cancel_left₀ t hzr.ne', ofReal_mul,
        Complex.ofReal_mul_cpow hzr.le]
      linear_combination
        -(exp (-z * (t : ℂ)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1)) * hpow_cancel
    rw [hcongr, hcomp, Complex.real_smul, ← mul_assoc]; congr 1
    rw [ofReal_inv, ← cpow_neg_one (z.re : ℂ), ← cpow_add _ _ hzrc]; congr 1; ring
  have hw_pow : z ^ a * ((z.re : ℂ) ^ (-a) * w ^ (-a)) = 1 := by
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw_re; norm_num at hw_re
    have hmul_pow : z ^ a = (z.re : ℂ) ^ a * w ^ a := by
      have hzw : z = (z.re : ℂ) * w := by dsimp [w]; field_simp [hzrc]
      conv_lhs => rw [hzw]
      rw [cpow_def_of_ne_zero (mul_ne_zero hzrc hw0), log_ofReal_mul hzr hw0,
        ofReal_log hzr.le, add_mul, exp_add,
        ← cpow_def_of_ne_zero hzrc, ← cpow_def_of_ne_zero hw0]
    have h1 : (z.re : ℂ) ^ a * (z.re : ℂ) ^ (-a) = 1 := by
      rw [← cpow_add _ _ hzrc, add_neg_cancel, cpow_zero]
    have h2 : w ^ a * w ^ (-a) = 1 := by rw [← cpow_add _ _ hw0, add_neg_cancel, cpow_zero]
    rw [hmul_pow]; linear_combination w ^ a * w ^ (-a) * h1 + h2
  obtain ⟨K, _, hK_bd⟩ := one_add_rpow_le_const_mul_exp (r := (1 / 2 : ℝ)) (by norm_num)
    (max 0 (b - a - 1).re)
  have hB_int : IntegrableOn
      (fun s : ℝ ↦ (1 + K * Real.exp (s / 2)) * (Real.exp (-s) * s ^ (a.re - 1))) (Ioi 0) :=
    ((Real.GammaIntegral_convergent ha).add
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (r := 1 / 2) ha
        (by norm_num)).const_mul K)).congr_fun (fun s _ ↦ by
      dsimp only [Pi.add_apply]
      have hexp : Real.exp (s / 2) * Real.exp (-s) = Real.exp (-(1 / 2 * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination K * s ^ (a.re - 1) * hexp.symm) measurableSet_Ioi
  have hI_int : IntegrableOn
      (fun s : ℝ ↦ exp (-w * s) * (s : ℂ) ^ (a - 1) *
        (1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1)) (Ioi 0) := by
    refine hB_int.mono' ((((continuous_exp.comp
        (continuous_const.mul continuous_ofReal)).continuousOn.mul
      (continuous_ofReal.continuousOn.cpow_const fun _ (hs : 0 < _) ↦
        Or.inl (by simpa using hs))).mul
      ((continuousOn_const.add (continuous_ofReal.comp
        (continuous_id.div_const z.re)).continuousOn).cpow_const fun s (hs : 0 < s) ↦
          Or.inl (by change 0 < 1 + s / z.re; positivity))).aestronglyMeasurable measurableSet_Ioi)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_mul, norm_exp_neg_mul_real, hw_re, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hs,
      show (1 : ℂ) + ((s / z.re : ℝ) : ℂ) = ((1 + s / z.re : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, sub_re, one_re]
    have hpow_le : (1 + s / z.re) ^ (b.re - a.re - 1) ≤ (1 + s) ^ max 0 (b - a - 1).re :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hs hzr])
        (by simp only [sub_re, one_re]; exact le_max_right _ _)).trans
        (Real.rpow_le_rpow (by positivity) (by gcongr; exact div_le_self hs.le hre1)
          (le_max_left _ _))
    have hK_s := hK_bd s hs; rw [show (1 / 2 : ℝ) * s = s / 2 by ring] at hK_s
    calc Real.exp (-s) * s ^ (a.re - 1) * (1 + s / z.re) ^ (b.re - a.re - 1)
        ≤ Real.exp (-s) * s ^ (a.re - 1) * (K * Real.exp (s / 2)) := by
          gcongr; exact hpow_le.trans hK_s
      _ ≤ (1 + K * Real.exp (s / 2)) * (Real.exp (-s) * s ^ (a.re - 1)) := by
          nlinarith [mul_nonneg (Real.exp_pos (-s)).le (Real.rpow_nonneg hs.le (a.re - 1))]
  have href_int : IntegrableOn (fun s : ℝ ↦ exp (-w * s) * (s : ℂ) ^ (a - 1)) (Ioi 0) := by
    simpa using integrableOn_tricomi_integrand (a := a) (b := a + 1) (z := w) ha (by linarith)
  have hdiff_eq : z ^ a * kummerU a b z - 1 =
      (z ^ a * (z.re : ℂ) ^ (-a)) * (Gamma a)⁻¹ * ∫ s in Ioi (0 : ℝ),
        exp (-w * s) * (s : ℂ) ^ (a - 1) * ((1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1) := by
    rw [kummerU_def, hscale]
    have hsub : (∫ s in Ioi (0 : ℝ),
          exp (-w * s) * (s : ℂ) ^ (a - 1) * ((1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1)) =
        (∫ s in Ioi (0 : ℝ),
          exp (-w * s) * (s : ℂ) ^ (a - 1) * (1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1)) -
        (∫ s in Ioi (0 : ℝ), exp (-w * s) * (s : ℂ) ^ (a - 1)) := by
      rw [← integral_sub hI_int href_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsub, integral_exp_neg_mul_cpow_Ioi ha (by linarith), mul_sub]
    have h1term : (z ^ a * (z.re : ℂ) ^ (-a)) * (Gamma a)⁻¹ * (Gamma a * w ^ (-a)) = 1 := by
      calc (z ^ a * (z.re : ℂ) ^ (-a)) * (Gamma a)⁻¹ * (Gamma a * w ^ (-a))
          = ((Gamma a)⁻¹ * Gamma a) * (z ^ a * ((z.re : ℂ) ^ (-a) * w ^ (-a))) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hΓ, hw_pow, mul_one]
    rw [h1term]; ring
  have hpref_le : ‖z ^ a * (z.re : ℂ) ^ (-a)‖ ≤ Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hzr, neg_re,
      Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp, mul_re, log_re, log_im, Real.exp_sub,
      div_eq_mul_inv, ← Real.exp_neg, Real.exp_mul, Real.exp_log hzn]
    have hle : ‖z‖ / z.re ≤ δ⁻¹ := by
      rw [div_le_iff₀ hzr, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hδ]; linarith
    have hratio : (‖z‖ / z.re) ^ a.re ≤ max 1 (δ ^ (-a.re)) :=
      (Real.rpow_le_rpow (by positivity) hle ha.le).trans
        (by rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]; exact le_max_right _ _)
    have harg_exp : Real.exp (-(z.arg * a.im)) ≤ Real.exp (π * |a.im|) :=
      Real.exp_le_exp.mpr <| (neg_le_abs _).trans <| by
        rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi z
    calc ‖z‖ ^ a.re * Real.exp (-(z.arg * a.im)) * z.re ^ (-a.re)
        = Real.exp (-(z.arg * a.im)) * (‖z‖ / z.re) ^ a.re := by
          rw [Real.div_rpow hzn.le hzr.le, div_eq_mul_inv, Real.rpow_neg hzr.le]; ring
      _ ≤ Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) :=
          mul_le_mul harg_exp hratio (by positivity) (Real.exp_pos _).le
  rw [hdiff_eq, norm_mul, norm_mul, norm_inv]
  have hC_nn : 0 ≤ Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) :=
    mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
  calc ‖z ^ a * (z.re : ℂ) ^ (-a)‖ * ‖Gamma a‖⁻¹ *
        ‖∫ s in Ioi (0 : ℝ),
          exp (-w * s) * (s : ℂ) ^ (a - 1) * ((1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1)‖
      ≤ (Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) / ‖Gamma a‖) *
        ∫ s in Ioi (0 : ℝ),
          ‖exp (-w * s) * (s : ℂ) ^ (a - 1) * ((1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1)‖ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hpref_le (by positivity))
          (norm_integral_le_integral_norm _) (norm_nonneg _) (by positivity)
    _ = (Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) / ‖Gamma a‖) *
        ∫ s in Ioi (0 : ℝ),
          Real.exp (-s) * s ^ (a.re - 1) * ‖(1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1‖ := by
        congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        rw [norm_mul, norm_mul, norm_exp_neg_mul_real, hw_re, one_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hs, sub_re, one_re]

/-- **Complex sectorial large-argument asymptotic of Tricomi's `U`**: for `0 < a.re`, any `b : ℂ`,
and any sector parameter `0 < δ`, `z ^ a * Complex.kummerU a b z → 1` as `‖z‖ → ∞` within the
closed sector `{z : ℂ | δ * ‖z‖ ≤ z.re}`. -/
theorem tendsto_cpow_mul_kummerU_sector {a : ℂ} (ha : 0 < a.re) (b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z : ℂ ↦ z ^ a * kummerU a b z)
      (comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}) (𝓝 1) := by
  let l : Filter ℂ := comap norm atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}
  have hl_sec : ∀ᶠ z : ℂ in l, δ * ‖z‖ ≤ z.re :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hl_re : Tendsto (fun z : ℂ ↦ z.re) l atTop :=
    tendsto_atTop_mono' l hl_sec ((tendsto_comap.mono_left inf_le_left).const_mul_atTop hδ)
  let M : ℝ := max 0 (b - a - 1).re
  obtain ⟨K, _, hK_bd⟩ := one_add_rpow_le_const_mul_exp (r := (1 / 2 : ℝ)) (by norm_num) M
  let B : ℝ → ℝ := fun s ↦ (1 + K * Real.exp (s / 2)) * (Real.exp (-s) * s ^ (a.re - 1))
  have hB_int : IntegrableOn B (Ioi 0) :=
    ((Real.GammaIntegral_convergent ha).add
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (r := 1 / 2) ha
        (by norm_num)).const_mul K)).congr_fun (fun s _ ↦ by
      dsimp only [B, Pi.add_apply]
      have hexp : Real.exp (s / 2) * Real.exp (-s) = Real.exp (-(1 / 2 * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination K * s ^ (a.re - 1) * hexp.symm) measurableSet_Ioi
  have hdom_lim : Tendsto (fun r : ℝ ↦ ∫ s in Ioi (0 : ℝ),
        Real.exp (-s) * s ^ (a.re - 1) * ‖(1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1) - 1‖)
      atTop (𝓝 0) := by
    have hconv := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (l := (atTop : Filter ℝ))
      (F := fun r s ↦
        Real.exp (-s) * s ^ (a.re - 1) * ‖(1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1) - 1‖)
      (f := fun _ ↦ (0 : ℝ)) B ?_ ?_ hB_int ?_
    · simpa only [integral_zero] using hconv
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
      exact (((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.rpow_const fun _ (hs : 0 < _) ↦ Or.inl hs.ne')).mul
        ((((continuousOn_const.add (continuous_ofReal.comp
          (continuous_id.div_const r)).continuousOn).cpow_const fun s (hs : 0 < s) ↦
            Or.inl (by change 0 < 1 + s / r; positivity)).sub
          continuousOn_const).norm)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (by positivity)]
      have hnorm_sub : ‖(1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1) - 1‖ ≤
          1 + K * Real.exp (s / 2) := by
        have htri := norm_sub_le ((1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1)) 1
        have h1 : ‖(1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1)‖ = (1 + s / r) ^ (b - a - 1).re := by
          rw [show (1 : ℂ) + ((s / r : ℝ) : ℂ) = ((1 + s / r : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
        rw [norm_one, h1] at htri
        have hle : (1 + s / r) ^ (b - a - 1).re ≤ (1 + s) ^ M :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos hs (by linarith : 0 < r)])
            (le_max_right _ _)).trans
            (Real.rpow_le_rpow (by positivity) (by gcongr; exact div_le_self hs.le hr)
              (le_max_left _ _))
        have hK_s := hK_bd s hs; rw [show (1 / 2 : ℝ) * s = s / 2 by ring] at hK_s
        linarith
      dsimp only [B]; rw [mul_comm (1 + K * Real.exp (s / 2))]
      exact mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hbase : Tendsto (fun r : ℝ ↦ (1 : ℂ) + ((s / r : ℝ) : ℂ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.div_atTop tendsto_id))
      have hcpow : Tendsto (fun r : ℝ ↦ (1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using ((continuousAt_cpow_const (a := 1) (b := b - a - 1)
          (Or.inl zero_lt_one)).tendsto.comp hbase)
      have hsub : Tendsto (fun r : ℝ ↦ ‖(1 + ((s / r : ℝ) : ℂ)) ^ (b - a - 1) - 1‖)
          atTop (𝓝 0) := by
        simpa using (hcpow.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
      simpa using (tendsto_const_nhds (x := Real.exp (-s) * s ^ (a.re - 1))).mul hsub
  change Tendsto (fun z : ℂ ↦ z ^ a * kummerU a b z) l (𝓝 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C_sec : ℝ := Real.exp (π * |a.im|) * max 1 (δ ^ (-a.re)) / ‖Gamma a‖
  have hdiff_bound : ∀ᶠ z : ℂ in l,
      ‖z ^ a * kummerU a b z - 1‖ ≤
        C_sec * ∫ s in Ioi (0 : ℝ),
          Real.exp (-s) * s ^ (a.re - 1) * ‖(1 + ((s / z.re : ℝ) : ℂ)) ^ (b - a - 1) - 1‖ := by
    filter_upwards [hl_sec, hl_re.eventually (eventually_ge_atTop 1)] with z hsec hre1
    exact kummerU_sector_error_le ha b hδ hsec hre1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_bound ?_
  have hcomp := (hdom_lim.comp hl_re).const_mul C_sec
  rwa [mul_zero] at hcomp

/-- **Positive-real large-argument asymptotic of Tricomi's `U`**: for `0 < a.re` and any `b : ℂ`,
`(x : ℂ) ^ a * Complex.kummerU a b x → 1` as `x → ∞` in `ℝ`. -/
theorem tendsto_cpow_mul_kummerU_ofReal_atTop {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ a * kummerU a b (x : ℂ)) atTop (𝓝 1) := by
  refine (tendsto_cpow_mul_kummerU_sector ha b zero_lt_one).comp ?_
  rw [tendsto_inf, tendsto_comap_iff, tendsto_principal]
  refine ⟨tendsto_id.congr' ?_, ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simp [Real.norm_of_nonneg hx]

/-- Asymptotic equivalence `Complex.kummerU a b (x : ℂ) ~ (x : ℂ) ^ (-a)` as `x → ∞` in `ℝ`
for `0 < a.re` and any `b : ℂ`. -/
theorem kummerU_ofReal_isEquivalent_atTop {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    (fun x : ℝ ↦ kummerU a b (x : ℂ)) ~[atTop] fun x : ℝ ↦ (x : ℂ) ^ (-a) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  · refine (tendsto_cpow_mul_kummerU_ofReal_atTop ha b).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    change (x : ℂ) ^ a * kummerU a b (x : ℂ) = kummerU a b (x : ℂ) / (x : ℂ) ^ (-a)
    rw [cpow_neg, div_inv_eq_mul, mul_comm]

end Complex

/-! #### Right-hand origin blowup and linear independence of `kummerM` and `kummerU` -/

/-- **Origin blowup rate of Tricomi's `U`**: for real `0 < a` and `1 < b`,
`x ^ (b - 1) * (Complex.kummerU a b x).re → Γ(b - 1) / Γ(a)` as `x → 0⁺`. -/
theorem Real.tendsto_rpow_mul_kummerU_re_nhdsGT {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    Tendsto (fun x : ℝ ↦ x ^ (b - 1) * (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re)
      (𝓝[>] 0) (𝓝 (Real.Gamma (b - 1) / Real.Gamma a)) := by
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  let B : ℝ → ℝ := fun u ↦
    Real.exp (-u) * (u ^ (b - 2) + u ^ (a - 1) * (1 + u) ^ max 0 (b - a - 1))
  have hB_int : IntegrableOn B (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (b - 2)) (Ioi 0) := by
      simpa [show b - 1 - 1 = b - 2 by ring] using Real.GammaIntegral_convergent hb1
    obtain ⟨K, _, hK_bd⟩ := Complex.one_add_rpow_le_const_mul_exp (r := (1 / 2 : ℝ))
      (by norm_num) (max 0 (b - a - 1))
    have h2 : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-u) * (u ^ (a - 1) * (1 + u) ^ max 0 (b - a - 1))) (Ioi 0) := by
      refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (r := 1 / 2) ha
        (by norm_num)).const_mul K).mono'
        (((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          ((continuousOn_id.rpow_const fun _ (hu : 0 < _) ↦ Or.inl hu.ne').mul
            ((continuousOn_const.add continuousOn_id).rpow_const fun u (hu : 0 < u) ↦
              Or.inl (by change (1 : ℝ) + u ≠ 0; linarith)))).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (by positivity)]
      calc Real.exp (-u) * (u ^ (a - 1) * (1 + u) ^ max 0 (b - a - 1))
          ≤ Real.exp (-u) * (u ^ (a - 1) * (K * Real.exp (1 / 2 * u))) := by
            gcongr; exact hK_bd u hu
        _ = K * (u ^ (a - 1) * (Real.exp (-u) * Real.exp (1 / 2 * u))) := by ring
        _ = K * (u ^ (a - 1) * Real.exp (-(1 / 2 * u))) := by rw [← Real.exp_add]; congr 3; ring
    exact (h1.add h2).congr_fun (fun _ _ ↦ by dsimp [B, Pi.add_apply]; ring) measurableSet_Ioi
  have hint_lim : Tendsto
      (fun x : ℝ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) * (x + u) ^ (b - a - 1))
      (𝓝[>] 0) (𝓝 (Real.Gamma (b - 1))) := by
    rw [Real.Gamma_eq_integral hb1, setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
      show Real.exp (-u) * u ^ (b - 1 - 1) = Real.exp (-u) * u ^ (a - 1) * u ^ (b - a - 1) by
        rw [mul_assoc, ← Real.rpow_add hu]; congr 2; ring]
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact (((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.rpow_const fun _ (hu : 0 < _) ↦ Or.inl hu.ne')).mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun u (hu : 0 < u) ↦
          Or.inl (by change x + u ≠ 0; linarith [hx.1]))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hxu_pos : 0 < x + u := by linarith [hx.1]
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [B]
      rcases le_or_gt (b - a - 1) 0 with hba | hba
      · have hle := Real.rpow_le_rpow_of_nonpos hu (by linarith [hx.1] : u ≤ x + u) hba
        have hpow : u ^ (a - 1) * u ^ (b - a - 1) = u ^ (b - 2) := by
          rw [← Real.rpow_add hu]; congr 1; ring
        calc Real.exp (-u) * u ^ (a - 1) * (x + u) ^ (b - a - 1)
            ≤ Real.exp (-u) * (u ^ (a - 1) * u ^ (b - a - 1)) := by rw [mul_assoc]; gcongr
          _ = Real.exp (-u) * u ^ (b - 2) := by rw [hpow]
          _ ≤ Real.exp (-u) * (u ^ (b - 2) + u ^ (a - 1) * (1 + u) ^ max 0 (b - a - 1)) := by
              gcongr
              linarith [mul_nonneg (Real.rpow_nonneg hu.le (a - 1))
                (Real.rpow_nonneg (by linarith : 0 ≤ 1 + u) (max 0 (b - a - 1)))]
      · have hle : (x + u) ^ (b - a - 1) ≤ (1 + u) ^ max 0 (b - a - 1) := by
          rw [max_eq_right hba.le]
          exact Real.rpow_le_rpow hxu_pos.le (by linarith [hx.2]) hba.le
        calc Real.exp (-u) * u ^ (a - 1) * (x + u) ^ (b - a - 1)
            ≤ Real.exp (-u) * (u ^ (a - 1) * (1 + u) ^ max 0 (b - a - 1)) := by
              rw [mul_assoc]; gcongr
          _ ≤ Real.exp (-u) * (u ^ (b - 2) + u ^ (a - 1) * (1 + u) ^ max 0 (b - a - 1)) := by
              gcongr; linarith [Real.rpow_nonneg hu.le (b - 2)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hadd : Tendsto (fun x : ℝ ↦ x + u) (𝓝[>] 0) (𝓝 u) := by
        simpa using ((by fun_prop : Continuous fun x : ℝ ↦ x + u).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul (hadd.rpow tendsto_const_nhds (Or.inl hu.ne'))
  refine (div_eq_inv_mul (Real.Gamma (b - 1)) (Real.Gamma a) ▸
    hint_lim.const_mul (Real.Gamma a)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Complex.kummerU_ofReal_re_eq_integral, ← mul_assoc, mul_comm (x ^ (b - 1)), mul_assoc]
  congr 1
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1) * (x + u) ^ (b - a - 1)) (0 : ℝ) hx
  rw [mul_zero, smul_eq_mul] at hcomp
  have hstep : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) * (x + u) ^ (b - a - 1) =
      x * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(x * t)) * (x * t) ^ (a - 1) * (x + x * t) ^ (b - a - 1) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  rw [hstep, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have h3 : x * x ^ (a - 1) * x ^ (b - a - 1) = x ^ (b - 1) := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  rw [Real.mul_rpow hx.le ht.le, show x + x * t = x * (1 + t) by ring,
    Real.mul_rpow hx.le (by linarith), show -(x * t) = -x * t by ring]
  linear_combination (Real.exp (-x * t) * t ^ (a - 1) * (1 + t) ^ (b - a - 1)) * h3

/-- **Divergence of Tricomi's `U` at the origin**: for real `0 < a` and `1 < b`,
`(Complex.kummerU a b x).re → +∞` as `x → 0⁺`. -/
theorem Real.tendsto_kummerU_re_nhdsGT_atTop {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    Tendsto (fun x : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re) (𝓝[>] 0) atTop := by
  have hL : 0 < Real.Gamma (b - 1) / Real.Gamma a :=
    div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hb)) (Real.Gamma_pos_of_pos ha)
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ (b - 1))⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun _ (hx : 0 < _) ↦ Real.rpow_pos_of_pos hx _⟩)
    simpa [Real.zero_rpow (sub_pos.mpr hb).ne'] using
      (Real.continuousAt_rpow_const 0 (b - 1) (Or.inr (sub_pos.mpr hb).le)).tendsto.mono_left
        nhdsWithin_le_nhds
  refine (Filter.Tendsto.atTop_mul_pos hL hinv
    (Real.tendsto_rpow_mul_kummerU_re_nhdsGT ha hb)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hx _).ne', one_mul]

/-- **`ℂ`-linear independence of Kummer's `M` and Tricomi's `U`**: for real `0 < a` and `1 < b`,
the two solutions `kummerM a b` and `kummerU a b` of Kummer's confluent differential equation are
`ℂ`-linearly independent on the right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem Complex.linearIndependent_kummerM_kummerU {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    LinearIndependent ℂ
      (![fun z : {w : ℂ // 0 < w.re} ↦ kummerM (a : ℂ) (b : ℂ) z.val,
         fun z : {w : ℂ // 0 < w.re} ↦ kummerU (a : ℂ) (b : ℂ) z.val] :
        Fin 2 → {w : ℂ // 0 < w.re} → ℂ) := by
  rw [linearIndependent_fin2]
  refine ⟨fun h ↦ ?_, fun c hc ↦ ?_⟩
  · have h1 := congrArg Complex.re (congrFun h ⟨((1 : ℝ) : ℂ), by simp⟩)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, zero_re] at h1
    exact (kummerU_ofReal_re_pos ha b zero_lt_one).ne' h1
  · have hM_lim : Tendsto (fun x : ℝ ↦ kummerM (a : ℂ) (b : ℂ) (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hb_ne : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
        have hre := congrArg Complex.re h
        simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcomp : ContinuousAt (fun x : ℝ ↦ kummerM (a : ℂ) (b : ℂ) (x : ℂ)) 0 :=
        ((analyticOnNhd_kummerM (a : ℂ) hb_ne (0 : ℂ) (mem_univ _)).continuousAt).comp
          (f := Complex.ofReal) (by simpa using Complex.continuous_ofReal.continuousAt)
      simpa [kummerM_zero_right] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    by_cases hc0 : c = 0
    · subst hc0
      have hzero : Tendsto (fun x : ℝ ↦ kummerM (a : ℂ) (b : ℂ) (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
          simpa using congrFun hc ⟨(x : ℂ), by simpa using hx⟩)
      exact one_ne_zero (tendsto_nhds_unique hM_lim hzero)
    · have hU_norm : Tendsto (fun x : ℝ ↦ ‖kummerU (a : ℂ) (b : ℂ) (x : ℂ)‖) (𝓝[>] 0) atTop :=
        tendsto_atTop_mono (fun _ ↦ Complex.re_le_norm _)
          (Real.tendsto_kummerU_re_nhdsGT_atTop ha hb)
      have hcU : Tendsto (fun x : ℝ ↦ ‖c * kummerU (a : ℂ) (b : ℂ) (x : ℂ)‖) (𝓝[>] 0) atTop :=
        (hU_norm.const_mul_atTop (norm_pos_iff.mpr hc0)).congr fun _ ↦ (norm_mul c _).symm
      have htop : Tendsto (fun x : ℝ ↦ ‖kummerM (a : ℂ) (b : ℂ) (x : ℂ)‖) (𝓝[>] 0) atTop :=
        hcU.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          simpa using congrArg norm (congrFun hc ⟨(x : ℂ), by simpa using hx⟩))
      have hM_norm : Tendsto (fun x : ℝ ↦ ‖kummerM (a : ℂ) (b : ℂ) (x : ℂ)‖) (𝓝[>] 0) (𝓝 1) := by
        simpa using hM_lim.norm
      obtain ⟨_, hx1, hx2⟩ := ((htop.eventually (eventually_gt_atTop (2 : ℝ))).and
        (hM_norm.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
      linarith

end TricomiFunction

/-! ### Part 3: Large-argument asymptotic expansion of Kummer's `₁F₁(a; b; x)` -/

section KummerMAsymptotics

private lemma abs_one_sub_rpow_taylor2 (α : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |(1 - s) ^ α - (1 - α * s)| ≤ |α * (α - 1)| * max 1 ((2 : ℝ) ^ (2 - α)) * s ^ 2 := by
  let M : ℝ := |α * (α - 1)| * max 1 ((2 : ℝ) ^ (2 - α))
  let h : ℝ → ℝ := fun t ↦ (1 - t) ^ α - (1 - α * t)
  let h' : ℝ → ℝ := fun t ↦ -α * (1 - t) ^ (α - 1) + α
  have hh'_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt h' (α * (α - 1) * (1 - t) ^ (α - 2)) t := fun t ht ↦ by
    have hd := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := α - 1)
      (Or.inl (by linarith [ht.2]))).const_mul (-α)
    exact (hd.add_const α).congr_deriv (by rw [show α - 1 - 1 = α - 2 by ring]; ring)
  have hh'_bound : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ‖α * (α - 1) * (1 - t) ^ (α - 2)‖ ≤ M := fun t ht ↦ by
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hrpow : (1 - t) ^ (α - 2) ≤ max 1 ((2 : ℝ) ^ (2 - α)) := by
      rcases le_or_gt 0 (α - 2) with hα | hα
      · exact (Real.rpow_le_one h1t_pos.le (by linarith [ht.1]) hα).trans (le_max_left _ _)
      · have h12 : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
        have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h12 hα.le
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub] at hle
        exact hle.trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t_pos _)]
    exact mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
  have hh'_le : ∀ t ∈ Icc (0 : ℝ) s, ‖h' t‖ ≤ M * s := fun t ht ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h')
      (f' := fun u ↦ α * (α - 1) * (1 - u) ^ (α - 2)) (s := Icc (0 : ℝ) (1 / 2)) (C := M)
      (fun u hu ↦ (hh'_deriv u hu).hasDerivWithinAt) hh'_bound (convex_Icc _ _)
      (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Icc 0 (1 / 2)) ⟨ht.1, ht.2.trans hs1⟩
    rw [show h' 0 = 0 by simp [h'], sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))))
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt h (h' t) t := fun t ht ↦
    ((((hasDerivAt_id' t).const_sub 1).rpow_const (p := α)
      (Or.inl (by linarith [ht.2, hs1]))).sub
      (((hasDerivAt_id' t).const_mul α).const_sub 1)).congr_deriv (by dsimp [h']; ring)
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h')
    (s := Icc (0 : ℝ) s) (C := M * s)
    (fun t ht ↦ (hh_deriv t ht).hasDerivWithinAt) hh'_le (convex_Icc _ _)
    (⟨le_rfl, hs0⟩ : (0 : ℝ) ∈ Icc 0 s) ⟨hs0, le_rfl⟩
  rw [show h 0 = 0 by simp [h], sub_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_of_nonneg hs0] at hmv2
  simpa [h, M, sq, mul_assoc] using hmv2

private lemma integral_Ioi_exp_neg_mul_rpow_eq {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q - 1) = Real.Gamma q * x ^ (-q) := by
  have hc : ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q - 1) =
      ∫ s in Ioi (0 : ℝ), s ^ (q - 1) * Real.exp (-(x * s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul, mul_comm]
  rw [hc, Real.integral_rpow_mul_exp_neg_mul_Ioi hq hx, one_div, Real.inv_rpow hx.le,
    ← Real.rpow_neg hx.le, mul_comm]

private lemma integral_Ioi_half_exp_neg_mul_rpow_le {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1) ≤
      4 * Real.Gamma (q + 2) * x ^ (-(q + 2)) := by
  have hq2 : 0 < q + 2 := by linarith
  have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s) * s ^ (q + 1)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq2 hx).congr_fun
      (fun _ _ ↦ by rw [show q + 2 - 1 = q + 1 by ring, neg_mul, mul_comm]) measurableSet_Ioi
  have hbase : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s) * s ^ (q - 1)) (Ioi (1 / 2)) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hx).mono_set
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2))).congr_fun
      (fun _ _ ↦ by rw [neg_mul, mul_comm]) measurableSet_Ioi
  have hle_pt : ∀ s ∈ Ioi (1 / 2 : ℝ),
      Real.exp (-x * s) * s ^ (q - 1) ≤ 4 * (Real.exp (-x * s) * s ^ (q + 1)) := fun s hs ↦ by
    have hs0 : 0 < s := lt_trans (by norm_num) hs
    have hpow : s ^ (q - 1) * s ^ 2 = s ^ (q + 1) := by
      rw [← Real.rpow_ofNat s 2, ← Real.rpow_add hs0]; congr 1; norm_num; ring
    calc Real.exp (-x * s) * s ^ (q - 1)
        ≤ (4 * s ^ 2) * (Real.exp (-x * s) * s ^ (q - 1)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith [hs.out])
      _ = 4 * (Real.exp (-x * s) * (s ^ (q - 1) * s ^ 2)) := by ring
      _ = 4 * (Real.exp (-x * s) * s ^ (q + 1)) := by rw [hpow]
  have hval : ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q + 1) =
      Real.Gamma (q + 2) * x ^ (-(q + 2)) := by
    simpa [show q + 2 - 1 = q + 1 by ring] using integral_Ioi_exp_neg_mul_rpow_eq hq2 hx
  calc ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1)
      ≤ ∫ s in Ioi (1 / 2 : ℝ), 4 * (Real.exp (-x * s) * s ^ (q + 1)) :=
        setIntegral_mono_on hbase
          ((hdom.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul 4) measurableSet_Ioi hle_pt
    _ = 4 * ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q + 1) := integral_const_mul _ _
    _ ≤ 4 * ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q + 1) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom ?_
          (Filter.Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))) (by norm_num)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s); positivity
    _ = 4 * Real.Gamma (q + 2) * x ^ (-(q + 2)) := by rw [hval]; ring

private lemma kummerM_ofReal_eq_euler_sub {a b : ℝ} (ha : 0 < a) (hlt : a < b) (x : ℝ) :
    Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) =
      (((Real.Gamma b / (Real.Gamma a * Real.Gamma (b - a))) * Real.exp x *
        ∫ s in (0 : ℝ)..1, Real.exp (-x * s) * s ^ (b - a - 1) * (1 - s) ^ (a - 1) : ℝ) : ℂ) := by
  rw [Complex.kummerM_eq_euler_integral ha hlt (x : ℂ)]
  have hcongr_C : ∫ t in (0 : ℝ)..1,
        Complex.exp ((x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
          (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) =
      ((∫ t in (0 : ℝ)..1,
        Real.exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        Complex.exp ((x : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
          (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) =
        ((Real.exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) : ℝ) : ℂ) := fun t ht ↦ by
      have h1 : Complex.exp ((x : ℂ) * t) = ((Real.exp (x * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; rfl
      have h2 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
      have h3 : (1 - (t : ℂ)) ^ ((b - a : ℝ) - 1 : ℂ) = (((1 - t) ^ (b - a - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]; push_cast; rfl
      rw [h1, h2, h3]; push_cast; rfl
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]; exact integral_ofReal
  have hsub : ∫ t in (0 : ℝ)..1, Real.exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1) =
      Real.exp x * ∫ s in (0 : ℝ)..1, Real.exp (-x * s) * s ^ (b - a - 1) * (1 - s) ^ (a - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ Real.exp (x * t) * t ^ (a - 1) * (1 - t) ^ (b - a - 1)) 1 (a := 0) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [sub_sub_cancel, show x * (1 - s) = x + (-x * s) by ring, Real.exp_add]; ring
  rw [hcongr_C, hsub]; push_cast; ring

private lemma integral_Ioc_half_one_euler_le {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ C_tail ≥ 0, ∀ x : ℝ, 1 ≤ x →
      ∫ s in Ioc (1 / 2 : ℝ) 1, Real.exp (-x * s) * s ^ (q - 1) * (1 - s) ^ (a - 1) ≤
        C_tail * x ^ (-(q + 2)) := by
  let I_tail : ℝ := ∫ s in Ioc (1 / 2 : ℝ) 1, (1 - s) ^ (a - 1)
  have hI_tail_int : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (a - 1)) (Ioc (1 / 2) 1) := by
    have h2 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (r := a - 1) (by linarith)).comp_sub_left 1).symm
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h2
  have hI_tail_nn : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_Ioc fun _ hs ↦ Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  let k : ℕ := Nat.ceil (max 0 (q + 2))
  have hk_ge : q + 2 ≤ (k : ℝ) := le_trans (le_max_right 0 (q + 2)) (Nat.le_ceil _)
  have hmax_nn : 0 ≤ max 1 ((2 : ℝ) ^ (1 - q)) := le_trans zero_le_one (le_max_left _ _)
  refine ⟨max 1 ((2 : ℝ) ^ (1 - q)) * (2 : ℝ) ^ k * (k ! : ℝ) * I_tail, by positivity,
    fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hf_2 : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-x * s) * s ^ (q - 1) * (1 - s) ^ (a - 1)) (Ioc (1 / 2) 1) := by
    have hw : IntegrableOn (fun s : ℝ ↦ s ^ (q - 1) * (1 - s) ^ (a - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hq ha)
    exact ((hw.mul_continuousOn_of_subset (by fun_prop : ContinuousOn (fun s ↦ Real.exp (-x * s))
      (Icc 0 1)) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun
      (fun _ _ ↦ by ring) measurableSet_Ioc).mono_set (Ioc_subset_Ioc_left (by norm_num))
  have hexp_half : Real.exp (-x / 2) ≤ (2 : ℝ) ^ k * (k ! : ℝ) * x ^ (-(q + 2)) := by
    have h1 : Real.exp (-x / 2) ≤ ((x / 2) ^ k / (k ! : ℝ))⁻¹ := by
      rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (x / 2) (by positivity) k)
    have h2 : ((x / 2) ^ k / (k ! : ℝ))⁻¹ = (2 : ℝ) ^ k * (k ! : ℝ) * x ^ (-(k : ℝ)) := by
      rw [inv_div, div_pow, div_eq_mul_inv, inv_div, Real.rpow_neg hx.le, Real.rpow_natCast]; ring
    have h3 := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -(k : ℝ) ≤ -(q + 2))
    rw [h2] at h1; exact h1.trans (by gcongr)
  have hpt : ∀ s ∈ Ioc (1 / 2 : ℝ) 1,
      Real.exp (-x * s) * s ^ (q - 1) * (1 - s) ^ (a - 1) ≤
        (max 1 ((2 : ℝ) ^ (1 - q)) * Real.exp (-x / 2)) * (1 - s) ^ (a - 1) := fun s hs ↦ by
    have hs0 : 0 < s := lt_trans (by norm_num) hs.1
    have hsq_le : s ^ (q - 1) ≤ max 1 ((2 : ℝ) ^ (1 - q)) := by
      rcases le_or_gt 0 (q - 1) with hq1 | hq1
      · exact (Real.rpow_le_one hs0.le hs.2 hq1).trans (le_max_left _ _)
      · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hs.1.le hq1.le
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub] at hle
        exact hle.trans (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
    rw [mul_comm (max 1 _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hsq_le
      (by positivity) (Real.exp_pos _).le
  calc ∫ s in Ioc (1 / 2 : ℝ) 1, Real.exp (-x * s) * s ^ (q - 1) * (1 - s) ^ (a - 1)
      ≤ ∫ s in Ioc (1 / 2 : ℝ) 1,
          (max 1 ((2 : ℝ) ^ (1 - q)) * Real.exp (-x / 2)) * (1 - s) ^ (a - 1) :=
        setIntegral_mono_on hf_2 (hI_tail_int.const_mul _) measurableSet_Ioc hpt
    _ = max 1 ((2 : ℝ) ^ (1 - q)) * Real.exp (-x / 2) * I_tail := integral_const_mul _ _
    _ ≤ max 1 ((2 : ℝ) ^ (1 - q)) * ((2 : ℝ) ^ k * (k ! : ℝ) * x ^ (-(q + 2))) * I_tail := by
        gcongr
    _ = (max 1 ((2 : ℝ) ^ (1 - q)) * (2 : ℝ) ^ k * (k ! : ℝ) * I_tail) * x ^ (-(q + 2)) := by
        ring

private lemma abs_integral_Ioc_taylor_rem_le (a : ℝ) {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hR_int : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-x * s) * s ^ (q - 1) * ((1 - s) ^ (a - 1) - (1 - (a - 1) * s)))
      (Ioc 0 (1 / 2))) :
    |∫ s in Ioc (0 : ℝ) (1 / 2),
        Real.exp (-x * s) * s ^ (q - 1) * ((1 - s) ^ (a - 1) - (1 - (a - 1) * s))| ≤
      (|(a - 1) * (a - 2)| * max 1 ((2 : ℝ) ^ (2 - (a - 1)))) *
        Real.Gamma (q + 2) * x ^ (-(q + 2)) := by
  let M₂ : ℝ := |(a - 1) * (a - 2)| * max 1 ((2 : ℝ) ^ (2 - (a - 1)))
  have hM₂_nn : 0 ≤ M₂ := mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hsub_half : Ioc (0 : ℝ) (1 / 2) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hI2_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s) * s ^ (q + 1)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := q + 2) (by linarith) hx).congr_fun
      (fun _ _ ↦ by rw [show q + 2 - 1 = q + 1 by ring, neg_mul, mul_comm]) measurableSet_Ioi
  have hI2_val : ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q + 1) =
      Real.Gamma (q + 2) * x ^ (-(q + 2)) := by
    simpa [show q + 2 - 1 = q + 1 by ring] using
      integral_Ioi_exp_neg_mul_rpow_eq (q := q + 2) (by linarith) hx
  have hpt : ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
      ‖Real.exp (-x * s) * s ^ (q - 1) * ((1 - s) ^ (a - 1) - (1 - (a - 1) * s))‖ ≤
        M₂ * (Real.exp (-x * s) * s ^ (q + 1)) := fun s hs ↦ by
    have hsq2 : s ^ (q - 1) * s ^ 2 = s ^ (q + 1) := by
      rw [← Real.rpow_ofNat s 2, ← Real.rpow_add hs.1]; congr 1; norm_num; ring
    have htay := abs_one_sub_rpow_taylor2 (a - 1) hs.1.le hs.2
    rw [show a - 1 - 1 = a - 2 by ring] at htay
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (by have := hs.1; positivity : 0 < Real.exp (-x * s) * s ^ (q - 1))]
    calc Real.exp (-x * s) * s ^ (q - 1) * |(1 - s) ^ (a - 1) - (1 - (a - 1) * s)|
        ≤ Real.exp (-x * s) * s ^ (q - 1) * (M₂ * s ^ 2) := by have := hs.1; gcongr
      _ = M₂ * (Real.exp (-x * s) * (s ^ (q - 1) * s ^ 2)) := by ring
      _ = M₂ * (Real.exp (-x * s) * s ^ (q + 1)) := by rw [hsq2]
  calc |∫ s in Ioc (0 : ℝ) (1 / 2),
        Real.exp (-x * s) * s ^ (q - 1) * ((1 - s) ^ (a - 1) - (1 - (a - 1) * s))|
      ≤ ∫ s in Ioc (0 : ℝ) (1 / 2),
          ‖Real.exp (-x * s) * s ^ (q - 1) * ((1 - s) ^ (a - 1) - (1 - (a - 1) * s))‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc (0 : ℝ) (1 / 2), M₂ * (Real.exp (-x * s) * s ^ (q + 1)) :=
        setIntegral_mono_on hR_int.norm ((hI2_int.mono_set hsub_half).const_mul M₂)
          measurableSet_Ioc hpt
    _ = M₂ * ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ (q + 1) :=
        integral_const_mul _ _
    _ ≤ M₂ * ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q + 1) := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hI2_int ?_ hsub_half.eventuallySubset) hM₂_nn
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s); positivity
    _ = M₂ * Real.Gamma (q + 2) * x ^ (-(q + 2)) := by rw [hI2_val]; ring

private lemma abs_euler_laplace_rem_le {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(Real.Gamma q)⁻¹ * x ^ q *
          (∫ s in (0 : ℝ)..1, Real.exp (-x * s) * s ^ (q - 1) * (1 - s) ^ (a - 1)) -
        (1 + q * (1 - a) / x)| ≤ C * (x ^ 2)⁻¹ := by
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  let M₂ : ℝ := |(a - 1) * (a - 2)| * max 1 ((2 : ℝ) ^ (2 - (a - 1)))
  obtain ⟨C_tail, _, hB4_fn⟩ := integral_Ioc_half_one_euler_le ha hq
  let C_sum : ℝ :=
    M₂ * Real.Gamma (q + 2) + 4 * Real.Gamma (q + 2) + |a - 1| * (4 * Real.Gamma (q + 3)) + C_tail
  refine ⟨(Real.Gamma q)⁻¹ * C_sum, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let f : ℝ → ℝ := fun s ↦ Real.exp (-x * s) * s ^ (q - 1) * (1 - s) ^ (a - 1)
  have hf_int : IntegrableOn f (Ioc 0 1) := by
    have hw : IntegrableOn (fun s : ℝ ↦ s ^ (q - 1) * (1 - s) ^ (a - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hq ha)
    exact (hw.mul_continuousOn_of_subset (by fun_prop : ContinuousOn (fun s ↦ Real.exp (-x * s))
      (Icc 0 1)) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun
      (fun s _ ↦ by dsimp [f]; ring) measurableSet_Ioc
  have hf_1 := hf_int.mono_set (Ioc_subset_Ioc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hf_2 := hf_int.mono_set (Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hsplit : ∫ s in (0 : ℝ)..1, f s =
      (∫ s in Ioc (0 : ℝ) (1 / 2), f s) + ∫ s in Ioc (1 / 2 : ℝ) 1, f s := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf_1 hf_2]
  have hI0_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s) * s ^ (q - 1)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hx).congr_fun
      (fun _ _ ↦ by rw [neg_mul, mul_comm]) measurableSet_Ioi
  have hI1_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s) * s ^ q) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (by linarith) hx).congr_fun
      (fun _ _ ↦ by rw [add_sub_cancel_right, neg_mul, mul_comm]) measurableSet_Ioi
  have hI0_val := integral_Ioi_exp_neg_mul_rpow_eq hq hx
  have hI1_val : ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ q =
      q * Real.Gamma q * x ^ (-(q + 1)) := by
    have h := integral_Ioi_exp_neg_mul_rpow_eq (q := q + 1) (by linarith) hx
    rw [add_sub_cancel_right, Real.Gamma_add_one hq.ne'] at h; linear_combination h
  have hI0_split : ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ (q - 1) =
      (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ (q - 1)) +
      ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI0_int.mono_set Ioc_subset_Ioi_self) (hI0_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have hI1_split : ∫ s in Ioi (0 : ℝ), Real.exp (-x * s) * s ^ q =
      (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ q) +
      ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ q := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI1_int.mono_set Ioc_subset_Ioi_self) (hI1_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
  let R : ℝ → ℝ := fun s ↦
    Real.exp (-x * s) * s ^ (q - 1) * ((1 - s) ^ (a - 1) - (1 - (a - 1) * s))
  have hsub_half : Ioc (0 : ℝ) (1 / 2) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hR_int : IntegrableOn R (Ioc 0 (1 / 2)) :=
    ((hf_1.sub (hI0_int.mono_set hsub_half)).add
      ((hI1_int.mono_set hsub_half).const_mul (a - 1))).congr_fun (fun s hs ↦ by
      have hsq : s ^ (q - 1) * s = s ^ q := by
        nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs.1, sub_add_cancel]
      dsimp only [R, f, Pi.sub_apply, Pi.add_apply]
      linear_combination (a - 1) * Real.exp (-x * s) * hsq.symm) measurableSet_Ioc
  have hR_eq : ∫ s in Ioc (0 : ℝ) (1 / 2), f s =
      (∫ s in Ioc (0 : ℝ) (1 / 2), R s) +
      (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ (q - 1)) -
      (a - 1) * (∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ q) := by
    have hsub := integral_sub (hR_int.add (hI0_int.mono_set hsub_half))
      ((hI1_int.mono_set hsub_half).const_mul (a - 1))
    have hadd := integral_add hR_int (hI0_int.mono_set hsub_half)
    simp only [Pi.add_apply, integral_const_mul] at hsub hadd
    rw [← hadd, ← hsub]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsq : s ^ (q - 1) * s = s ^ q := by
      nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs.1, sub_add_cancel]
    dsimp only [f, R]; linear_combination -(a - 1) * Real.exp (-x * s) * hsq
  have hB1 : |∫ s in Ioc (0 : ℝ) (1 / 2), R s| ≤ M₂ * Real.Gamma (q + 2) * x ^ (-(q + 2)) :=
    abs_integral_Ioc_taylor_rem_le a hq hx hR_int
  have hB2_nn : 0 ≤ ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
      have : 0 < s := lt_trans (by norm_num) hs; positivity
  have hB2 := integral_Ioi_half_exp_neg_mul_rpow_le hq hx
  have hB3_nn : 0 ≤ ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ q :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
      have : 0 < s := lt_trans (by norm_num) hs; positivity
  have hB3 : ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ q ≤
      4 * Real.Gamma (q + 3) * x ^ (-(q + 2)) := by
    have h := integral_Ioi_half_exp_neg_mul_rpow_le (q := q + 1) (by linarith) hx
    rw [add_sub_cancel_right, show q + 1 + 2 = q + 3 by ring] at h
    have hxp := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -(q + 3) ≤ -(q + 2))
    have hGq3 := Real.Gamma_pos_of_pos (by linarith : 0 < q + 3)
    exact h.trans (by gcongr)
  have hB4_nn : 0 ≤ ∫ s in Ioc (1 / 2 : ℝ) 1, f s :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ by
      have : 0 < s := lt_trans (by norm_num) hs.1
      have : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      dsimp [f]; positivity
  have hB4 : ∫ s in Ioc (1 / 2 : ℝ) 1, f s ≤ C_tail * x ^ (-(q + 2)) := hB4_fn x hx1
  have hxq_main : (Real.Gamma q)⁻¹ * x ^ q *
        (Real.Gamma q * x ^ (-q) - (a - 1) * (q * Real.Gamma q * x ^ (-(q + 1)))) =
      1 + q * (1 - a) / x := by
    have hx_q0 : x ^ q * x ^ (-q) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    have hx_q1 : x ^ q * x ^ (-(q + 1)) = x⁻¹ := by
      rw [← Real.rpow_add hx, show q + -(q + 1) = -1 by ring, Real.rpow_neg_one]
    calc (Real.Gamma q)⁻¹ * x ^ q *
          (Real.Gamma q * x ^ (-q) - (a - 1) * (q * Real.Gamma q * x ^ (-(q + 1))))
        = ((Real.Gamma q)⁻¹ * Real.Gamma q) * (x ^ q * x ^ (-q)) -
          (a - 1) * q * ((Real.Gamma q)⁻¹ * Real.Gamma q) * (x ^ q * x ^ (-(q + 1))) := by ring
      _ = 1 + q * (1 - a) / x := by rw [inv_mul_cancel₀ hGq, hx_q0, hx_q1, div_eq_mul_inv]; ring
  have hdecomp : (Real.Gamma q)⁻¹ * x ^ q * (∫ s in (0 : ℝ)..1, f s) - (1 + q * (1 - a) / x) =
      (Real.Gamma q)⁻¹ * x ^ q *
        ((∫ s in Ioc (0 : ℝ) (1 / 2), R s) -
          (∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1)) +
          (a - 1) * (∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ q) +
          ∫ s in Ioc (1 / 2 : ℝ) 1, f s) := by
    have h0 : ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ (q - 1) =
        Real.Gamma q * x ^ (-q) - ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1) := by
      linarith [hI0_val, hI0_split]
    have h1 : ∫ s in Ioc (0 : ℝ) (1 / 2), Real.exp (-x * s) * s ^ q =
        q * Real.Gamma q * x ^ (-(q + 1)) - ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ q := by
      linarith [hI1_val, hI1_split]
    rw [hsplit, hR_eq, h0, h1, ← hxq_main]; ring
  have hxq_pow : x ^ q * x ^ (-(q + 2)) = (x ^ 2)⁻¹ := by
    rw [← Real.rpow_add hx, show q + -(q + 2) = -(2 : ℝ) by ring,
      Real.rpow_neg hx.le, Real.rpow_ofNat]
  rw [hdecomp, abs_mul, abs_of_pos (by positivity : 0 < (Real.Gamma q)⁻¹ * x ^ q)]
  let J0 := ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ (q - 1)
  let J1 := ∫ s in Ioi (1 / 2 : ℝ), Real.exp (-x * s) * s ^ q
  have htri : |(∫ s in Ioc (0 : ℝ) (1 / 2), R s) - J0 + (a - 1) * J1 +
      ∫ s in Ioc (1 / 2 : ℝ) 1, f s| ≤ C_sum * x ^ (-(q + 2)) := by
    have t1 := abs_add_le ((∫ s in Ioc (0 : ℝ) (1 / 2), R s) - J0 + (a - 1) * J1)
      (∫ s in Ioc (1 / 2 : ℝ) 1, f s)
    have t2 := abs_add_le ((∫ s in Ioc (0 : ℝ) (1 / 2), R s) - J0) ((a - 1) * J1)
    have t3 := abs_sub (∫ s in Ioc (0 : ℝ) (1 / 2), R s) J0
    rw [abs_mul, abs_of_nonneg hB3_nn] at t2
    rw [abs_of_nonneg hB4_nn] at t1; rw [abs_of_nonneg hB2_nn] at t3
    have h3m := mul_le_mul_of_nonneg_left hB3 (abs_nonneg (a - 1))
    dsimp [C_sum, J0, J1] at *; linarith
  calc (Real.Gamma q)⁻¹ * x ^ q *
        |(∫ s in Ioc (0 : ℝ) (1 / 2), R s) - J0 + (a - 1) * J1 + ∫ s in Ioc (1 / 2 : ℝ) 1, f s|
      ≤ (Real.Gamma q)⁻¹ * x ^ q * (C_sum * x ^ (-(q + 2))) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (Real.Gamma q)⁻¹ * C_sum * (x ^ 2)⁻¹ := by rw [← hxq_pow]; ring

/-- **Large-argument asymptotic expansion of Kummer's `₁F₁(a; b; x)`**: for real `0 < a` and
`a ≤ b`,
`kummerM a b x / ((Γ(b) / Γ(a)) * exp x * x ^ (a - b)) - (1 + (b - a) * (1 - a) / x) = O(x⁻²)`
as `x → ∞`. -/
theorem Complex.kummerM_ofReal_asymptotic_isBigO {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun x : ℝ ↦
        Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) /
          (((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b) : ℝ) : ℂ) -
          (1 + (((b - a) * (1 - a) / x : ℝ) : ℂ)))
      =O[atTop] fun x : ℝ ↦ (((x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have haC : ∀ n : ℕ, (a : ℂ) + n ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [Complex.kummerM_self haC (x : ℂ), div_self (Real.Gamma_pos_of_pos ha).ne', one_mul,
      sub_self, Real.rpow_zero, mul_one, Complex.ofReal_exp, div_self (Complex.exp_ne_zero _),
      zero_mul, zero_div, Complex.ofReal_zero, add_zero, sub_self, norm_zero, zero_mul]
  · obtain ⟨C, hC⟩ := abs_euler_laplace_rem_le ha (sub_pos.mpr hlt)
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos (ha.trans hlt)).ne'
    have hGq : Real.Gamma (b - a) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hlt)).ne'
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hreal_eq :
        Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) /
            (((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b) : ℝ) : ℂ) -
          (1 + (((b - a) * (1 - a) / x : ℝ) : ℂ)) =
        (((Real.Gamma (b - a))⁻¹ * x ^ (b - a) *
            (∫ s in (0 : ℝ)..1, Real.exp (-x * s) * s ^ (b - a - 1) * (1 - s) ^ (a - 1)) -
          (1 + (b - a) * (1 - a) / x) : ℝ) : ℂ) := by
      rw [kummerM_ofReal_eq_euler_sub ha hlt x, ← Complex.ofReal_div, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_sub]
      congr 1
      have hxp : x ^ (a - b) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hxq : (x ^ (a - b))⁻¹ = x ^ (b - a) := by
        rw [← Real.rpow_neg hx.le]; congr 1; ring
      rw [← hxq]; field_simp [hGa, hGb, hGq, hexp, hxp]
    rw [hreal_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    exact hC x hx1

/-- Leading-order large-argument ratio limit for Kummer's `₁F₁(a; b; x)`: for real `0 < a` and
`a ≤ b`, `kummerM a b x / ((Γ(b) / Γ(a)) * exp x * x ^ (a - b)) → 1` as `x → ∞`. -/
theorem Complex.tendsto_kummerM_ofReal_div_asymptotic {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ ↦ Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) /
        (((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b) : ℝ) : ℂ))
      atTop (𝓝 1) := by
  have hO := Complex.kummerM_ofReal_asymptotic_isBigO ha hab
  have hinv2 : Tendsto (fun x : ℝ ↦ (((x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
  have hrem := hO.trans_tendsto hinv2
  have hC : Tendsto (fun x : ℝ ↦ (((b - a) * (1 - a) / x : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hlin : Tendsto (fun x : ℝ ↦ (1 : ℂ) + (((b - a) * (1 - a) / x : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hC
  have hsum : Tendsto
      (fun x : ℝ ↦ (Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) /
          (((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b) : ℝ) : ℂ) -
        (1 + (((b - a) * (1 - a) / x : ℝ) : ℂ))) +
        (1 + (((b - a) * (1 - a) / x : ℝ) : ℂ)))
      atTop (𝓝 1) := by
    simpa only [zero_add] using hrem.add hlin
  exact hsum.congr fun _ ↦ sub_add_cancel _ _

/-- Leading-order asymptotic equivalence for Kummer's `₁F₁(a; b; x)` along the positive real axis:
for real `0 < a` and `a ≤ b`,
`kummerM a b x ~ (Γ(b) / Γ(a)) * exp x * x ^ (a - b)` as `x → ∞`. -/
theorem Complex.kummerM_ofReal_isEquivalent_atTop {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun x : ℝ ↦ Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)) ~[atTop]
      fun x : ℝ ↦ (((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b) : ℝ) : ℂ) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine (isEquivalent_iff_tendsto_one ?_).mpr
    (Complex.tendsto_kummerM_ofReal_div_asymptotic ha hab)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have := Real.Gamma_pos_of_pos ha
  have := Real.Gamma_pos_of_pos hb
  exact Complex.ofReal_ne_zero.mpr (by positivity)

end KummerMAsymptotics

end
