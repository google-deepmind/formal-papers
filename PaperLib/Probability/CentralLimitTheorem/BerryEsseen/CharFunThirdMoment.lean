module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction

public section

/-!
# Characteristic Function Modulus and Difference Bounds Under Finite Third Moment

This module establishes sharp characteristic-function estimates for zero-mean, unit-variance
real probability measures (and standardized i.i.d. sums) with finite third absolute moment
$\rho = \int |x|^3 \, d\mu(x)$:

1. **Taylor remainder bounds**:
   $\|\varphi_\mu(t) - (1 - t^2 / 2)\| \le \frac{1}{6} \rho |t|^3$ for all $t \in \mathbb{R}$,
   together with real-part, imaginary-part, and Gaussian-comparison refinements.
2. **Modulus upper bounds**:
   both the global symmetrized exponential bound
   $\|\varphi_\mu(t)\| \le \exp(-t^2 / 2 + \frac{\rho + 3 \mu_1}{8} |t|^3)
   \le \exp(-t^2 / 2 + \frac{1}{2} \rho |t|^3)$
   and the sharp central-interval bound
   $\|\varphi_\mu(t)\| \le \exp(-t^2 / 2 + \frac{1}{6} \rho |t|^3)$ for $|t| \le \sqrt{2}$.
3. **Standardized i.i.d. sum difference bounds**:
   parametric and uniform bounds on $\|\varphi_\mu(t / \sqrt{n})^n - e^{-t^2 / 2}\|$ and on
   the characteristic function of $S_n / \sqrt{n}$ over the central interval
   $|t| \le \alpha \sqrt{n} / \rho$.
-/

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

open MeasureTheory ProbabilityTheory Complex Real
open scoped Topology

/-! ### Section 1: Elementary Real and Complex Taylor Bounds -/

/-- For every real `u`, `1 - u ^ 2 / 2 ≤ cos u`. -/
lemma one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u
    := Real.one_sub_sq_div_two_le_cos

/-- For every real `u`, `cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24`. -/
lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    rw [Real.cos_neg] at h
    linarith [show (-u) ^ 2 = u ^ 2 by ring, show (-u) ^ 4 = u ^ 4 by ring]
  let g : ℝ → ℝ := fun x => -x + x ^ 3 / 6 + Real.sin x
  let f : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-1 + x ^ 2 / 2 + Real.cos x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1
      ring
    have h3 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    exact (h1.add h2).add h3
  have hg_mono : Monotone g :=
    monotone_of_deriv_nonneg (fun x => (hg_deriv x).differentiableAt) (fun x => by
      rw [(hg_deriv x).deriv]
      linarith [one_sub_sq_div_two_le_cos x])
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2 / 2) (-x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (x ^ 3 / 6) x := by
      convert (hasDerivAt_pow 4 x).div_const 24 using 1
      ring
    have h3 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    convert (h1.add h2).sub h3 using 1
    simp only [g]
    ring
  have hf_diff : Differentiable ℝ f := fun x => (hf_deriv x).differentiableAt
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn (fun x hx => by
        rw [(hf_deriv x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        have hg0 : g 0 = 0 := by simp [g]
        linarith [hg_mono hx0])
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : f 0 ≤ f u := hf_mono le_rfl hu hu
  simp only [f, hf0] at hfu
  linarith

/-- For every real `u`, `cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 8`. -/
lemma cos_le_one_sub_sq_div_two_add_abs_cube_div_eight (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 8 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    simpa [Real.cos_neg, abs_neg] using h
  rw [abs_of_nonneg hu]
  by_cases h3 : u ≤ 3
  · have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 u
    have hpow : 0 ≤ u ^ 3 := pow_nonneg hu 3
    nlinarith
  · by_cases h4 : 4 ≤ u
    · have hcos := Real.cos_le_one u
      nlinarith [sq_nonneg u]
    · push Not at h3 h4
      have hcos_sub : Real.cos (u - Real.pi) = -Real.cos u := Real.cos_sub_pi u
      have hlb := one_sub_sq_div_two_le_cos (u - Real.pi)
      have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq : (u - Real.pi) ^ 2 ≤ 1 := by nlinarith
      have hcube : 0 ≤ (u - 3) ^ 3 := pow_nonneg (by linarith) 3
      have hpoly : -1 / 8 ≤ 1 - u ^ 2 / 2 + u ^ 3 / 8 := by
        nlinarith [sq_nonneg (u - 3)]
      linarith

/-- For every real `u`, `|sin u - u| ≤ |u| ^ 3 / 6`. -/
lemma abs_sin_sub_self_le_abs_cube_div_six (u : ℝ) :
    |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → |Real.sin x - x| ≤ x ^ 3 / 6 := by
    intro x hx
    have hmono₁ : Monotone (fun t : ℝ => t - Real.sin t) := by
      apply monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_sin)
      intro t
      rw [((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).deriv]
      linarith [Real.cos_le_one t]
    have hmono₂ : Monotone (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) := by
      apply monotone_of_deriv_nonneg
      · exact ((differentiable_pow 3).div_const 6).sub
          (differentiable_id.sub Real.differentiable_sin)
      · intro t
        have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - (s - Real.sin s))
            ((3 : ℕ) * t ^ (3 - 1) / 6 - (1 - Real.cos t)) t :=
          ((hasDerivAt_pow 3 t).div_const 6).sub ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
        rw [hd.deriv]
        have hc := one_sub_sq_div_two_le_cos t
        simp only [Nat.cast_ofNat, Nat.reduceSub]
        linarith
    have h1 : 0 ≤ x - Real.sin x := by
      have := hmono₁ hx
      simpa using this
    have h2 : 0 ≤ x ^ 3 / 6 - (x - Real.sin x) := by
      have := hmono₂ hx
      simpa using this
    rw [abs_le]
    constructor <;> linarith
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact hnonneg u hu
  · have h := hnonneg (-u) (neg_nonneg.mpr hu)
    rw [Real.sin_neg] at h
    rw [abs_of_nonpos hu]
    have heq : |Real.sin u - u| = |-Real.sin u - -u| := by
      rw [← abs_neg (Real.sin u - u)]
      ring_nf
    rw [heq]
    exact h

/-- First-order remainder bound on the unit circle: `‖exp (u * I) - 1‖ ≤ |u|`. -/
lemma norm_exp_I_mul_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
    (f' := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * (1 * Complex.I))
    (s := Set.univ) (C := 1) (x := 0) (y := u)
    (fun s _ ↦ (((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp).hasDerivWithinAt)
    (fun s _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    convex_univ (Set.mem_univ 0) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using h

/-- Second-order remainder bound on the unit circle:
`‖exp (u * I) - (1 + u * I)‖ ≤ u ^ 2 / 2`. -/
lemma norm_exp_I_mul_sub_linear_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)‖ ≤ u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t => t ^ 4 / 4 - (2 - 2 * Real.cos t - 2 * t * Real.sin t + t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt h (2 * t * (Real.cos t - (1 - t ^ 2 / 2))) t := fun t => by
    have h1 := (hasDerivAt_pow 4 t).div_const 4
    have h2 := (((hasDerivAt_const t (2 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul 2)).sub
      (((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_sin t))).add (hasDerivAt_pow 2 t)
    exact (h1.sub h2).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonneg (by linarith [Set.mem_Ioi.mp ht])
        (by linarith [one_sub_sq_div_two_le_cos t])
  have h_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := fun t ht => by
    have h0 : h 0 = 0 := by norm_num [h]
    simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) ht ht
  have hu : 0 ≤ h u := by
    rcases le_total 0 u with h0u | hu0
    · exact h_nonneg u h0u
    · have heven : h (-u) = h u := by simp only [h, Real.cos_neg, Real.sin_neg]; ring
      rw [← heven]
      exact h_nonneg (-u) (by linarith)
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)‖ ^ 2 =
      2 - 2 * Real.cos u - 2 * u * Real.sin u + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.cos_sq_add_sin_sq u]
  have hsq_le : ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      (u ^ 2 / 2) ^ 2 := by
    rw [hsq]
    dsimp only [h] at hu
    linarith
  nlinarith [norm_nonneg (Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I)),
    sq_nonneg u]

/-- Sharp third-order remainder bound on the unit circle:
`‖exp (u * I) - (1 + u * I - u ^ 2 / 2)‖ ≤ |u| ^ 3 / 6`. -/
lemma norm_exp_I_mul_sub_quadratic_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤
      |u| ^ 3 / 6 := by
  let g : ℝ → ℂ := fun s =>
    Complex.exp ((s : ℂ) * Complex.I) - (1 + (s : ℂ) * Complex.I - (s : ℂ) ^ 2 / 2)
  change ‖g u‖ ≤ |u| ^ 3 / 6
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - (1 + (s : ℂ) * Complex.I))) s := by
    intro s
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s :=
      (hasDerivAt_id s).ofReal_comp
    have hmul : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I s := by
      simpa using hof.mul_const Complex.I
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s :=
      hmul.cexp
    have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 / 2) (s : ℂ) s := by
      have h1 := (hof.pow 2).div_const (2 : ℂ)
      convert h1 using 1
      ring
    have hpoly : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2)
        (Complex.I - (s : ℂ)) s := by
      have h1 := ((hasDerivAt_const s (1 : ℂ)).add hmul).sub hsq
      convert h1 using 1
      ring
    have hsub := hexp.sub hpoly
    convert hsub using 1
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnonneg : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ v ^ 3 / 6 := by
    intro v hv
    let c : ℂ := starRingEnd ℂ (g v)
    let φ : ℝ → ℝ := fun s => ‖g v‖ * (s ^ 3 / 6) - (c * g s).re
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
        (‖g v‖ * (s ^ 2 / 2) -
          (c * (Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - (1
              + (s : ℂ) * Complex.I)))).re) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => ‖g v‖ * (t ^ 3 / 6)) (‖g v‖ * (s ^ 2 / 2)) s := by
        have hpow := ((hasDerivAt_pow 3 s).div_const (6 : ℝ)).const_mul ‖g v‖
        convert hpow using 1
        ring
      have h2 : HasDerivAt (fun t : ℝ => (c * g t).re)
          (c * (Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - (1
              + (s : ℂ) * Complex.I)))).re s := by
        simpa [Function.comp_def] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hg_deriv s).const_mul c)
      exact h1.sub h2
    have hφ_mono : Monotone φ := by
      refine monotone_of_deriv_nonneg (fun s => (hφ_deriv s).differentiableAt) fun s => ?_
      rw [(hφ_deriv s).deriv, sub_nonneg]
      calc
        (c * (Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - (1 + (s : ℂ) * Complex.I)))).re
            ≤ ‖c * (Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - (1 + (s : ℂ) * Complex.I)))‖ :=
          Complex.re_le_norm _
        _ = ‖g v‖ * ‖Complex.exp ((s : ℂ) * Complex.I) - (1 + (s : ℂ) * Complex.I)‖ := by
          simp [c, Complex.norm_I]
        _ ≤ ‖g v‖ * (s ^ 2 / 2) := by
          exact mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_linear_le s) (norm_nonneg _)
    have h0 : φ 0 = 0 := by
      simp [φ, g]
    have hle : 0 ≤ φ v := by
      rw [← h0]
      exact hφ_mono hv
    have hre : (c * g v).re = ‖g v‖ ^ 2 := by
      dsimp [c]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsq_le : ‖g v‖ ^ 2 ≤ ‖g v‖ * (v ^ 3 / 6) := by
      dsimp [φ] at hle
      linarith [hle, hre]
    rcases eq_or_lt_of_le (norm_nonneg (g v)) with hzero | hpos
    · rw [← hzero]
      positivity
    · nlinarith
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact hnonneg u hu
  · rw [abs_of_nonpos hu]
    have hconj : g (-u) = starRingEnd ℂ (g u) := by
      simp only [g, map_sub, map_add, map_one, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
        Complex.conj_I, map_ofNat, ← Complex.exp_conj]
      push_cast
      ring_nf
    have hnorm : ‖g u‖ = ‖g (-u)‖ := by
      rw [hconj, Complex.norm_conj]
    rw [hnorm]
    exact hnonneg (-u) (neg_nonneg.mpr hu)

/-- For every nonnegative `a`, `0 ≤ exp (-a) - (1 - a) ≤ a ^ 2 / 2`. -/
lemma exp_neg_sub_one_add_bounds {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Real.exp (-a) - (1 - a) ∧ Real.exp (-a) - (1 - a) ≤ a ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-a)], ?_⟩
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.exp (-x) + 1 - x
  have hg : ∀ x, HasDerivAt g (x + Real.exp (-x) - 1) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h3 : HasDerivAt g (2 * x ^ (2 - 1) / 2 - Real.exp (-x) * (-1) + 0 - 1) x :=
      ((h1.sub h2).add (hasDerivAt_const x (1 : ℝ))).sub (hasDerivAt_id x)
    convert h3 using 1
    ring
  have hmono : Monotone g :=
    monotone_of_deriv_nonneg (fun x => (hg x).differentiableAt) fun x => by
      rw [(hg x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h0 : g 0 ≤ g a := hmono ha
  simp only [g, neg_zero, Real.exp_zero] at h0
  linarith

/-- Telescoping power-difference inequality in `ℂ`:
if `‖z‖ ≤ M`, `‖w‖ ≤ M`, and `0 ≤ M`, then `‖z ^ n - w ^ n‖ ≤ n * M ^ (n - 1) * ‖z - w‖`. -/
lemma norm_pow_sub_pow_le {z w : ℂ} {M : ℝ} (n : ℕ)
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (hM : 0 ≤ M) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
    rw [hsplit]
    calc
      ‖z * (z ^ n - w ^ n) + (z - w) * w ^ n‖
          ≤ ‖z * (z ^ n - w ^ n)‖ + ‖(z - w) * w ^ n‖ := norm_add_le _ _
      _ = ‖z‖ * ‖z ^ n - w ^ n‖ + ‖z - w‖ * ‖w‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M * ((n : ℝ) * M ^ (n - 1) * ‖z - w‖) + ‖z - w‖ * M ^ n := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1 - 1) * ‖z - w‖ := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring

/-! ### Section 2: Moment Integrability and Lyapunov Inequalities -/

/-- Finite third absolute moment implies integrability of `x ↦ |x|`. -/
lemma integrable_abs_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun x : ℝ ↦ |x|) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' continuous_abs.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
  have h1 : 0 ≤ (|x| - 1) ^ 2 * (|x| + 2) := by positivity
  have h2 : 0 ≤ |x| ^ 3 := by positivity
  have h3 : |x| ^ 3 + 2 - 3 * |x| = (|x| - 1) ^ 2 * (|x| + 2) := by ring
  linarith

/-- Finite third absolute moment implies integrability of `x ↦ x`. -/
lemma integrable_id_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun x : ℝ ↦ x) μ := by
  refine (integrable_abs_of_integrable_abs_cube hint).mono' measurable_id.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp

/-- Finite third absolute moment implies integrability of `x ↦ x ^ 2`. -/
lemma integrable_sq_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono'
    (continuous_pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg x)]
  simp only [Pi.add_apply]
  by_cases hx : |x| ≤ 1
  · have h1 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have h2 : 0 ≤ |x| ^ 3 := by positivity
    linarith
  · have h1 : 1 < |x| := lt_of_not_ge hx
    have h2 : x ^ 2 ≤ |x| ^ 3 := by nlinarith [sq_abs x, sq_nonneg x]
    linarith

/-- For a probability measure with unit second moment, `∫ |x| dμ ≤ 1`. -/
lemma integral_abs_le_one_of_integral_sq_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∫ x : ℝ, |x| ∂μ ≤ 1 := by
  have hle : ∀ x : ℝ, |x| ≤ (1 + x ^ 2) / 2 := fun x ↦ by
    have h : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    have hsq_abs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hdom : Integrable (fun x : ℝ ↦ (1 + x ^ 2) / 2) μ :=
    ((integrable_const (1 : ℝ)).add hsq).div_const 2
  have habs : Integrable (fun x : ℝ ↦ |x|) μ :=
    hdom.mono' continuous_abs.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, abs_abs] using hle x)
  calc
    ∫ x : ℝ, |x| ∂μ ≤ ∫ x : ℝ, (1 + x ^ 2) / 2 ∂μ :=
      integral_mono habs hdom hle
    _ = (∫ x : ℝ, (1 + x ^ 2) ∂μ) / 2 := integral_div 2 _
    _ = ((∫ _ : ℝ, (1 : ℝ) ∂μ) + ∫ x : ℝ, x ^ 2 ∂μ) / 2 := by
      rw [integral_add (integrable_const (1 : ℝ)) hsq]
    _ = 1 := by
      simp [hvar]

/-- Lyapunov's inequality for unit second moment: `1 ≤ ∫ |x| ^ 3 dμ`. -/
lemma one_le_integral_abs_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    1 ≤ ∫ x : ℝ, |x| ^ 3 ∂μ := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_integrable_abs_cube hint
  have hpt : ∀ x : ℝ, x ^ 2 ≤ 1 / 3 + 2 / 3 * |x| ^ 3 := by
    intro x
    have hnonneg : 0 ≤ (|x| - 1) ^ 2 * (2 * |x| + 1) := by positivity
    nlinarith [sq_abs x]
  have hle : ∫ x : ℝ, x ^ 2 ∂μ ≤ ∫ x : ℝ, (1 / 3 + 2 / 3 * |x| ^ 3) ∂μ :=
    integral_mono hsq ((integrable_const _).add (hint.const_mul _)) hpt
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hvar] at hle
  have hconst : ∫ _ : ℝ, (1 / 3 : ℝ) ∂μ = 1 / 3 := by simp
  rw [hconst] at hle
  linarith

/-! ### Section 3: Sharp Taylor Remainder Bounds for Characteristic Functions -/

/-- The real part of `charFun μ t` is `∫ cos (t * x) dμ`. -/
lemma re_charFun_eq_integral_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x : ℝ, Real.cos (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound
      ((by fun_prop :
        Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ).re =
      ∫ x : ℝ, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).re ∂μ :=
    (integral_re hint).symm
  rw [hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `charFun μ t` is `∫ sin (t * x) dμ`. -/
lemma im_charFun_eq_integral_sin (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).im = ∫ x : ℝ, Real.sin (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine (integral_im hint).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).im = Real.sin (t * x)
  simp [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Upper bound on the real part of the characteristic function under unit second moment
and finite third absolute moment. -/
lemma re_charFun_le_of_unit_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) (t : ℝ) :
    (charFun μ t).re ≤ 1 - t ^ 2 / 2 + (1 / 8 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 := by
  rw [re_charFun_eq_integral_cos]
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_integrable_abs_cube hint
  have hcos : Integrable (fun x : ℝ ↦ Real.cos (t * x)) μ :=
    Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * x))
  have hle : ∀ x : ℝ, Real.cos (t * x) ≤ 1 - (t ^ 2 / 2) * x ^ 2 + (|t| ^ 3 / 8) * |x| ^ 3 :=
    fun x ↦ by
      calc Real.cos (t * x)
          ≤ 1 - (t * x) ^ 2 / 2 + |t * x| ^ 3 / 8 :=
            cos_le_one_sub_sq_div_two_add_abs_cube_div_eight (t * x)
        _ = 1 - (t ^ 2 / 2) * x ^ 2 + (|t| ^ 3 / 8) * |x| ^ 3 := by
            rw [abs_mul, mul_pow]
            ring
  calc ∫ x : ℝ, Real.cos (t * x) ∂μ
      ≤ ∫ x : ℝ, (1 - (t ^ 2 / 2) * x ^ 2 + (|t| ^ 3 / 8) * |x| ^ 3) ∂μ :=
        integral_mono hcos
          (((integrable_const (1 : ℝ)).sub (hsq.const_mul (t ^ 2 / 2))).add
            (hint.const_mul (|t| ^ 3 / 8))) hle
    _ = ∫ x : ℝ, (1 - (t ^ 2 / 2) * x ^ 2) ∂μ + ∫ x : ℝ, (|t| ^ 3 / 8) * |x| ^ 3 ∂μ :=
        integral_add ((integrable_const (1 : ℝ)).sub (hsq.const_mul (t ^ 2 / 2)))
          (hint.const_mul (|t| ^ 3 / 8))
    _ = (∫ x : ℝ, (1 : ℝ) ∂μ - ∫ x : ℝ, (t ^ 2 / 2) * x ^ 2 ∂μ) +
          ∫ x : ℝ, (|t| ^ 3 / 8) * |x| ^ 3 ∂μ := by
        rw [integral_sub (integrable_const (1 : ℝ)) (hsq.const_mul (t ^ 2 / 2))]
    _ = 1 - t ^ 2 / 2 + (1 / 8 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 := by
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, mul_one, integral_const_mul, hvar]
        ring

/-- Upper bound on the imaginary part of the characteristic function under zero mean
and finite third absolute moment. -/
lemma abs_im_charFun_le_of_zero_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hmean : ∫ x : ℝ, x ∂μ = 0) (t : ℝ) :
    |(charFun μ t).im| ≤ (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 := by
  rw [im_charFun_eq_integral_sin]
  have hid : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_integrable_abs_cube hint
  have htx : Integrable (fun x : ℝ ↦ t * x) μ := hid.const_mul t
  have hsin : Integrable (fun x : ℝ ↦ Real.sin (t * x)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (t * x))
  have hzero : ∫ x : ℝ, t * x ∂μ = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hsub : ∫ x : ℝ, Real.sin (t * x) ∂μ = ∫ x : ℝ, (Real.sin (t * x) - t * x) ∂μ := by
    rw [integral_sub hsin htx, hzero, sub_zero]
  rw [hsub]
  calc
    |∫ x : ℝ, (Real.sin (t * x) - t * x) ∂μ|
      ≤ ∫ x : ℝ, |Real.sin (t * x) - t * x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, ((1 / 6 : ℝ) * |t| ^ 3 * |x| ^ 3) ∂μ := by
      refine integral_mono (hsin.sub htx).abs (hint.const_mul ((1 / 6 : ℝ) * |t| ^ 3)) fun x ↦ ?_
      have h1 := abs_sin_sub_self_le_abs_cube_div_six (t * x)
      rw [abs_mul, mul_pow] at h1
      linarith
    _ = (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 := by
      rw [integral_const_mul]
      ring

/-- Sharp third-order Taylor remainder bound for the characteristic function of a zero-mean,
unit-variance real probability measure with finite third absolute moment:
`‖charFun μ t - (1 - t ^ 2 / 2)‖ ≤ (1 / 6) * (∫ |x| ^ 3 dμ) * |t| ^ 3`. -/
theorem norm_charFun_sub_quadratic_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) (t : ℝ) :
    ‖charFun μ t - (1 - (t : ℂ) ^ 2 / 2)‖ ≤
      (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 := by
  have hchar : charFun μ t = ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply_real]
    congr 1
    ext x
    push_cast
    ring_nf
  have h_exp : Integrable (fun x : ℝ ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    · fun_prop
    · simp only [Complex.norm_exp_ofReal_mul_I, le_refl]
  have h_id : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_integrable_abs_cube hint
  have h_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_integrable_abs_cube hint
  have h_lin : Integrable (fun x : ℝ ↦ ((t * x : ℝ) : ℂ) * Complex.I) μ := by
    have h : Integrable (fun x : ℝ ↦ ((t : ℂ) * Complex.I) * (x : ℂ)) μ :=
      (Complex.ofRealCLM.integrable_comp h_id).const_mul ((t : ℂ) * Complex.I)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring
  have h_quad : Integrable (fun x : ℝ ↦ ((t * x : ℝ) : ℂ) ^ 2 / 2) μ := by
    have h : Integrable (fun x : ℝ ↦ ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ)) μ :=
      (Complex.ofRealCLM.integrable_comp h_sq).const_mul ((t : ℂ) ^ 2 / 2)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring
  have h_one_lin : Integrable (fun x : ℝ ↦ (1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I) μ :=
    (integrable_const (1 : ℂ)).add h_lin
  have h_poly_int :
      Integrable (fun x : ℝ ↦ (1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)
        μ :=
    h_one_lin.sub h_quad
  have h_poly :
      ∫ x : ℝ, (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2) ∂μ =
        1 - (t : ℂ) ^ 2 / 2 := by
    rw [integral_sub h_one_lin h_quad, integral_add (integrable_const (1 : ℂ)) h_lin]
    have h1 : ∫ _ : ℝ, (1 : ℂ) ∂μ = 1 := by simp
    have h2 : ∫ x : ℝ, ((t * x : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
      have : (fun x : ℝ ↦ ((t * x : ℝ) : ℂ) * Complex.I) =
          fun x : ℝ ↦ ((t : ℂ) * Complex.I) * Complex.ofRealCLM x := by
        ext x
        simp [Complex.ofRealCLM_apply]
        ring
      rw [this, integral_const_mul, Complex.ofRealCLM.integral_comp_comm h_id, hmean]
      simp
    have h3 : ∫ x : ℝ, ((t * x : ℝ) : ℂ) ^ 2 / 2 ∂μ = (t : ℂ) ^ 2 / 2 := by
      have : (fun x : ℝ ↦ ((t * x : ℝ) : ℂ) ^ 2 / 2) =
          fun x : ℝ ↦ ((t : ℂ) ^ 2 / 2) * Complex.ofRealCLM (x ^ 2) := by
        ext x
        simp [Complex.ofRealCLM_apply]
        ring
      rw [this, integral_const_mul, Complex.ofRealCLM.integral_comp_comm h_sq, hvar]
      simp
    rw [h1, h2, h3]
    ring
  have h_diff :
      charFun μ t - (1 - (t : ℂ) ^ 2 / 2) =
        ∫ x : ℝ,
          (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
            (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)) ∂μ := by
    rw [hchar, ← h_poly, ← integral_sub h_exp h_poly_int]
  rw [h_diff]
  have h_eq : (fun x : ℝ ↦ |t * x| ^ 3 / 6) =
      fun x : ℝ ↦ (|t| ^ 3 / 6) * |x| ^ 3 := by
    ext x
    rw [abs_mul, mul_pow]
    ring
  calc
    ‖∫ x : ℝ,
        (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
          (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)) ∂μ‖
      ≤ ∫ x : ℝ,
          ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
            (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |t * x| ^ 3 / 6 ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _) ?_
          (Filter.Eventually.of_forall fun x ↦ norm_exp_I_mul_sub_quadratic_le (t * x))
        rw [h_eq]
        exact hint.const_mul (|t| ^ 3 / 6)
    _ = (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 := by
        rw [h_eq, integral_const_mul]
        ring

/-- Comparison between `charFun μ t` and the standard Gaussian characteristic function
`exp (-t ^ 2 / 2)` for all `t : ℝ`. -/
lemma norm_charFun_sub_exp_neg_sq_div_two_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) (t : ℝ) :
    ‖charFun μ t - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤
      (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 + (1 / 8 : ℝ) * t ^ 4 := by
  have h1 := norm_charFun_sub_quadratic_le hint hmean hvar t
  have h2 := exp_neg_sub_one_add_bounds (a := t ^ 2 / 2) (by positivity)
  have hcast :
      Complex.exp (-(t : ℂ) ^ 2 / 2) - (1 - (t : ℂ) ^ 2 / 2) =
        ((Real.exp (-(t ^ 2 / 2)) - (1 - t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp]
    have harg : (-(t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    push_cast
    ring
  have h3 : ‖Complex.exp (-(t : ℂ) ^ 2 / 2) - (1 - (t : ℂ) ^ 2 / 2)‖ ≤ (1 / 8 : ℝ) * t ^ 4 := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2.1]
    exact h2.2.trans_eq (by ring)
  calc
    ‖charFun μ t - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
      = ‖(charFun μ t - (1 - (t : ℂ) ^ 2 / 2)) -
          (Complex.exp (-(t : ℂ) ^ 2 / 2) - (1 - (t : ℂ) ^ 2 / 2))‖ := by ring_nf
    _ ≤ ‖charFun μ t - (1 - (t : ℂ) ^ 2 / 2)‖ +
          ‖Complex.exp (-(t : ℂ) ^ 2 / 2) - (1 - (t : ℂ) ^ 2 / 2)‖ := norm_sub_le _ _
    _ ≤ (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3 + (1 / 8 : ℝ) * t ^ 4 := add_le_add h1 h3

/-! ### Section 4: Tyurin / Shevtsova Modulus Upper Bounds -/

/-- Symmetrization identity: `‖charFun μ t‖ ^ 2 = ∫ cos (t * (x - y)) d(μ × μ)`. -/
lemma norm_charFun_sq_eq_integral_prod_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
  have hcos : Integrable (fun p : ℝ × ℝ ↦ Real.cos (t * p.1) * Real.cos (t * p.2)) (μ.prod μ) := by
    refine Integrable.of_bound ((by fun_prop : Continuous _).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsin : Integrable (fun p : ℝ × ℝ ↦ Real.sin (t * p.1) * Real.sin (t * p.2)) (μ.prod μ) := by
    refine Integrable.of_bound ((by fun_prop : Continuous _).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    re_charFun_eq_integral_cos, im_charFun_eq_integral_sin,
    ← integral_prod_mul, ← integral_prod_mul, ← integral_add hcos hsin]
  congr 1
  ext p
  rw [← Real.cos_sub, ← mul_sub]

/-- For a zero-mean, unit-variance probability measure, the symmetrized second moment is `2`. -/
lemma integral_prod_sub_sq_eq_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 := by
  have hx : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_integrable_abs_cube hint
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_integrable_abs_cube hint
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := hsq.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := hsq.comp_snd μ
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hx.mul_prod hx
  have hsub : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) := by
    have heq : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =
        fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2 := by
      ext p
      ring
    rw [heq]
    exact (h1.sub (h12.const_mul 2)).add h2
  rw [integral_prod _ hsub]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 ∂μ = x ^ 2 + 1 := by
    intro x
    have heq : (fun y : ℝ ↦ (x - y) ^ 2) = fun y : ℝ ↦ x ^ 2 - 2 * x * y + y ^ 2 := by
      ext y
      ring
    have hsubx : Integrable (fun y : ℝ ↦ x ^ 2 - 2 * x * y) μ :=
      (integrable_const (x ^ 2)).sub (hx.const_mul (2 * x))
    rw [heq, integral_add hsubx hsq,
      integral_sub (integrable_const (x ^ 2)) (hx.const_mul (2 * x)),
      integral_const, integral_const_mul, hmean, hvar]
    simp
  simp_rw [hinner]
  rw [integral_add hsq (integrable_const (1 : ℝ)), hvar, integral_const]
  simp
  norm_num

/-- Upper bound on the symmetrized third absolute moment in terms of the first and third
absolute moments. -/
lemma integral_prod_abs_sub_cube_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) ≤
      2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 6 * (∫ x : ℝ, |x| ∂μ) := by
  have h1 : Integrable (fun x : ℝ ↦ |x|) μ := integrable_abs_of_integrable_abs_cube hint
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_integrable_abs_cube hint
  have hle : ∀ p : ℝ × ℝ,
      |p.1 - p.2| ^ 3 ≤
        |p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|) + 3 * (|p.1| * p.2 ^ 2) + |p.2| ^ 3 := by
    intro p
    have habs : |p.1 - p.2| ≤ |p.1| + |p.2| := by
      calc |p.1 - p.2| = |p.1 + -p.2| := by rw [sub_eq_add_neg]
        _ ≤ |p.1| + |-p.2| := abs_add_le _ _
        _ = |p.1| + |p.2| := by rw [abs_neg]
    calc |p.1 - p.2| ^ 3 ≤ (|p.1| + |p.2|) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ = |p.1| ^ 3 + 3 * (|p.1| ^ 2 * |p.2|) + 3 * (|p.1| * |p.2| ^ 2) + |p.2| ^ 3 := by ring
      _ = |p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|) + 3 * (|p.1| * p.2 ^ 2) + |p.2| ^ 3 := by
          rw [sq_abs, sq_abs]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (μ.prod μ) := by
    simpa using hint.mul_prod (integrable_const (1 : ℝ))
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * |p.2|) (μ.prod μ) := h2.mul_prod h1
  have hint3 : Integrable (fun p : ℝ × ℝ ↦ |p.1| * p.2 ^ 2) (μ.prod μ) := h1.mul_prod h2
  have hint4 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ 3) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hint
  have hint12 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|)) (μ.prod μ) :=
    hint1.add (hint2.const_mul 3)
  have hint123 : Integrable
      (fun p : ℝ × ℝ ↦ |p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|) + 3 * (|p.1| * p.2 ^ 2)) (μ.prod μ) :=
    hint12.add (hint3.const_mul 3)
  have hdom : Integrable
      (fun p : ℝ × ℝ ↦ |p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|) + 3 * (|p.1| * p.2 ^ 2) + |p.2| ^ 3)
      (μ.prod μ) :=
    hint123.add hint4
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ 3) (μ.prod μ) :=
    hdom.mono' ((continuous_fst.sub continuous_snd).abs.pow 3).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle p)
  have hmono :
      ∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) ≤
        ∫ p : ℝ × ℝ,
          (|p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|) + 3 * (|p.1| * p.2 ^ 2) + |p.2| ^ 3)
          ∂(μ.prod μ) :=
    integral_mono hint_lhs hdom hle
  have hrhs :
      ∫ p : ℝ × ℝ,
          (|p.1| ^ 3 + 3 * (p.1 ^ 2 * |p.2|) + 3 * (|p.1| * p.2 ^ 2) + |p.2| ^ 3)
          ∂(μ.prod μ) =
        2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 6 * (∫ x : ℝ, |x| ∂μ) := by
    rw [integral_add hint123 hint4, integral_add hint12 (hint3.const_mul 3),
      integral_add hint1 (hint2.const_mul 3), integral_const_mul, integral_const_mul]
    have hI1 : ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ) = ∫ x : ℝ, |x| ^ 3 ∂μ := by
      have h := integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ |x| ^ 3) (fun _ : ℝ ↦ (1 : ℝ))
      simpa using h
    have hI2 : ∫ p : ℝ × ℝ, p.1 ^ 2 * |p.2| ∂(μ.prod μ) = ∫ x : ℝ, |x| ∂μ := by
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ |y|), hvar,
        one_mul]
    have hI3 : ∫ p : ℝ × ℝ, |p.1| * p.2 ^ 2 ∂(μ.prod μ) = ∫ x : ℝ, |x| ∂μ := by
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ |x|) (fun y : ℝ ↦ y ^ 2), hvar,
        mul_one]
    have hI4 : ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ) = ∫ x : ℝ, |x| ^ 3 ∂μ := by
      have h := integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ 3)
      simpa using h
    rw [hI1, hI2, hI3, hI4]
    ring
  linarith

/-- Global symmetrized modulus upper bound with explicit first-moment dependence, valid for
all `t : ℝ`. -/
theorem norm_charFun_le_exp_symmetrized {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) (t : ℝ) :
    ‖charFun μ t‖ ≤
      Real.exp (-(t ^ 2 / 2) +
        ((∫ x : ℝ, |x| ^ 3 ∂μ) + 3 * (∫ x : ℝ, |x| ∂μ)) / 8 * |t| ^ 3) := by
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_sq_of_integrable_abs_cube hint
  have h1_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := by
    simpa using hsq_int.mul_prod (integrable_const (1 : ℝ))
  have h2_sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hsq_int
  have hprod_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) := by
    refine Integrable.mono' ((h1_sq.add h2_sq).const_mul 2)
      ((continuous_fst.sub continuous_snd).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (p.1 + p.2)]
  have h1_cube : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (μ.prod μ) := by
    simpa using hint.mul_prod (integrable_const (1 : ℝ))
  have h2_cube : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ 3) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hint
  have hprod_cube : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ 3) (μ.prod μ) := by
    refine Integrable.mono' ((h1_cube.add h2_cube).const_mul 4)
      (((continuous_fst.sub continuous_snd).abs).pow 3).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    have htri : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub _ _
    have hpow : |p.1 - p.2| ^ 3 ≤ (|p.1| + |p.2|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) htri 3
    have hnonneg : 0 ≤ (|p.1| + |p.2|) * (|p.1| - |p.2|) ^ 2 :=
      mul_nonneg (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2)) (sq_nonneg _)
    nlinarith
  have hcos_int : Integrable (fun p : ℝ × ℝ ↦ Real.cos (t * (p.1 - p.2))) (μ.prod μ) :=
    Integrable.of_bound
      (Real.continuous_cos.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have h12_int : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) - (t ^ 2 / 2) * (p.1 - p.2) ^ 2) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).sub (hprod_sq.const_mul (t ^ 2 / 2))
  have hrhs_int : Integrable (fun p : ℝ × ℝ ↦
      (1 : ℝ) - (t ^ 2 / 2) * (p.1 - p.2) ^ 2 + (|t| ^ 3 / 8) * |p.1 - p.2| ^ 3) (μ.prod μ) :=
    h12_int.add (hprod_cube.const_mul (|t| ^ 3 / 8))
  have hle_int : ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) ≤
      ∫ p : ℝ × ℝ, ((1 : ℝ) - (t ^ 2 / 2) * (p.1 - p.2) ^ 2 +
        (|t| ^ 3 / 8) * |p.1 - p.2| ^ 3) ∂(μ.prod μ) := by
    refine integral_mono hcos_int hrhs_int fun p ↦ ?_
    have h := cos_le_one_sub_sq_div_two_add_abs_cube_div_eight (t * (p.1 - p.2))
    rw [abs_mul, mul_pow, mul_pow] at h
    linarith
  have hrhs_eq : ∫ p : ℝ × ℝ, ((1 : ℝ) - (t ^ 2 / 2) * (p.1 - p.2) ^ 2 +
      (|t| ^ 3 / 8) * |p.1 - p.2| ^ 3) ∂(μ.prod μ) =
      1 - t ^ 2 + (|t| ^ 3 / 8) * ∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) := by
    rw [integral_add h12_int (hprod_cube.const_mul _),
      integral_sub (integrable_const (1 : ℝ)) (hprod_sq.const_mul _),
      integral_const, integral_const_mul, integral_const_mul,
      integral_prod_sub_sq_eq_two hint hmean hvar]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    ring
  have hcube_le := integral_prod_abs_sub_cube_le hint hvar
  set A : ℝ := -(t ^ 2 / 2) +
    ((∫ x : ℝ, |x| ^ 3 ∂μ) + 3 * (∫ x : ℝ, |x| ∂μ)) / 8 * |t| ^ 3
  have hsq_le : ‖charFun μ t‖ ^ 2 ≤ (Real.exp A) ^ 2 := by
    rw [norm_charFun_sq_eq_integral_prod_cos μ t]
    have h1 : 1 - t ^ 2 + (|t| ^ 3 / 8) * ∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) ≤
        2 * A + 1 := by
      have hmul : (|t| ^ 3 / 8) * ∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) ≤
          (|t| ^ 3 / 8) * (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 6 * (∫ x : ℝ, |x| ∂μ)) :=
        mul_le_mul_of_nonneg_left hcube_le (by positivity)
      dsimp only [A]
      linarith
    have h2 : 2 * A + 1 ≤ Real.exp (2 * A) := Real.add_one_le_exp (2 * A)
    have h3 : Real.exp (2 * A) = (Real.exp A) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos A).le).mp hsq_le

/-- Global modulus upper bound in terms of the third absolute moment alone, valid for all
`t : ℝ`. -/
lemma norm_charFun_le_exp_global {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) (t : ℝ) :
    ‖charFun μ t‖ ≤
      Real.exp (-(t ^ 2 / 2) + (1 / 2 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3) := by
  have h1 : ∫ x : ℝ, |x| ∂μ ≤ 1 :=
    integral_abs_le_one_of_integral_sq_eq_one (integrable_sq_of_integrable_abs_cube hint) hvar
  have h3 : 1 ≤ ∫ x : ℝ, |x| ^ 3 ∂μ := one_le_integral_abs_cube hint hvar
  refine (norm_charFun_le_exp_symmetrized hint hmean hvar t).trans (Real.exp_le_exp.mpr ?_)
  have ht : 0 ≤ |t| ^ 3 := by positivity
  nlinarith

/-- Sharp central-interval modulus upper bound: for `|t| ≤ √2`,
`‖charFun μ t‖ ≤ exp (-t ^ 2 / 2 + (1 / 6) * (∫ |x| ^ 3 dμ) * |t| ^ 3)`. -/
theorem norm_charFun_le_exp_of_abs_le_sqrt_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {t : ℝ} (ht : |t| ≤ Real.sqrt 2) :
    ‖charFun μ t‖ ≤
      Real.exp (-(t ^ 2 / 2) + (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3) := by
  have ht2 : t ^ 2 ≤ 2 := by
    nlinarith [sq_abs t, abs_nonneg t, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h1 : 0 ≤ 1 - t ^ 2 / 2 := by linarith
  have hnorm : ‖(1 - (t : ℂ) ^ 2 / 2)‖ = 1 - t ^ 2 / 2 := by
    have hcast : (1 - (t : ℂ) ^ 2 / 2) = ((1 - t ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
  have htri : ‖charFun μ t‖ ≤
      ‖(1 - (t : ℂ) ^ 2 / 2)‖ + ‖charFun μ t - (1 - (t : ℂ) ^ 2 / 2)‖ := by
    calc
      ‖charFun μ t‖ = ‖(1 - (t : ℂ) ^ 2 / 2) + (charFun μ t - (1 - (t : ℂ) ^ 2 / 2))‖ := by
        ring_nf
      _ ≤ ‖(1 - (t : ℂ) ^ 2 / 2)‖ + ‖charFun μ t - (1 - (t : ℂ) ^ 2 / 2)‖ := norm_add_le _ _
  have hrem := norm_charFun_sub_quadratic_le hint hmean hvar t
  calc
    ‖charFun μ t‖
        ≤ (-(t ^ 2 / 2) + (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3) + 1 := by linarith
    _ ≤ Real.exp (-(t ^ 2 / 2) + (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * |t| ^ 3) :=
      Real.add_one_le_exp _

/-- Gaussian-type modulus decay on the central interval `|t| ≤ α / ρ` for `0 ≤ α ≤ √2`. -/
lemma norm_charFun_le_exp_central {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {α t : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ Real.sqrt 2)
    (ht : |t| ≤ α / (∫ x : ℝ, |x| ^ 3 ∂μ)) :
    ‖charFun μ t‖ ≤ Real.exp (-((1 / 2 - α / 6) * t ^ 2)) := by
  set ρ := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hρ : 1 ≤ ρ := one_le_integral_abs_cube hint hvar
  have hρ_pos : 0 < ρ := by linarith
  have ht_sqrt : |t| ≤ Real.sqrt 2 := ht.trans ((div_le_self hα0 hρ).trans hα)
  have hρt : ρ * |t| ≤ α := by
    have h := (le_div_iff₀ hρ_pos).mp ht
    linarith
  have hcube : ρ * |t| ^ 3 ≤ α * t ^ 2 := by
    have h1 : ρ * |t| ^ 3 = (ρ * |t|) * t ^ 2 := by
      have : |t| ^ 3 = |t| * t ^ 2 := by
        calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
        _ = |t| * t ^ 2 := by rw [sq_abs]
      rw [this]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hρt (sq_nonneg t)
  calc
    ‖charFun μ t‖ ≤ Real.exp (-(t ^ 2 / 2) + (1 / 6 : ℝ) * ρ * |t| ^ 3) :=
      norm_charFun_le_exp_of_abs_le_sqrt_two hint hmean hvar ht_sqrt
    _ ≤ Real.exp (-((1 / 2 - α / 6) * t ^ 2)) := by
      apply Real.exp_le_exp.mpr
      linarith

/-! ### Section 5: Sharp Difference Bounds for Standardized i.i.d. Sums -/

/-- Parametric sharp difference bound for `charFun μ (t / √n) ^ n - exp (-t ^ 2 / 2)`
on the central interval `|t| ≤ α * √n / ρ` for any `1 ≤ n` and `0 ≤ α ≤ √2`. -/
theorem norm_charFun_pow_sub_exp_le_parametric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 1 ≤ n) {α t : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ Real.sqrt 2)
    (ht : |t| ≤ α * Real.sqrt n / (∫ x : ℝ, |x| ^ 3 ∂μ)) :
    ‖charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤
      (1 / 6 + α / 8) * ((∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt n) * |t| ^ 3 *
        Real.exp (-(((n : ℝ) - 1) / (n : ℝ) * (1 / 2 - α / 6) * t ^ 2)) := by
  set ρ : ℝ := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hρ : 1 ≤ ρ := one_le_integral_abs_cube hint hvar
  have hρ_pos : 0 < ρ := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set u : ℝ := t / Real.sqrt n
  have hu_abs : |u| = |t| / Real.sqrt n := by
    simp [u, abs_div, abs_of_pos hsqrt_pos]
  have hu : |u| ≤ α / ρ := by
    rw [hu_abs]
    calc
      |t| / Real.sqrt n ≤ (α * Real.sqrt n / ρ) / Real.sqrt n :=
        div_le_div_of_nonneg_right ht hsqrt_pos.le
      _ = α / ρ := by field_simp [hsqrt_ne]
  set z : ℂ := charFun μ u
  set w : ℂ := Complex.exp (-(u : ℂ) ^ 2 / 2)
  set M : ℝ := Real.exp (-((1 / 2 - α / 6) * u ^ 2))
  have hwn : w ^ n = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    have hsqrt_c_ne : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
    have hsqrt_c_sq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast hsqrt_sq
    simp only [u, Complex.ofReal_div]
    field_simp [hsqrt_c_ne]
    rw [hsqrt_c_sq]
    ring
  have hz : ‖z‖ ≤ M := norm_charFun_le_exp_central hint hmean hvar hα0 hα hu
  have hw : ‖w‖ ≤ M := by
    have hnorm_w : ‖w‖ = Real.exp (-(u ^ 2 / 2)) := by
      have hcast : (-(u : ℂ) ^ 2 / 2) = ((-(u ^ 2 / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      simp only [w, hcast, Complex.norm_exp, Complex.ofReal_re]
    rw [hnorm_w]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ α / 6 * u ^ 2 := by positivity
    linarith
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hpow : ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖z - w‖ :=
    norm_pow_sub_pow_le n hz hw hM
  rw [hwn] at hpow
  have hM_pow : M ^ (n - 1) =
      Real.exp (-(((n : ℝ) - 1) / (n : ℝ) * (1 / 2 - α / 6) * t ^ 2)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]
    have hu_sq : u ^ 2 = t ^ 2 / (n : ℝ) := by
      simp only [u, div_pow, hsqrt_sq]
    rw [hu_sq]
    field_simp [hn_pos.ne']
  have hdiff : ‖z - w‖ ≤ (1 / 6 + α / 8) * ρ * |u| ^ 3 := by
    have h1 := norm_charFun_sub_exp_neg_sq_div_two_le hint hmean hvar u
    have hρ_inv : α / ρ ≤ α * ρ := by
      rw [div_le_iff₀ hρ_pos]
      have hρ_sq : 1 ≤ ρ * ρ := by nlinarith
      nlinarith
    have hu4 : u ^ 4 ≤ α * ρ * |u| ^ 3 := by
      have hsq : u ^ 4 = |u| * |u| ^ 3 := by
        calc
          u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (|u| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |u| * |u| ^ 3 := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hu.trans hρ_inv) (by positivity)
    linarith
  have hscale : (n : ℝ) * ((1 / 6 + α / 8) * ρ * |u| ^ 3) =
      (1 / 6 + α / 8) * (ρ / Real.sqrt n) * |t| ^ 3 := by
    rw [hu_abs, div_pow]
    have hsqrt_cube : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by
      calc
        Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n := by ring
        _ = (n : ℝ) * Real.sqrt n := by rw [hsqrt_sq]
    rw [hsqrt_cube]
    field_simp [hn_pos.ne', hsqrt_ne]
  calc
    ‖charFun μ u ^ n - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
        ≤ (n : ℝ) * M ^ (n - 1) * ‖z - w‖ := hpow
    _ ≤ (n : ℝ) * M ^ (n - 1) * ((1 / 6 + α / 8) * ρ * |u| ^ 3) := by
        gcongr
    _ = ((n : ℝ) * ((1 / 6 + α / 8) * ρ * |u| ^ 3)) * M ^ (n - 1) := by ring
    _ = (1 / 6 + α / 8) * (ρ / Real.sqrt n) * |t| ^ 3 *
          Real.exp (-(((n : ℝ) - 1) / (n : ℝ) * (1 / 2 - α / 6) * t ^ 2)) := by
        rw [hscale, hM_pow]

/-- Uniform Berry–Esseen central-interval difference bound for all `n ≥ 1` and
`|t| ≤ √n / ρ`:
`‖charFun μ (t / √n) ^ n - exp (-t ^ 2 / 2)‖ ≤ (7 / 20) * (ρ / √n) * |t| ^ 3 * exp (-t ^ 2 / 6)`.
-/
theorem norm_charFun_pow_sub_exp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : |t| ≤ Real.sqrt n / (∫ x : ℝ, |x| ^ 3 ∂μ)) :
    ‖charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤
      (7 / 20 : ℝ) * ((∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt n) * |t| ^ 3 *
        Real.exp (-(t ^ 2 / 6)) := by
  set ρ : ℝ := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hρ_one : 1 ≤ ρ := one_le_integral_abs_cube hint hvar
  have hρ_pos : 0 < ρ := by linarith
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one, Real.sqrt_one, div_one, pow_one] at ht ⊢
    have hmain := norm_charFun_sub_exp_neg_sq_div_two_le hint hmean hvar t
    have ht1 : |t| ≤ 1 := by
      calc
        |t| ≤ 1 / ρ := ht
        _ ≤ 1 := div_le_one_of_le₀ hρ_one hρ_pos.le
    have ht_le_ρ : |t| ≤ ρ := ht1.trans hρ_one
    have ht4 : t ^ 4 ≤ ρ * |t| ^ 3 := by
      have habs : t ^ 4 = |t| * |t| ^ 3 := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]
        ring
      rw [habs]
      exact mul_le_mul_of_nonneg_right ht_le_ρ (by positivity)
    have hexp : (5 / 6 : ℝ) ≤ Real.exp (-(t ^ 2 / 6)) := by
      have htsq : t ^ 2 ≤ 1 := by
        nlinarith [sq_abs t, abs_nonneg t]
      calc
        (5 / 6 : ℝ) = -(1 / 6 : ℝ) + 1 := by norm_num
        _ ≤ Real.exp (-(1 / 6 : ℝ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-(t ^ 2 / 6)) := Real.exp_le_exp.mpr (by linarith)
    calc
      ‖charFun μ t - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
          ≤ (1 / 6 : ℝ) * ρ * |t| ^ 3 + (1 / 8 : ℝ) * t ^ 4 := hmain
      _ ≤ (1 / 6 : ℝ) * ρ * |t| ^ 3 + (1 / 8 : ℝ) * (ρ * |t| ^ 3) := by gcongr
      _ = (7 / 20 : ℝ) * ρ * |t| ^ 3 * (5 / 6 : ℝ) := by ring
      _ ≤ (7 / 20 : ℝ) * ρ * |t| ^ 3 * Real.exp (-(t ^ 2 / 6)) := by
          gcongr
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 2 ≤ n by omega)
    have hparam := norm_charFun_pow_sub_exp_le_parametric hint hmean hvar hn
      (α := 1) (by norm_num)
      (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      (by simpa using ht)
    have hfrac : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hexp :
        Real.exp (-(((n : ℝ) - 1) / (n : ℝ) * (1 / 2 - 1 / 6) * t ^ 2)) ≤
          Real.exp (-(t ^ 2 / 6)) := by
      apply Real.exp_le_exp.mpr
      have htsq : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    have hcoeff : (1 / 6 + 1 / 8 : ℝ) ≤ (7 / 20 : ℝ) := by norm_num
    have hnonneg : 0 ≤ ρ / Real.sqrt n * |t| ^ 3 := by positivity
    calc
      ‖charFun μ (t / Real.sqrt n) ^ n - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
          ≤ (1 / 6 + 1 / 8 : ℝ) * (ρ / Real.sqrt n) * |t| ^ 3 *
              Real.exp (-(((n : ℝ) - 1) / (n : ℝ) * (1 / 2 - 1 / 6) * t ^ 2)) := hparam
      _ ≤ (7 / 20 : ℝ) * (ρ / Real.sqrt n) * |t| ^ 3 * Real.exp (-(t ^ 2 / 6)) := by
          gcongr

/-- The characteristic function of the standardized sum `(∑ i : Fin n, X i) / √n` of i.i.d.
real random variables equals `charFun (P.map (X 0)) (t / √n) ^ n`. -/
lemma charFun_map_stdSum_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P) (t : ℝ) :
    charFun (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) t =
      charFun (P.map (X ⟨0, hn⟩)) (t / Real.sqrt n) ^ n := by
  let v : WithLp 2 (Fin n → ℝ) := WithLp.toLp 2 (fun _ : Fin n ↦ t / Real.sqrt n)
  have hpi := (iIndepFun_iff_charFun_pi hmeas).mp hindep v
  have hrhs : (∏ i : Fin n, charFun (P.map (X i)) (v i)) =
      charFun (P.map (X ⟨0, hn⟩)) (t / Real.sqrt n) ^ n := by
    have hfactor : ∀ i : Fin n,
        charFun (P.map (X i)) (v i) = charFun (P.map (X ⟨0, hn⟩)) (t / Real.sqrt n) := by
      intro i
      rw [(hident i).map_eq]
    simp_rw [hfactor]
    simp
  rw [← hrhs, ← hpi]
  have hsum_meas : AEMeasurable (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n) P := by
    simp_rw [← Finset.sum_apply]
    exact (Finset.aemeasurable_sum Finset.univ fun i _ ↦ hmeas i).div_const _
  have hvec_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) P := by
    have h1 : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P := aemeasurable_pi_iff.mpr hmeas
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable h1
  have hcont1 : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
    fun_prop
  have hcont2 : Continuous (fun x : WithLp 2 (Fin n → ℝ) ↦
      Complex.exp ((inner ℝ x v : ℂ) * Complex.I)) := by
    fun_prop
  rw [charFun_apply_real, charFun_apply,
    integral_map hsum_meas hcont1.aestronglyMeasurable,
    integral_map hvec_meas hcont2.aestronglyMeasurable]
  congr 1
  ext ω
  congr 2
  rw [PiLp.inner_apply]
  simp only [v, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Sharp difference bound between the characteristic function of a standardized i.i.d. sum
`S_n / √n` and the standard Gaussian characteristic function `exp (-t ^ 2 / 2)` on the
central interval `|t| ≤ √n / ρ`. -/
theorem norm_charFun_map_stdSum_sub_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (hint : Integrable (fun ω ↦ |X ⟨0, hn⟩ ω| ^ 3) P)
    (hmean : ∫ ω, X ⟨0, hn⟩ ω ∂P = 0)
    (hvar : ∫ ω, (X ⟨0, hn⟩ ω) ^ 2 ∂P = 1)
    {t : ℝ} (ht : |t| ≤ Real.sqrt n / (∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P)) :
    ‖charFun (P.map (fun ω ↦ (∑ i : Fin n, X i ω) / Real.sqrt n)) t -
        Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤
      (7 / 20 : ℝ) * ((∫ ω, |X ⟨0, hn⟩ ω| ^ 3 ∂P) / Real.sqrt n) * |t| ^ 3 *
        Real.exp (-(t ^ 2 / 6)) := by
  set X₀ := X ⟨0, hn⟩
  have hX₀ : AEMeasurable X₀ P := hmeas ⟨0, hn⟩
  have : IsProbabilityMeasure (P.map X₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX₀ MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  have hint' : Integrable (fun x : ℝ ↦ |x| ^ 3) (P.map X₀) :=
    (integrable_map_measure (by fun_prop) hX₀).mpr hint
  have hρ : ∫ x : ℝ, |x| ^ 3 ∂(P.map X₀) = ∫ ω, |X₀ ω| ^ 3 ∂P :=
    integral_map hX₀ (by fun_prop)
  have hmean' : ∫ x : ℝ, x ∂(P.map X₀) = 0 := by
    rw [integral_map hX₀ (by fun_prop)]
    exact hmean
  have hvar' : ∫ x : ℝ, x ^ 2 ∂(P.map X₀) = 1 := by
    rw [integral_map hX₀ (by fun_prop)]
    exact hvar
  rw [charFun_map_stdSum_eq_pow hn hmeas hindep hident t, ← hρ]
  exact norm_charFun_pow_sub_exp_le hint' hmean' hvar' hn (hρ.symm ▸ ht)

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
