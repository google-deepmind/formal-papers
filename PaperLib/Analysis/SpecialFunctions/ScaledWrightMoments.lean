module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.ScaledWright
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Moments, Gamma-Laplace Series, and Transforms of the Scaled Wright Kernel

Extends `PaperLib.Analysis.SpecialFunctions.ScaledWright` with the differentiated
Gamma-Laplace multichoose power series in $t$, complex and real Mellin fractional moments in $s$,
subordination normalization, moment integrability sharpness at $\gamma = -1$, and Mittag-Leffler
Laplace transforms in $s$ under standard Lean axioms.

## Main declarations

- `Real.integrableOn_exp_div_mul_pow_scaledWright`,
  `Real.summable_norm_multichoose_scaledWright_series`,
  `Real.integral_exp_div_mul_pow_scaledWright`: differentiated Gamma-Laplace multichoose series.
- `Real.integrableOn_cpow_mul_scaledWright`, `Real.integral_cpow_mul_scaledWright`,
  `Real.integrableOn_rpow_mul_scaledWright`, `Real.integral_rpow_mul_scaledWright`,
  `Real.integrableOn_rpow_mul_scaledWright_one_sub`,
  `Real.integral_rpow_mul_scaledWright_one_sub`, `Real.integral_scaledWright_one_sub`,
  `Real.integral_mul_scaledWright_one_sub`,
  `Real.not_integrableOn_rpow_neg_one_mul_scaledWright`: Mellin moments and $\gamma = -1$ sharpness.
- `Real.integrableOn_cexp_mul_scaledWright`, `Real.integral_cexp_mul_scaledWright`,
  `Real.integrableOn_exp_mul_scaledWright`, `Real.integral_exp_mul_scaledWright`: complex and real
  Laplace transforms in $s$ in terms of the two-parameter Mittag-Leffler function.

## References

* Luciano Abadias, Edgardo Alvarez, Stiven Díaz, *Subordination principle, Wright functions and
  large-time behaviour for the discrete in time fractional diffusion equation*, arXiv:2102.10105
  (2021) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### Private Hankel Log-Polar Helpers -/

private lemma hankelLogPolarIntegral_add_ofReal (a c θ : ℝ) (G : ℂ → ℂ) :
    Complex.hankelLogPolarIntegral (a + c) θ G =
      Complex.hankelLogPolarIntegral a θ (fun ζ ↦ G (ζ + (c : ℂ))) := by
  have hshift : ∀ σ : ℝ, ∫ u in Ioi (a + c), G ((u : ℂ) + (σ : ℂ) * Complex.I) =
      ∫ u in Ioi a, G (((u : ℂ) + (σ : ℂ) * Complex.I) + (c : ℂ)) := fun σ ↦ by
    have himg : (fun x : ℝ ↦ x + c) '' Ioi a = Ioi (a + c) := by
      ext v; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨u, hu, h⟩ ↦ by linarith, fun hv ↦ ⟨v - c, by linarith, sub_add_cancel v c⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id' u).add_const c).hasDerivWithinAt) (add_left_injective c).injOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp only [abs_one, one_smul, Complex.ofReal_add]; congr 1; ring
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def, hshift θ]
  congr 1
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by simp [sub_eq_add_neg] :
        EqOn (fun u : ℝ ↦ G ((u : ℂ) - (θ : ℂ) * Complex.I))
          (fun u : ℝ ↦ G ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) (Ioi (a + c))),
      hshift (-θ)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [sub_eq_add_neg]
  · congr 1; exact intervalIntegral.integral_congr fun φ _ ↦ by congr 1; push_cast; ring

private lemma const_mul_hankelLogPolarIntegral (z : ℂ) (a θ : ℝ) (G : ℂ → ℂ) :
    z * Complex.hankelLogPolarIntegral a θ G =
      Complex.hankelLogPolarIntegral a θ (fun ζ ↦ z * G ζ) := by
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def, mul_add, mul_sub,
    ← integral_const_mul, ← integral_const_mul, mul_left_comm z Complex.I,
    ← intervalIntegral.integral_const_mul]

private noncomputable def scaledWrightLogPolarIntegrand (α β t s : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((1 - (β : ℂ)) * w + (t : ℂ) * Complex.exp w -
    (s : ℂ) * Complex.exp ((α : ℂ) * w))

private lemma exp_mul_scaledWrightHankel_eq (α β t s : ℝ) {w : ℂ} (hw : |w.im| < π) :
    Complex.exp w * (Complex.exp w ^ (-(β : ℂ)) *
        Complex.exp ((t : ℂ) * Complex.exp w - (s : ℂ) * Complex.exp w ^ (α : ℂ))) =
      scaledWrightLogPolarIntegrand α β t s w := by
  dsimp only [scaledWrightLogPolarIntegrand]
  rw [TauCeti.exp_cpow (abs_lt.mp hw).1 (abs_lt.mp hw).2.le,
    TauCeti.exp_cpow (abs_lt.mp hw).1 (abs_lt.mp hw).2.le,
    ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

private lemma norm_scaledWrightLogPolarIntegrand (α β t s r φ : ℝ) :
    ‖scaledWrightLogPolarIntegrand α β t s ((r : ℂ) + (φ : ℂ) * Complex.I)‖ =
      Real.exp ((1 - β) * r + t * Real.exp r * Real.cos φ -
        s * Real.exp (α * r) * Real.cos (α * φ)) := by
  have hexp_re : ∀ a b : ℝ, (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)).re =
      Real.exp a * Real.cos b := fun a b ↦ by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hα_arg : (α : ℂ) * ((r : ℂ) + (φ : ℂ) * Complex.I) =
      ((α * r : ℝ) : ℂ) + ((α * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  dsimp only [scaledWrightLogPolarIntegrand]; rw [Complex.norm_exp]; congr 1
  simp only [hα_arg, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hexp_re]; ring

private lemma cos_mul_ge_of_abs_le {α θ φ : ℝ} (hα₀ : 0 < α) (hαθ : α * θ < π / 2)
    (hφ : |φ| ≤ θ) : Real.cos (α * θ) ≤ Real.cos (α * φ) := by
  have hαφ : α * |φ| ≤ α * θ := mul_le_mul_of_nonneg_left hφ hα₀.le
  rw [← Real.cos_abs (α * φ), abs_mul, abs_of_pos hα₀]
  exact Real.antitoneOn_cos
    ⟨mul_nonneg hα₀.le (abs_nonneg φ), hαφ.trans (hαθ.le.trans (by linarith [Real.pi_pos]))⟩
    ⟨mul_nonneg hα₀.le ((abs_nonneg φ).trans hφ), hαθ.le.trans (by linarith [Real.pi_pos])⟩ hαφ

private lemma hankelAngle_props {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    π / 2 < π / (1 + α) ∧ π / (1 + α) < π ∧ α * (π / (1 + α)) < π / 2 ∧
      0 < Real.cos (α * (π / (1 + α))) := by
  have h1 : π / 2 < π / (1 + α) := by
    rw [div_lt_div_iff₀ zero_lt_two (by positivity)]; nlinarith [Real.pi_pos]
  have h2 : π / (1 + α) < π := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have h3 : α * (π / (1 + α)) < π / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
  exact ⟨h1, h2, h3, Real.cos_pos_of_mem_Ioo
    ⟨(by linarith [Real.pi_pos] : -(π / 2) < 0).trans (mul_pos hα₀ (by linarith)), h3⟩⟩

private lemma norm_scaledWrightLogPolarIntegrand_ray_le {α β t s M a u σ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hs : 0 ≤ s)
    (hM : M ≤ Real.exp (α * a) * Real.cos (α * (π / (1 + α))))
    (hu : a ≤ u) (hσ : |σ| = π / (1 + α)) :
    ‖scaledWrightLogPolarIntegrand α β t s ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
      (Real.exp (-M * s) * Real.exp ((1 - β - max 1 (1 - β)) * a)) *
        Real.exp (max 1 (1 - β) * u - (-(t * Real.cos (π / (1 + α)))) * Real.exp u) := by
  obtain ⟨_, _, _, hc₀⟩ := hankelAngle_props hα₀ hα₁
  rw [norm_scaledWrightLogPolarIntegrand, ← Real.exp_add, ← Real.exp_add]
  have hcos_σ : Real.cos σ = Real.cos (π / (1 + α)) := by rw [← Real.cos_abs σ, hσ]
  have hcos_ασ : Real.cos (α * σ) = Real.cos (α * (π / (1 + α))) := by
    rw [← Real.cos_abs (α * σ), abs_mul, abs_of_pos hα₀, hσ]
  have hMs : M * s ≤ s * Real.exp (α * u) * Real.cos (α * (π / (1 + α))) := by
    have hexp : Real.exp (α * a) * Real.cos (α * (π / (1 + α))) ≤
        Real.exp (α * u) * Real.cos (α * (π / (1 + α))) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hα₀.le))
        hc₀.le
    nlinarith [hM.trans hexp]
  have hγ_le := mul_le_mul_of_nonneg_right (le_max_right 1 (1 - β)) (sub_nonneg.mpr hu)
  rw [hcos_σ, hcos_ασ]; exact Real.exp_le_exp.mpr (by linarith)

/-! ### Differentiated Gamma-Laplace Multichoose Series in `t` -/

private lemma integrableOn_exp_neg_mul_pow_scaledWright {α β u s : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 ≤ β) (hu : 0 < u) (hs : 0 ≤ s) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * t ^ k * scaledWright α β t s) (Ioi 0) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (u / 2) (half_pos hu)).eventually
      (ge_mem_nhds zero_lt_one))
  let B : ℝ := max 0 R; let C : ℝ := 1 + B ^ k
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-u * t) * t ^ k * scaledWright α β t s) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuous_pow k).continuousOn).mul (continuousOn_scaledWright_fst hα₁ β s)
  refine ((integrableOn_exp_neg_mul_scaledWright hα₀ hα₁ hβ hs (half_pos hu)).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht; have hnn := scaledWright_nonneg hα₀ hα₁ hβ ht_pos hs
  have hpk : t ^ k * Real.exp (-(u / 2) * t) ≤ C := by
    by_cases htB : t ≤ B
    · have h3 : t ^ k * Real.exp (-(u / 2) * t) ≤ B ^ k * 1 := mul_le_mul
        (pow_le_pow_left₀ ht_pos.le htB k)
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hu).le) ht_pos.le))
        (Real.exp_pos _).le (pow_nonneg (le_max_left 0 R) k)
      dsimp only [C]; linarith
    · push Not at htB
      have h1 := hR t ((le_max_right 0 R).trans htB.le); rw [Real.rpow_natCast] at h1
      dsimp only [C]; linarith [pow_nonneg (le_max_left 0 R) k]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht_pos.le k))
    hnn), show Real.exp (-u * t) * t ^ k * scaledWright α β t s =
      (t ^ k * Real.exp (-(u / 2) * t)) * (Real.exp (-(u / 2) * t) * scaledWright α β t s) by
      rw [show Real.exp (-u * t) = Real.exp (-(u / 2) * t) * Real.exp (-(u / 2) * t) by
        rw [← Real.exp_add]; congr 1; ring]; ring]
  exact mul_le_mul_of_nonneg_right hpk (mul_nonneg (Real.exp_pos _).le hnn)

/-- Integrability of $t \mapsto \mathrm{e}^{-t / h} t^{n - 1} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$
on $(0, \infty)$ for $0 < \alpha < 1$, $\beta \ge 0$, $h > 0$, $n \ge 1$, and $s \ge 0$. -/
theorem integrableOn_exp_div_mul_pow_scaledWright {α β h s : ℝ} {n : ℕ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 ≤ β) (hh : 0 < h) (_hn : 1 ≤ n) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / h) * t ^ (n - 1) * scaledWright α β t s) (Ioi 0) :=
  (integrableOn_exp_neg_mul_pow_scaledWright hα₀ hα₁ hβ (inv_pos.mpr hh) hs (n - 1)).congr <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; congr 3; ring

private lemma factorial_succ_mul_multichoose (r : ℝ) (k : ℕ) :
    ((k + 1).factorial : ℝ) * Ring.multichoose r (k + 1) =
      (k.factorial : ℝ) * Ring.multichoose r k * (r + (k : ℝ)) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (k + 1)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  rw [nsmul_eq_mul] at h1 h2
  rw [h1, ascPochhammer_succ_right, Polynomial.smeval_mul, ← h2, Polynomial.smeval_add,
    Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, pow_one, pow_zero]
  simp

private lemma abs_multichoose_le_pow (r : ℝ) (k : ℕ) :
    |Ring.multichoose r k| ≤ (|r| + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := factorial_succ_mul_multichoose r k
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) * Ring.multichoose r (k + 1) =
        Ring.multichoose r k * (r + (k : ℝ)) := mul_left_cancel₀ hfac <| by
      rw [← mul_assoc, show (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1).factorial : ℝ) by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring, hrec, mul_assoc]
    have hrk : |r + (k : ℝ)| ≤ (|r| + 1) * ((k + 1 : ℕ) : ℝ) := (abs_add_le r (k : ℝ)).trans
      (by rw [Nat.abs_cast]; push_cast; nlinarith [abs_nonneg r, Nat.cast_nonneg (α := ℝ) k])
    refine le_of_mul_le_mul_left ?_ hk1_pos
    calc ((k + 1 : ℕ) : ℝ) * |Ring.multichoose r (k + 1)|
        = |Ring.multichoose r k| * |r + (k : ℝ)| := by
          rw [← abs_of_pos hk1_pos, ← abs_mul, hstep, abs_mul]
      _ ≤ (|r| + 1) ^ k * ((|r| + 1) * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih hrk (abs_nonneg _) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (|r| + 1) ^ (k + 1) := by rw [pow_succ]; ring

private lemma abs_multichoose_sub_mul_le (α β : ℝ) (k i : ℕ) :
    |Ring.multichoose (β - α * (i : ℝ)) k| ≤
      (|β| + |α| + 1) ^ k * ((2 ^ k : ℝ)) ^ i := by
  have hbase : |β - α * (i : ℝ)| + 1 ≤ (|β| + |α| + 1) * (2 : ℝ) ^ i := by
    have h1 : |β - α * (i : ℝ)| + 1 ≤ |β| + |α| * (i : ℝ) + 1 := by
      have := abs_sub β (α * (i : ℝ)); rw [abs_mul, Nat.abs_cast] at this; linarith
    have hi2 : (i : ℝ) + 1 ≤ (2 : ℝ) ^ i := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact h1.trans (by nlinarith [abs_nonneg β, abs_nonneg α, Nat.cast_nonneg (α := ℝ) i])
  exact (abs_multichoose_le_pow _ k).trans
    ((pow_le_pow_left₀ (by positivity) hbase k).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm i k, pow_mul]))

/-- Absolute convergence of the differentiated Gamma-Laplace multichoose power series for all
$\alpha, \beta, s \in \mathbb{R}$, $h > 0$, and $n \in \mathbb{N}$. -/
theorem summable_norm_multichoose_scaledWright_series {α h : ℝ} (hh : 0 < h) (β s : ℝ) (n : ℕ) :
    Summable fun i : ℕ ↦
      ‖h ^ (-α * (i : ℝ)) * Ring.multichoose (β - α * (i : ℝ)) n *
        ((-s) ^ i / (i.factorial : ℝ))‖ := by
  let R : ℝ := h ^ (-α) * (2 ^ n : ℝ) * |s|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((Real.summable_pow_div_factorial R).mul_left ((|β| + |α| + 1) ^ n))
  have hs_div : |(-s) ^ i / (i.factorial : ℝ)| = |s| ^ i / (i.factorial : ℝ) := by
    rw [abs_div, abs_pow, abs_neg, Nat.abs_cast]
  rw [show h ^ (-α * (i : ℝ)) = (h ^ (-α)) ^ i by rw [Real.rpow_mul hh.le, Real.rpow_natCast],
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg hh.le _), hs_div]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_multichoose_sub_mul_le α β n i) (by positivity))
    (by positivity)).trans_eq (by dsimp only [R]; rw [mul_pow, mul_pow]; ring)

private lemma integral_exp_neg_mul_neg_pow_scaledWright {α β s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 ≤ β) (hs : 0 < s) :
    ∀ (k : ℕ) {u : ℝ}, 0 < u →
      (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * ((-t) ^ k * scaledWright α β t s)) =
        ∑' i : ℕ, ((-s) ^ i / (i.factorial : ℝ)) *
          ((-1) ^ k * (k.factorial : ℝ) * Ring.multichoose (β - α * (i : ℝ)) k) *
          u ^ (α * (i : ℝ) - β - (k : ℝ)) := by
  let J : ℕ → ℝ → ℝ := fun k u ↦
    ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * ((-t) ^ k * scaledWright α β t s)
  let term : ℕ → ℕ → ℝ → ℝ := fun k i u ↦ ((-s) ^ i / (i.factorial : ℝ)) *
    ((-1) ^ k * (k.factorial : ℝ) * Ring.multichoose (β - α * (i : ℝ)) k) *
    u ^ (α * (i : ℝ) - β - (k : ℝ))
  let S : ℕ → ℝ → ℝ := fun k u ↦ ∑' i : ℕ, term k i u
  have hF_meas : ∀ (m : ℕ) (u : ℝ), AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-u * t) * ((-t) ^ m * scaledWright α β t s))
      (volume.restrict (Ioi 0)) := fun m u ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((continuous_neg.pow m).continuousOn).mul
        (continuousOn_scaledWright_fst hα₁ β s))).aestronglyMeasurable measurableSet_Ioi
  have hterm_summable : ∀ (k : ℕ) {u : ℝ}, 0 < u → Summable (fun i : ℕ ↦ term k i u) :=
    fun k u hu ↦ by
    refine Summable.of_norm_bounded ((summable_norm_multichoose_scaledWright_series (α := α)
      (inv_pos.mpr hu) β s k).mul_left ((k.factorial : ℝ) * u ^ (-β - (k : ℝ)))) fun i ↦ ?_
    have hk_abs : |(-1 : ℝ) ^ k * (k.factorial : ℝ) * Ring.multichoose (β - α * (i : ℝ)) k| =
        (k.factorial : ℝ) * |Ring.multichoose (β - α * (i : ℝ)) k| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    have hu_abs : |u ^ (-β - (k : ℝ)) * (u⁻¹) ^ (-α * (i : ℝ))| =
        u ^ (-β - (k : ℝ)) * (u⁻¹) ^ (-α * (i : ℝ)) :=
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos (inv_pos.mpr hu) _))
    dsimp only [term]
    rw [show u ^ (α * (i : ℝ) - β - (k : ℝ)) =
        u ^ (-β - (k : ℝ)) * (u⁻¹) ^ (-α * (i : ℝ)) by
        rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hu,
          Real.rpow_def_of_pos (inv_pos.mpr hu), Real.log_inv, ← Real.exp_add]; congr 1; ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hk_abs, hu_abs,
      abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hu) _)]
    exact le_of_eq (by ring)
  intro k; induction k with
  | zero =>
    intro u hu
    have hJ0 : J 0 u = u ^ (-β) * Real.exp (-s * u ^ α) := by
      simpa [J] using integral_exp_neg_mul_scaledWright hα₀ hα₁ hβ hs.le (Or.inr hs) hu
    change J 0 u = S 0 u
    rw [hJ0, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]; dsimp only [S]
    refine tsum_congr fun i ↦ ?_; dsimp only [term]
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, Ring.multichoose_zero_right,
      Nat.cast_zero, sub_zero, mul_one, mul_one, mul_pow, ← Real.rpow_natCast (u ^ α),
      ← Real.rpow_mul hu.le, show α * (i : ℝ) - β = α * (i : ℝ) + -β by ring, Real.rpow_add hu]
    ring
  | succ k ih =>
    intro u₀ hu₀
    set V := Ioo (u₀ / 2) (2 * u₀); have hu₀_mem : u₀ ∈ V := ⟨half_lt_self hu₀, by linarith⟩
    have hJ_deriv : HasDerivAt (J k) (J (k + 1) u₀) u₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
        (F := fun u t ↦ Real.exp (-u * t) * ((-t) ^ k * scaledWright α β t s))
        (F' := fun u t ↦ Real.exp (-u * t) * ((-t) ^ (k + 1) * scaledWright α β t s))
        (bound := fun t ↦ Real.exp (-(u₀ / 2) * t) * t ^ (k + 1) * scaledWright α β t s)
        (isOpen_Ioo.mem_nhds hu₀_mem) (Eventually.of_forall (hF_meas k)) ?_
        (hF_meas (k + 1) u₀) ?_
        (integrableOn_exp_neg_mul_pow_scaledWright hα₀ hα₁ hβ (half_pos hu₀) hs.le (k + 1)) ?_).2
      · refine (integrableOn_exp_neg_mul_pow_scaledWright hα₀ hα₁ hβ hu₀ hs.le k).mono'
          (hF_meas k u₀) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_neg,
          Real.norm_of_nonneg ht_pos.le,
          Real.norm_of_nonneg (scaledWright_nonneg hα₀ hα₁ hβ ht_pos hs.le), mul_assoc]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
        have ht_pos : 0 < t := mem_Ioi.mp ht
        have hnn := scaledWright_nonneg hα₀ hα₁ hβ ht_pos hs.le
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_neg,
          Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hnn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hu.1])) (by positivity))
          hnn
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * t)) (Real.exp (-u * t) * (-t)) u :=
          (((hasDerivAt_neg u).mul_const t).exp).congr_deriv (by simp [neg_mul])
        simpa [pow_succ', mul_assoc, mul_left_comm] using
          (hexp.mul_const ((-t) ^ k * scaledWright α β t s))
    have hS_deriv : HasDerivAt (S k) (S (k + 1) u₀) u₀ := by
      let M_u : ℝ := ((k + 1).factorial : ℝ) * (|β| + |α| + 1) ^ (k + 1) *
        (u₀ / 2) ^ (-β - ((k + 1 : ℕ) : ℝ))
      let R_u : ℝ := (2 * u₀) ^ α * (2 ^ (k + 1) : ℝ) * |s|
      refine hasDerivAt_tsum_of_isPreconnected
        (u := fun i : ℕ ↦ M_u * (R_u ^ i / (i.factorial : ℝ)))
        (g := term k) (g' := term (k + 1)) (t := V) (y₀ := u₀)
        ((Real.summable_pow_div_factorial R_u).mul_left M_u)
        isOpen_Ioo (convex_Ioo _ _).isPreconnected ?_ ?_ hu₀_mem (hterm_summable k hu₀) hu₀_mem
      · intro i u hu
        have hu_pos : 0 < u := lt_trans (half_pos hu₀) hu.1
        have hderiv := ((hasDerivAt_id u).rpow_const
          (p := α * (i : ℝ) - β - (k : ℝ)) (Or.inl hu_pos.ne')).const_mul
          (((-s) ^ i / (i.factorial : ℝ)) *
            ((-1) ^ k * (k.factorial : ℝ) * Ring.multichoose (β - α * (i : ℝ)) k))
        dsimp only [id, term] at hderiv ⊢; refine hderiv.congr_deriv ?_
        have hcoef : (-1 : ℝ) ^ k * (k.factorial : ℝ) * Ring.multichoose (β - α * (i : ℝ)) k *
              (α * (i : ℝ) - β - (k : ℝ)) = (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
              Ring.multichoose (β - α * (i : ℝ)) (k + 1) := by
          rw [show (-1 : ℝ) ^ k * (k.factorial : ℝ) * Ring.multichoose (β - α * (i : ℝ)) k *
              (α * (i : ℝ) - β - (k : ℝ)) = (-1 : ℝ) ^ (k + 1) * ((k.factorial : ℝ) *
              Ring.multichoose (β - α * (i : ℝ)) k * (β - α * (i : ℝ) + (k : ℝ))) by
              rw [pow_succ]; ring, ← factorial_succ_mul_multichoose, mul_assoc]
        rw [one_mul, show α * (i : ℝ) - β - (k : ℝ) - 1 =
          α * (i : ℝ) - β - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        linear_combination ((-s) ^ i / (i.factorial : ℝ)) *
          u ^ (α * (i : ℝ) - β - ((k + 1 : ℕ) : ℝ)) * hcoef
      · intro i u hu
        have hu_pos : 0 < u := lt_trans (half_pos hu₀) hu.1; dsimp only [term]
        have hupow : u ^ (α * (i : ℝ) - β - ((k + 1 : ℕ) : ℝ)) ≤
            ((2 * u₀) ^ α) ^ i * (u₀ / 2) ^ (-β - ((k + 1 : ℕ) : ℝ)) := by
          rw [show α * (i : ℝ) - β - ((k + 1 : ℕ) : ℝ) =
              α * (i : ℝ) + (-β - ((k + 1 : ℕ) : ℝ)) by ring,
            Real.rpow_add hu_pos, Real.rpow_mul hu_pos.le, Real.rpow_natCast]
          exact mul_le_mul
            (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hu_pos.le hu.2.le hα₀.le) i)
            (Real.rpow_le_rpow_of_nonpos (half_pos hu₀) hu.1.le
              (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
            (by positivity) (by positivity)
        have h1 : |(-s) ^ i / (i.factorial : ℝ)| = |s| ^ i / (i.factorial : ℝ) := by
          rw [abs_div, abs_pow, abs_neg, Nat.abs_cast]
        have h2 : |(-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
            Ring.multichoose (β - α * (i : ℝ)) (k + 1)| =
            ((k + 1).factorial : ℝ) * |Ring.multichoose (β - α * (i : ℝ)) (k + 1)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, h1, h2,
          abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
        have h12 : (|s| ^ i / (i.factorial : ℝ)) *
            (((k + 1).factorial : ℝ) * |Ring.multichoose (β - α * (i : ℝ)) (k + 1)|) ≤
            (|s| ^ i / (i.factorial : ℝ)) * (((k + 1).factorial : ℝ) *
              ((|β| + |α| + 1) ^ (k + 1) * (2 ^ (k + 1) : ℝ) ^ i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_multichoose_sub_mul_le α β (k + 1) i) (by positivity)) (by positivity)
        exact (mul_le_mul h12 hupow (by positivity) (by positivity)).trans_eq
          (by dsimp only [M_u, R_u]; rw [mul_pow, mul_pow]; ring)
    exact (hJ_deriv.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hu₀_mem)
      (fun u hu ↦ (ih (lt_trans (half_pos hu₀) hu.1)).symm))).unique hS_deriv

/-- **Differentiated Gamma-Laplace multichoose series of `Real.scaledWright` in `t`**: for
$0 < \alpha < 1$, $\beta \ge 0$, $h > 0$, $n \ge 1$, and $s > 0$,
$$\int_0^\infty \mathrm{e}^{-t / h} t^{n - 1} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)\,\mathrm{d}t
= h^{n + \beta - 1} \Gamma(n) \sum_{i=0}^\infty h^{-\alpha i}
\left(\!\!\binom{\beta - \alpha i}{n - 1}\!\!\right) \frac{(-s)^i}{i!}.$$ -/
theorem integral_exp_div_mul_pow_scaledWright {α β h s : ℝ} {n : ℕ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 ≤ β) (hh : 0 < h) (hn : 1 ≤ n) (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t / h) * t ^ (n - 1) * scaledWright α β t s) =
      h ^ ((n : ℝ) + β - 1) * Real.Gamma (n : ℝ) *
        ∑' i : ℕ, h ^ (-α * (i : ℝ)) * Ring.multichoose (β - α * (i : ℝ)) (n - 1) *
          ((-s) ^ i / (i.factorial : ℝ)) := by
  set k := n - 1; have hnk : n = k + 1 := (Nat.sub_add_cancel hn).symm
  have hbase := congrArg (((-1 : ℝ) ^ k) * ·)
    (integral_exp_neg_mul_neg_pow_scaledWright hα₀ hα₁ hβ hs k (inv_pos.mpr hh))
  have hlhs : (-1 : ℝ) ^ k *
      (∫ t in Ioi (0 : ℝ), Real.exp (-h⁻¹ * t) * ((-t) ^ k * scaledWright α β t s)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t / h) * t ^ k * scaledWright α β t s := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hneg : (-1 : ℝ) ^ k * (-t) ^ k = t ^ k := by rw [← mul_pow, neg_one_mul, neg_neg]
    rw [show -h⁻¹ * t = -t / h by ring]
    linear_combination Real.exp (-t / h) * scaledWright α β t s * hneg
  rw [← hlhs, hbase, show Real.Gamma (n : ℝ) = (k.factorial : ℝ) by
      rw [hnk, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial],
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hhpow : (h⁻¹) ^ (α * (i : ℝ) - β - (k : ℝ)) =
      h ^ ((n : ℝ) + β - 1) * h ^ (-α * (i : ℝ)) := by
    rw [Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    congr 1; rw [hnk]; push_cast; ring
  rw [hhpow]
  linear_combination ((k.factorial : ℝ) * h ^ ((n : ℝ) + β - 1) * h ^ (-α * (i : ℝ)) *
    Ring.multichoose (β - α * (i : ℝ)) k * ((-s) ^ i / (i.factorial : ℝ))) * hsign

/-! ### Complex and Real Fractional Moments / Mellin Transform in `s` -/

private lemma continuousOn_ofReal_cpow (w : ℂ) :
    ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ w) (Ioi 0) := fun s hs ↦
  ((differentiableAt_id.cpow_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hs)))).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- Integrability of $s \mapsto s^w W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on $(0, \infty)$
for $0 < \alpha < 1$, $\beta \in \mathbb{R}$, $t > 0$, and $\mathrm{Re}(w) > -1$. -/
theorem integrableOn_cpow_mul_scaledWright {α β t : ℝ} {w : ℂ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hw : -1 < w.re) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ w * (scaledWright α β t s : ℂ)) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_abs_scaledWright_le_exp_neg_mul hα₀ hα₁ β ht zero_lt_one
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ w.re * Real.exp (-1 * s)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hw zero_lt_one zero_lt_one
  refine (hint.const_mul C).mono'
    (((continuousOn_ofReal_cpow w).mul (Complex.continuous_ofReal.comp
      (contDiff_scaledWright_snd hα₁ β t).continuous).continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := mem_Ioi.mp hs
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hC s hs_pos.le) (by positivity)).trans_eq (by ring)

/-- **Complex fractional moment / Mellin transform of `Real.scaledWright` in `s`**: for
$0 < \alpha < 1$, $\beta \in \mathbb{R}$, $t > 0$, and $\mathrm{Re}(w) > -1$,
$$\int_0^\infty s^w W^{\mathrm{sc}}_{\alpha, \beta}(t, s)\,\mathrm{d}s =
\frac{\Gamma(w + 1)}{\Gamma(\alpha w + \alpha + \beta)}\,t^{\alpha w + \alpha + \beta - 1}.$$ -/
theorem integral_cpow_mul_scaledWright {α β t : ℝ} {w : ℂ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hw : -1 < w.re) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ w * (scaledWright α β t s : ℂ)) =
      Complex.Gamma (w + 1) / Complex.Gamma ((α : ℂ) * w + (α : ℂ) + (β : ℂ)) *
        (t : ℂ) ^ ((α : ℂ) * w + (α : ℂ) + (β : ℂ) - 1) := by
  obtain ⟨hθ₁, hθ₂, hαθ_lt, hc₀⟩ := hankelAngle_props hα₀ hα₁
  set θ := π / (1 + α); set c₀ := Real.cos (α * θ)
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hc₁ : 0 < -(t * Real.cos θ) := by
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos]); nlinarith
  set μ' : ℂ := (α : ℂ) * w + (α : ℂ) + (β : ℂ)
  let A : ℂ → ℂ := fun ζ ↦ Complex.exp ((1 - (β : ℂ)) * ζ + (t : ℂ) * Complex.exp ζ)
  let q : ℂ → ℂ := fun ζ ↦ Complex.exp ((α : ℂ) * ζ)
  let B : ℂ → ℂ := fun ζ ↦ Complex.exp ((1 - μ') * ζ + (t : ℂ) * Complex.exp ζ)
  let seg : ℂ → ℝ → ℂ := fun ζ s ↦ (s : ℂ) ^ w * (A ζ * Complex.exp (-(s : ℂ) * q ζ))
  have hAq : ∀ s r φ : ℝ, A ((r : ℂ) + (φ : ℂ) * Complex.I) *
      Complex.exp (-(s : ℂ) * q ((r : ℂ) + (φ : ℂ) * Complex.I)) =
      scaledWrightLogPolarIntegrand α β t s ((r : ℂ) + (φ : ℂ) * Complex.I) := fun s r φ ↦ by
    dsimp only [A, q, scaledWrightLogPolarIntegrand]; rw [← Complex.exp_add]; congr 1; ring
  have hsw : ∀ s : ℝ, (scaledWright α β t s : ℂ) = (2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral 0 θ (fun ζ ↦ A ζ * Complex.exp (-(s : ℂ) * q ζ)) :=
    fun s ↦ by
    rw [ofReal_scaledWright_eq_hankelContourIntegral hα₁ ht zero_lt_one hθ₁ hθ₂,
      Complex.hankelContourIntegral_eq_hankelLogPolarIntegral zero_lt_one hθ₀, Real.log_one]
    refine congrArg _ (Complex.hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ fun ζ hζ ↦ ?_)
    rw [exp_mul_scaledWrightHankel_eq α β t s hζ]; dsimp only [scaledWrightLogPolarIntegrand, A, q]
    rw [← Complex.exp_add]; congr 1; ring
  have hinner : ∀ ζ : ℂ, |ζ.im| ≤ θ →
      (∫ s in Ioi (0 : ℝ), seg ζ s) = Complex.Gamma (w + 1) * B ζ := fun ζ hζ ↦ by
    have hαζ_im : |((α : ℂ) * ζ).im| ≤ α * θ := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [abs_mul, abs_of_pos hα₀]; exact mul_le_mul_of_nonneg_left hζ hα₀.le
    have hq_re : 0 < (q ζ).re := by
      dsimp only [q]
      rw [← Complex.re_add_im ((α : ℂ) * ζ), Complex.exp_add, ← Complex.ofReal_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp hαζ_im).1], lt_of_le_of_lt (abs_le.mp hαζ_im).2 hαθ_lt⟩)
    rw [show (∫ s in Ioi (0 : ℝ), seg ζ s) =
          A ζ * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ w * Complex.exp (-(s : ℂ) * q ζ) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [seg]; ring,
      Complex.integral_cpow_mul_exp_neg_mul hw hq_re]
    dsimp only [A, B, q, μ']
    have hαζ_lt : |((α : ℂ) * ζ).im| < π := hαζ_im.trans_lt (by linarith [Real.pi_pos])
    rw [TauCeti.exp_cpow (abs_lt.mp hαζ_lt).1 (abs_lt.mp hαζ_lt).2.le,
      ← mul_assoc, mul_comm (A ζ), mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hs_int : IntegrableOn (fun s : ℝ ↦ s ^ w.re * Real.exp (-c₀ * s)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hw zero_lt_one hc₀
  have hu_int := Real.integrableOn_exp_mul_sub_mul_exp (a := 0) hc₁
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 - β)))
  have hK_cont_gen : ∀ {X : Set ℝ} (g : ℝ → ℂ), Continuous g →
      ContinuousOn (fun p : ℝ × ℝ ↦ seg (g p.2) p.1) (Ioi 0 ×ˢ X) := fun g hg ↦
    ((continuousOn_ofReal_cpow w).comp continuousOn_fst fun p hp ↦ (mem_prod.mp hp).1).mul
      (Continuous.continuousOn (by dsimp only [A, q]; fun_prop))
  have hray_fub : ∀ σ : ℝ, |σ| = θ →
      IntegrableOn (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ), seg ((u : ℂ) + (σ : ℂ) * Complex.I) s)
          (Ioi 0) ∧
        (∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), seg ((u : ℂ) + (σ : ℂ) * Complex.I) s) =
          Complex.Gamma (w + 1) * ∫ u in Ioi (0 : ℝ), B ((u : ℂ) + (σ : ℂ) * Complex.I) := by
    intro σ hσ
    let K : ℝ × ℝ → ℂ := fun p ↦ seg ((p.2 : ℂ) + (σ : ℂ) * Complex.I) p.1
    have hK_cont : ContinuousOn K (Ioi 0 ×ˢ Ioi 0) :=
      hK_cont_gen (fun u : ℝ ↦ (u : ℂ) + (σ : ℂ) * Complex.I) (by fun_prop)
    have hprod : ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hK_int : Integrable K ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [hprod]
      refine (hprod ▸ hs_int.mul_prod hu_int).mono'
        (hK_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      obtain ⟨hs_pos, hu_pos⟩ := hp
      dsimp only [K, seg]; rw [hAq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos]
      have hray := norm_scaledWrightLogPolarIntegrand_ray_le (β := β) (t := t) (M := c₀)
        (a := 0) hα₀ hα₁ hs_pos.le (by dsimp only [c₀, θ]; rw [mul_zero, Real.exp_zero, one_mul])
        hu_pos.le hσ
      rw [mul_zero, Real.exp_zero, mul_one] at hray
      exact (mul_le_mul_of_nonneg_left hray (Real.rpow_nonneg hs_pos.le _)).trans_eq (by ring)
    refine ⟨hK_int.integral_prod_left, ?_⟩
    rw [integral_integral_swap hK_int, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hinner _ (by simp [hσ])
  have harc_fub :
      IntegrableOn (fun s : ℝ ↦ ∫ φ in -θ..θ, seg ((φ : ℂ) * Complex.I) s) (Ioi 0) ∧
        (∫ s in Ioi (0 : ℝ), ∫ φ in -θ..θ, seg ((φ : ℂ) * Complex.I) s) =
          Complex.Gamma (w + 1) * ∫ φ in -θ..θ, B ((φ : ℂ) * Complex.I) := by
    let K : ℝ × ℝ → ℂ := fun p ↦ seg ((p.2 : ℂ) * Complex.I) p.1
    have hK_cont : ContinuousOn K (Ioi 0 ×ˢ Ioc (-θ) θ) :=
      hK_cont_gen (fun φ : ℝ ↦ (φ : ℂ) * Complex.I) (by fun_prop)
    have harc_const : IntegrableOn (fun _ : ℝ ↦ Real.exp t) (Ioc (-θ) θ) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Ioc_subset_Icc_self
    have hprod : ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (-θ) θ))) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioc (-θ) θ) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hK_int : Integrable K ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (-θ) θ))) := by
      rw [hprod]
      refine (hprod ▸ hs_int.mul_prod harc_const).mono'
        (hK_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      obtain ⟨hs_pos, hφ⟩ := hp
      have h1 := hAq p.1 0 p.2; rw [Complex.ofReal_zero, zero_add] at h1
      dsimp only [K, seg]
      rw [h1, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos,
        show (p.2 : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I by simp,
        norm_scaledWrightLogPolarIntegrand]
      simp only [mul_zero, Real.exp_zero, mul_one, zero_add]
      have hcos_ge := cos_mul_ge_of_abs_le hα₀ hαθ_lt (abs_le.mpr ⟨hφ.1.le, hφ.2⟩)
      have hcos_le : t * Real.cos p.2 ≤ t := mul_le_of_le_one_right ht.le (Real.cos_le_one _)
      have hexp_le : t * Real.cos p.2 - p.1 * Real.cos (α * p.2) ≤ -c₀ * p.1 + t := by
        have hc0p : c₀ * p.1 ≤ p.1 * Real.cos (α * p.2) := by
          dsimp only [c₀]; rw [mul_comm p.1]; exact mul_le_mul_of_nonneg_right hcos_ge hs_pos.le
        linarith
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
        (Real.rpow_nonneg hs_pos.le w.re)).trans_eq (by rw [Real.exp_add, ← mul_assoc])
    simp_rw [intervalIntegral.integral_of_le (by linarith : -θ ≤ θ)]
    refine ⟨hK_int.integral_prod_left, ?_⟩
    rw [integral_integral_swap hK_int, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦
      hinner _ (by simpa using abs_le.mpr ⟨hφ.1.le, hφ.2⟩)
  let f_up : ℝ → ℂ := fun s ↦ ∫ u in Ioi (0 : ℝ), seg ((u : ℂ) + (θ : ℂ) * Complex.I) s
  let f_lo : ℝ → ℂ := fun s ↦ ∫ u in Ioi (0 : ℝ), seg ((u : ℂ) - (θ : ℂ) * Complex.I) s
  let f_arc : ℝ → ℂ := fun s ↦ ∫ φ in -θ..θ, seg ((φ : ℂ) * Complex.I) s
  obtain ⟨hi_up, heq_up⟩ := hray_fub θ (abs_of_nonneg hθ₀)
  obtain ⟨hi_lo0, heq_lo0⟩ := hray_fub (-θ) (by rw [abs_neg, abs_of_nonneg hθ₀])
  obtain ⟨hi_arc, heq_arc⟩ := harc_fub
  change IntegrableOn f_up (Ioi 0) at hi_up; change IntegrableOn f_arc (Ioi 0) at hi_arc
  change (∫ s in Ioi (0 : ℝ), f_up s) = _ at heq_up
  change (∫ s in Ioi (0 : ℝ), f_arc s) = _ at heq_arc
  have hi_lo : IntegrableOn f_lo (Ioi 0) := by simpa [f_lo, sub_eq_add_neg] using hi_lo0
  have heq_lo : (∫ s in Ioi (0 : ℝ), f_lo s) =
      Complex.Gamma (w + 1) * ∫ u in Ioi (0 : ℝ), B ((u : ℂ) - (θ : ℂ) * Complex.I) := by
    simpa [f_lo, sub_eq_add_neg] using heq_lo0
  have hlhs_eq : (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ w * (scaledWright α β t s : ℂ)) =
      Complex.Gamma (w + 1) * ((2 * (π : ℂ) * Complex.I)⁻¹ *
        Complex.hankelLogPolarIntegral 0 θ B) := by
    have hcongr : (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ w * (scaledWright α β t s : ℂ)) =
        (2 * (π : ℂ) * Complex.I)⁻¹ *
          ∫ s in Ioi (0 : ℝ), (f_up s - f_lo s) + Complex.I * f_arc s := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [hsw s, Complex.hankelLogPolarIntegral_def, Complex.ofReal_zero]; simp only [zero_add]
      rw [← mul_assoc ((s : ℂ) ^ w), mul_comm ((s : ℂ) ^ w),
        mul_assoc ((2 * (π : ℂ) * Complex.I)⁻¹), mul_add, mul_sub, ← integral_const_mul,
        ← integral_const_mul, mul_left_comm ((s : ℂ) ^ w) Complex.I,
        ← intervalIntegral.integral_const_mul]
    have hi_sub : IntegrableOn (fun s ↦ f_up s - f_lo s) (Ioi 0) := hi_up.sub hi_lo
    have hi_Iarc : IntegrableOn (fun s ↦ Complex.I * f_arc s) (Ioi 0) := hi_arc.const_mul Complex.I
    rw [hcongr, integral_add hi_sub hi_Iarc, integral_sub hi_up hi_lo, integral_const_mul,
      heq_up, heq_lo, heq_arc, Complex.hankelLogPolarIntegral_def, Complex.ofReal_zero]
    simp only [zero_add]; ring
  let G : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp z + (1 - μ') * z)
  have hshift := hankelLogPolarIntegral_add_ofReal 0 (Real.log t) θ
    (fun z ↦ (t : ℂ) ^ (μ' - 1) * G z)
  rw [zero_add, ← const_mul_hankelLogPolarIntegral] at hshift
  have hB_congr : Complex.hankelLogPolarIntegral 0 θ B =
      Complex.hankelLogPolarIntegral 0 θ
        (fun ζ ↦ (t : ℂ) ^ (μ' - 1) * G (ζ + (Real.log t : ℂ))) := by
    refine Complex.hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ fun ζ _ ↦ ?_
    dsimp only [B, G]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hexp1 : Complex.exp (ζ + (Real.log t : ℂ)) = (t : ℂ) * Complex.exp ζ := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht, mul_comm]
    rw [hexp1, Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht.le, ← Complex.exp_add]
    congr 1; ring
  rw [hlhs_eq, hB_congr, ← hshift, ← mul_assoc ((2 * (π : ℂ) * Complex.I)⁻¹),
    mul_comm (2 * (π : ℂ) * Complex.I)⁻¹ ((t : ℂ) ^ (μ' - 1)), mul_assoc ((t : ℂ) ^ (μ' - 1)),
    ← Complex.inv_Gamma_eq_hankelLogPolarIntegral (Real.log t) hθ₁ hθ₂ μ']
  dsimp only [μ']; rw [div_eq_mul_inv]; ring

/-- Integrability of $s \mapsto s^\gamma W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on $(0, \infty)$
for $0 < \alpha < 1$, $\beta \in \mathbb{R}$, $t > 0$, and $\gamma > -1$. -/
theorem integrableOn_rpow_mul_scaledWright {α β t γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hγ : -1 < γ) :
    IntegrableOn (fun s : ℝ ↦ s ^ γ * scaledWright α β t s) (Ioi 0) := by
  refine ((integrableOn_cpow_mul_scaledWright (β := β) (w := (γ : ℂ)) hα₀ hα₁ ht
    (by simpa using hγ)).re).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [RCLike.re_eq_complex_re, ← Complex.ofReal_cpow (mem_Ioi.mp hs).le, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- **Real fractional moment / Mellin transform of `Real.scaledWright` in `s`**: for
$0 < \alpha < 1$, $\beta \in \mathbb{R}$, $t > 0$, and $\gamma > -1$,
$$\int_0^\infty s^\gamma W^{\mathrm{sc}}_{\alpha, \beta}(t, s)\,\mathrm{d}s =
\frac{\Gamma(\gamma + 1)}{\Gamma(\alpha\gamma + \alpha + \beta)}\,
t^{\alpha\gamma + \alpha + \beta - 1}.$$ -/
theorem integral_rpow_mul_scaledWright {α β t γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hγ : -1 < γ) :
    (∫ s in Ioi (0 : ℝ), s ^ γ * scaledWright α β t s) =
      Real.Gamma (γ + 1) / Real.Gamma (α * γ + α + β) * t ^ (α * γ + α + β - 1) := by
  apply Complex.ofReal_injective
  have hlhs : ((∫ s in Ioi (0 : ℝ), s ^ γ * scaledWright α β t s : ℝ) : ℂ) =
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (γ : ℂ) * (scaledWright α β t s : ℂ) := by
    have h0 := (_root_.integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun s : ℝ ↦ s ^ γ * scaledWright α β t s)).symm
    simp only [RCLike.ofReal_eq_complex_ofReal] at h0; rw [h0]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (mem_Ioi.mp hs).le]
  rw [hlhs, integral_cpow_mul_scaledWright hα₀ hα₁ ht (by simpa using hγ),
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow ht.le]
  push_cast; rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]; push_cast; rfl

/-- Integrability of $s \mapsto s^\gamma W^{\mathrm{sc}}_{\alpha, 1 - \alpha}(t, s)$ on
$(0, \infty)$ for $0 < \alpha < 1$, $t > 0$, and $\gamma > -1$. -/
theorem integrableOn_rpow_mul_scaledWright_one_sub {α t γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hγ : -1 < γ) :
    IntegrableOn (fun s : ℝ ↦ s ^ γ * scaledWright α (1 - α) t s) (Ioi 0) :=
  integrableOn_rpow_mul_scaledWright hα₀ hα₁ ht hγ

/-- Fractional moment of the inverse-stable subordination kernel
$W^{\mathrm{sc}}_{\alpha, 1 - \alpha}(t, s)$ for $0 < \alpha < 1$, $t > 0$, and $\gamma > -1$:
$$\int_0^\infty s^\gamma W^{\mathrm{sc}}_{\alpha, 1 - \alpha}(t, s)\,\mathrm{d}s =
\frac{\Gamma(\gamma + 1)}{\Gamma(\alpha\gamma + 1)}\,t^{\alpha\gamma}.$$ -/
theorem integral_rpow_mul_scaledWright_one_sub {α t γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hγ : -1 < γ) :
    (∫ s in Ioi (0 : ℝ), s ^ γ * scaledWright α (1 - α) t s) =
      Real.Gamma (γ + 1) / Real.Gamma (α * γ + 1) * t ^ (α * γ) := by
  rw [integral_rpow_mul_scaledWright hα₀ hα₁ ht hγ]; congr 2 <;> ring_nf

/-- Probability-density normalization $\int_0^\infty W^{\mathrm{sc}}_{\alpha, 1 - \alpha}(t, s)\,
\mathrm{d}s = 1$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem integral_scaledWright_one_sub {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ), scaledWright α (1 - α) t s) = 1 := by
  simpa using integral_rpow_mul_scaledWright_one_sub hα₀ hα₁ ht (γ := 0) neg_one_lt_zero

/-- First moment $\int_0^\infty s W^{\mathrm{sc}}_{\alpha, 1 - \alpha}(t, s)\,\mathrm{d}s =
t^\alpha / \Gamma(\alpha + 1)$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem integral_mul_scaledWright_one_sub {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ), s * scaledWright α (1 - α) t s) = t ^ α / Real.Gamma (α + 1) := by
  simpa [show (1 + 1 : ℝ) = ((1 + 1 : ℕ) : ℝ) by norm_num, Real.Gamma_nat_eq_factorial,
    div_eq_inv_mul, mul_comm] using
    integral_rpow_mul_scaledWright_one_sub hα₀ hα₁ ht (γ := 1) (by norm_num)

/-- Sharpness of $-1 < \gamma$ in `integrableOn_rpow_mul_scaledWright`: when $\alpha < 1$,
$\beta > 0$, and $t > 0$, $s \mapsto s^{-1} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ is not
integrable on $(0, \infty)$. -/
theorem not_integrableOn_rpow_neg_one_mul_scaledWright {α β t : ℝ} (hα₁ : α < 1) (hβ : 0 < β)
    (ht : 0 < t) :
    ¬ IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ) * scaledWright α β t s) (Ioi 0) := by
  intro hint; set c₀ := scaledWright α β t 0
  have hc₀_pos : 0 < c₀ := by
    rw [show c₀ = scaledWright α β t 0 from rfl, scaledWright_zero_right]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (inv_pos.mpr (Real.Gamma_pos_of_pos hβ))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.mp
    ((contDiff_scaledWright_snd hα₁ β t).continuous.continuousAt (x := 0))).1
    (c₀ / 2) (half_lt_self hc₀_pos))
  have hinv_int : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioo 0 δ) := by
    refine ((hint.mono_set Ioo_subset_Ioi_self).const_mul (c₀ / 2)⁻¹).mono'
      ((continuousOn_inv₀.mono fun _ hs ↦ (mem_Ioo.mp hs).1.ne').aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_pos : 0 < s := (mem_Ioo.mp hs).1
    have hge : c₀ / 2 ≤ scaledWright α β t s :=
      le_of_lt (hball (y := s) (by rw [Real.dist_0_eq_abs, abs_of_pos hs_pos]; exact hs.2))
    have hc_pos : 0 < (c₀ / 2)⁻¹ := inv_pos.mpr (half_pos hc₀_pos)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), Real.rpow_neg_one]
    exact (le_of_eq (by field_simp [(half_pos hc₀_pos).ne'])).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hs_pos.le))
        hc_pos.le)
  have hiv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hiv
  exact hiv.elim (fun h ↦ by linarith) fun h ↦ h (by rw [uIcc_of_le hδ.le]; exact ⟨le_rfl, hδ.le⟩)

/-! ### Complex and Real Laplace Transforms in `s` -/

/-- Integrability of $s \mapsto \mathrm{e}^{\lambda s} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on
$(0, \infty)$ for $0 < \alpha < 1$, $\beta \in \mathbb{R}$, $t > 0$, and every
$\lambda \in \mathbb{C}$. -/
theorem integrableOn_cexp_mul_scaledWright {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (β : ℝ) (ht : 0 < t) (lam : ℂ) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * (scaledWright α β t s : ℂ))
      (Ioi 0) := by
  obtain ⟨C, _, hC⟩ :=
    exists_abs_scaledWright_le_exp_neg_mul hα₀ hα₁ β ht (by positivity : 0 < |lam.re| + 1)
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (0 : ℝ) * Real.exp (-1 * s)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) neg_one_lt_zero zero_lt_one
        zero_lt_one
  refine (hint.const_mul C).mono' (Continuous.aestronglyMeasurable
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (contDiff_scaledWright_snd hα₁ β t).continuous))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := mem_Ioi.mp hs
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Real.rpow_zero, one_mul]
  refine (mul_le_mul_of_nonneg_left (hC s hs_pos.le) (by positivity)).trans ?_
  rw [← mul_left_comm C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hre : (lam * (s : ℂ)).re = lam.re * s := by simp [Complex.mul_re]
  rw [hre]; nlinarith [le_abs_self lam.re]

/-- **Complex Laplace transform of `Real.scaledWright` in `s`**: for $0 < \alpha < 1$,
$\beta \in \mathbb{R}$, $t > 0$, and all $\lambda \in \mathbb{C}$,
$$\int_0^\infty \mathrm{e}^{\lambda s} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)\,\mathrm{d}s
= t^{\alpha + \beta - 1} E_{\alpha, \alpha + \beta}\!\bigl(\lambda t^\alpha\bigr).$$ -/
theorem integral_cexp_mul_scaledWright {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (β : ℝ) (ht : 0 < t) (lam : ℂ) :
    (∫ s in Ioi (0 : ℝ), Complex.exp (lam * (s : ℂ)) * (scaledWright α β t s : ℂ)) =
      ((t ^ (α + β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (lam * ((t ^ α : ℝ) : ℂ)) := by
  let term : ℕ → ℝ → ℂ := fun k s ↦
    (lam ^ k / (k.factorial : ℂ)) * ((s : ℂ) ^ (k : ℂ) * (scaledWright α β t s : ℂ))
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      Complex.exp (lam * (s : ℂ)) * (scaledWright α β t s : ℂ) = ∑' k : ℕ, term k s := fun s _ ↦ by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by dsimp only [term]; rw [Complex.cpow_natCast, mul_pow]; ring
  set M := ‖lam‖ + 1; have hM : 0 < M := by positivity
  obtain ⟨C, _, hC⟩ := exists_abs_scaledWright_le_exp_neg_mul hα₀ hα₁ β ht hM
  have hre_gt : ∀ k : ℕ, -1 < (k : ℂ).re := fun k ↦ by
    simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hexch : HasSum (fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), term k s)
      (∫ s in Ioi (0 : ℝ), ∑' k : ℕ, term k s) := by
    have hgeom : Summable fun k : ℕ ↦ (C / M) * (‖lam‖ / M) ^ k :=
      (summable_geometric_of_lt_one (by positivity)
        ((div_lt_one hM).mpr (by dsimp only [M]; linarith))).mul_left (C / M)
    refine hasSum_integral_of_summable_integral_norm
      (fun k ↦ (integrableOn_cpow_mul_scaledWright hα₀ hα₁ ht (hre_gt k)).const_mul _)
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom)
    have hk_gt : -1 < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpt_bd : ∀ s ∈ Ioi (0 : ℝ), ‖term k s‖ ≤
        (C * (‖lam‖ ^ k / (k.factorial : ℝ))) * (s ^ (k : ℝ) * Real.exp (-M * s)) := fun s hs ↦ by
      have hs_pos : 0 < s := mem_Ioi.mp hs; dsimp only [term]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hs_pos, Complex.natCast_re, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC s hs_pos.le) (by positivity)) (by positivity)).trans_eq
        (by ring)
    have hint_k : IntegrableOn (fun s : ℝ ↦ ‖term k s‖) (Ioi 0) :=
      ((integrableOn_cpow_mul_scaledWright hα₀ hα₁ ht (hre_gt k)).const_mul _).norm
    have hint_M : IntegrableOn (fun s : ℝ ↦ s ^ (k : ℝ) * Real.exp (-M * s)) (Ioi 0) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hk_gt zero_lt_one hM
    refine (setIntegral_mono_on hint_k (hint_M.const_mul _) measurableSet_Ioi hpt_bd).trans ?_
    have hval_M : (∫ s in Ioi (0 : ℝ), s ^ (k : ℝ) * Real.exp (-M * s)) =
        M ^ (-((k : ℝ) + 1)) * Real.Gamma ((k : ℝ) + 1) := by
      simpa only [Real.rpow_one, div_one, mul_one] using
        integral_rpow_mul_exp_neg_mul_rpow (p := 1) zero_lt_one hk_gt hM
    rw [integral_const_mul, hval_M, Real.Gamma_nat_eq_factorial]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hMpow : M ^ (-((k : ℝ) + 1)) = M⁻¹ * (M⁻¹) ^ k := by
      rw [neg_add, Real.rpow_add hM, Real.rpow_neg_one, Real.rpow_neg hM.le,
        Real.rpow_natCast, inv_pow, mul_comm]
    exact le_of_eq (by rw [hMpow, div_pow, inv_pow]; field_simp [hfac, hM.ne'])
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hml := (Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα₀)
    ((α + β : ℝ) : ℂ) (lam * ((t ^ α : ℝ) : ℂ))).mul_left ((t ^ (α + β - 1) : ℝ) : ℂ)
  refine (hexch.congr_fun fun k ↦ ?_).unique hml; dsimp only [term]
  rw [integral_const_mul, integral_cpow_mul_scaledWright hα₀ hα₁ ht (hre_gt k),
    Complex.Gamma_nat_eq_factorial]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have ht_pow : (t : ℂ) ^ ((α : ℂ) * (k : ℂ) + (α : ℂ) + (β : ℂ) - 1) =
      ((t ^ (α + β - 1) : ℝ) : ℂ) * (((t ^ α : ℝ) : ℂ)) ^ k := by
    rw [show (α : ℂ) * (k : ℂ) + (α : ℂ) + (β : ℂ) - 1 =
        (((α + β - 1 + α * (k : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [ht_pow, mul_pow, show (α : ℂ) * (k : ℂ) + (α : ℂ) + (β : ℂ) =
    (α : ℂ) * (k : ℂ) + ((α + β : ℝ) : ℂ) by push_cast; ring]
  field_simp [hfac]

/-- Integrability of $s \mapsto \mathrm{e}^{\lambda s} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on
$(0, \infty)$ for $0 < \alpha < 1$, $\beta \in \mathbb{R}$, $t > 0$, and every
$\lambda \in \mathbb{R}$. -/
theorem integrableOn_exp_mul_scaledWright {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (β : ℝ) (ht : 0 < t) (lam : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * scaledWright α β t s) (Ioi 0) := by
  refine ((integrableOn_cexp_mul_scaledWright hα₀ hα₁ β ht (lam : ℂ)).re).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- **Real Laplace transform of `Real.scaledWright` in `s`**: for $0 < \alpha < 1$,
$\beta \in \mathbb{R}$, $t > 0$, and all $\lambda \in \mathbb{R}$,
$$\int_0^\infty \mathrm{e}^{\lambda s} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)\,\mathrm{d}s
= t^{\alpha + \beta - 1} E_{\alpha, \alpha + \beta}^{\mathbb{R}}\!\bigl(\lambda t^\alpha\bigr).$$ -/
theorem integral_exp_mul_scaledWright {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (β : ℝ) (ht : 0 < t) (lam : ℝ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (lam * s) * scaledWright α β t s) =
      t ^ (α + β - 1) * Real.mittagLeffler α (α + β) (lam * t ^ α) := by
  apply Complex.ofReal_injective
  have hlhs : ((∫ s in Ioi (0 : ℝ), Real.exp (lam * s) * scaledWright α β t s : ℝ) : ℂ) =
      ∫ s in Ioi (0 : ℝ), Complex.exp ((lam : ℂ) * (s : ℂ)) * (scaledWright α β t s : ℂ) := by
    have h0 := (_root_.integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun s : ℝ ↦ Real.exp (lam * s) * scaledWright α β t s)).symm
    simp only [RCLike.ofReal_eq_complex_ofReal] at h0; rw [h0]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [hlhs, integral_cexp_mul_scaledWright hα₀ hα₁ β ht (lam : ℂ),
    Complex.ofReal_mul, Complex.ofReal_mittagLeffler]; push_cast; rfl

end Real
