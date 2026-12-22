module

public import PaperLib.Analysis.SpecialFunctions.WrightFunction

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Two-Variable Scaled Wright Subordination Kernel

Develops the two-variable scaled Wright function (subordination and fractional diffusion kernel)
$$W^{\mathrm{sc}}_{\alpha, \beta}(t, s) = t^{\beta - 1} W_{-\alpha, \beta}(-s t^{-\alpha})$$
for $0 < \alpha < 1$ and $\beta, t, s \in \mathbb{R}$ under standard Lean axioms: scaling and
boundary evaluations, smoothness, Hankel contour representation, arbitrary-rate exponential decay
in $s \ge 0$, nonnegativity via Hausdorff--Bernstein--Widder and characteristic-function Fourier
inversion, and unilateral Laplace transform in $t$ (with differentiated Gamma-Laplace series,
Mellin fractional moments, and $s$-Laplace transforms in `ScaledWrightMoments`).

## Main declarations

- `Real.scaledWright`, `Real.scaledWright_def`, `Real.scaledWright_apply`,
  `Real.scaledWright_eq_rpow_mul_one`, `Real.scaledWright_zero_right`,
  `Real.scaledWright_zero_zero`, `Real.hasSum_scaledWright`, `Real.contDiff_scaledWright_snd`,
  `Real.continuousOn_scaledWright_fst`: definition, scaling, boundary values, series, regularity.
- `Real.ofReal_scaledWright_eq_hankelContourIntegral`,
  `Real.exists_abs_scaledWright_le_exp_neg_mul`: Hankel contour integral representation and
  arbitrary-rate exponential decay in $s \ge 0$ for $0 < \alpha < 1$ and $t > 0$.
- `Real.scaledWright_nonneg`, `Real.integrableOn_exp_neg_mul_scaledWright`,
  `Real.integral_exp_neg_mul_scaledWright`: nonnegativity and unilateral Laplace transform in $t$.

## References

* Luciano Abadias, Edgardo Alvarez, Stiven Díaz, *Subordination principle, Wright functions and
  large-time behaviour for the discrete in time fractional diffusion equation*, arXiv:2102.10105
  (2021) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Real

/-! ### Definition, Scaling, Boundary Evaluations, and Regularity -/

/-- Two-variable scaled Wright function
$W^{\mathrm{sc}}_{\alpha, \beta}(t, s) = t^{\beta - 1} W_{-\alpha, \beta}(-s t^{-\alpha})$. -/
noncomputable def scaledWright (α β t s : ℝ) : ℝ :=
  t ^ (β - 1) * wrightFn (-α) β (-s * t ^ (-α))

/-- Unapplied definition of `Real.scaledWright`. -/
theorem scaledWright_def (α β : ℝ) :
    scaledWright α β = fun t s ↦ t ^ (β - 1) * wrightFn (-α) β (-s * t ^ (-α)) := by
  ext t s; rw [scaledWright]

/-- Pointwise unfolding of `Real.scaledWright`. -/
@[simp, grind =]
theorem scaledWright_apply (α β t s : ℝ) :
    scaledWright α β t s = t ^ (β - 1) * wrightFn (-α) β (-s * t ^ (-α)) := by
  rw [scaledWright]

/-- Self-similar scaling law $W^{\mathrm{sc}}_{\alpha, \beta}(t, s) =
t^{\beta - 1} W^{\mathrm{sc}}_{\alpha, \beta}(1, s t^{-\alpha})$. -/
theorem scaledWright_eq_rpow_mul_one (α β t s : ℝ) :
    scaledWright α β t s = t ^ (β - 1) * scaledWright α β 1 (s * t ^ (-α)) := by
  simp [Real.one_rpow, neg_mul]

/-- Boundary evaluation
$W^{\mathrm{sc}}_{\alpha, \beta}(t, 0) = t^{\beta - 1} \Gamma(\beta)^{-1}$. -/
theorem scaledWright_zero_right (α β t : ℝ) :
    scaledWright α β t 0 = t ^ (β - 1) * (Real.Gamma β)⁻¹ := by simp

/-- Degenerate boundary evaluation $W^{\mathrm{sc}}_{\alpha, 0}(t, 0) = 0$. -/
theorem scaledWright_zero_zero (α t : ℝ) : scaledWright α 0 t 0 = 0 := by simp [Real.Gamma_zero]

/-- Series expansion of `Real.scaledWright` for $\alpha < 1$. -/
theorem hasSum_scaledWright {α : ℝ} (hα₁ : α < 1) (β t s : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ (β - 1) *
        ((-s * t ^ (-α)) ^ n / ((n.factorial : ℝ) * Real.Gamma (-α * n + β))))
      (scaledWright α β t s) :=
  (hasSum_wrightFn (by linarith : -1 < -α) β (-s * t ^ (-α))).mul_left (t ^ (β - 1))

/-- Smoothness of $s \mapsto W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on $\mathbb{R}$ when
$\alpha < 1$. -/
theorem contDiff_scaledWright_snd {α : ℝ} (hα₁ : α < 1) (β t : ℝ) :
    ContDiff ℝ ∞ (scaledWright α β t) :=
  contDiff_const.mul
    ((contDiff_wrightFn (by linarith : -1 < -α) β).comp (contDiff_id.neg.mul contDiff_const))

/-- Continuity of $t \mapsto W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on $(0, \infty)$ when
$\alpha < 1$. -/
theorem continuousOn_scaledWright_fst {α : ℝ} (hα₁ : α < 1) (β s : ℝ) :
    ContinuousOn (fun t : ℝ ↦ scaledWright α β t s) (Ioi 0) :=
  (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
    ((contDiff_wrightFn (by linarith : -1 < -α) β).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')))

/-! ### Hankel Contour Representation and Arbitrary-Rate Exponential Decay in `s` -/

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

/-- **Hankel contour representation of `Real.scaledWright`** on $t > 0$:
for $\alpha < 1$, $\beta, s \in \mathbb{R}$, $t > 0$, $\kappa > 0$, and $\pi / 2 < \theta < \pi$,
$$W^{\mathrm{sc}}_{\alpha, \beta}(t, s) = \frac{1}{2\pi\mathrm{i}} \int_{\Gamma_{\theta, \kappa}}
z^{-\beta} \exp\!\bigl(t z - s z^\alpha\bigr)\,\mathrm{d}z.$$ -/
theorem ofReal_scaledWright_eq_hankelContourIntegral {α β t s θ κ : ℝ} (hα₁ : α < 1)
    (ht : 0 < t) (hκ : 0 < κ) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) :
    (scaledWright α β t s : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
      PaperLib.Complex.hankelContourIntegral θ κ
        (fun z ↦ z ^ (-(β : ℂ)) * Complex.exp ((t : ℂ) * z - (s : ℂ) * z ^ (α : ℂ))) := by
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  have htκ : 0 < t * κ := mul_pos ht hκ
  rw [scaledWright_apply, Complex.ofReal_mul, Complex.ofReal_wrightFn]; push_cast
  rw [Complex.wrightFn_eq_hankelContourIntegral (by simp; linarith) htκ hθ₁ hθ₂,
    Complex.hankelContourIntegral_eq_hankelLogPolarIntegral htκ hθ₀,
    Complex.hankelContourIntegral_eq_hankelLogPolarIntegral hκ hθ₀,
    ← mul_assoc, mul_comm ((t ^ (β - 1) : ℝ) : ℂ) (2 * (π : ℂ) * Complex.I)⁻¹, mul_assoc]
  congr 1; set a := Real.log κ; set c := Real.log t
  change ((t ^ (β - 1) : ℝ) : ℂ) * Complex.hankelLogPolarIntegral (Real.log (t * κ)) θ _ =
    Complex.hankelLogPolarIntegral a θ _
  rw [show Real.log (t * κ) = a + c by rw [Real.log_mul ht.ne' hκ.ne', add_comm],
    const_mul_hankelLogPolarIntegral, hankelLogPolarIntegral_add_ofReal]
  refine Complex.hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ fun ζ hζ ↦ ?_
  have hζ' := abs_lt.mp hζ
  have hζc' := abs_lt.mp (by simpa using hζ : |(ζ + (c : ℂ)).im| < π)
  rw [neg_neg, TauCeti.exp_cpow hζc'.1 hζc'.2.le, TauCeti.exp_cpow hζc'.1 hζc'.2.le,
    TauCeti.exp_cpow hζ'.1 hζ'.2.le, TauCeti.exp_cpow hζ'.1 hζ'.2.le]
  have hexpc : Complex.exp (ζ + (c : ℂ)) = (t : ℂ) * Complex.exp ζ := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht, mul_comm]
  have ht1 : ((t ^ (β - 1) : ℝ) : ℂ) * Complex.exp ((1 - (β : ℂ)) * (c : ℂ)) = 1 := by
    rw [Real.rpow_def_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
    exact Complex.exp_eq_one_iff.mpr ⟨0, by dsimp only [c]; push_cast; ring⟩
  have ht2 : ((t ^ (-α) : ℝ) : ℂ) * Complex.exp ((α : ℂ) * (c : ℂ)) = 1 := by
    rw [Real.rpow_def_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
    exact Complex.exp_eq_one_iff.mpr ⟨0, by dsimp only [c]; push_cast; ring⟩
  have hinner : Complex.exp (ζ + (c : ℂ)) +
        (-(s : ℂ) * ((t ^ (-α) : ℝ) : ℂ)) * Complex.exp ((α : ℂ) * (ζ + (c : ℂ))) =
      (t : ℂ) * Complex.exp ζ - (s : ℂ) * Complex.exp ((α : ℂ) * ζ) := by
    rw [hexpc, mul_add (α : ℂ), Complex.exp_add]
    linear_combination -(s : ℂ) * Complex.exp ((α : ℂ) * ζ) * ht2
  have hpref : ((t ^ (β - 1) : ℝ) : ℂ) * Complex.exp (ζ + (c : ℂ)) *
        Complex.exp (-(β : ℂ) * (ζ + (c : ℂ))) =
      Complex.exp ζ * Complex.exp (-(β : ℂ) * ζ) := by
    rw [mul_assoc ((t ^ (β - 1) : ℝ) : ℂ), ← Complex.exp_add,
      show ζ + (c : ℂ) + -(β : ℂ) * (ζ + (c : ℂ)) =
        (1 - (β : ℂ)) * (c : ℂ) + (1 - (β : ℂ)) * ζ by ring,
      Complex.exp_add, ← mul_assoc, ht1, one_mul, ← Complex.exp_add]; congr 1; ring
  rw [hinner]
  linear_combination
    Complex.exp ((t : ℂ) * Complex.exp ζ - (s : ℂ) * Complex.exp ((α : ℂ) * ζ)) * hpref

private noncomputable def scaledWrightLogPolarIntegrand (α β t s : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((1 - (β : ℂ)) * w + (t : ℂ) * Complex.exp w -
    (s : ℂ) * Complex.exp ((α : ℂ) * w))

private lemma differentiable_scaledWrightLogPolarIntegrand (α β t s : ℝ) :
    Differentiable ℂ (scaledWrightLogPolarIntegrand α β t s) := by
  unfold scaledWrightLogPolarIntegrand; fun_prop

private lemma exp_mul_scaledWrightHankel_eq (α β t s : ℝ) {w : ℂ} (hw : |w.im| < π) :
    Complex.exp w * (Complex.exp w ^ (-(β : ℂ)) *
        Complex.exp ((t : ℂ) * Complex.exp w - (s : ℂ) * Complex.exp w ^ (α : ℂ))) =
      scaledWrightLogPolarIntegrand α β t s w := by
  have hw' := abs_lt.mp hw
  dsimp only [scaledWrightLogPolarIntegrand]
  rw [TauCeti.exp_cpow hw'.1 hw'.2.le, TauCeti.exp_cpow hw'.1 hw'.2.le,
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

/-- **Arbitrary-rate exponential decay of `Real.scaledWright` in `s`**: for $0 < \alpha < 1$,
$\beta \in \mathbb{R}$, $t > 0$, and every $M > 0$, there exists $C > 0$ such that
$|W^{\mathrm{sc}}_{\alpha, \beta}(t, s)| \le C \mathrm{e}^{-M s}$ for all $s \ge 0$. -/
theorem exists_abs_scaledWright_le_exp_neg_mul {α t M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (β : ℝ) (ht : 0 < t) (hM : 0 < M) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s → |scaledWright α β t s| ≤ C * Real.exp (-M * s) := by
  obtain ⟨hθ₁, hθ₂, hαθ_lt, hc₀⟩ := hankelAngle_props hα₀ hα₁
  set θ := π / (1 + α); set c₀ := Real.cos (α * θ)
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hc₁ : 0 < -(t * Real.cos θ) := by
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos]); nlinarith
  set κ := (M / c₀) ^ (1 / α); have hκ : 0 < κ := Real.rpow_pos_of_pos (div_pos hM hc₀) _
  set a := Real.log κ
  have hκ_pow : Real.exp (α * a) * c₀ = M := by
    rw [show Real.exp (α * a) = κ ^ α by rw [Real.rpow_def_of_pos hκ, mul_comm]]
    dsimp only [κ]
    rw [← Real.rpow_mul (div_pos hM hc₀).le, one_div_mul_cancel hα₀.ne', Real.rpow_one,
      div_mul_cancel₀ _ hc₀.ne']
  let γ : ℝ := max 1 (1 - β); have hγ₀ : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R_ray : ℝ := Real.exp ((1 - β - γ) * a) * (Real.Gamma γ * (-(t * Real.cos θ)) ^ (-γ))
  let R_arc : ℝ := Real.exp ((1 - β) * a + t * κ) * (2 * θ)
  refine ⟨1 + (2 * π)⁻¹ * (2 * R_ray + R_arc), by positivity, fun s hs ↦ ?_⟩
  have hrep : (scaledWright α β t s : ℂ) = (2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral a θ (scaledWrightLogPolarIntegrand α β t s) := by
    rw [ofReal_scaledWright_eq_hankelContourIntegral hα₁ ht hκ hθ₁ hθ₂,
      Complex.hankelContourIntegral_eq_hankelLogPolarIntegral hκ hθ₀]
    exact congrArg _ (Complex.hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ fun _ hw ↦
      exp_mul_scaledWrightHankel_eq α β t s hw)
  have hray_bd : ∀ σ : ℝ, |σ| = θ →
      ‖∫ u in Ioi a, scaledWrightLogPolarIntegrand α β t s ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
        Real.exp (-M * s) * R_ray := fun σ hσ ↦ by
    have hdom_int := Real.integrableOn_exp_mul_sub_mul_exp (a := a) hc₁ hγ₀
    have hpt : ∀ u ∈ Ioi a,
        ‖scaledWrightLogPolarIntegrand α β t s ((u : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
          (Real.exp (-M * s) * Real.exp ((1 - β - γ) * a)) *
            Real.exp (γ * u - (-(t * Real.cos θ)) * Real.exp u) := fun u hu ↦
      norm_scaledWrightLogPolarIntegrand_ray_le hα₀ hα₁ hs hκ_pow.symm.le
        (mem_Ioi.mp hu).le hσ
    have hint_norm : IntegrableOn
        (fun u : ℝ ↦ ‖scaledWrightLogPolarIntegrand α β t s ((u : ℂ) + (σ : ℂ) * Complex.I)‖)
        (Ioi a) :=
      (hdom_int.const_mul _).mono' (Continuous.aestronglyMeasurable
        (by dsimp only [scaledWrightLogPolarIntegrand]; fun_prop))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u hu)
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hint_norm (hdom_int.const_mul _) measurableSet_Ioi hpt).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (Real.integral_exp_mul_sub_mul_exp_le (a := a) hc₁ hγ₀)
      (by positivity)).trans_eq (by dsimp only [R_ray]; ring)
  have harc_bd :
      ‖∫ φ in -θ..θ, scaledWrightLogPolarIntegrand α β t s ((a : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
        Real.exp (-M * s) * R_arc := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Real.exp (-M * s) * Real.exp ((1 - β) * a + t * κ)) fun φ hφ ↦ ?_).trans_eq
      (by rw [show θ - -θ = 2 * θ by ring, abs_of_nonneg (by positivity)]; dsimp only [R_arc]; ring)
    rw [uIoc_of_le (by linarith)] at hφ
    rw [norm_scaledWrightLogPolarIntegrand, ← Real.exp_add]
    have hcos_ge := cos_mul_ge_of_abs_le hα₀ hαθ_lt (abs_le.mpr ⟨hφ.1.le, hφ.2⟩)
    have hMs : M * s ≤ s * Real.exp (α * a) * Real.cos (α * φ) := by
      rw [mul_comm M s, ← hκ_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_ge (Real.exp_pos _).le) hs
    have hcos_le : t * Real.exp a * Real.cos φ ≤ t * κ := by
      rw [Real.exp_log hκ]; exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one φ)
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 := hray_bd θ (abs_of_nonneg hθ₀)
  have h2 : ‖∫ u in Ioi a, scaledWrightLogPolarIntegrand α β t s
      ((u : ℂ) - (θ : ℂ) * Complex.I)‖ ≤ Real.exp (-M * s) * R_ray := by
    simpa [sub_eq_add_neg] using hray_bd (-θ) (by rw [abs_neg, abs_of_nonneg hθ₀])
  rw [← Real.norm_eq_abs (scaledWright α β t s), ← Complex.norm_real, hrep, norm_mul, norm_inv,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, Complex.hankelLogPolarIntegral_def]
  have htri : ‖(∫ u in Ioi a, scaledWrightLogPolarIntegrand α β t s
        ((u : ℂ) + (θ : ℂ) * Complex.I)) -
      (∫ u in Ioi a, scaledWrightLogPolarIntegrand α β t s ((u : ℂ) - (θ : ℂ) * Complex.I)) +
      Complex.I * ∫ φ in -θ..θ,
        scaledWrightLogPolarIntegrand α β t s ((a : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
      Real.exp (-M * s) * (2 * R_ray + R_arc) := by
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, one_mul]
    exact (add_le_add (norm_sub_le _ _) harc_bd).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans
    (by nlinarith [Real.exp_pos (-M * s)])

/-! ### Nonnegativity and Unilateral Laplace Transform in `t` -/

private lemma isContinuousCM_shifted_wrightFn_laplace {α β s σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hσ : 0 < σ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun v : ℝ ↦ (v + σ) ^ (-β) * Real.exp (-s * (v + σ) ^ α)) :=
  TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
    (((TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hβ).mul
      (TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
        hs hα₀.le hα₁.le).isCompletelyMonotoneOnIoi).isCompletelyMonotone_comp_add_const hσ)

private lemma measurable_nnreal_val : Measurable (fun p : ℝ≥0 ↦ (p : ℝ)) :=
  NNReal.continuous_coe.measurable

private lemma charFun_bernstein_scaledWright {α β s σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hσ : 0 < σ) (y : ℝ) :
    let ψ : ℝ → ℝ := fun v ↦ (v + σ) ^ (-β) * Real.exp (-s * (v + σ) ^ α)
    charFun ((TauCeti.bernsteinMeasure ψ).map (fun p : ℝ≥0 ↦ (p : ℝ))) y =
      ((σ : ℂ) - Complex.I * (y : ℂ)) ^ (-(β : ℂ)) *
        Complex.exp (-(s : ℂ) * ((σ : ℂ) - Complex.I * (y : ℂ)) ^ (α : ℂ)) := by
  intro ψ
  let μ₀ : Measure ℝ≥0 := TauCeti.bernsteinMeasure ψ; let coeNN : ℝ≥0 → ℝ := fun p ↦ (p : ℝ)
  have hcoe_meas : Measurable coeNN := measurable_nnreal_val
  have hψ := isContinuousCM_shifted_wrightFn_laplace hα₀ hα₁ hβ hs hσ
  let g : ℂ → ℂ := fun z ↦
    ((σ : ℂ) - z) ^ (-(β : ℂ)) * Complex.exp (-(s : ℂ) * ((σ : ℂ) - z) ^ (α : ℂ))
  have han_σ : AnalyticOnNhd ℂ g {z : ℂ | z.re < σ} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt Complex.continuous_re continuous_const)
    have hslit : (σ : ℂ) - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl
      (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [show z.re < σ from hz]))
    have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ (σ : ℂ) - w) z :=
      differentiableAt_id.const_sub (σ : ℂ)
    exact ((hsub.cpow_const hslit).mul
      (((hsub.cpow_const hslit).const_mul (-(s : ℂ))).cexp)).differentiableWithinAt
  have hsub_exp : Iio (0 : ℝ) ⊆ ProbabilityTheory.integrableExpSet coeNN μ₀ := fun r hr ↦
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hcoe_meas)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le p.val_nonneg))
  have hmgf : ∀ r ∈ Iio (0 : ℝ), g r = (ProbabilityTheory.mgf coeNN μ₀ r : ℂ) := fun r hr ↦ by
    have hpos : 0 ≤ σ - r := by linarith [mem_Iio.mp hr]
    have hlap : ProbabilityTheory.mgf coeNN μ₀ r = ψ (-r) := by
      rw [ProbabilityTheory.mgf, show (∫ p, Real.exp (r * coeNN p) ∂μ₀) =
          TauCeti.laplaceTransform μ₀ (-r) by
        rw [TauCeti.laplaceTransform_apply]; congr 1; ext p; dsimp only [coeNN]; ring_nf]
      exact TauCeti.laplaceTransform_bernsteinMeasure hψ (by linarith [mem_Iio.mp hr])
    rw [hlap]; dsimp only [g, ψ]
    rw [show (σ : ℂ) - (r : ℂ) = ((σ - r : ℝ) : ℂ) by push_cast; ring,
      show -r + σ = σ - r by ring, Complex.ofReal_mul, Complex.ofReal_cpow hpos,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_cpow hpos]; push_cast; rfl
  have hEq := (TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio (0 : ℝ)) hsub_exp
    (han_σ.mono fun _ hz ↦ lt_trans hz hσ) hmgf).of_subset_closure
    (TauCeti.continuousOn_complexMGF_of_nonneg hcoe_meas.aemeasurable
      (Eventually.of_forall fun p ↦ p.val_nonneg))
    (han_σ.continuousOn.mono fun _ hz ↦ lt_of_le_of_lt hz hσ) (fun _ hz ↦ le_of_lt hz)
    (by simp only [mem_Iio, Complex.closure_setOfPred_re_lt, Subset.rfl])
  have hval : ProbabilityTheory.complexMGF coeNN μ₀ (Complex.I * (y : ℂ)) = g (Complex.I * y) :=
    hEq (x := Complex.I * (y : ℂ)) (by simp)
  rw [charFun_apply_real, integral_map hcoe_meas.aemeasurable (by fun_prop)]
  change _ = g (Complex.I * (y : ℂ)); rw [← hval, ProbabilityTheory.complexMGF]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only [coeNN]; congr 1; ring)

private lemma integrable_exp_neg_mul_rpow_abs {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y| ^ α)) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 / α) c hc).eventually (ge_mem_nhds zero_lt_one))
  let B : ℝ := max 1 R; let M : ℝ := 1 + B ^ (2 / α)
  refine (integrable_inv_one_add_sq.const_mul M).mono' (by fun_prop)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  suffices h : Real.exp (-c * |y| ^ α) * (1 + y ^ 2) ≤ M from
    ((le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)).mpr h).trans_eq (div_eq_mul_inv M _)
  have hB1 : 1 ≤ B := le_max_left _ _
  by_cases hy : |y| ^ α ≤ B
  · have hysq : y ^ 2 ≤ B ^ (2 / α) := by
      rcases eq_or_lt_of_le (abs_nonneg y) with h0 | hy_pos
      · rw [show y ^ 2 = 0 by rw [← sq_abs, ← h0]; ring]
        exact Real.rpow_nonneg (zero_le_one.trans hB1) _
      · rw [show y ^ 2 = (|y| ^ α) ^ (2 / α) by
          rw [← Real.rpow_mul hy_pos.le, mul_div_cancel₀ _ hα.ne', Real.rpow_two, sq_abs]]
        exact Real.rpow_le_rpow (by positivity) hy (by positivity)
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (abs_nonneg y) α]))
      (by linarith) (by positivity) zero_le_one).trans_eq (one_mul M)
  · push Not at hy
    have hy_pos : 0 < |y| := by
      by_contra h0; push Not at h0
      rw [le_antisymm h0 (abs_nonneg y), Real.zero_rpow hα.ne'] at hy; linarith
    have hu_eq : (|y| ^ α) ^ (2 / α) = y ^ 2 := by
      rw [← Real.rpow_mul hy_pos.le, mul_div_cancel₀ _ hα.ne', Real.rpow_two, sq_abs]
    have hbd1 : y ^ 2 * Real.exp (-c * |y| ^ α) ≤ 1 :=
      hu_eq ▸ hR (|y| ^ α) ((le_max_right 1 R).trans hy.le)
    have hexp_le : Real.exp (-c * |y| ^ α) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hB1, hy])
    have hB_ge1 : 1 ≤ B ^ (2 / α) := Real.one_le_rpow hB1 (by positivity)
    dsimp only [M]; linarith

private lemma norm_vertical_wrightFn_integrand_le {α β t s σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hσ : 0 < σ) (y : ℝ) :
    let z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    ‖z ^ (-(β : ℂ)) * Complex.exp ((t : ℂ) * z - (s : ℂ) * z ^ (α : ℂ))‖ ≤
      σ ^ (-β) * Real.exp (t * σ) *
        Real.exp (-(s * Real.cos (α * (π / 2))) * |y| ^ α) := by
  intro z
  have hz_re : z.re = σ := by simp [z]
  have hnorm_ge_σ : σ ≤ ‖z‖ := hz_re ▸ Complex.re_le_norm z
  have hnorm_ge_y : |y| ≤ ‖z‖ := (show z.im = y by simp [z]) ▸ Complex.abs_im_le_norm z
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hσ hnorm_ge_σ
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have harg_le : |z.arg| ≤ π / 2 := abs_le.mpr
    ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hz_re.symm ▸ hσ))).le,
     (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hz_re.symm ▸ hσ))).le⟩
  have hcpow_β : ‖z ^ (-(β : ℂ))‖ ≤ σ ^ (-β) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp,
      show (Complex.log z * -(β : ℂ)).re = Real.log ‖z‖ * (-β) by
        simp [Complex.mul_re, Complex.log_re], ← Real.rpow_def_of_pos hz_pos]
    exact Real.rpow_le_rpow_of_nonpos hσ hnorm_ge_σ (neg_nonpos.mpr hβ)
  have hcpow_α_re : (z ^ (α : ℂ)).re = ‖z‖ ^ α * Real.cos (α * z.arg) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne,
      show Complex.log z * (α : ℂ) =
        ((Real.log ‖z‖ * α : ℝ) : ℂ) + ((α * z.arg : ℝ) : ℂ) * Complex.I by
        rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hz_pos,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
  have hαpi2 : α * (π / 2) < π / 2 := mul_lt_of_lt_one_left (by positivity) hα₁
  have hcos_ge := cos_mul_ge_of_abs_le hα₀ hαpi2 harg_le
  have hcos_pos : 0 < Real.cos (α * (π / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨(by linarith [Real.pi_pos] : -(π / 2) < 0).trans
      (mul_pos hα₀ (by positivity)), hαpi2⟩
  rw [norm_mul, Complex.norm_exp]
  have hre_exp : ((t : ℂ) * z - (s : ℂ) * z ^ (α : ℂ)).re ≤
      t * σ + -(s * Real.cos (α * (π / 2))) * |y| ^ α := by
    have h2 : |y| ^ α * Real.cos (α * (π / 2)) ≤ ‖z‖ ^ α * Real.cos (α * z.arg) :=
      mul_le_mul (Real.rpow_le_rpow (abs_nonneg y) hnorm_ge_y hα₀.le) hcos_ge
        hcos_pos.le (Real.rpow_nonneg hz_pos.le α)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hz_re, hcpow_α_re]; nlinarith
  exact (mul_le_mul hcpow_β (Real.exp_le_exp.mpr hre_exp) (Real.exp_pos _).le
    (by positivity)).trans_eq (by rw [Real.exp_add, mul_assoc])

private lemma vertical_integral_eq_hankelContourIntegral {α β t s σ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 ≤ β) (ht : 0 < t) (hs : 0 < s) (hσ : 0 < σ) :
    let F : ℂ → ℂ := fun z ↦ z ^ (-(β : ℂ)) * Complex.exp ((t : ℂ) * z - (s : ℂ) * z ^ (α : ℂ))
    Complex.I * (∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      PaperLib.Complex.hankelContourIntegral (π / (1 + α)) σ F := by
  intro F; obtain ⟨hθ₁, hθ₂, hαθ_lt, hcos_αθ⟩ := hankelAngle_props hα₀ hα₁
  set θ := π / (1 + α); set a := Real.log σ; have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  let H : ℂ → ℂ := scaledWrightLogPolarIntegrand α β t s
  have hHF : ∀ w : ℂ, |w.im| < π → Complex.exp w * F (Complex.exp w) = H w :=
    fun _ hw ↦ exp_mul_scaledWrightHankel_eq α β t s hw
  obtain ⟨P, hP_w⟩ := Convex.exists_forall_hasDerivWithinAt convex_univ
    (differentiable_scaledWrightLogPolarIntegrand α β t s).differentiableOn
  have hP : ∀ w : ℂ, HasDerivAt P (H w) w := fun w ↦ hasDerivWithinAt_univ.mp (hP_w w trivial)
  let zv : ℝ → ℂ := fun y ↦ (σ : ℂ) + (y : ℂ) * Complex.I
  let wv : ℝ → ℂ := fun y ↦ Complex.log (zv y)
  have hzv_slit : ∀ y : ℝ, zv y ∈ Complex.slitPlane := fun y ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [zv, hσ]))
  have hzv_ne : ∀ y : ℝ, zv y ≠ 0 := fun y ↦ Complex.slitPlane_ne_zero (hzv_slit y)
  have hF_diff : ∀ z ∈ Complex.slitPlane, DifferentiableAt ℂ F z := fun z hz ↦
    (differentiableAt_id.cpow_const hz).mul (((differentiableAt_id.const_mul (t : ℂ)).sub
      ((differentiableAt_id.cpow_const hz).const_mul (s : ℂ))).cexp)
  have hF_cont : Continuous (fun y : ℝ ↦ F (zv y)) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hF_diff (zv y) (hzv_slit y)).continuousAt.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hftc_vert : ∀ Y : ℝ,
      Complex.I * (∫ y in -Y..Y, F (zv y)) = P (wv Y) - P (wv (-Y)) := fun Y ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ P (wv y)) (fun y _ ↦ ?_)
      ((hF_cont.const_mul Complex.I).intervalIntegrable (-Y) Y)
    have hdz : HasDerivAt zv Complex.I y :=
      ((hasDerivAt_const y (σ : ℂ)).add
        ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)).congr_deriv (by simp)
    have hw_im : |(wv y).im| < π := by
      rw [Complex.log_im]
      exact (abs_le.mpr
        ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by simp [zv, hσ]))).le,
         (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [zv, hσ]))).le⟩).trans_lt
        (by linarith [Real.pi_pos])
    have h1 := hHF (wv y) hw_im; rw [Complex.exp_log (hzv_ne y)] at h1
    refine ((hP (wv y)).comp y (HasDerivAt.clog_real hdz (hzv_slit y))).congr_deriv ?_
    rw [← h1]; field_simp [hzv_ne y]
  have hftc_ray : ∀ c b : ℝ, ∫ u in a..b, H ((u : ℂ) + (c : ℂ) * Complex.I) =
      P ((b : ℂ) + (c : ℂ) * Complex.I) - P ((a : ℂ) + (c : ℂ) * Complex.I) := fun c b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ P ((u : ℂ) + (c : ℂ) * Complex.I)) (fun u _ ↦
        ((hP ((u : ℂ) + (c : ℂ) * Complex.I)).comp u
          ((Complex.ofRealCLM.hasDerivAt (x := u)).add_const
            ((c : ℂ) * Complex.I))).congr_deriv (by simp))
      (Continuous.intervalIntegrable
        (show Continuous fun u : ℝ ↦ H ((u : ℂ) + (c : ℂ) * Complex.I) by
          dsimp only [H, scaledWrightLogPolarIntegrand]; fun_prop) a b)
  have hftc_arc : ∀ r φ₁ φ₂ : ℝ,
      Complex.I * (∫ φ in φ₁..φ₂, H ((r : ℂ) + (φ : ℂ) * Complex.I)) =
        P ((r : ℂ) + (φ₂ : ℂ) * Complex.I) - P ((r : ℂ) + (φ₁ : ℂ) * Complex.I) :=
    fun r φ₁ φ₂ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ : ℝ ↦ P ((r : ℂ) + (φ : ℂ) * Complex.I)) (fun φ _ ↦ by
        have hφ0 := (hasDerivAt_const φ (r : ℂ)).add
          ((Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I)
        exact ((hP _).comp φ (hφ0.congr_deriv (by simp))).congr_deriv (mul_comm _ _))
      (Continuous.intervalIntegrable
        (show Continuous fun φ : ℝ ↦ Complex.I * H ((r : ℂ) + (φ : ℂ) * Complex.I) by
          dsimp only [H, scaledWrightLogPolarIntegrand]; fun_prop) φ₁ φ₂)
  let R : ℝ → ℝ := fun Y ↦ ‖zv Y‖; let b : ℝ → ℝ := fun Y ↦ Real.log (R Y)
  let φY : ℝ → ℝ := fun Y ↦ (zv Y).arg
  let Thankel : ℝ → ℂ := fun B ↦ (∫ u in a..B, H ((u : ℂ) + (θ : ℂ) * Complex.I)) -
    (∫ u in a..B, H ((u : ℂ) - (θ : ℂ) * Complex.I)) +
    Complex.I * ∫ φ in -θ..θ, H ((a : ℂ) + (φ : ℂ) * Complex.I)
  have hdiff_Y : ∀ Y : ℝ, 0 < Y →
      ‖Thankel (b Y) - Complex.I * (∫ y in -Y..Y, F (zv y))‖ ≤
        2 * π * Real.exp (t * σ) * (((R Y) ^ α) ^ ((1 - β) / α) *
          Real.exp (-(s * Real.cos (α * θ)) * (R Y) ^ α)) := fun Y hY ↦ by
    have hw_pos : wv Y = (b Y : ℂ) + (φY Y : ℂ) * Complex.I := by
      rw [← Complex.re_add_im (wv Y), Complex.log_re, Complex.log_im]
    have hw_neg : wv (-Y) = (b Y : ℂ) - (φY Y : ℂ) * Complex.I := by
      have harg_ne : (zv Y).arg ≠ π := fun hp ↦ by
        have := (Complex.arg_eq_pi_iff.mp hp).1; simp [zv] at this; linarith
      rw [← Complex.re_add_im (wv (-Y)), Complex.log_re, Complex.log_im,
        show zv (-Y) = starRingEnd ℂ (zv Y) by simp [zv], Complex.norm_conj, Complex.arg_conj,
        ite_eq_right_iff.mpr fun hp ↦ (harg_ne hp).elim]; push_cast; ring
    have hTh : Thankel (b Y) =
        P ((b Y : ℂ) + (θ : ℂ) * Complex.I) - P ((b Y : ℂ) - (θ : ℂ) * Complex.I) := by
      dsimp only [Thankel]
      simp_rw [show ∀ u : ℝ, (u : ℂ) - (θ : ℂ) * Complex.I =
        (u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I from fun u ↦ by push_cast; ring]
      rw [hftc_ray θ (b Y), hftc_ray (-θ) (b Y), hftc_arc a (-θ) θ]
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]; ring
    have hcap : Thankel (b Y) - Complex.I * (∫ y in -Y..Y, F (zv y)) =
        Complex.I * (∫ ψ in φY Y..θ, H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)) +
          Complex.I * (∫ ψ in -θ..-φY Y, H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)) := by
      rw [hTh, hftc_vert Y, hw_pos, hw_neg, hftc_arc (b Y) (φY Y) θ,
        hftc_arc (b Y) (-θ) (-φY Y)]
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]; ring
    have hφ_nn : 0 ≤ φY Y := Complex.arg_nonneg_iff.mpr (by simp [zv, hY.le])
    have hφ_lt : φY Y < θ :=
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [zv, hσ]))).trans_le hθ₁.le
    have hR_pos : 0 < R Y := lt_of_lt_of_le hσ (by simpa [R, zv] using Complex.re_le_norm (zv Y))
    let B_Y : ℝ := Real.exp (t * σ) * (((R Y) ^ α) ^ ((1 - β) / α) *
      Real.exp (-(s * Real.cos (α * θ)) * (R Y) ^ α))
    have hH_bd : ∀ ψ : ℝ, φY Y ≤ |ψ| → |ψ| ≤ θ →
        ‖H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤ B_Y := fun ψ hψ₁ hψ₂ ↦ by
      rw [norm_scaledWrightLogPolarIntegrand, Real.exp_log hR_pos,
        show Real.exp (α * b Y) = (R Y) ^ α by rw [Real.rpow_def_of_pos hR_pos, mul_comm]]
      have hcos_ψ : Real.cos ψ ≤ Real.cos (φY Y) := by
        rw [← Real.cos_abs ψ]
        exact Real.antitoneOn_cos ⟨hφ_nn, hφ_lt.le.trans hθ₂.le⟩
          ⟨abs_nonneg ψ, hψ₂.trans hθ₂.le⟩ hψ₁
      have hRcos : R Y * Real.cos ψ ≤ σ :=
        (mul_le_mul_of_nonneg_left hcos_ψ hR_pos.le).trans_eq (by simp [R, φY, zv])
      have hcos_αψ := cos_mul_ge_of_abs_le hα₀ hαθ_lt hψ₂
      have hb_pow : ((R Y) ^ α) ^ ((1 - β) / α) = Real.exp ((1 - β) * b Y) := by
        rw [← Real.rpow_mul hR_pos.le, mul_div_cancel₀ _ hα₀.ne',
          Real.rpow_def_of_pos hR_pos, mul_comm]
      dsimp only [B_Y]; rw [hb_pow, ← Real.exp_add, ← Real.exp_add]
      have h2 := mul_le_mul_of_nonneg_left hcos_αψ (mul_nonneg hs.le (Real.rpow_nonneg hR_pos.le α))
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hint1 : ‖∫ ψ in φY Y..θ, H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤ B_Y * (θ - φY Y) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun ψ hψ ↦ ?_).trans_eq
        (by rw [abs_of_pos (sub_pos.mpr hφ_lt)])
      rw [uIoc_of_le hφ_lt.le] at hψ
      exact hH_bd ψ (hψ.1.le.trans (le_abs_self ψ))
        ((abs_of_nonneg (hφ_nn.trans hψ.1.le)).trans_le hψ.2)
    have hint2 :
        ‖∫ ψ in -θ..-φY Y, H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤ B_Y * (θ - φY Y) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun ψ hψ ↦ ?_).trans_eq
        (by rw [show -φY Y - -θ = θ - φY Y by ring, abs_of_pos (sub_pos.mpr hφ_lt)])
      rw [uIoc_of_le (by linarith)] at hψ
      have hψ_neg : ψ ≤ 0 := hψ.2.trans (neg_nonpos.mpr hφ_nn)
      exact hH_bd ψ (by rw [abs_of_nonpos hψ_neg]; linarith [hψ.2])
        (by rw [abs_of_nonpos hψ_neg]; linarith [hψ.1])
    have hB_nn : 0 ≤ B_Y := by positivity
    rw [hcap]
    exact (norm_add_le _ _).trans ((by simp only [norm_mul, Complex.norm_I, one_mul]; linarith :
      ‖Complex.I * ∫ ψ in φY Y..θ, H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)‖ +
        ‖Complex.I * ∫ ψ in -θ..-φY Y, H ((b Y : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤
        2 * (B_Y * (θ - φY Y))).trans
      ((by nlinarith [hθ₂, hφ_nn] : 2 * (B_Y * (θ - φY Y)) ≤ 2 * π * B_Y).trans_eq
        (by dsimp only [B_Y]; ring)))
  have hR_top : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun Y ↦ (le_abs_self Y).trans (by simpa [R, zv] using Complex.abs_im_le_norm (zv Y)))
    tendsto_id
  have hb_top : Tendsto b atTop atTop := Real.tendsto_log_atTop.comp hR_top
  have hray_int : ∀ c : ℝ, |c| = θ →
      IntegrableOn (fun u : ℝ ↦ H ((u : ℂ) + (c : ℂ) * Complex.I)) (Ioi a) := fun c hc ↦ by
    have hcos_neg : 0 < -(t * Real.cos θ) := by
      have := Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos]); nlinarith
    let γ : ℝ := max 1 (1 - β)
    refine ((Real.integrableOn_exp_mul_sub_mul_exp (a := a) (c := -(t * Real.cos θ)) (γ := γ)
      hcos_neg (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).const_mul
      (Real.exp ((1 - β - γ) * a))).mono' (Continuous.aestronglyMeasurable
        (by dsimp only [H, scaledWrightLogPolarIntegrand]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa [H, neg_zero, zero_mul, Real.exp_zero, one_mul] using
      norm_scaledWrightLogPolarIntegrand_ray_le (M := 0) (s := s) hα₀ hα₁ hs.le
        (mul_nonneg (Real.exp_pos _).le hcos_αθ.le) (mem_Ioi.mp hu).le hc
  have hTh_lim : Tendsto (fun Y : ℝ ↦ Thankel (b Y)) atTop
      (𝓝 (PaperLib.Complex.hankelContourIntegral θ σ F)) := by
    rw [Complex.hankelContourIntegral_eq_hankelLogPolarIntegral hσ hθ₀,
      Complex.hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ hHF,
      Complex.hankelLogPolarIntegral_def]
    have ht1 := intervalIntegral_tendsto_integral_Ioi a (hray_int θ (abs_of_nonneg hθ₀)) hb_top
    have ht2 : Tendsto (fun Y : ℝ ↦ ∫ u in a..b Y, H ((u : ℂ) - (θ : ℂ) * Complex.I)) atTop
        (𝓝 (∫ u in Ioi a, H ((u : ℂ) - (θ : ℂ) * Complex.I))) := by
      simpa [sub_eq_add_neg] using intervalIntegral_tendsto_integral_Ioi a
        (hray_int (-θ) (by rw [abs_neg, abs_of_nonneg hθ₀])) hb_top
    exact (ht1.sub ht2).add tendsto_const_nhds
  have hF_int : Integrable (fun y : ℝ ↦ F (zv y)) := by
    have hcos_pos : 0 < Real.cos (α * (π / 2)) := Real.cos_pos_of_mem_Ioo
      ⟨(by linarith [Real.pi_pos] : -(π / 2) < 0).trans (mul_pos hα₀ (by positivity)),
       mul_lt_of_lt_one_left (by positivity) hα₁⟩
    exact ((integrable_exp_neg_mul_rpow_abs hα₀ (mul_pos hs hcos_pos)).const_mul
      (σ ^ (-β) * Real.exp (t * σ))).mono' hF_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ norm_vertical_wrightFn_integrand_le hα₀ hα₁ hβ hs.le hσ y)
  have hvert_lim := (intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot
    tendsto_id).const_mul Complex.I
  have hcap_zero : Tendsto
      (fun Y : ℝ ↦ Thankel (b Y) - Complex.I * ∫ y in -Y..Y, F (zv y)) atTop (𝓝 0) :=
    squeeze_zero_norm'
      (by filter_upwards [eventually_gt_atTop 0] with Y hY; exact hdiff_Y Y hY)
      (by simpa [mul_zero] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 - β) / α)
        (s * Real.cos (α * θ)) (mul_pos hs hcos_αθ)).comp
        ((tendsto_rpow_atTop hα₀).comp hR_top)).const_mul (2 * π * Real.exp (t * σ)))
  have hlim2 := hTh_lim.sub hcap_zero; rw [sub_zero] at hlim2
  exact tendsto_nhds_unique hvert_lim (hlim2.congr fun Y ↦ by dsimp only [id]; ring)

private lemma charFun_integrable_and_density_scaledWright {α β s σ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hβ : 0 ≤ β) (hs : 0 < s) (hσ : 0 < σ) :
    let ψ : ℝ → ℝ := fun v ↦ (v + σ) ^ (-β) * Real.exp (-s * (v + σ) ^ α)
    let ν : Measure ℝ := (TauCeti.bernsteinMeasure ψ).map (fun p : ℝ≥0 ↦ (p : ℝ))
    Integrable (charFun ν) ∧
      ∀ t : ℝ, 0 < t → ν.charFunDensity t = Real.exp (-σ * t) * scaledWright α β t s := by
  intro ψ ν
  have hcf := charFun_bernstein_scaledWright hα₀ hα₁ hβ hs.le hσ
  have hcf_cont : Continuous (charFun ν) := by
    let zc : ℝ → ℂ := fun y ↦ (σ : ℂ) - Complex.I * (y : ℂ)
    have hzc_cont : Continuous zc := by dsimp only [zc]; fun_prop
    rw [funext hcf]; refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hslit : zc y ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [zc, hσ]))
    exact (((differentiableAt_id.cpow_const hslit).mul
      (((differentiableAt_id.cpow_const hslit).const_mul (-(s : ℂ))).cexp)).continuousAt
      (x := zc y)).comp hzc_cont.continuousAt
  have hint : Integrable (charFun ν) := by
    have hcos_pos : 0 < Real.cos (α * (π / 2)) := Real.cos_pos_of_mem_Ioo
      ⟨(by linarith [Real.pi_pos] : -(π / 2) < 0).trans (mul_pos hα₀ (by positivity)),
       mul_lt_of_lt_one_left (by positivity) hα₁⟩
    refine ((integrable_exp_neg_mul_rpow_abs hα₀ (mul_pos hs hcos_pos)).const_mul
      (σ ^ (-β) * Real.exp (0 * σ))).mono' hcf_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hbd := norm_vertical_wrightFn_integrand_le (t := 0) hα₀ hα₁ hβ hs.le hσ (-y)
    rw [abs_neg] at hbd
    exact (le_of_eq (by rw [hcf y]; congr 2 <;> simp [sub_eq_add_neg, mul_comm Complex.I])).trans
      hbd
  refine ⟨hint, fun t ht ↦ ?_⟩
  let F : ℂ → ℂ := fun z ↦ z ^ (-(β : ℂ)) * Complex.exp ((t : ℂ) * z - (s : ℂ) * z ^ (α : ℂ))
  have hflip : (∫ y : ℝ, Complex.exp (-((y : ℂ) * (t : ℂ) * Complex.I)) * charFun ν y) =
      ((Real.exp (-σ * t) : ℝ) : ℂ) * ∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    rw [← integral_neg_eq_self, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [hcf (-y)]; dsimp only [F]
    rw [show (σ : ℂ) - Complex.I * ((-y : ℝ) : ℂ) = (σ : ℂ) + (y : ℂ) * Complex.I by
      push_cast; ring, Complex.ofReal_exp]
    symm; rw [mul_left_comm, ← Complex.exp_add, mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  obtain ⟨hθ₁, hθ₂, _, _⟩ := hankelAngle_props hα₀ hα₁
  have hvert := vertical_integral_eq_hankelContourIntegral hα₀ hα₁ hβ ht hs hσ
  have hhankel :=
    ofReal_scaledWright_eq_hankelContourIntegral (β := β) (s := s) hα₁ ht hσ hθ₁ hθ₂
  have hI2pi : (((2 * π)⁻¹ : ℝ) : ℂ) = (2 * (π : ℂ) * Complex.I)⁻¹ * Complex.I := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi, Complex.I_ne_zero]
  have hval : (((2 * π)⁻¹ : ℝ) : ℂ) * (∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      (scaledWright α β t s : ℂ) := by rw [hI2pi, mul_assoc, hvert, ← hhankel]
  rw [Measure.charFunDensity_def, hflip,
    show (2 * π)⁻¹ *
      ((((Real.exp (-σ * t) : ℝ) : ℂ) * ∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I)).re) =
      (((Real.exp (-σ * t) : ℝ) : ℂ) *
        ((((2 * π)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, F ((σ : ℂ) + (y : ℂ) * Complex.I))).re by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring,
    hval, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Nonnegativity $W^{\mathrm{sc}}_{\alpha, \beta}(t, s) \ge 0$ for $0 < \alpha < 1$,
$\beta \ge 0$, $t > 0$, and $s \ge 0$. -/
theorem scaledWright_nonneg {α β t s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 ≤ β)
    (ht : 0 < t) (hs : 0 ≤ s) : 0 ≤ scaledWright α β t s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [scaledWright_zero_right]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (inv_nonneg.mpr (Real.Gamma_nonneg_of_nonneg hβ))
  · let ν : Measure ℝ := (TauCeti.bernsteinMeasure
      (fun v : ℝ ↦ (v + 1) ^ (-β) * Real.exp (-s * (v + 1) ^ α))).map (fun p : ℝ≥0 ↦ (p : ℝ))
    have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    obtain ⟨_, hdens⟩ :=
      charFun_integrable_and_density_scaledWright hα₀ hα₁ hβ hs_pos zero_lt_one
    have hnn := Measure.charFunDensity_nonneg (μ := ν) t
    rw [hdens t ht] at hnn; exact nonneg_of_mul_nonneg_right hnn (Real.exp_pos _)

/-- Integrability of $t \mapsto \mathrm{e}^{-u t} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)$ on
$(0, \infty)$ for $0 < \alpha < 1$, $\beta \ge 0$, $s \ge 0$, and $u > 0$. -/
theorem integrableOn_exp_neg_mul_scaledWright {α β s u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * scaledWright α β t s) (Ioi 0) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simp
    · refine IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
          (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) 0 hu).mpr
          (by simpa [mul_zero] using Real.GammaIntegral_convergent hβ_pos)).const_mul
          (u ^ (1 - β) * (Real.Gamma β)⁻¹)) (fun t ht ↦ ?_) measurableSet_Ioi
      rw [scaledWright_zero_right, Real.mul_rpow hu.le (mem_Ioi.mp ht).le, ← neg_mul]
      have hu_pow : u ^ (1 - β) * u ^ (β - 1) = 1 := by
        rw [← Real.rpow_add hu, show (1 - β) + (β - 1) = 0 by ring, Real.rpow_zero]
      linear_combination (Real.Gamma β)⁻¹ * Real.exp (-u * t) * t ^ (β - 1) * hu_pow
  · set σ := u / 2; have hσ : 0 < σ := half_pos hu
    let ψ : ℝ → ℝ := fun v ↦ (v + σ) ^ (-β) * Real.exp (-s * (v + σ) ^ α)
    let ν : Measure ℝ := (TauCeti.bernsteinMeasure ψ).map (fun p : ℝ≥0 ↦ (p : ℝ))
    have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    obtain ⟨hint_cf, hdens⟩ := charFun_integrable_and_density_scaledWright hα₀ hα₁ hβ hs_pos hσ
    have hg_ν : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Ioi 0) ν := by
      refine Integrable.integrableOn ((integrable_const (1 : ℝ)).mono' (by fun_prop) ?_)
      filter_upwards [(ae_map_iff measurable_nnreal_val.aemeasurable measurableSet_Ici).mpr
        (Eventually.of_forall fun p ↦ p.val_nonneg)] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hwd : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Ioi 0)
        (volume.withDensity fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) :=
      (Measure.eq_withDensity_charFunDensity hint_cf) ▸ hg_ν
    rw [IntegrableOn, restrict_withDensity measurableSet_Ioi,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
        Measure.continuous_charFunDensity.aemeasurable
        (Eventually.of_forall fun x ↦ Measure.charFunDensity_nonneg x)] at hwd
    refine IntegrableOn.congr_fun hwd (fun t ht ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, hdens t (mem_Ioi.mp ht), mul_right_comm, ← Real.exp_add]
    congr 2; dsimp only [σ]; ring

/-- **Unilateral Laplace transform of `Real.scaledWright` in `t`**: for $0 < \alpha < 1$,
$\beta \ge 0$, $s \ge 0$ with $0 < \beta \lor 0 < s$, and $u > 0$,
$$\int_0^\infty \mathrm{e}^{-u t} W^{\mathrm{sc}}_{\alpha, \beta}(t, s)\,\mathrm{d}t =
u^{-\beta} \mathrm{e}^{-s u^\alpha}.$$ -/
theorem integral_exp_neg_mul_scaledWright {α β s u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hβs : 0 < β ∨ 0 < s) (hu : 0 < u) :
    (∫ t in Ioi 0, Real.exp (-u * t) * scaledWright α β t s) =
      u ^ (-β) * Real.exp (-s * u ^ α) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hβ_pos : 0 < β := hβs.resolve_right (lt_irrefl 0)
    have hcomp := integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ (β - 1)) 0 hu
    rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hβ_pos] at hcomp
    have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * scaledWright α β t 0) =
        (u ^ (1 - β) * (Real.Gamma β)⁻¹) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * (u * t) ^ (β - 1) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [scaledWright_zero_right, Real.mul_rpow hu.le (mem_Ioi.mp ht).le, ← neg_mul]
      have hu_pow : u ^ (1 - β) * u ^ (β - 1) = 1 := by
        rw [← Real.rpow_add hu, show (1 - β) + (β - 1) = 0 by ring, Real.rpow_zero]
      linear_combination -(Real.Gamma β)⁻¹ * Real.exp (-u * t) * t ^ (β - 1) * hu_pow
    rw [hcongr, hcomp, neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hG_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ_pos).ne'
    have hu_pow : u ^ (1 - β) * u⁻¹ = u ^ (-β) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]; congr 1; ring
    calc u ^ (1 - β) * (Real.Gamma β)⁻¹ * (u⁻¹ * Real.Gamma β)
        = (u ^ (1 - β) * u⁻¹) * ((Real.Gamma β)⁻¹ * Real.Gamma β) := by ring
      _ = u ^ (-β) := by rw [hu_pow, inv_mul_cancel₀ hG_ne, mul_one]
  · set σ := u / 2; have hσ : 0 < σ := half_pos hu
    let ψ : ℝ → ℝ := fun v ↦ (v + σ) ^ (-β) * Real.exp (-s * (v + σ) ^ α)
    let ν : Measure ℝ := (TauCeti.bernsteinMeasure ψ).map (fun p : ℝ≥0 ↦ (p : ℝ))
    have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    obtain ⟨hint_cf, hdens⟩ := charFun_integrable_and_density_scaledWright hα₀ hα₁ hβ hs_pos hσ
    have hν_wd : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) :=
      Measure.eq_withDensity_charFunDensity hint_cf
    have hν_neg : ν (Iio 0) = 0 := by
      rw [Measure.map_apply measurable_nnreal_val measurableSet_Iio]
      convert measure_empty (μ := TauCeti.bernsteinMeasure ψ); ext p; simp
    have hν_zero : ν {0} = 0 := by
      rw [hν_wd, withDensity_apply _ (measurableSet_singleton 0),
        setLIntegral_measure_zero _ _ Real.volume_singleton]
    have hν_rest : ν.restrict (Ioi 0) = ν := Measure.restrict_eq_self_of_ae_mem <| by
      rw [ae_iff]
      exact measure_mono_null (fun x (hx : ¬ 0 < x) ↦ (not_lt.mp hx).lt_or_eq)
        (measure_union_null hν_neg hν_zero)
    have hψ := isContinuousCM_shifted_wrightFn_laplace hα₀ hα₁ hβ hs_pos.le hσ
    have hlap : (∫ x : ℝ, Real.exp (-σ * x) ∂ν) = u ^ (-β) * Real.exp (-s * u ^ α) := by
      have h1 : (∫ x : ℝ, Real.exp (-σ * x) ∂ν) =
          TauCeti.laplaceTransform (TauCeti.bernsteinMeasure ψ) σ := by
        rw [TauCeti.laplaceTransform_apply]; dsimp only [ν]
        rw [integral_map measurable_nnreal_val.aemeasurable (by fun_prop)]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [neg_mul])
      rw [h1, TauCeti.laplaceTransform_bernsteinMeasure hψ hσ.le]; dsimp only [ψ, σ]; ring_nf
    rw [← hlap, ← hν_rest]; conv_rhs => rw [hν_wd]
    rw [restrict_withDensity measurableSet_Ioi,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        Measure.continuous_charFunDensity.aemeasurable
        (Eventually.of_forall fun x ↦ Measure.charFunDensity_nonneg x)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [smul_eq_mul, hdens t (mem_Ioi.mp ht), mul_right_comm, ← Real.exp_add]
    congr 2; dsimp only [σ]; ring

end Real
