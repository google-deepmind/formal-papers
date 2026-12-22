module

public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.Probability.Diffusion.ScaleSpeed

import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint

/-!
# Formal Fokker–Planck Adjoint, Speed-Density Stationarity, and Multivariate Gibbs Equilibria

This module develops the one-dimensional and finite-coordinate formal $L^2$ Fokker–Planck (forward
Kolmogorov) operators, probability current, Feller speed-density stationary equilibria with
zero-flux drift inversion, and multivariate gradient-potential Boltzmann–Gibbs equilibria:

1. **1D probability current and Fokker–Planck operators** (`probabilityCurrent`,
   `fokkerPlanckAdjoint`, `itoFokkerPlanckAdjoint`), divergence form
   $\mathcal{L}^*_{b,a} p = -(\mathcal{J}_{b,a}(p))'$, scaling homogeneity, $C^2$ linearity, and
   $L^2(\mathbb{R})$ integration-by-parts duality against `diffusionGenerator` and `itoGenerator`.
2. **1D stationary speed weight, normalized speed density, and drift inversion**
   (`stationarySpeedWeight`, `stationarySpeedDensity`): bridge
   $w_{b,\sigma,x_0} = \frac{1}{2} m_{b,\sigma^2,x_0}$ to `speedDensity`, zero-flux stationarity,
   Lebesgue probability normalization (`InformationTheory.IsProbDensity`), basepoint invariance, and
   algebraic drift recovery $b(x) = \frac{(a p)'(x)}{2 p(x)}$.
3. **Multivariate Fokker–Planck operator and Boltzmann–Gibbs stationary densities**
   (`multivariateFokkerPlanckAdjoint`, `gradientDrift`, `isotropicDiffusionMatrix`,
   `gibbsStationaryWeight`, `gibbsStationaryDensity`), Clairaut–Schwarz symmetry on
   $C^2(\mathbb{R}^\iota)$, $L^2(\mathbb{R}^\iota)$ duality against
   `multivariateDiffusionGenerator`, and gradient-potential Gibbs equilibria, together with
   Ornstein–Uhlenbeck, planar quadratic Gibbs, and hypothesis-sharpness witnesses.

## Main declarations

* `ProbabilityTheory.probabilityCurrent`, `ProbabilityTheory.fokkerPlanckAdjoint`,
  `ProbabilityTheory.itoFokkerPlanckAdjoint`,
  `ProbabilityTheory.fokkerPlanckAdjoint_eq_neg_deriv_probabilityCurrent`,
  `ProbabilityTheory.integral_diffusionGenerator_mul_eq_integral_mul_fokkerPlanckAdjoint`,
  `ProbabilityTheory.integral_itoGenerator_mul_eq_integral_mul_itoFokkerPlanckAdjoint`.
* `ProbabilityTheory.stationarySpeedWeight`, `ProbabilityTheory.stationarySpeedDensity`,
  `ProbabilityTheory.stationarySpeedWeight_eq_half_speedDensity`,
  `ProbabilityTheory.probabilityCurrent_stationarySpeedWeight`,
  `ProbabilityTheory.itoFokkerPlanckAdjoint_stationarySpeedWeight`,
  `ProbabilityTheory.isProbDensity_stationarySpeedDensity`,
  `ProbabilityTheory.stationarySpeedDensity_basepoint_invariant`,
  `ProbabilityTheory.probabilityCurrent_eq_zero_and_drift_eq_of_fokkerPlanckAdjoint_eq_zero`.
* `ProbabilityTheory.multivariateFokkerPlanckAdjoint`,
  `ProbabilityTheory.coordPartial_comm_of_contDiff_two`,
  `integral_multivariateDiffusionGenerator_mul_eq_integral_mul_multivariateFokkerPlanckAdjoint`.
* `ProbabilityTheory.gradientDrift`, `ProbabilityTheory.isotropicDiffusionMatrix`,
  `ProbabilityTheory.gibbsStationaryWeight`, `ProbabilityTheory.gibbsStationaryDensity`,
  `ProbabilityTheory.multivariateFokkerPlanckAdjoint_gibbsStationaryWeight`,
  `ProbabilityTheory.isProbDensity_gibbsStationaryDensity`,
  `ProbabilityTheory.multivariateFokkerPlanckAdjoint_gibbsStationaryDensity`.

## References

* Xiaoli Chen, Hui Wang, Jinqiao Duan, *Detecting Stochastic Governing Laws with Observation on
  Stationary Distributions*, arXiv:2302.08036 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Probability Current and Fokker–Planck Operators -/

section OneDimensionalOperators

/-- One-dimensional probability current
$\mathcal{J}_{b,a}(p)(x) = b(x)\,p(x) - \frac{1}{2}\,(a p)'(x)$ associated with drift $b$,
variance $a$, and scalar density $p$ on $\mathbb{R}$. -/
noncomputable def probabilityCurrent (b a p : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * p x - (1 / 2 : ℝ) * deriv (fun y ↦ a y * p y) x

lemma probabilityCurrent_def (b a p : ℝ → ℝ) :
    probabilityCurrent b a p = fun x ↦ b x * p x - (1 / 2 : ℝ) * deriv (fun y ↦ a y * p y) x := rfl

@[simp, grind =] lemma probabilityCurrent_apply (b a p : ℝ → ℝ) (x : ℝ) :
    probabilityCurrent b a p x = b x * p x - (1 / 2 : ℝ) * deriv (fun y ↦ a y * p y) x := rfl

@[simp] lemma probabilityCurrent_zero (b a : ℝ → ℝ) : probabilityCurrent b a 0 = 0 := by ext x; simp

@[simp] lemma probabilityCurrent_zero_zero (p : ℝ → ℝ) : probabilityCurrent 0 0 p = 0 := by
  ext x; simp

/-- Scalar homogeneity of `ProbabilityTheory.probabilityCurrent` in the pair $(b, a)$. -/
theorem probabilityCurrent_smul_left (c : ℝ) (b a p : ℝ → ℝ) (x : ℝ) :
    probabilityCurrent (c • b) (c • a) p x = c * probabilityCurrent b a p x := by
  have hmul : (fun y ↦ (c • a) y * p y) = fun y ↦ c * (a y * p y) :=
    funext fun y ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [probabilityCurrent_apply, probabilityCurrent_apply, hmul, deriv_const_mul_field c,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `ProbabilityTheory.probabilityCurrent` in the density argument $p$. -/
theorem probabilityCurrent_const_mul (b a : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    probabilityCurrent b a (fun y ↦ c * p y) x = c * probabilityCurrent b a p x := by
  have hmul : (fun y ↦ a y * (c * p y)) = fun y ↦ c * (a y * p y) := funext fun y ↦ by ring
  rw [probabilityCurrent_apply, probabilityCurrent_apply, hmul, deriv_const_mul_field c]; ring

lemma probabilityCurrent_smul (b a : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    probabilityCurrent b a (c • p) x = c * probabilityCurrent b a p x :=
  probabilityCurrent_const_mul b a c p x

/-- Negation homogeneity of `ProbabilityTheory.probabilityCurrent` in the density argument. -/
theorem probabilityCurrent_neg (b a p : ℝ → ℝ) (x : ℝ) :
    probabilityCurrent b a (-p) x = -probabilityCurrent b a p x := by
  simpa [neg_one_smul] using probabilityCurrent_smul b a (-1) p x

/-- Additivity of `ProbabilityTheory.probabilityCurrent` on $C^1(\mathbb{R})$ densities when
$a \in C^1(\mathbb{R})$. -/
theorem probabilityCurrent_add (b : ℝ → ℝ) {a p q : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (x : ℝ) :
    probabilityCurrent b a (p + q) x =
      probabilityCurrent b a p x + probabilityCurrent b a q x := by
  have hap := ((ha.mul hp).differentiable one_ne_zero) x
  have haq := ((ha.mul hq).differentiable one_ne_zero) x
  have hsum : (fun y ↦ a y * (p + q) y) = fun y ↦ a y * p y + a y * q y :=
    funext fun y ↦ by simp [mul_add]
  rw [probabilityCurrent_apply, probabilityCurrent_apply, probabilityCurrent_apply,
    Pi.add_apply, hsum, deriv_fun_add hap haq]; ring

/-- One-dimensional variance-form Fokker–Planck (forward Kolmogorov) operator:
$(\mathcal{L}^*_{b,a} p)(x) = -(b p)'(x) + \frac{1}{2}\,(a p)''(x)$. -/
noncomputable def fokkerPlanckAdjoint (b a p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ b y * p y) x + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ a y * p y)) x

lemma fokkerPlanckAdjoint_def (b a p : ℝ → ℝ) :
    fokkerPlanckAdjoint b a p =
      fun x ↦ -deriv (fun y ↦ b y * p y) x + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ a y * p y)) x :=
  rfl

@[simp, grind =] lemma fokkerPlanckAdjoint_apply (b a p : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckAdjoint b a p x =
      -deriv (fun y ↦ b y * p y) x + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ a y * p y)) x := rfl

@[simp] lemma fokkerPlanckAdjoint_zero (b a : ℝ → ℝ) : fokkerPlanckAdjoint b a 0 = 0 := by
  ext x; simp

@[simp] lemma fokkerPlanckAdjoint_zero_zero (p : ℝ → ℝ) : fokkerPlanckAdjoint 0 0 p = 0 := by
  ext x; simp

/-- Scalar homogeneity of `ProbabilityTheory.fokkerPlanckAdjoint` in the pair $(b, a)$. -/
theorem fokkerPlanckAdjoint_smul_left (c : ℝ) (b a p : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckAdjoint (c • b) (c • a) p x = c * fokkerPlanckAdjoint b a p x := by
  have hb : (fun y ↦ (c • b) y * p y) = fun y ↦ c * (b y * p y) :=
    funext fun y ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have ha : (fun y ↦ (c • a) y * p y) = fun y ↦ c * (a y * p y) :=
    funext fun y ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have ha1 : deriv (fun y ↦ c * (a y * p y)) = fun y ↦ c * deriv (fun z ↦ a z * p z) y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [fokkerPlanckAdjoint_apply, fokkerPlanckAdjoint_apply, hb, ha, deriv_const_mul_field c, ha1,
    deriv_const_mul_field c]; ring

/-- Scalar homogeneity of `ProbabilityTheory.fokkerPlanckAdjoint` in the density argument $p$. -/
theorem fokkerPlanckAdjoint_const_mul (b a : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckAdjoint b a (fun y ↦ c * p y) x = c * fokkerPlanckAdjoint b a p x := by
  have hb : (fun y ↦ b y * (c * p y)) = fun y ↦ c * (b y * p y) := funext fun y ↦ by ring
  have ha : (fun y ↦ a y * (c * p y)) = fun y ↦ c * (a y * p y) := funext fun y ↦ by ring
  have ha1 : deriv (fun y ↦ c * (a y * p y)) = fun y ↦ c * deriv (fun z ↦ a z * p z) y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [fokkerPlanckAdjoint_apply, fokkerPlanckAdjoint_apply, hb, ha, deriv_const_mul_field c, ha1,
    deriv_const_mul_field c]; ring

lemma fokkerPlanckAdjoint_smul (b a : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckAdjoint b a (c • p) x = c * fokkerPlanckAdjoint b a p x :=
  fokkerPlanckAdjoint_const_mul b a c p x

/-- Negation homogeneity of `ProbabilityTheory.fokkerPlanckAdjoint` in the density argument. -/
theorem fokkerPlanckAdjoint_neg (b a p : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckAdjoint b a (-p) x = -fokkerPlanckAdjoint b a p x := by
  simpa [neg_one_smul] using fokkerPlanckAdjoint_smul b a (-1) p x

/-- Additivity of `ProbabilityTheory.fokkerPlanckAdjoint` on $C^2(\mathbb{R})$ densities when
$b \in C^1(\mathbb{R})$ and $a \in C^2(\mathbb{R})$. -/
theorem fokkerPlanckAdjoint_add {b a p q : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : ℝ) :
    fokkerPlanckAdjoint b a (p + q) x =
      fokkerPlanckAdjoint b a p x + fokkerPlanckAdjoint b a q x := by
  have hbp := ((hb.mul (hp.of_le one_le_two)).differentiable one_ne_zero) x
  have hbq := ((hb.mul (hq.of_le one_le_two)).differentiable one_ne_zero) x
  have hap : ContDiff ℝ 2 (fun y ↦ a y * p y) := ha.mul hp
  have haq : ContDiff ℝ 2 (fun y ↦ a y * q y) := ha.mul hq
  have hb_sum : (fun y ↦ b y * (p + q) y) = fun y ↦ b y * p y + b y * q y :=
    funext fun y ↦ by simp [mul_add]
  have ha_sum : (fun y ↦ a y * (p + q) y) = fun y ↦ a y * p y + a y * q y :=
    funext fun y ↦ by simp [mul_add]
  have hd1 : deriv (fun y ↦ a y * p y + a y * q y) =
      fun y ↦ deriv (fun z ↦ a z * p z) y + deriv (fun z ↦ a z * q z) y :=
    funext fun y ↦ deriv_fun_add ((hap.differentiable two_ne_zero) y)
      ((haq.differentiable two_ne_zero) y)
  rw [fokkerPlanckAdjoint_apply, fokkerPlanckAdjoint_apply, fokkerPlanckAdjoint_apply,
    hb_sum, ha_sum, deriv_fun_add hbp hbq, hd1,
    deriv_fun_add (hap.differentiable_deriv_two x) (haq.differentiable_deriv_two x)]; ring

/-- Subtraction linearity of `ProbabilityTheory.fokkerPlanckAdjoint` on $C^2(\mathbb{R})$
densities. -/
theorem fokkerPlanckAdjoint_sub {b a p q : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : ℝ) :
    fokkerPlanckAdjoint b a (p - q) x =
      fokkerPlanckAdjoint b a p x - fokkerPlanckAdjoint b a q x := by
  have hq' : ContDiff ℝ 2 (-q) := hq.neg
  rw [sub_eq_add_neg, fokkerPlanckAdjoint_add hb ha hp hq' x, fokkerPlanckAdjoint_neg,
    sub_eq_add_neg]

/-- One-dimensional Itô Fokker–Planck operator
$(\mathcal{A}^*_{b,\sigma} p)(x) = (\mathcal{L}^*_{b,\sigma^2} p)(x) =
-(b p)'(x) + \frac{1}{2}\,(\sigma^2 p)''(x)$ associated with drift $b$ and volatility $\sigma$. -/
noncomputable def itoFokkerPlanckAdjoint (b σ p : ℝ → ℝ) (x : ℝ) : ℝ :=
  fokkerPlanckAdjoint b (fun y ↦ σ y ^ 2) p x

lemma itoFokkerPlanckAdjoint_def (b σ p : ℝ → ℝ) :
    itoFokkerPlanckAdjoint b σ p =
      fun x ↦ -deriv (fun y ↦ b y * p y) x +
        (1 / 2 : ℝ) * deriv (deriv (fun y ↦ σ y ^ 2 * p y)) x := rfl

lemma itoFokkerPlanckAdjoint_eq_fokkerPlanckAdjoint (b σ p : ℝ → ℝ) :
    itoFokkerPlanckAdjoint b σ p = fokkerPlanckAdjoint b (fun y ↦ σ y ^ 2) p := rfl

@[simp, grind =] lemma itoFokkerPlanckAdjoint_apply (b σ p : ℝ → ℝ) (x : ℝ) :
    itoFokkerPlanckAdjoint b σ p x =
      -deriv (fun y ↦ b y * p y) x + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ σ y ^ 2 * p y)) x := rfl

@[simp] lemma itoFokkerPlanckAdjoint_zero (b σ : ℝ → ℝ) : itoFokkerPlanckAdjoint b σ 0 = 0 :=
  fokkerPlanckAdjoint_zero b (fun y ↦ σ y ^ 2)

@[simp] lemma itoFokkerPlanckAdjoint_zero_zero (p : ℝ → ℝ) : itoFokkerPlanckAdjoint 0 0 p = 0 := by
  ext x; simp

/-- Sign invariance of `ProbabilityTheory.itoFokkerPlanckAdjoint` under $\sigma \mapsto -\sigma$. -/
@[simp] theorem itoFokkerPlanckAdjoint_neg_vol (b σ : ℝ → ℝ) :
    itoFokkerPlanckAdjoint b (-σ) = itoFokkerPlanckAdjoint b σ := by ext p x; simp

/-- Nonnegative time-rescaling homogeneity of `ProbabilityTheory.itoFokkerPlanckAdjoint`. -/
theorem itoFokkerPlanckAdjoint_smul_left {c : ℝ} (hc : 0 ≤ c) (b σ p : ℝ → ℝ) (x : ℝ) :
    itoFokkerPlanckAdjoint (c • b) (fun y ↦ √c * σ y) p x =
      c * itoFokkerPlanckAdjoint b σ p x := by
  have hsq : (fun y ↦ (√c * σ y) ^ 2) = c • fun y ↦ σ y ^ 2 :=
    funext fun y ↦ by rw [mul_pow, Real.sq_sqrt hc]; rfl
  rw [itoFokkerPlanckAdjoint_eq_fokkerPlanckAdjoint, hsq,
    fokkerPlanckAdjoint_smul_left, itoFokkerPlanckAdjoint_eq_fokkerPlanckAdjoint]

/-- Scalar homogeneity of `ProbabilityTheory.itoFokkerPlanckAdjoint` in the density argument $p$. -/
theorem itoFokkerPlanckAdjoint_const_mul (b σ : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    itoFokkerPlanckAdjoint b σ (fun y ↦ c * p y) x = c * itoFokkerPlanckAdjoint b σ p x :=
  fokkerPlanckAdjoint_const_mul b (fun y ↦ σ y ^ 2) c p x

lemma itoFokkerPlanckAdjoint_smul (b σ : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    itoFokkerPlanckAdjoint b σ (c • p) x = c * itoFokkerPlanckAdjoint b σ p x :=
  itoFokkerPlanckAdjoint_const_mul b σ c p x

/-- Negation homogeneity of `ProbabilityTheory.itoFokkerPlanckAdjoint` in the density argument. -/
theorem itoFokkerPlanckAdjoint_neg (b σ p : ℝ → ℝ) (x : ℝ) :
    itoFokkerPlanckAdjoint b σ (-p) x = -itoFokkerPlanckAdjoint b σ p x :=
  fokkerPlanckAdjoint_neg b (fun y ↦ σ y ^ 2) p x

/-- Additivity of `ProbabilityTheory.itoFokkerPlanckAdjoint` on $C^2(\mathbb{R})$ densities when
$b \in C^1(\mathbb{R})$ and $\sigma \in C^2(\mathbb{R})$. -/
theorem itoFokkerPlanckAdjoint_add {b σ p q : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 2 σ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : ℝ) :
    itoFokkerPlanckAdjoint b σ (p + q) x =
      itoFokkerPlanckAdjoint b σ p x + itoFokkerPlanckAdjoint b σ q x :=
  fokkerPlanckAdjoint_add hb (hσ.pow 2) hp hq x

/-- Subtraction linearity of `ProbabilityTheory.itoFokkerPlanckAdjoint` on $C^2(\mathbb{R})$
densities. -/
theorem itoFokkerPlanckAdjoint_sub {b σ p q : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 2 σ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : ℝ) :
    itoFokkerPlanckAdjoint b σ (p - q) x =
      itoFokkerPlanckAdjoint b σ p x - itoFokkerPlanckAdjoint b σ q x :=
  fokkerPlanckAdjoint_sub hb (hσ.pow 2) hp hq x

end OneDimensionalOperators

/-! ### 2. One-Dimensional Stationary Speed Weight and Normalized Speed Density -/

section StationarySpeedDefinitions

/-- Unnormalized one-dimensional stationary speed weight
$w_{b,\sigma,x_0}(x) = \sigma(x)^{-2}
\exp\bigl(\int_{x_0}^x \frac{2 b(y)}{\sigma(y)^2}\,\mathrm{d}y\bigr)$ at basepoint $x_0$. -/
noncomputable def stationarySpeedWeight (b σ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  (σ x ^ 2)⁻¹ * Real.exp (∫ y in x₀..x, 2 * b y / σ y ^ 2)

lemma stationarySpeedWeight_def (b σ : ℝ → ℝ) (x₀ : ℝ) :
    stationarySpeedWeight b σ x₀ =
      fun x ↦ (σ x ^ 2)⁻¹ * Real.exp (∫ y in x₀..x, 2 * b y / σ y ^ 2) := rfl

@[simp, grind =] lemma stationarySpeedWeight_apply (b σ : ℝ → ℝ) (x₀ x : ℝ) :
    stationarySpeedWeight b σ x₀ x =
      (σ x ^ 2)⁻¹ * Real.exp (∫ y in x₀..x, 2 * b y / σ y ^ 2) := rfl

@[simp] lemma stationarySpeedWeight_neg_vol (b σ : ℝ → ℝ) (x₀ : ℝ) :
    stationarySpeedWeight b (-σ) x₀ = stationarySpeedWeight b σ x₀ := by ext x; simp

/-- Normalized one-dimensional stationary speed density
$p_{b,\sigma,x_0}(x) = w_{b,\sigma,x_0}(x) / \int_{\mathbb{R}} w_{b,\sigma,x_0}(z)\,\mathrm{d}z$
with respect to Lebesgue measure on $\mathbb{R}$. -/
noncomputable def stationarySpeedDensity (b σ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  stationarySpeedWeight b σ x₀ x / ∫ z, stationarySpeedWeight b σ x₀ z

lemma stationarySpeedDensity_def (b σ : ℝ → ℝ) (x₀ : ℝ) :
    stationarySpeedDensity b σ x₀ =
      fun x ↦ stationarySpeedWeight b σ x₀ x / ∫ z, stationarySpeedWeight b σ x₀ z := rfl

@[simp, grind =] lemma stationarySpeedDensity_apply (b σ : ℝ → ℝ) (x₀ x : ℝ) :
    stationarySpeedDensity b σ x₀ x =
      stationarySpeedWeight b σ x₀ x / ∫ z, stationarySpeedWeight b σ x₀ z := rfl

@[simp] lemma stationarySpeedDensity_neg_vol (b σ : ℝ → ℝ) (x₀ : ℝ) :
    stationarySpeedDensity b (-σ) x₀ = stationarySpeedDensity b σ x₀ := by ext x; simp

end StationarySpeedDefinitions

/-! ### 3. Multivariate Fokker–Planck Operator and Gradient-Gibbs Equilibrium -/

section MultivariateAdjointDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-coordinate multivariate Fokker–Planck (forward Kolmogorov) operator on
$\iota \to \mathbb{R}$:
$(\mathcal{L}^*_{b,A} p)(x) = -\sum_{i \in \iota} \partial_i(b_i p)(x) +
\frac{1}{2} \sum_{i, j \in \iota} \partial_i \partial_j(A_{ij} p)(x)$. -/
noncomputable def multivariateFokkerPlanckAdjoint
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  -∑ i, coordPartial i (fun y ↦ b y i * p y) x +
    (1 / 2 : ℝ) * ∑ i, ∑ j, coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x

lemma multivariateFokkerPlanckAdjoint_def
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) :
    multivariateFokkerPlanckAdjoint b A p = fun x ↦
      -∑ i, coordPartial i (fun y ↦ b y i * p y) x +
        (1 / 2 : ℝ) * ∑ i, ∑ j, coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x := rfl

@[simp, grind =] lemma multivariateFokkerPlanckAdjoint_apply
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint b A p x =
      -∑ i, coordPartial i (fun y ↦ b y i * p y) x +
        (1 / 2 : ℝ) * ∑ i, ∑ j, coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x := rfl

@[simp] lemma multivariateFokkerPlanckAdjoint_zero
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) :
    multivariateFokkerPlanckAdjoint b A 0 = 0 := by
  have hz : ∀ j : ι, coordPartial j (fun _ : ι → ℝ ↦ (0 : ℝ)) = 0 :=
    fun j ↦ funext fun y ↦ coordPartial_const j 0 y
  ext x; simp [hz]

@[simp] lemma multivariateFokkerPlanckAdjoint_zero_zero (p : (ι → ℝ) → ℝ) :
    multivariateFokkerPlanckAdjoint (0 : (ι → ℝ) → ι → ℝ) (0 : (ι → ℝ) → Matrix ι ι ℝ) p = 0 := by
  have hz : ∀ j : ι, coordPartial j (fun _ : ι → ℝ ↦ (0 : ℝ)) = 0 :=
    fun j ↦ funext fun y ↦ coordPartial_const j 0 y
  ext x; simp [hz]

end MultivariateAdjointDefs

section GradientAndIsotropicDefs

variable {ι : Type*} [DecidableEq ι]

/-- Negative coordinate gradient drift vector field $b_\Phi(x)_i = -\partial_i \Phi(x)$ associated
with a scalar potential $\Phi : (\iota \to \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def gradientDrift (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ := -coordPartial i Φ x

lemma gradientDrift_def (Φ : (ι → ℝ) → ℝ) : gradientDrift Φ = fun x i ↦ -coordPartial i Φ x := rfl

@[simp, grind =] lemma gradientDrift_apply (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) :
    gradientDrift Φ x i = -coordPartial i Φ x := rfl

@[simp] lemma gradientDrift_const (c : ℝ) : gradientDrift (fun _ : ι → ℝ ↦ c) = 0 := by
  ext x i; simp

@[simp] lemma gradientDrift_zero : gradientDrift (0 : (ι → ℝ) → ℝ) = 0 := gradientDrift_const 0

/-- Constant isotropic diffusion covariance matrix field $A_\sigma(x) = \sigma^2 I_\iota$ on
$\iota \to \mathbb{R}$. -/
def isotropicDiffusionMatrix (σ : ℝ) : (ι → ℝ) → Matrix ι ι ℝ := fun _ ↦ σ ^ 2 • (1 : Matrix ι ι ℝ)

lemma isotropicDiffusionMatrix_def (σ : ℝ) :
    isotropicDiffusionMatrix (ι := ι) σ = fun _ ↦ σ ^ 2 • (1 : Matrix ι ι ℝ) := rfl

@[simp, grind =] lemma isotropicDiffusionMatrix_apply (σ : ℝ) (x : ι → ℝ) :
    isotropicDiffusionMatrix σ x = σ ^ 2 • (1 : Matrix ι ι ℝ) := rfl

@[simp] lemma isotropicDiffusionMatrix_zero : isotropicDiffusionMatrix (ι := ι) 0 = 0 := by
  ext x i j; simp

@[simp] lemma isotropicDiffusionMatrix_neg (σ : ℝ) :
    isotropicDiffusionMatrix (ι := ι) (-σ) = isotropicDiffusionMatrix σ := by ext x i j; simp

end GradientAndIsotropicDefs

section GibbsWeightDefs

variable {ι : Type*}

/-- Unnormalized Boltzmann–Gibbs weight
$w^{\mathrm{Gibbs}}_{\Phi,\sigma}(x) = \exp(-2 \Phi(x) / \sigma^2)$ on $\iota \to \mathbb{R}$. -/
noncomputable def gibbsStationaryWeight (Φ : (ι → ℝ) → ℝ) (σ : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(2 * Φ x / σ ^ 2))

lemma gibbsStationaryWeight_def (Φ : (ι → ℝ) → ℝ) (σ : ℝ) :
    gibbsStationaryWeight Φ σ = fun x ↦ Real.exp (-(2 * Φ x / σ ^ 2)) := rfl

@[simp, grind =] lemma gibbsStationaryWeight_apply (Φ : (ι → ℝ) → ℝ) (σ : ℝ) (x : ι → ℝ) :
    gibbsStationaryWeight Φ σ x = Real.exp (-(2 * Φ x / σ ^ 2)) := rfl

@[simp] lemma gibbsStationaryWeight_zero_potential (σ : ℝ) :
    gibbsStationaryWeight (0 : (ι → ℝ) → ℝ) σ = fun _ ↦ 1 := by ext x; simp

@[simp] lemma gibbsStationaryWeight_neg_vol (Φ : (ι → ℝ) → ℝ) (σ : ℝ) :
    gibbsStationaryWeight Φ (-σ) = gibbsStationaryWeight Φ σ := by ext x; simp

end GibbsWeightDefs

section GibbsDensityDefs

variable {ι : Type*} [Fintype ι]

/-- Normalized Boltzmann–Gibbs stationary density
$p^{\mathrm{Gibbs}}_{\Phi,\sigma}(x) = w^{\mathrm{Gibbs}}_{\Phi,\sigma}(x) /
\int_{\mathbb{R}^\iota} w^{\mathrm{Gibbs}}_{\Phi,\sigma}(y)\,\mathrm{d}y$ on
$\iota \to \mathbb{R}$. -/
noncomputable def gibbsStationaryDensity (Φ : (ι → ℝ) → ℝ) (σ : ℝ) (x : ι → ℝ) : ℝ :=
  gibbsStationaryWeight Φ σ x / ∫ y, gibbsStationaryWeight Φ σ y

lemma gibbsStationaryDensity_def (Φ : (ι → ℝ) → ℝ) (σ : ℝ) :
    gibbsStationaryDensity Φ σ =
      fun x ↦ gibbsStationaryWeight Φ σ x / ∫ y, gibbsStationaryWeight Φ σ y := rfl

@[simp, grind =] lemma gibbsStationaryDensity_apply (Φ : (ι → ℝ) → ℝ) (σ : ℝ) (x : ι → ℝ) :
    gibbsStationaryDensity Φ σ x =
      gibbsStationaryWeight Φ σ x / ∫ y, gibbsStationaryWeight Φ σ y := rfl

@[simp] lemma gibbsStationaryDensity_neg_vol (Φ : (ι → ℝ) → ℝ) (σ : ℝ) :
    gibbsStationaryDensity Φ (-σ) = gibbsStationaryDensity Φ σ := by ext x; simp

end GibbsDensityDefs

/-! ### 4. One-Dimensional Fokker–Planck Duality, Speed-Density Stationarity, and Drift Inversion -/

section OneDimensionalStationarity

/-- Divergence-form representation $(\mathcal{L}^*_{b,a} p)(x) = -(\mathcal{J}_{b,a}(p))'(x)$ of
`fokkerPlanckAdjoint` for $b \in C^1(\mathbb{R})$ and $a, p \in C^2(\mathbb{R})$. -/
theorem fokkerPlanckAdjoint_eq_neg_deriv_probabilityCurrent {b a p : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a) (hp : ContDiff ℝ 2 p) (x : ℝ) :
    fokkerPlanckAdjoint b a p x = -deriv (probabilityCurrent b a p) x := by
  have hbp := ((hb.mul (hp.of_le one_le_two)).differentiable one_ne_zero) x
  have hap := ((ha.mul hp).differentiable_deriv_two x).const_mul (1 / 2 : ℝ)
  rw [probabilityCurrent_def, deriv_fun_sub hbp hap, deriv_const_mul_field (1 / 2 : ℝ),
    fokkerPlanckAdjoint_apply]; ring

private lemma hasCompactSupport_deriv_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (deriv f) := by
  refine hf.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport f))
  intro x hx; by_contra hnx
  have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnx
  exact hx (by rw [h0.deriv_eq, deriv_zero]; rfl)

private lemma integral_deriv_mul_eq_neg_of_hasCompactSupport {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hsupp : HasCompactSupport F) :
    ∫ x, deriv F x * G x = -∫ x, F x * deriv G x := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hG_diff : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hsupp_dF := hasCompactSupport_deriv_of_hasCompactSupport hsupp
  have hFG : Integrable (fun x ↦ F x * G x) volume :=
    (hF.continuous.mul hG.continuous).integrable_of_hasCompactSupport hsupp.mul_right
  have hdFG : Integrable (fun x ↦ deriv F x * G x) volume :=
    ((hF.continuous_deriv le_rfl).mul hG.continuous).integrable_of_hasCompactSupport
      hsupp_dF.mul_right
  have hFdG : Integrable (fun x ↦ F x * deriv G x) volume :=
    (hF.continuous.mul (hG.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hzero : ∫ x, (deriv F x * G x + F x * deriv G x) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x ↦ (hF_diff x).hasDerivAt.mul (hG_diff x).hasDerivAt) (hdFG.add hFdG) hFG
  rw [integral_add hdFG hFdG] at hzero; linarith

/-- One-dimensional $L^2(\mathbb{R})$ integration-by-parts duality between `diffusionGenerator` and
`fokkerPlanckAdjoint` on compactly supported $C^2(\mathbb{R})$ observables. -/
theorem integral_diffusionGenerator_mul_eq_integral_mul_fokkerPlanckAdjoint {b a p u : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a) (hp : ContDiff ℝ 2 p) (hu : ContDiff ℝ 2 u)
    (hsupp : HasCompactSupport u) :
    ∫ x, diffusionGenerator b a u x * p x = ∫ x, u x * fokkerPlanckAdjoint b a p x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hdu1 : ContDiff ℝ 1 (deriv u) :=
    (contDiff_succ_iff_deriv.mp (hu : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u)).2.2
  have hbp : ContDiff ℝ 1 (fun x ↦ b x * p x) := hb.mul (hp.of_le one_le_two)
  have hap : ContDiff ℝ 2 (fun x ↦ a x * p x) := ha.mul hp
  have hdap : ContDiff ℝ 1 (deriv (fun x ↦ a x * p x)) :=
    (contDiff_succ_iff_deriv.mp (hap : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _)).2.2
  have hsupp_du := hasCompactSupport_deriv_of_hasCompactSupport hsupp
  have hsupp_d2u := hasCompactSupport_deriv_of_hasCompactSupport hsupp_du
  have hibp1 := integral_deriv_mul_eq_neg_of_hasCompactSupport hu1 hbp hsupp
  have hibp2 : ∫ x, deriv (deriv u) x * (a x * p x) =
      ∫ x, u x * deriv (deriv (fun y ↦ a y * p y)) x := by
    rw [integral_deriv_mul_eq_neg_of_hasCompactSupport hdu1 (hap.of_le one_le_two) hsupp_du,
      integral_deriv_mul_eq_neg_of_hasCompactSupport hu1 hdap hsupp, neg_neg]
  have hint_l1 : Integrable (fun x ↦ deriv u x * (b x * p x)) volume :=
    (hdu1.continuous.mul hbp.continuous).integrable_of_hasCompactSupport hsupp_du.mul_right
  have hint_l2 : Integrable (fun x ↦ (1 / 2 : ℝ) * (deriv (deriv u) x * (a x * p x))) volume :=
    (((hdu1.continuous_deriv le_rfl).mul
      hap.continuous).integrable_of_hasCompactSupport hsupp_d2u.mul_right).const_mul (1 / 2 : ℝ)
  have hint_r1 : Integrable (fun x ↦ -(u x * deriv (fun y ↦ b y * p y) x)) volume :=
    ((hu1.continuous.mul
      (hbp.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hsupp.mul_right).fun_neg
  have hint_r2 :
      Integrable (fun x ↦ (1 / 2 : ℝ) * (u x * deriv (deriv (fun y ↦ a y * p y)) x)) volume :=
    ((hu1.continuous.mul
      (hdap.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hsupp.mul_right).const_mul
      (1 / 2 : ℝ)
  have hlhs : (fun x ↦ diffusionGenerator b a u x * p x) =
      fun x ↦ deriv u x * (b x * p x) + (1 / 2 : ℝ) * (deriv (deriv u) x * (a x * p x)) :=
    funext fun x ↦ by rw [diffusionGenerator_apply]; ring
  have hrhs : (fun x ↦ u x * fokkerPlanckAdjoint b a p x) =
      fun x ↦ -(u x * deriv (fun y ↦ b y * p y) x) +
        (1 / 2 : ℝ) * (u x * deriv (deriv (fun y ↦ a y * p y)) x) :=
    funext fun x ↦ by rw [fokkerPlanckAdjoint_apply]; ring
  rw [hlhs, hrhs, integral_add hint_l1 hint_l2, integral_add hint_r1 hint_r2,
    integral_const_mul, integral_neg, integral_const_mul, hibp1, hibp2]

/-- One-dimensional $L^2(\mathbb{R})$ integration-by-parts duality between `itoGenerator` and
`itoFokkerPlanckAdjoint` on compactly supported $C^2(\mathbb{R})$ observables. -/
theorem integral_itoGenerator_mul_eq_integral_mul_itoFokkerPlanckAdjoint {b σ p u : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 2 σ) (hp : ContDiff ℝ 2 p) (hu : ContDiff ℝ 2 u)
    (hsupp : HasCompactSupport u) :
    ∫ x, itoGenerator b σ u x * p x = ∫ x, u x * itoFokkerPlanckAdjoint b σ p x :=
  integral_diffusionGenerator_mul_eq_integral_mul_fokkerPlanckAdjoint hb (hσ.pow 2) hp hu hsupp

/-- Exact identity $w_{b,\sigma,x_0}(x) = \frac{1}{2}\,m_{b,\sigma^2,x_0}(x)$ relating
`stationarySpeedWeight` to half of Feller's `speedDensity`. -/
theorem stationarySpeedWeight_eq_half_speedDensity (b σ : ℝ → ℝ) (x₀ x : ℝ) :
    stationarySpeedWeight b σ x₀ x = (1 / 2 : ℝ) * speedDensity b (fun y ↦ σ y ^ 2) x₀ x := by
  rw [stationarySpeedWeight_apply, speedDensity_apply, scaleDeriv_apply, Real.exp_neg,
    div_eq_mul_inv (2 : ℝ), mul_inv, inv_inv]; ring

/-- Unconditional nonnegativity of `ProbabilityTheory.stationarySpeedWeight`. -/
lemma stationarySpeedWeight_nonneg (b σ : ℝ → ℝ) (x₀ x : ℝ) :
    0 ≤ stationarySpeedWeight b σ x₀ x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg (σ x))) (Real.exp_pos _).le

/-- Strict positivity $w_{b,\sigma,x_0}(x) > 0$ whenever $\sigma(x) \ne 0$. -/
theorem stationarySpeedWeight_pos (b : ℝ → ℝ) {σ : ℝ → ℝ} (x₀ : ℝ) {x : ℝ} (hσ : σ x ≠ 0) :
    0 < stationarySpeedWeight b σ x₀ x :=
  mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hσ)) (Real.exp_pos _)

/-- Continuity of `stationarySpeedWeight` when $b, \sigma$ are continuous and $\sigma$ is nowhere
zero. -/
theorem continuous_stationarySpeedWeight {b σ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ)
    (hσ_ne : ∀ x, σ x ≠ 0) (x₀ : ℝ) :
    Continuous (stationarySpeedWeight b σ x₀) := by
  have hσ2 : Continuous (fun x ↦ σ x ^ 2) := hσ.pow 2
  rw [funext (stationarySpeedWeight_eq_half_speedDensity b σ x₀)]
  exact continuous_const.mul
    (continuous_speedDensity hb hσ2 (fun x ↦ sq_pos_of_ne_zero (hσ_ne x)) x₀)

/-- $C^2(\mathbb{R})$ smoothness of `stationarySpeedWeight` when $b \in C^1(\mathbb{R})$,
$\sigma \in C^2(\mathbb{R})$, and $\sigma$ is nowhere zero. -/
theorem contDiff_two_stationarySpeedWeight {b σ : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hσ : ContDiff ℝ 2 σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ : ℝ) :
    ContDiff ℝ 2 (stationarySpeedWeight b σ x₀) := by
  have hσ2 : ContDiff ℝ 2 (fun x ↦ σ x ^ 2) := hσ.pow 2
  have hσ2_ne : ∀ x, σ x ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (hσ_ne x)
  have hq : ContDiff ℝ 1 (fun y ↦ 2 * b y / σ y ^ 2) :=
    (contDiff_const.mul hb).div (hσ2.of_le one_le_two) hσ2_ne
  have hQ_deriv : ∀ x, HasDerivAt (fun z ↦ ∫ y in x₀..z, 2 * b y / σ y ^ 2)
      (2 * b x / σ x ^ 2) x :=
    fun x ↦ (hq.continuous.integral_hasStrictDerivAt x₀ x).hasDerivAt
  have hQ : ContDiff ℝ 2 (fun x ↦ ∫ y in x₀..x, 2 * b y / σ y ^ 2) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hQ_deriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun z ↦ ∫ y in x₀..z, 2 * b y / σ y ^ 2) = fun y ↦ 2 * b y / σ y ^ 2 from
      funext fun x ↦ (hQ_deriv x).deriv]; exact hq
  exact (hσ2.inv hσ2_ne).mul (Real.contDiff_exp.comp hQ)

/-- Zero-flux identity $\mathcal{J}_{b,\sigma^2}(w_{b,\sigma,x_0})(x) = 0$ under continuous
coefficients with $\sigma$ nowhere vanishing. -/
theorem probabilityCurrent_stationarySpeedWeight {b σ : ℝ → ℝ} (hb : Continuous b)
    (hσ : Continuous σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ x : ℝ) :
    probabilityCurrent b (fun y ↦ σ y ^ 2) (stationarySpeedWeight b σ x₀) x = 0 := by
  have hmul : (fun y ↦ σ y ^ 2 * stationarySpeedWeight b σ x₀ y) =
      fun y ↦ Real.exp (∫ u in x₀..y, 2 * b u / σ u ^ 2) := funext fun y ↦ by
    rw [stationarySpeedWeight_apply, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hσ_ne y)),
      one_mul]
  have hq_cont : Continuous (fun u ↦ 2 * b u / σ u ^ 2) :=
    (continuous_const.mul hb).div (hσ.pow 2) fun u ↦ pow_ne_zero 2 (hσ_ne u)
  have hd := (hq_cont.integral_hasStrictDerivAt x₀ x).hasDerivAt.exp
  rw [probabilityCurrent_apply, hmul, hd.deriv, stationarySpeedWeight_apply]
  have hσ2 : σ x ^ 2 ≠ 0 := pow_ne_zero 2 (hσ_ne x)
  field_simp [hσ2]; ring

/-- Pointwise stationarity $(\mathcal{A}^*_{b,\sigma} w_{b,\sigma,x_0})(x) = 0$ when
$b \in C^1(\mathbb{R})$, $\sigma \in C^2(\mathbb{R})$, and $\sigma$ is nowhere zero. -/
theorem itoFokkerPlanckAdjoint_stationarySpeedWeight {b σ : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hσ : ContDiff ℝ 2 σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ x : ℝ) :
    itoFokkerPlanckAdjoint b σ (stationarySpeedWeight b σ x₀) x = 0 := by
  have hσ2 : ContDiff ℝ 2 (fun y ↦ σ y ^ 2) := hσ.pow 2
  rw [itoFokkerPlanckAdjoint_eq_fokkerPlanckAdjoint,
    fokkerPlanckAdjoint_eq_neg_deriv_probabilityCurrent hb hσ2
      (contDiff_two_stationarySpeedWeight hb hσ hσ_ne x₀) x,
    show probabilityCurrent b (fun y ↦ σ y ^ 2) (stationarySpeedWeight b σ x₀) = fun _ ↦ 0 from
      funext (probabilityCurrent_stationarySpeedWeight hb.continuous hσ.continuous hσ_ne x₀),
    deriv_const, neg_zero]

/-- Strict positivity $\int_{\mathbb{R}} w_{b,\sigma,x_0}(z)\,\mathrm{d}z > 0$ when $\sigma$ is
nowhere zero and $w_{b,\sigma,x_0}$ is Lebesgue integrable. -/
theorem integral_stationarySpeedWeight_pos {b σ : ℝ → ℝ} (hσ_ne : ∀ x, σ x ≠ 0) {x₀ : ℝ}
    (hw : Integrable (stationarySpeedWeight b σ x₀) volume) :
    0 < ∫ z, stationarySpeedWeight b σ x₀ z := by
  have hsupp : Function.support (stationarySpeedWeight b σ x₀) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (stationarySpeedWeight_pos b x₀ (hσ_ne x)).ne'
  rw [integral_pos_iff_support_of_nonneg (stationarySpeedWeight_nonneg b σ x₀) hw, hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Strict positivity $p_{b,\sigma,x_0}(x) > 0$ when $\sigma$ is nowhere zero and
$w_{b,\sigma,x_0}$ is Lebesgue integrable. -/
theorem stationarySpeedDensity_pos {b σ : ℝ → ℝ} (hσ_ne : ∀ x, σ x ≠ 0) {x₀ : ℝ}
    (hw : Integrable (stationarySpeedWeight b σ x₀) volume) (x : ℝ) :
    0 < stationarySpeedDensity b σ x₀ x :=
  div_pos (stationarySpeedWeight_pos b x₀ (hσ_ne x)) (integral_stationarySpeedWeight_pos hσ_ne hw)

/-- Unit normalization $\int_{\mathbb{R}} p_{b,\sigma,x_0}(x)\,\mathrm{d}x = 1$ when $\sigma$ is
nowhere zero and $w_{b,\sigma,x_0}$ is Lebesgue integrable. -/
theorem integral_stationarySpeedDensity {b σ : ℝ → ℝ} (hσ_ne : ∀ x, σ x ≠ 0) {x₀ : ℝ}
    (hw : Integrable (stationarySpeedWeight b σ x₀) volume) :
    ∫ x, stationarySpeedDensity b σ x₀ x = 1 := by
  rw [stationarySpeedDensity_def, integral_div,
    div_self (integral_stationarySpeedWeight_pos hσ_ne hw).ne']

/-- When $\sigma$ is nowhere zero and $w_{b,\sigma,x_0}$ is Lebesgue integrable,
`stationarySpeedDensity` is a Lebesgue probability density on $\mathbb{R}$. -/
theorem isProbDensity_stationarySpeedDensity {b σ : ℝ → ℝ} (hσ_ne : ∀ x, σ x ≠ 0) {x₀ : ℝ}
    (hw : Integrable (stationarySpeedWeight b σ x₀) volume) :
    InformationTheory.IsProbDensity volume (stationarySpeedDensity b σ x₀) := by
  have hint := hw.div_const (∫ z, stationarySpeedWeight b σ x₀ z)
  exact InformationTheory.isProbDensity_iff.mpr ⟨hint.aemeasurable,
    ae_of_all _ fun x ↦ (stationarySpeedDensity_pos hσ_ne hw x).le,
    hint, integral_stationarySpeedDensity hσ_ne hw⟩

/-- Vanishing probability current $\mathcal{J}_{b,\sigma^2}(p_{b,\sigma,x_0})(x) = 0$ under
continuous coefficients with $\sigma$ nowhere zero. -/
theorem probabilityCurrent_stationarySpeedDensity {b σ : ℝ → ℝ} (hb : Continuous b)
    (hσ : Continuous σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ x : ℝ) :
    probabilityCurrent b (fun y ↦ σ y ^ 2) (stationarySpeedDensity b σ x₀) x = 0 := by
  have hmul : stationarySpeedDensity b σ x₀ =
      fun y ↦ (∫ z, stationarySpeedWeight b σ x₀ z)⁻¹ * stationarySpeedWeight b σ x₀ y :=
    funext fun y ↦ by rw [stationarySpeedDensity_apply, div_eq_inv_mul]
  rw [hmul, probabilityCurrent_const_mul, probabilityCurrent_stationarySpeedWeight hb hσ hσ_ne,
    mul_zero]

/-- Pointwise Itô Fokker–Planck stationarity $(\mathcal{A}^*_{b,\sigma} p_{b,\sigma,x_0})(x) = 0$
when $b \in C^1(\mathbb{R})$, $\sigma \in C^2(\mathbb{R})$, and $\sigma$ is nowhere zero. -/
theorem itoFokkerPlanckAdjoint_stationarySpeedDensity {b σ : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hσ : ContDiff ℝ 2 σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ x : ℝ) :
    itoFokkerPlanckAdjoint b σ (stationarySpeedDensity b σ x₀) x = 0 := by
  have hmul : stationarySpeedDensity b σ x₀ =
      fun y ↦ (∫ z, stationarySpeedWeight b σ x₀ z)⁻¹ * stationarySpeedWeight b σ x₀ y :=
    funext fun y ↦ by rw [stationarySpeedDensity_apply, div_eq_inv_mul]
  rw [hmul, itoFokkerPlanckAdjoint_const_mul,
    itoFokkerPlanckAdjoint_stationarySpeedWeight hb hσ hσ_ne, mul_zero]

/-- Basepoint shift identity
$w_{b,\sigma,x_1}(x) = \exp\bigl(\int_{x_1}^{x_0} \frac{2 b(y)}{\sigma(y)^2}\,\mathrm{d}y\bigr)\,
w_{b,\sigma,x_0}(x)$ for `stationarySpeedWeight`. -/
theorem stationarySpeedWeight_basepoint_shift {b σ : ℝ → ℝ} (hb : Continuous b)
    (hσ : Continuous σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ x₁ x : ℝ) :
    stationarySpeedWeight b σ x₁ x =
      Real.exp (∫ y in x₁..x₀, 2 * b y / σ y ^ 2) * stationarySpeedWeight b σ x₀ x := by
  have hσ2 : Continuous (fun y ↦ σ y ^ 2) := hσ.pow 2
  rw [stationarySpeedWeight_eq_half_speedDensity, stationarySpeedWeight_eq_half_speedDensity,
    speedDensity_basepoint_shift hb hσ2 (fun y ↦ sq_pos_of_ne_zero (hσ_ne y)) x₀ x₁ x,
    intervalIntegral.integral_symm x₀ x₁, Real.exp_neg, div_eq_mul_inv]; ring

/-- Basepoint invariance $p_{b,\sigma,x_1} = p_{b,\sigma,x_0}$ of `stationarySpeedDensity` under
continuous coefficients with $\sigma$ nowhere zero. -/
theorem stationarySpeedDensity_basepoint_invariant {b σ : ℝ → ℝ} (hb : Continuous b)
    (hσ : Continuous σ) (hσ_ne : ∀ x, σ x ≠ 0) (x₀ x₁ : ℝ) :
    stationarySpeedDensity b σ x₁ = stationarySpeedDensity b σ x₀ := by
  set c := Real.exp (∫ y in x₁..x₀, 2 * b y / σ y ^ 2)
  have hshift : stationarySpeedWeight b σ x₁ = fun z ↦ c * stationarySpeedWeight b σ x₀ z :=
    funext (stationarySpeedWeight_basepoint_shift hb hσ hσ_ne x₀ x₁)
  ext x
  rw [stationarySpeedDensity_apply, stationarySpeedDensity_apply, hshift, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Pointwise equivalence between vanishing probability current $\mathcal{J}_{b,a}(p)(x) = 0$ and
the drift formula $b(x) = \frac{(a p)'(x)}{2 p(x)}$ whenever $p(x) \ne 0$. -/
theorem probabilityCurrent_eq_zero_iff (b a : ℝ → ℝ) {p : ℝ → ℝ} {x : ℝ} (hp : p x ≠ 0) :
    probabilityCurrent b a p x = 0 ↔ b x = deriv (fun y ↦ a y * p y) x / (2 * p x) := by
  rw [probabilityCurrent_apply, eq_div_iff (mul_ne_zero two_ne_zero hp)]
  constructor <;> intro h <;> linarith

/-- Zero-flux drift inversion for `fokkerPlanckAdjoint`: if $b \in C^1(\mathbb{R})$,
$a, p \in C^2(\mathbb{R})$ with $p > 0$, $\mathcal{L}^*_{b,a} p \equiv 0$, and
$\lim_{x \to \infty} \mathcal{J}_{b,a}(p)(x) = 0$, then $\mathcal{J}_{b,a}(p) \equiv 0$ and
$b(x) = \frac{(a p)'(x)}{2 p(x)}$ for all $x \in \mathbb{R}$. -/
theorem probabilityCurrent_eq_zero_and_drift_eq_of_fokkerPlanckAdjoint_eq_zero {b a p : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a) (hp : ContDiff ℝ 2 p) (hp_pos : ∀ x, 0 < p x)
    (hfp : ∀ x, fokkerPlanckAdjoint b a p x = 0)
    (htend : Tendsto (probabilityCurrent b a p) atTop (𝓝 0)) :
    (∀ x, probabilityCurrent b a p x = 0) ∧
      ∀ x, b x = deriv (fun y ↦ a y * p y) x / (2 * p x) := by
  have hJ_diff : Differentiable ℝ (probabilityCurrent b a p) := fun y ↦ by
    rw [probabilityCurrent_def]
    exact (((hb.mul (hp.of_le one_le_two)).differentiable one_ne_zero) y).sub
      (((ha.mul hp).differentiable_deriv_two y).const_mul (1 / 2 : ℝ))
  have hJ_deriv : ∀ y, deriv (probabilityCurrent b a p) y = 0 := fun y ↦ by
    have h := fokkerPlanckAdjoint_eq_neg_deriv_probabilityCurrent hb ha hp y
    rw [hfp y] at h; linarith
  have hJ_zero : ∀ x, probabilityCurrent b a p x = 0 := fun x ↦ by
    have hconst : probabilityCurrent b a p = fun _ ↦ probabilityCurrent b a p x :=
      funext fun y ↦ is_const_of_deriv_eq_zero hJ_diff hJ_deriv y x
    exact tendsto_nhds_unique (hconst ▸ tendsto_const_nhds (f := atTop)) htend
  exact ⟨hJ_zero, fun x ↦ (probabilityCurrent_eq_zero_iff b a (hp_pos x).ne').mp (hJ_zero x)⟩

/-- Zero-flux drift inversion specialized to `itoFokkerPlanckAdjoint`. -/
theorem probabilityCurrent_eq_zero_and_drift_eq_of_itoFokkerPlanckAdjoint_eq_zero {b σ p : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 2 σ) (hp : ContDiff ℝ 2 p) (hp_pos : ∀ x, 0 < p x)
    (hfp : ∀ x, itoFokkerPlanckAdjoint b σ p x = 0)
    (htend : Tendsto (probabilityCurrent b (fun y ↦ σ y ^ 2) p) atTop (𝓝 0)) :
    (∀ x, probabilityCurrent b (fun y ↦ σ y ^ 2) p x = 0) ∧
      ∀ x, b x = deriv (fun y ↦ σ y ^ 2 * p y) x / (2 * p x) :=
  probabilityCurrent_eq_zero_and_drift_eq_of_fokkerPlanckAdjoint_eq_zero hb (hσ.pow 2) hp hp_pos
    hfp htend

end OneDimensionalStationarity

/-! ### 5. Multivariate Fokker–Planck Duality, Scaling, and Gradient Gibbs Equilibria -/

section CoordPartialHelpers

variable {ι : Type*} [DecidableEq ι]

private lemma coordPartial_const_mul_eq (i : ι) (c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ c * f y) x = c * coordPartial i f x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]; exact deriv_const_mul_field c

private lemma hasCompactSupport_coordPartial (i : ι) {f : (ι → ℝ) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (coordPartial i f) := by
  refine hf.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport f))
  intro x hx; by_contra hnx
  have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnx
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) 0 := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ x + t • Pi.single i 1) (𝓝 0) (𝓝 x) := by
    simpa using hcont.tendsto
  have hline : (fun t : ℝ ↦ f (x + t • Pi.single i 1)) =ᶠ[𝓝 (0 : ℝ)] 0 := h0.comp_tendsto htend
  exact hx (by rw [coordPartial_apply, lineDeriv, hline.deriv_eq, deriv_zero]; rfl)

end CoordPartialHelpers

private lemma integrable_mul_of_hasCompactSupport {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hsupp : HasCompactSupport F) :
    Integrable (fun x ↦ F x * G x) volume :=
  (hF.mul hG).integrable_of_hasCompactSupport hsupp.mul_right

section MultivariateDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma contDiff_one_coordPartial_of_contDiff_two (i : ι) {g : (ι → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (coordPartial i g) := by
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hcp : coordPartial i g =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ g x) :=
    funext fun x ↦ by rw [coordPartial_apply, (hdg x).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
    (hg.fderiv_right (m := 1) le_rfl)

private lemma continuous_coordPartial_of_contDiff_one (i : ι) {g : (ι → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) : Continuous (coordPartial i g) := by
  have hdg : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcp : coordPartial i g =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ g x) :=
    funext fun x ↦ by rw [coordPartial_apply, (hdg x).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private lemma coordPartial_add_of_contDiff_one (i : ι) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ι → ℝ) :
    coordPartial i (fun y ↦ F y + G y) x = coordPartial i F x + coordPartial i G x :=
  vecFieldAct_add (fun _ ↦ Pi.single i 1) ((hF.differentiable one_ne_zero) x)
    ((hG.differentiable one_ne_zero) x)

/-- Scalar homogeneity $\mathcal{L}^*_{c b, c A} p = c\,\mathcal{L}^*_{b, A} p$ in $(b, A)$. -/
theorem multivariateFokkerPlanckAdjoint_smul_left (c : ℝ) (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint (c • b) (c • A) p x =
      c * multivariateFokkerPlanckAdjoint b A p x := by
  have hb : ∀ i : ι, coordPartial i (fun y ↦ (c • b) y i * p y) x =
      c * coordPartial i (fun y ↦ b y i * p y) x := fun i ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      coordPartial_const_mul_eq i c (fun y ↦ b y i * p y) x
  have hA : ∀ i j : ι, coordPartial i (coordPartial j (fun y ↦ (c • A) y i j * p y)) x =
      c * coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x := fun i j ↦ by
    have h1 : coordPartial j (fun y ↦ (c • A) y i j * p y) =
        fun y ↦ c * coordPartial j (fun z ↦ A z i j * p z) y := funext fun y ↦ by
      simpa only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc] using
        coordPartial_const_mul_eq j c (fun z ↦ A z i j * p z) y
    rw [h1, coordPartial_const_mul_eq]
  rw [multivariateFokkerPlanckAdjoint_apply, multivariateFokkerPlanckAdjoint_apply]
  simp_rw [hb, hA, ← Finset.mul_sum]; ring

/-- Scalar homogeneity of `multivariateFokkerPlanckAdjoint` in the density argument $p$. -/
theorem multivariateFokkerPlanckAdjoint_const_mul (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (c : ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint b A (fun y ↦ c * p y) x =
      c * multivariateFokkerPlanckAdjoint b A p x := by
  have hb : ∀ i : ι, coordPartial i (fun y ↦ b y i * (c * p y)) x =
      c * coordPartial i (fun y ↦ b y i * p y) x := fun i ↦ by
    rw [show (fun y ↦ b y i * (c * p y)) = fun y ↦ c * (b y i * p y) from funext fun _ ↦ by ring,
      coordPartial_const_mul_eq]
  have hA : ∀ i j : ι, coordPartial i (coordPartial j (fun y ↦ A y i j * (c * p y))) x =
      c * coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x := fun i j ↦ by
    have h1 : coordPartial j (fun y ↦ A y i j * (c * p y)) =
        fun y ↦ c * coordPartial j (fun z ↦ A z i j * p z) y := funext fun y ↦ by
      rw [show (fun z ↦ A z i j * (c * p z)) = fun z ↦ c * (A z i j * p z) from
        funext fun _ ↦ by ring, coordPartial_const_mul_eq]
    rw [h1, coordPartial_const_mul_eq]
  rw [multivariateFokkerPlanckAdjoint_apply, multivariateFokkerPlanckAdjoint_apply]
  simp_rw [hb, hA, ← Finset.mul_sum]; ring

lemma multivariateFokkerPlanckAdjoint_smul (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (c : ℝ) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint b A (c • p) x =
      c * multivariateFokkerPlanckAdjoint b A p x :=
  multivariateFokkerPlanckAdjoint_const_mul b A c p x

/-- Negation homogeneity of `multivariateFokkerPlanckAdjoint` in the density argument. -/
theorem multivariateFokkerPlanckAdjoint_neg (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint b A (-p) x = -multivariateFokkerPlanckAdjoint b A p x := by
  simpa [neg_one_smul] using multivariateFokkerPlanckAdjoint_smul b A (-1) p x

/-- Additivity of `multivariateFokkerPlanckAdjoint` on $C^2(\mathbb{R}^\iota)$ densities when
$b_i \in C^1(\mathbb{R}^\iota)$ and $A_{ij} \in C^2(\mathbb{R}^\iota)$. -/
theorem multivariateFokkerPlanckAdjoint_add {b : (ι → ℝ) → ι → ℝ} {A : (ι → ℝ) → Matrix ι ι ℝ}
    {p q : (ι → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ 1 (fun x ↦ b x i))
    (hA : ∀ i j, ContDiff ℝ 2 (fun x ↦ A x i j))
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint b A (p + q) x =
      multivariateFokkerPlanckAdjoint b A p x + multivariateFokkerPlanckAdjoint b A q x := by
  have hb_add : ∀ i : ι, coordPartial i (fun y ↦ b y i * (p + q) y) x =
      coordPartial i (fun y ↦ b y i * p y) x + coordPartial i (fun y ↦ b y i * q y) x := fun i ↦ by
    simpa only [Pi.add_apply, mul_add] using coordPartial_add_of_contDiff_one i
      ((hb i).mul (hp.of_le one_le_two)) ((hb i).mul (hq.of_le one_le_two)) x
  have hA_add : ∀ i j : ι, coordPartial i (coordPartial j (fun y ↦ A y i j * (p + q) y)) x =
      coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x +
        coordPartial i (coordPartial j (fun y ↦ A y i j * q y)) x := fun i j ↦ by
    have h1 : coordPartial j (fun y ↦ A y i j * (p + q) y) =
        fun y ↦ coordPartial j (fun z ↦ A z i j * p z) y +
          coordPartial j (fun z ↦ A z i j * q z) y := funext fun y ↦ by
      simpa only [Pi.add_apply, mul_add] using coordPartial_add_of_contDiff_one j
        (((hA i j).mul hp).of_le one_le_two) (((hA i j).mul hq).of_le one_le_two) y
    rw [h1]
    exact coordPartial_add_of_contDiff_one i
      (contDiff_one_coordPartial_of_contDiff_two j ((hA i j).mul hp))
      (contDiff_one_coordPartial_of_contDiff_two j ((hA i j).mul hq)) x
  rw [multivariateFokkerPlanckAdjoint_apply, multivariateFokkerPlanckAdjoint_apply,
    multivariateFokkerPlanckAdjoint_apply]
  simp_rw [hb_add, hA_add, Finset.sum_add_distrib]; ring

/-- Subtraction linearity of `multivariateFokkerPlanckAdjoint` on $C^2(\mathbb{R}^\iota)$. -/
theorem multivariateFokkerPlanckAdjoint_sub {b : (ι → ℝ) → ι → ℝ} {A : (ι → ℝ) → Matrix ι ι ℝ}
    {p q : (ι → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ 1 (fun x ↦ b x i))
    (hA : ∀ i j, ContDiff ℝ 2 (fun x ↦ A x i j))
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint b A (p - q) x =
      multivariateFokkerPlanckAdjoint b A p x - multivariateFokkerPlanckAdjoint b A q x := by
  have hq' : ContDiff ℝ 2 (-q) := hq.neg
  rw [sub_eq_add_neg, multivariateFokkerPlanckAdjoint_add hb hA hp hq' x,
    multivariateFokkerPlanckAdjoint_neg, sub_eq_add_neg]

/-- Clairaut–Schwarz symmetry $\partial_i \partial_j g(x) = \partial_j \partial_i g(x)$ of mixed
second coordinate partial derivatives on $C^2(\mathbb{R}^\iota)$. -/
theorem coordPartial_comm_of_contDiff_two (i j : ι) {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : ι → ℝ) : coordPartial i (coordPartial j g) x = coordPartial j (coordPartial i g) x := by
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hg' : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h2 : ∀ a b : ι, coordPartial a (coordPartial b g) x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    have hcb : coordPartial b g = fun y ↦ fderiv ℝ g y (Pi.single b 1) :=
      funext fun y ↦ by rw [coordPartial_apply, (hg1 y).lineDeriv_eq_fderiv]
    have hdb := (contDiff_one_coordPartial_of_contDiff_two b hg).differentiable one_ne_zero
    rw [coordPartial_apply, (hdb x).lineDeriv_eq_fderiv, hcb]
    let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have hfd : HasFDerivAt (fun y ↦ ev (fderiv ℝ g y)) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      ev.hasFDerivAt.comp x (hg' x).hasFDerivAt
    change fderiv ℝ (fun y ↦ ev (fderiv ℝ g y)) x (Pi.single a 1) = _
    rw [hfd.fderiv]; rfl
  rw [h2 i j, h2 j i]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma integral_coordPartial_mul_eq_neg_of_hasCompactSupport (i : ι) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hsupp : HasCompactSupport F) :
    ∫ x, coordPartial i F x * G x = -∫ x, F x * coordPartial i G x :=
  integral_coordPartial_mul_eq_neg i
    (hF.differentiable one_ne_zero) (hG.differentiable one_ne_zero)
    (integrable_mul_of_hasCompactSupport hF.continuous hG.continuous hsupp)
    (integrable_mul_of_hasCompactSupport (continuous_coordPartial_of_contDiff_one i hF)
      hG.continuous (hasCompactSupport_coordPartial i hsupp))
    (integrable_mul_of_hasCompactSupport hF.continuous
      (continuous_coordPartial_of_contDiff_one i hG) hsupp)

/-- Multivariate $L^2(\mathbb{R}^\iota)$ integration-by-parts duality between
`multivariateDiffusionGenerator` and `multivariateFokkerPlanckAdjoint` on compactly supported
$C^2(\mathbb{R}^\iota)$ observables. -/
theorem integral_multivariateDiffusionGenerator_mul_eq_integral_mul_multivariateFokkerPlanckAdjoint
    {b : (ι → ℝ) → ι → ℝ} {A : (ι → ℝ) → Matrix ι ι ℝ} {p u : (ι → ℝ) → ℝ}
    (hb : ∀ i, ContDiff ℝ 1 (fun x ↦ b x i))
    (hA : ∀ i j, ContDiff ℝ 2 (fun x ↦ A x i j))
    (hp : ContDiff ℝ 2 p) (hu : ContDiff ℝ 2 u) (hsupp : HasCompactSupport u) :
    ∫ x, multivariateDiffusionGenerator b A u x * p x =
      ∫ x, u x * multivariateFokkerPlanckAdjoint b A p x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hbp : ∀ i, ContDiff ℝ 1 (fun x ↦ b x i * p x) := fun i ↦ (hb i).mul (hp.of_le one_le_two)
  have hAp : ∀ i j, ContDiff ℝ 2 (fun x ↦ A x i j * p x) := fun i j ↦ (hA i j).mul hp
  have hdrift_ibp : ∀ i : ι, ∫ x, coordPartial i u x * (b x i * p x) =
      -∫ x, u x * coordPartial i (fun y ↦ b y i * p y) x := fun i ↦
    integral_coordPartial_mul_eq_neg_of_hasCompactSupport i hu1 (hbp i) hsupp
  have hdiff_ibp : ∀ i j : ι, ∫ x, coordPartial i (coordPartial j u) x * (A x i j * p x) =
      ∫ x, u x * coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x := fun i j ↦ by
    rw [integral_coordPartial_mul_eq_neg_of_hasCompactSupport i
          (contDiff_one_coordPartial_of_contDiff_two j hu) ((hAp i j).of_le one_le_two)
          (hasCompactSupport_coordPartial j hsupp),
      integral_coordPartial_mul_eq_neg_of_hasCompactSupport j hu1
        (contDiff_one_coordPartial_of_contDiff_two i (hAp i j)) hsupp, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      congrArg (u x * ·) (coordPartial_comm_of_contDiff_two j i (hAp i j) x))
  have hint_l1 := fun i ↦ integrable_mul_of_hasCompactSupport
    (continuous_coordPartial_of_contDiff_one i hu1) (hbp i).continuous
    (hasCompactSupport_coordPartial i hsupp)
  have hint_l2 := fun i j ↦ integrable_mul_of_hasCompactSupport
    (continuous_coordPartial_of_contDiff_one i (contDiff_one_coordPartial_of_contDiff_two j hu))
    (hAp i j).continuous (hasCompactSupport_coordPartial i (hasCompactSupport_coordPartial j hsupp))
  have hint_r1 := fun i ↦ integrable_mul_of_hasCompactSupport hu1.continuous
    (continuous_coordPartial_of_contDiff_one i (hbp i)) hsupp
  have hint_r2 := fun i j ↦ integrable_mul_of_hasCompactSupport hu1.continuous
    (continuous_coordPartial_of_contDiff_one i
      (contDiff_one_coordPartial_of_contDiff_two j (hAp i j))) hsupp
  have hint_l1_sum := integrable_finsetSum Finset.univ fun i _ ↦ hint_l1 i
  have hint_l2_sum := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_l2 i j
  have hint_r1_sum := integrable_finsetSum Finset.univ fun i _ ↦ hint_r1 i
  have hint_r2_sum := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_r2 i j
  have hlhs_split : ∫ x, multivariateDiffusionGenerator b A u x * p x =
      (∫ x, ∑ i, coordPartial i u x * (b x i * p x)) +
        (1 / 2 : ℝ) * ∫ x, ∑ i, ∑ j, coordPartial i (coordPartial j u) x * (A x i j * p x) := by
    have heq : (fun x ↦ multivariateDiffusionGenerator b A u x * p x) = fun x ↦
        (∑ i, coordPartial i u x * (b x i * p x)) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, coordPartial i (coordPartial j u) x * (A x i j * p x) :=
      funext fun x ↦ by
        rw [multivariateDiffusionGenerator_apply, add_mul, Finset.sum_mul, mul_assoc,
          Finset.sum_mul]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
          (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring))
    exact (congrArg (∫ x, · x) heq).trans <|
      (integral_add hint_l1_sum (hint_l2_sum.const_mul (1 / 2 : ℝ))).trans <|
        congrArg _ (integral_const_mul (1 / 2 : ℝ) _)
  have hrhs_split : ∫ x, u x * multivariateFokkerPlanckAdjoint b A p x =
      -(∫ x, ∑ i, u x * coordPartial i (fun y ↦ b y i * p y) x) +
        (1 / 2 : ℝ) *
          ∫ x, ∑ i, ∑ j, u x * coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x := by
    have heq : (fun x ↦ u x * multivariateFokkerPlanckAdjoint b A p x) = fun x ↦
        -(∑ i, u x * coordPartial i (fun y ↦ b y i * p y) x) +
          (1 / 2 : ℝ) *
            ∑ i, ∑ j, u x * coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x :=
      funext fun x ↦ by
        rw [multivariateFokkerPlanckAdjoint_apply, mul_add, mul_neg, Finset.mul_sum,
          ← mul_assoc, mul_comm (u x) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
        exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _))
    exact (congrArg (∫ x, · x) heq).trans <|
      (integral_add hint_r1_sum.fun_neg (hint_r2_sum.const_mul (1 / 2 : ℝ))).trans <|
        congrArg₂ (· + ·) (integral_neg _) (integral_const_mul (1 / 2 : ℝ) _)
  have hpart1 : (∫ x, ∑ i, coordPartial i u x * (b x i * p x)) =
      -(∫ x, ∑ i, u x * coordPartial i (fun y ↦ b y i * p y) x) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_l1 i,
      integral_finsetSum Finset.univ fun i _ ↦ hint_r1 i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hdrift_ibp i
  have hpart2 : (∫ x, ∑ i, ∑ j, coordPartial i (coordPartial j u) x * (A x i j * p x)) =
      ∫ x, ∑ i, ∑ j, u x * coordPartial i (coordPartial j (fun y ↦ A y i j * p y)) x :=
    (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_l2 i j).trans <|
      (Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hint_l2 i j).trans <|
          (Finset.sum_congr rfl fun j _ ↦ hdiff_ibp i j).trans
            (integral_finsetSum Finset.univ fun j _ ↦ hint_r2 i j).symm).trans
        (integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_r2 i j).symm
  rw [hlhs_split, hrhs_split, hpart1, hpart2]

end MultivariateDuality

section GibbsPositivity

/-- Unconditional strict positivity $w^{\mathrm{Gibbs}}_{\Phi,\sigma}(x) > 0$ of
`gibbsStationaryWeight`. -/
theorem gibbsStationaryWeight_pos {ι : Type*} (Φ : (ι → ℝ) → ℝ) (σ : ℝ) (x : ι → ℝ) :
    0 < gibbsStationaryWeight Φ σ x := Real.exp_pos _

end GibbsPositivity

section GibbsNormalization

variable {ι : Type*} [Fintype ι]

/-- $C^2(\mathbb{R}^\iota)$ smoothness of `gibbsStationaryWeight` whenever
$\Phi \in C^2(\mathbb{R}^\iota)$. -/
theorem contDiff_two_gibbsStationaryWeight {Φ : (ι → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ) (σ : ℝ) :
    ContDiff ℝ 2 (gibbsStationaryWeight Φ σ) :=
  Real.contDiff_exp.comp (((contDiff_const.mul hΦ).div_const (σ ^ 2)).neg)

/-- Strict positivity $\int_{\mathbb{R}^\iota} w^{\mathrm{Gibbs}}_{\Phi,\sigma}(y)\,\mathrm{d}y > 0$
whenever $w^{\mathrm{Gibbs}}_{\Phi,\sigma}$ is Lebesgue integrable on $\mathbb{R}^\iota$. -/
theorem integral_gibbsStationaryWeight_pos {Φ : (ι → ℝ) → ℝ} {σ : ℝ}
    (hw : Integrable (gibbsStationaryWeight Φ σ) volume) :
    0 < ∫ y, gibbsStationaryWeight Φ σ y := by
  have hsupp : Function.support (gibbsStationaryWeight Φ σ) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (gibbsStationaryWeight_pos Φ σ y).ne'
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (gibbsStationaryWeight_pos Φ σ y).le) hw, hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Strict positivity $p^{\mathrm{Gibbs}}_{\Phi,\sigma}(x) > 0$ when
$w^{\mathrm{Gibbs}}_{\Phi,\sigma}$ is Lebesgue integrable on $\mathbb{R}^\iota$. -/
theorem gibbsStationaryDensity_pos {Φ : (ι → ℝ) → ℝ} {σ : ℝ}
    (hw : Integrable (gibbsStationaryWeight Φ σ) volume) (x : ι → ℝ) :
    0 < gibbsStationaryDensity Φ σ x :=
  div_pos (gibbsStationaryWeight_pos Φ σ x) (integral_gibbsStationaryWeight_pos hw)

/-- Unit normalization
$\int_{\mathbb{R}^\iota} p^{\mathrm{Gibbs}}_{\Phi,\sigma}(y)\,\mathrm{d}y = 1$ when
$w^{\mathrm{Gibbs}}_{\Phi,\sigma}$ is Lebesgue integrable. -/
theorem integral_gibbsStationaryDensity {Φ : (ι → ℝ) → ℝ} {σ : ℝ}
    (hw : Integrable (gibbsStationaryWeight Φ σ) volume) :
    ∫ y, gibbsStationaryDensity Φ σ y = 1 := by
  rw [gibbsStationaryDensity_def, integral_div,
    div_self (integral_gibbsStationaryWeight_pos hw).ne']

/-- When $w^{\mathrm{Gibbs}}_{\Phi,\sigma}$ is Lebesgue integrable on $\mathbb{R}^\iota$,
`gibbsStationaryDensity` is a Lebesgue probability density on $\mathbb{R}^\iota$. -/
theorem isProbDensity_gibbsStationaryDensity {Φ : (ι → ℝ) → ℝ} {σ : ℝ}
    (hw : Integrable (gibbsStationaryWeight Φ σ) volume) :
    InformationTheory.IsProbDensity volume (gibbsStationaryDensity Φ σ) := by
  have hint := hw.div_const (∫ y, gibbsStationaryWeight Φ σ y)
  exact InformationTheory.isProbDensity_iff.mpr ⟨hint.aemeasurable,
    ae_of_all _ fun x ↦ (gibbsStationaryDensity_pos hw x).le,
    hint, integral_gibbsStationaryDensity hw⟩

end GibbsNormalization

section GibbsStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate zero-current identity
$\partial_i(\sigma^2 w^{\mathrm{Gibbs}}_{\Phi,\sigma})(x) =
-2\,\partial_i \Phi(x)\,w^{\mathrm{Gibbs}}_{\Phi,\sigma}(x)$ for $\Phi \in C^2(\mathbb{R}^\iota)$
and $\sigma \ne 0$. -/
theorem coordPartial_sq_mul_gibbsStationaryWeight {Φ : (ι → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {σ : ℝ} (hσ : σ ≠ 0) (i : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦ σ ^ 2 * gibbsStationaryWeight Φ σ y) x =
      -2 * coordPartial i Φ x * gibbsStationaryWeight Φ σ x := by
  have hg_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Φ (Function.update x i t)) (x i) :=
    ((hΦ.differentiable two_ne_zero) (Function.update x i (x i))).comp (x i)
      (differentiable_update_coord x i (x i))
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ Φ (Function.update x i t))
      (coordPartial i Φ x) (x i) := by
    rw [coordPartial_eq_deriv_update]; exact hg_diff.hasDerivAt
  have hexp_deriv := (((hg_deriv.const_mul 2).div_const (σ ^ 2)).fun_neg).exp
  rw [coordPartial_const_mul_eq, coordPartial_eq_deriv_update]
  change σ ^ 2 * deriv (fun t : ℝ ↦ Real.exp (-(2 * Φ (Function.update x i t) / σ ^ 2))) (x i) = _
  rw [hexp_deriv.deriv, Function.update_eq_self, gibbsStationaryWeight_apply]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]

/-- Pointwise stationarity
$(\mathcal{L}^*_{b_\Phi, A_\sigma} w^{\mathrm{Gibbs}}_{\Phi,\sigma})(x) = 0$ under
negative-gradient drift `gradientDrift Φ` and isotropic dispersion `isotropicDiffusionMatrix σ` when
$\Phi \in C^2(\mathbb{R}^\iota)$ and $\sigma \ne 0$. -/
theorem multivariateFokkerPlanckAdjoint_gibbsStationaryWeight {Φ : (ι → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {σ : ℝ} (hσ : σ ≠ 0) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint (gradientDrift Φ) (isotropicDiffusionMatrix σ)
      (gibbsStationaryWeight Φ σ) x = 0 := by
  have hdiag : ∀ i : ι,
      (∑ j, coordPartial i (coordPartial j
        (fun y ↦ isotropicDiffusionMatrix σ y i j * gibbsStationaryWeight Φ σ y)) x) =
        2 * coordPartial i (fun y ↦ gradientDrift Φ y i * gibbsStationaryWeight Φ σ y) x :=
    fun i ↦ by
      rw [Finset.sum_eq_single i]
      · have heq : (fun y ↦ isotropicDiffusionMatrix σ y i i * gibbsStationaryWeight Φ σ y) =
            fun y ↦ σ ^ 2 * gibbsStationaryWeight Φ σ y :=
          funext fun y ↦ by simp [isotropicDiffusionMatrix_apply]
        have hcp1 : coordPartial i (fun y ↦ σ ^ 2 * gibbsStationaryWeight Φ σ y) =
            fun y ↦ 2 * (gradientDrift Φ y i * gibbsStationaryWeight Φ σ y) :=
          funext fun y ↦ by
            rw [coordPartial_sq_mul_gibbsStationaryWeight hΦ hσ i y, gradientDrift_apply]; ring
        rw [heq, hcp1, coordPartial_const_mul_eq]
      · intro j _ hji
        have hzero : (fun y ↦ isotropicDiffusionMatrix σ y i j * gibbsStationaryWeight Φ σ y) =
            fun _ ↦ 0 := funext fun y ↦ by
          simp [isotropicDiffusionMatrix_apply, Matrix.one_apply_ne (Ne.symm hji)]
        have hz1 : coordPartial j (fun _ : ι → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
          funext fun y ↦ coordPartial_const j 0 y
        rw [hzero, hz1, coordPartial_const]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [multivariateFokkerPlanckAdjoint_apply]
  simp_rw [hdiag, ← Finset.mul_sum]; ring

/-- Pointwise stationarity
$(\mathcal{L}^*_{b_\Phi, A_\sigma} p^{\mathrm{Gibbs}}_{\Phi,\sigma})(x) = 0$ of
`gibbsStationaryDensity` for $\Phi \in C^2(\mathbb{R}^\iota)$ and $\sigma \ne 0$. -/
theorem multivariateFokkerPlanckAdjoint_gibbsStationaryDensity {Φ : (ι → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {σ : ℝ} (hσ : σ ≠ 0) (x : ι → ℝ) :
    multivariateFokkerPlanckAdjoint (gradientDrift Φ) (isotropicDiffusionMatrix σ)
      (gibbsStationaryDensity Φ σ) x = 0 := by
  have hmul : gibbsStationaryDensity Φ σ =
      fun y ↦ (∫ z, gibbsStationaryWeight Φ σ z)⁻¹ * gibbsStationaryWeight Φ σ y :=
    funext fun y ↦ by rw [gibbsStationaryDensity_apply, div_eq_inv_mul]
  rw [hmul, multivariateFokkerPlanckAdjoint_const_mul,
    multivariateFokkerPlanckAdjoint_gibbsStationaryWeight hΦ hσ, mul_zero]

end GibbsStationarity

/-! ### 6. Canonical Benchmarks and Hypothesis-Sharpness Witnesses -/

section BenchmarksAndSharpness

/-- Closed-form Gaussian speed weight $w_{-x, 1, 0}(x) = \mathrm{e}^{-x^2}$ for the canonical 1D
Ornstein–Uhlenbeck diffusion with drift $b(x) = -x$ and unit volatility $\sigma(x) = 1$. -/
theorem stationarySpeedWeight_ornsteinUhlenbeck (x : ℝ) :
    stationarySpeedWeight (fun y ↦ -y) (fun _ ↦ 1) 0 x = Real.exp (-(x ^ 2)) := by
  have hint : ∫ y in (0 : ℝ)..x, 2 * (-y) / (1 : ℝ) ^ 2 = -(x ^ 2) := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun z : ℝ ↦ -(z ^ 2)) (2 * (-y) / (1 : ℝ) ^ 2) y := fun y _ ↦
      (hasDerivAt_pow 2 y).fun_neg.congr_deriv (by ring)
    have hcont : Continuous (fun y : ℝ ↦ 2 * (-y) / (1 : ℝ) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 x)]; ring
  rw [stationarySpeedWeight_apply, hint]; ring

/-- Lebesgue integrability of the 1D Ornstein–Uhlenbeck speed weight $w_{-x, 1, 0}$ on
$\mathbb{R}$. -/
theorem integrable_stationarySpeedWeight_ornsteinUhlenbeck :
    Integrable (stationarySpeedWeight (fun y ↦ -y) (fun _ ↦ 1) 0) volume := by
  have heq : stationarySpeedWeight (fun y ↦ -y) (fun _ ↦ 1) 0 =
      fun x ↦ Real.exp (-1 * x ^ 2) := funext fun x ↦ by
    rw [stationarySpeedWeight_ornsteinUhlenbeck]; ring_nf
  rw [heq]; exact integrable_exp_neg_mul_sq zero_lt_one

/-- The 1D Ornstein–Uhlenbeck normalized speed density $p_{-x, 1, 0}$ is a strictly positive
Lebesgue probability density solving $\mathcal{A}^*_{-x, 1} p_{-x, 1, 0} \equiv 0$. -/
theorem isProbDensity_and_itoFokkerPlanckAdjoint_ornsteinUhlenbeck :
    InformationTheory.IsProbDensity volume (stationarySpeedDensity (fun y ↦ -y) (fun _ ↦ 1) 0) ∧
      ∀ x, itoFokkerPlanckAdjoint (fun y ↦ -y) (fun _ ↦ 1)
        (stationarySpeedDensity (fun y ↦ -y) (fun _ ↦ 1) 0) x = 0 :=
  ⟨isProbDensity_stationarySpeedDensity (fun _ ↦ one_ne_zero)
      integrable_stationarySpeedWeight_ornsteinUhlenbeck,
    itoFokkerPlanckAdjoint_stationarySpeedDensity contDiff_id.neg contDiff_const
      (fun _ ↦ one_ne_zero) 0⟩

/-- Lebesgue integrability of the planar isotropic quadratic Boltzmann–Gibbs weight on
$\mathrm{Fin}\,2 \to \mathbb{R}$ for $\Phi(x) = \frac{1}{2} \sum_{i \in \mathrm{Fin}\,2} x_i^2$ and
$\sigma = 1$. -/
theorem integrable_gibbsStationaryWeight_fin_two_quad :
    Integrable (gibbsStationaryWeight (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, x i ^ 2) 1)
      volume := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
      (volume : Measure (Fin 2 → ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).mul_prod (integrable_exp_neg_mul_sq zero_lt_one)
  have hcomp := (hmp.integrable_comp_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding).mpr hprod
  refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
  have hx0 : (MeasurableEquiv.finTwoArrow x).1 = x 0 := rfl
  have hx1 : (MeasurableEquiv.finTwoArrow x).2 = x 1 := rfl
  dsimp only [Function.comp_def]
  rw [hx0, hx1, gibbsStationaryWeight_apply, Fin.sum_univ_two, ← Real.exp_add]; congr 1; ring

/-- Planar quadratic Boltzmann–Gibbs benchmark on $\mathrm{Fin}\,2 \to \mathbb{R}$: for
$\Phi(x) = \frac{1}{2} \sum_{i \in \mathrm{Fin}\,2} x_i^2$ and $\sigma = 1$,
`gibbsStationaryDensity Φ 1` is a Lebesgue probability density satisfying
$\mathcal{L}^*_{b_\Phi, A_1} p^{\mathrm{Gibbs}}_{\Phi, 1} \equiv 0$. -/
theorem isProbDensity_and_multivariateFokkerPlanckAdjoint_fin_two_quad :
    InformationTheory.IsProbDensity volume
      (gibbsStationaryDensity (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, x i ^ 2) 1) ∧
    ∀ x : Fin 2 → ℝ,
      multivariateFokkerPlanckAdjoint
        (gradientDrift (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, y i ^ 2))
        (isotropicDiffusionMatrix 1)
        (gibbsStationaryDensity (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, y i ^ 2) 1) x =
        0 := by
  have hΦ : ContDiff ℝ 2 (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, y i ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).pow 2)
  exact ⟨isProbDensity_gibbsStationaryDensity integrable_gibbsStationaryWeight_fin_two_quad,
    multivariateFokkerPlanckAdjoint_gibbsStationaryDensity hΦ one_ne_zero⟩

/-- Sharpness of the vanishing-current boundary condition $\lim_{x \to \infty} \mathcal{J}(x) = 0$
in zero-flux drift inversion: constant coefficients $b = 1$, $\sigma = 1$, $p = 1 > 0$ satisfy
$\mathcal{A}^*_{1, 1} 1 \equiv 0$ everywhere while carrying a strictly nonzero constant probability
current $\mathcal{J}_{1, 1}(1) \equiv 1 \ne 0$. -/
theorem itoFokkerPlanckAdjoint_const_one_eq_zero_and_probabilityCurrent_eq_one :
    (∀ x, itoFokkerPlanckAdjoint (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) x = 0) ∧
      ∀ x, probabilityCurrent (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) x = 1 :=
  ⟨fun x ↦ by simp [itoFokkerPlanckAdjoint_apply], fun x ↦ by simp [probabilityCurrent_apply]⟩

/-- Sharpness of the Lebesgue integrability hypothesis on `stationarySpeedWeight`: for zero drift
$b = 0$ and unit volatility $\sigma = 1$, $w_{0, 1, 0} \equiv 1$ is smooth and strictly positive
everywhere on $\mathbb{R}$ yet is not Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_stationarySpeedWeight_zero_drift_unit_vol :
    ¬ Integrable (stationarySpeedWeight (fun _ ↦ 0) (fun _ ↦ 1) 0) volume := by
  have heq : stationarySpeedWeight (fun _ ↦ 0) (fun _ ↦ 1) 0 = fun _ ↦ (1 : ℝ) :=
    funext fun x ↦ by simp [stationarySpeedWeight_apply]
  intro h; rw [heq, integrable_const_iff] at h
  rcases h with h | h
  · exact one_ne_zero h
  · have hlt := measure_lt_top (volume : Measure ℝ) Set.univ
    simp at hlt

end BenchmarksAndSharpness

end ProbabilityTheory
