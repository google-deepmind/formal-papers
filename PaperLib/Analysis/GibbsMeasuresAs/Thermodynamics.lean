module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Probability.Moments.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Thermodynamic Convexity, Fluctuation–Dissipation, and Jaynes' Maximum-Entropy Principle

While fixing $\beta > 0$ characterizes Gibbs measures as variational minimizers of the Helmholtz
free energy (`PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`), varying the inverse temperature
$\beta \in \mathbb{R}$ along the logarithmic partition curve $\beta \mapsto \log Z_\nu(\beta, H)$
governs thermodynamic cumulants, energy monotonicity, and constrained maximum-entropy projections:

1. **Cumulant-generating and log-partition convexity**: for any measure $\mu$ and random variable
   $X : \Omega \to \mathbb{R}$, Hölder / weighted arithmetic–geometric mean interpolation yields
   log-convexity of `mgf` on `ProbabilityTheory.integrableExpSet X μ`
   (`ProbabilityTheory.mgf_combo_le_rpow_mul_rpow`) and convexity of `cgf`
   (`ProbabilityTheory.convexOn_cgf`, including $\mu = 0$). Specializing to $-H$ gives convexity of
   $\beta \mapsto \log Z_\nu(\beta, H)$ (`MeasureTheory.convexOn_logPartition`).
2. **Thermodynamic regularity, derivatives, and fluctuation–dissipation**: at interior inverse
   temperatures $\beta \in \mathrm{int}\{\beta' \in \mathbb{R} : e^{-\beta' H} \in L^1(\nu)\}$,
   $H \in L^p(\mu_{\nu,\beta,H})$ for all finite $p \ge 0$, in particular $L^1$ and $L^2$
   (`MeasureTheory.memLp_gibbsMeasure_of_mem_interior`,
   `MeasureTheory.integrable_gibbsMeasure_of_mem_interior`,
   `MeasureTheory.memLp_two_gibbsMeasure_of_mem_interior`), $\log Z_\nu(\cdot, H)$ is real-analytic
   and smooth at $\beta$ (`MeasureTheory.analyticAt_logPartition`,
   `MeasureTheory.contDiffAt_logPartition`), its first derivative is $-\int H\,d\mu_{\nu,\beta,H}$
   (`MeasureTheory.hasDerivAt_logPartition`, `MeasureTheory.deriv_logPartition`), and its second
   derivative is $\mathrm{Var}_{\mu_{\nu,\beta,H}}(H) \ge 0$
   (`MeasureTheory.hasDerivAt_deriv_logPartition`, `MeasureTheory.iteratedDeriv_two_logPartition`,
   `MeasureTheory.iteratedDeriv_two_logPartition_nonneg`).
3. **Cross-temperature relative entropy, Jeffreys divergence, and antitonicity of expected
   energy**: between two Gibbs states $\mu_1 = \mu_{\nu,\beta_1,H}$ and
   $\mu_2 = \mu_{\nu,\beta_2,H}$ with integrable $H$, the relative entropy is finite and satisfies
   $D_{\mathrm{KL}}(\mu_1 \Vert \mu_2) =
     (\beta_2 - \beta_1) \int H\,d\mu_1 + \log Z_\nu(\beta_2, H) - \log Z_\nu(\beta_1, H)$
   (`MeasureTheory.toReal_klDiv_gibbsMeasure_gibbsMeasure`). Symmetrizing yields the Jeffreys
   identity $D_{\mathrm{KL}}(\mu_1 \Vert \mu_2) + D_{\mathrm{KL}}(\mu_2 \Vert \mu_1) =
   (\beta_2 - \beta_1)(\int H\,d\mu_1 - \int H\,d\mu_2)$
   (`MeasureTheory.toReal_klDiv_add_symm_gibbsMeasure`), forcing $\beta \mapsto \int H\,d\mu_\beta$
   to be antitone (`MeasureTheory.integral_gibbsMeasure_le_of_le`) with equality for
   $\beta_1 < \beta_2$ iff $\mu_1 = \mu_2$ (`MeasureTheory.integral_gibbsMeasure_eq_iff_of_lt`).
4. **Jaynes' maximum-entropy principle and Csiszár's Pythagorean identity**: relative to a
   probability reference measure $\nu$, every probability measure $\mu$ on the constant-energy
   hyperplane $\int H\,d\mu = \int H\,d\mu_{\nu,\beta,H}$ satisfies the exact `ℝ≥0∞` Pythagorean
   decomposition $D_{\mathrm{KL}}(\mu \Vert \nu) = D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H}) +
   D_{\mathrm{KL}}(\mu_{\nu,\beta,H} \Vert \nu)$ for arbitrary $\beta \in \mathbb{R}$
   (`MeasureTheory.klDiv_eq_klDiv_gibbsMeasure_add_of_integral_eq`). Consequently,
   $\mu_{\nu,\beta,H}$ is the unique constrained relative-entropy minimizer
   (`MeasureTheory.IsMaxEntropyMeasure`, `MeasureTheory.isMaxEntropyMeasure_iff_eq_gibbsMeasure`),
   and for $\beta \ge 0$ this optimality and uniqueness extend to $\int H\,d\mu \le \int H\,
   d\mu_{\nu,\beta,H}$ (`MeasureTheory.klDiv_gibbsMeasure_le_of_integral_le`,
   `MeasureTheory.eq_gibbsMeasure_of_klDiv_le_of_integral_le`), accompanied by quantitative
   two-point and `Bool` equilibrium and non-optimality witnesses.

## Main declarations

- `ProbabilityTheory.mgf_combo_le_rpow_mul_rpow`, `ProbabilityTheory.convexOn_cgf`,
  `MeasureTheory.convexOn_logPartition`: log-convexity of `mgf` and convexity of `cgf` and
  `logPartition` on their exponential integrability domains.
- `MeasureTheory.memLp_gibbsMeasure_of_mem_interior`,
  `MeasureTheory.memLp_two_gibbsMeasure_of_mem_interior`,
  `MeasureTheory.integrable_gibbsMeasure_of_mem_interior`, `MeasureTheory.analyticAt_logPartition`,
  `MeasureTheory.contDiffAt_logPartition`, `MeasureTheory.hasDerivAt_logPartition`,
  `MeasureTheory.deriv_logPartition`, `MeasureTheory.hasDerivAt_deriv_logPartition`,
  `MeasureTheory.iteratedDeriv_two_logPartition`,
  `MeasureTheory.iteratedDeriv_two_logPartition_nonneg`: interior $L^p$ moments, analyticity,
  smoothness, and first/second thermodynamic derivatives of `logPartition`.
- `MeasureTheory.klDiv_gibbsMeasure_gibbsMeasure_ne_top`,
  `MeasureTheory.toReal_klDiv_gibbsMeasure_gibbsMeasure`,
  `MeasureTheory.toReal_klDiv_add_symm_gibbsMeasure`,
  `MeasureTheory.integral_gibbsMeasure_le_of_le`,
  `MeasureTheory.integral_gibbsMeasure_eq_iff_of_lt`: cross-temperature Kullback–Leibler
  divergence, symmetric Jeffreys identity, and antitonicity of expected energy.
- `MeasureTheory.IsMaxEntropyMeasure`, `MeasureTheory.isMaxEntropyMeasure_def`,
  `MeasureTheory.isMaxEntropyMeasure_iff`: maximum-entropy (minimum relative-entropy) equilibrium
  predicate under an expected-energy constraint.
- `MeasureTheory.klDiv_gibbsMeasure_self_ne_top`, `MeasureTheory.toReal_klDiv_gibbsMeasure_self`,
  `MeasureTheory.klDiv_eq_klDiv_gibbsMeasure_add_of_integral_eq`,
  `MeasureTheory.isMaxEntropyMeasure_gibbsMeasure`,
  `MeasureTheory.isMaxEntropyMeasure_iff_eq_gibbsMeasure`,
  `MeasureTheory.klDiv_gibbsMeasure_le_of_integral_le`,
  `MeasureTheory.eq_gibbsMeasure_of_klDiv_le_of_integral_le`: Csiszár's energy-hyperplane
  Pythagorean identity, Jaynes' maximum-entropy characterization, and sublevel half-space
  extension for $\beta \ge 0$.
- `MeasureTheory.integral_gibbsMeasure_twoPoint_zero_one`,
  `MeasureTheory.isMaxEntropyMeasure_twoPoint_zero_one`,
  `MeasureTheory.not_isMaxEntropyMeasure_dirac_twoPoint_zero_one`,
  `MeasureTheory.not_isMaxEntropyMeasure_uniform_twoPoint_zero_one`,
  `MeasureTheory.isMaxEntropyMeasure_zero_twoPoint`, `MeasureTheory.klDiv_dirac_twoPoint_uniform`,
  `MeasureTheory.not_isMaxEntropyMeasure_zero_dirac_twoPoint`,
  `MeasureTheory.exists_isMaxEntropyMeasure_bool`,
  `MeasureTheory.exists_not_isMaxEntropyMeasure_bool`: quantitative two-point and `Bool`
  positive/negative witnesses for `IsMaxEntropyMeasure`.

## References

* Thomas Borsoni, Marzia Bisi, Maria Groppi, *A general framework for the kinetic modeling of
  polyatomic gases*, arXiv:2107.11432 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Log-convexity of `mgf` and convexity of `cgf` -/

/-- Against a nonzero measure $\mu$, the moment-generating function $M_{\mu,X}(t)$ is
multiplicatively convex (log-convex) on `integrableExpSet X μ`: for $t_1, t_2$ in the exponential
integrability domain and $a, b \ge 0$ with $a + b = 1$,
$M_{\mu,X}(a t_1 + b t_2) \le M_{\mu,X}(t_1)^a M_{\mu,X}(t_2)^b$. -/
theorem mgf_combo_le_rpow_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NeZero μ] {X : Ω → ℝ} {t₁ t₂ a b : ℝ} (ht₁ : t₁ ∈ integrableExpSet X μ)
    (ht₂ : t₂ ∈ integrableExpSet X μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mgf X μ (a * t₁ + b * t₂) ≤ mgf X μ t₁ ^ a * mgf X μ t₂ ^ b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have hM₁ : 0 < mgf X μ t₁ := mgf_pos' (NeZero.ne μ) ht₁
  have hM₂ : 0 < mgf X μ t₂ := mgf_pos' (NeZero.ne μ) ht₂
  have hprod : 0 < mgf X μ t₁ ^ a * mgf X μ t₂ ^ b :=
    mul_pos (Real.rpow_pos_of_pos hM₁ a) (Real.rpow_pos_of_pos hM₂ b)
  rw [← div_le_one hprod]
  have h_combo : a * t₁ + b * t₂ ∈ integrableExpSet X μ :=
    convex_integrableExpSet ht₁ ht₂ ha_pos.le hb_pos.le hab
  have h_pt (ω : Ω) :
      Real.exp ((a * t₁ + b * t₂) * X ω) / (mgf X μ t₁ ^ a * mgf X μ t₂ ^ b) =
        (Real.exp (t₁ * X ω) / mgf X μ t₁) ^ a * (Real.exp (t₂ * X ω) / mgf X μ t₂) ^ b := by
    rw [Real.div_rpow (Real.exp_pos _).le hM₁.le, Real.div_rpow (Real.exp_pos _).le hM₂.le,
      div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring
  have h_int_lhs : MeasureTheory.Integrable
      (fun ω ↦ (Real.exp (t₁ * X ω) / mgf X μ t₁) ^ a *
        (Real.exp (t₂ * X ω) / mgf X μ t₂) ^ b) μ := by
    simpa only [← h_pt] using h_combo.div_const (mgf X μ t₁ ^ a * mgf X μ t₂ ^ b)
  have h_int_rhs : MeasureTheory.Integrable
      (fun ω ↦ a * (Real.exp (t₁ * X ω) / mgf X μ t₁) +
        b * (Real.exp (t₂ * X ω) / mgf X μ t₂)) μ :=
    ((ht₁.div_const _).const_mul a).add ((ht₂.div_const _).const_mul b)
  calc
    mgf X μ (a * t₁ + b * t₂) / (mgf X μ t₁ ^ a * mgf X μ t₂ ^ b)
      = ∫ ω, (Real.exp (t₁ * X ω) / mgf X μ t₁) ^ a *
          (Real.exp (t₂ * X ω) / mgf X μ t₂) ^ b ∂μ := by
        rw [mgf, ← MeasureTheory.integral_div]
        simp_rw [h_pt]
    _ ≤ ∫ ω, (a * (Real.exp (t₁ * X ω) / mgf X μ t₁) +
          b * (Real.exp (t₂ * X ω) / mgf X μ t₂)) ∂μ :=
        MeasureTheory.integral_mono h_int_lhs h_int_rhs fun _ ↦
          Real.geom_mean_le_arith_mean2_weighted ha_pos.le hb_pos.le (by positivity)
            (by positivity) hab
    _ = a * (∫ ω, Real.exp (t₁ * X ω) / mgf X μ t₁ ∂μ) +
          b * (∫ ω, Real.exp (t₂ * X ω) / mgf X μ t₂ ∂μ) := by
        rw [MeasureTheory.integral_add ((ht₁.div_const _).const_mul a)
            ((ht₂.div_const _).const_mul b),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = 1 := by
        rw [MeasureTheory.integral_div, MeasureTheory.integral_div, ← mgf, ← mgf,
          div_self hM₁.ne', div_self hM₂.ne', mul_one, mul_one, hab]

/-- For every measure $\mu$ (including $\mu = 0$) and function $X : \Omega \to \mathbb{R}$, the
cumulant-generating function `cgf X μ` is convex on `integrableExpSet X μ`. -/
theorem convexOn_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} (X : Ω → ℝ) :
    ConvexOn ℝ (integrableExpSet X μ) (cgf X μ) := by
  refine ⟨convex_integrableExpSet, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  simp only [smul_eq_mul]
  have h_combo : a * t₁ + b * t₂ ∈ integrableExpSet X μ :=
    convex_integrableExpSet ht₁ ht₂ ha hb hab
  have hM₁ : 0 < mgf X μ t₁ := mgf_pos' (NeZero.ne μ) ht₁
  have hM₂ : 0 < mgf X μ t₂ := mgf_pos' (NeZero.ne μ) ht₂
  have hMc : 0 < mgf X μ (a * t₁ + b * t₂) := mgf_pos' (NeZero.ne μ) h_combo
  calc
    cgf X μ (a * t₁ + b * t₂)
      = Real.log (mgf X μ (a * t₁ + b * t₂)) := rfl
    _ ≤ Real.log (mgf X μ t₁ ^ a * mgf X μ t₂ ^ b) :=
        Real.log_le_log hMc (mgf_combo_le_rpow_mul_rpow ht₁ ht₂ ha hb hab)
    _ = a * cgf X μ t₁ + b * cgf X μ t₂ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ a).ne' (Real.rpow_pos_of_pos hM₂ b).ne',
          Real.log_rpow hM₁, Real.log_rpow hM₂, cgf, cgf]

end ProbabilityTheory

namespace MeasureTheory

section ConvexityAndDerivatives

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : X → ℝ} {β : ℝ}

/-! ### Convexity and interior derivatives of `logPartition` -/

private lemma logPartition_fun_eq_cgf (ν : Measure X) (H : X → ℝ) :
    (fun b ↦ logPartition ν b H) = ProbabilityTheory.cgf (-H) ν :=
  funext fun b ↦ logPartition_eq_cgf_neg ν b H

private lemma gibbsMeasure_eq_tilted_neg (ν : Measure X) (β : ℝ) (H : X → ℝ) :
    gibbsMeasure ν β H = ν.tilted (fun x ↦ β * (-H) x) := by
  simp_rw [gibbsMeasure_def, Pi.neg_apply, mul_neg]

/-- For every reference measure $\nu$ and Hamiltonian $H : X \to \mathbb{R}$, the logarithmic
partition function $\beta \mapsto \log Z_\nu(\beta, H)$ is convex on the exponential integrability
domain `ProbabilityTheory.integrableExpSet (-H) ν`. -/
theorem convexOn_logPartition (ν : Measure X) (H : X → ℝ) :
    ConvexOn ℝ (ProbabilityTheory.integrableExpSet (-H) ν) (fun β ↦ logPartition ν β H) := by
  rw [logPartition_fun_eq_cgf]
  exact ProbabilityTheory.convexOn_cgf (-H)

/-- At any inverse temperature $\beta$ in the interior of
`ProbabilityTheory.integrableExpSet (-H) ν`, $H \in L^p(\mu_{\nu,\beta,H})$ for every finite
exponent $p \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_gibbsMeasure_of_mem_interior
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) (p : ℝ≥0) :
    MemLp H p (gibbsMeasure ν β H) := by
  rw [gibbsMeasure_eq_tilted_neg]
  simpa only [Pi.neg_def, neg_neg] using (ProbabilityTheory.memLp_tilted_mul hβ p).neg

/-- At any interior inverse temperature $\beta$, the Hamiltonian $H$ is square-integrable against
$\mu_{\nu,\beta,H}$. -/
theorem memLp_two_gibbsMeasure_of_mem_interior
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    MemLp H 2 (gibbsMeasure ν β H) := by
  simpa using memLp_gibbsMeasure_of_mem_interior hβ 2

/-- At any interior inverse temperature $\beta$, the Hamiltonian $H$ is integrable against
$\mu_{\nu,\beta,H}$. -/
theorem integrable_gibbsMeasure_of_mem_interior
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    Integrable H (gibbsMeasure ν β H) :=
  memLp_one_iff_integrable.mp (by simpa using memLp_gibbsMeasure_of_mem_interior hβ 1)

/-- At any interior inverse temperature $\beta$, the logarithmic partition function
$\beta' \mapsto \log Z_\nu(\beta', H)$ is real-analytic at $\beta$. -/
theorem analyticAt_logPartition
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    AnalyticAt ℝ (fun b ↦ logPartition ν b H) β := by
  rw [logPartition_fun_eq_cgf]
  exact ProbabilityTheory.analyticAt_cgf hβ

/-- At any interior inverse temperature $\beta$, $\beta' \mapsto \log Z_\nu(\beta', H)$ is $C^n$
(in particular smooth and twice continuously differentiable) at $\beta$ for every order $n$. -/
theorem contDiffAt_logPartition
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun b ↦ logPartition ν b H) β :=
  (analyticAt_logPartition hβ).contDiffAt

/-- **First thermodynamic derivative**: at any inverse temperature $\beta$ in the interior of
`ProbabilityTheory.integrableExpSet (-H) ν`, the derivative of
$\beta' \mapsto \log Z_\nu(\beta', H)$ equals minus the expected energy
$-\int H\,d\mu_{\nu,\beta,H}$. -/
theorem deriv_logPartition (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    deriv (fun b ↦ logPartition ν b H) β = -∫ x, H x ∂(gibbsMeasure ν β H) := by
  rw [logPartition_fun_eq_cgf, ← ProbabilityTheory.integral_tilted_mul_self hβ,
    ← gibbsMeasure_eq_tilted_neg, Pi.neg_def, integral_neg]

/-- **First thermodynamic derivative (`HasDerivAt` form)**: at any interior inverse temperature
$\beta$, $\beta' \mapsto \log Z_\nu(\beta', H)$ has derivative $-\int H\,d\mu_{\nu,\beta,H}$ at
$\beta$. -/
theorem hasDerivAt_logPartition
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    HasDerivAt (fun b ↦ logPartition ν b H) (-∫ x, H x ∂(gibbsMeasure ν β H)) β := by
  rw [← deriv_logPartition hβ]
  exact (analyticAt_logPartition hβ).differentiableAt.hasDerivAt

/-- **Second thermodynamic derivative (fluctuation–dissipation identity)**: at any inverse
temperature $\beta$ in the interior of `ProbabilityTheory.integrableExpSet (-H) ν`, the second
derivative of $\beta' \mapsto \log Z_\nu(\beta', H)$ equals the energy variance
$\mathrm{Var}_{\mu_{\nu,\beta,H}}(H)$. -/
theorem iteratedDeriv_two_logPartition
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    iteratedDeriv 2 (fun b ↦ logPartition ν b H) β =
      ProbabilityTheory.variance H (gibbsMeasure ν β H) := by
  rw [logPartition_fun_eq_cgf, ← ProbabilityTheory.variance_tilted_mul hβ,
    ← gibbsMeasure_eq_tilted_neg, ProbabilityTheory.variance_neg]

/-- **Second thermodynamic derivative (`HasDerivAt` form)**: at any interior inverse temperature
$\beta$, $\beta' \mapsto \frac{d}{d\beta'} \log Z_\nu(\beta', H)$ has derivative
$\mathrm{Var}_{\mu_{\nu,\beta,H}}(H)$ at $\beta$. -/
theorem hasDerivAt_deriv_logPartition
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    HasDerivAt (deriv (fun b ↦ logPartition ν b H))
      (ProbabilityTheory.variance H (gibbsMeasure ν β H)) β := by
  rw [← iteratedDeriv_two_logPartition hβ, iteratedDeriv_succ, iteratedDeriv_one]
  exact (analyticAt_logPartition hβ).deriv.differentiableAt.hasDerivAt

/-- At any interior inverse temperature $\beta$, the second derivative of $\log Z_\nu(\cdot, H)$ is
nonnegative. -/
theorem iteratedDeriv_two_logPartition_nonneg
    (hβ : β ∈ interior (ProbabilityTheory.integrableExpSet (-H) ν)) :
    0 ≤ iteratedDeriv 2 (fun b ↦ logPartition ν b H) β := by
  rw [iteratedDeriv_two_logPartition hβ]
  exact ProbabilityTheory.variance_nonneg H (gibbsMeasure ν β H)

end ConvexityAndDerivatives

section JeffreysHelpers

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {H : X → ℝ} {β₁ β₂ : ℝ}

private lemma gibbsMeasure_eq_gibbsMeasure_sub
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν) (β₂ : ℝ) :
    gibbsMeasure ν β₂ H = gibbsMeasure (gibbsMeasure ν β₁ H) (β₂ - β₁) H := by
  rw [gibbsMeasure_def (gibbsMeasure ν β₁ H), gibbsMeasure_def ν β₁, tilted_tilted hZ₁,
    gibbsMeasure_def]
  congr 1 with x
  simp only [Pi.add_apply]
  ring

private lemma integrable_exp_gibbsMeasure_sub
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν) :
    Integrable (fun x ↦ Real.exp (-((β₂ - β₁) * H x))) (gibbsMeasure ν β₁ H) := by
  rw [integrable_gibbsMeasure_iff hZ₁]
  refine hZ₂.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

end JeffreysHelpers

section JeffreysAndMonotonicity

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [NeZero ν] {H : X → ℝ} {β₁ β₂ : ℝ}

/-! ### Jeffreys divergence and antitonicity of expected energy -/

private lemma logPartition_gibbsMeasure_sub
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν) :
    logPartition (gibbsMeasure ν β₁ H) (β₂ - β₁) H =
      logPartition ν β₂ H - logPartition ν β₁ H := by
  rw [logPartition_def, gibbsPartition_def, gibbsMeasure_def, integral_exp_tilted]
  have hsum : (fun x ↦ -(β₁ * H x)) + (fun x ↦ -((β₂ - β₁) * H x)) = fun x ↦ -(β₂ * H x) := by
    ext x
    simp only [Pi.add_apply]
    ring
  rw [hsum, ← gibbsPartition_def, ← gibbsPartition_def,
    Real.log_div (gibbsPartition_pos hZ₂).ne' (gibbsPartition_pos hZ₁).ne',
    ← logPartition_def, ← logPartition_def]

/-- Against a nonzero reference measure $\nu$, if $\exp(-\beta_1 H)$ and $\exp(-\beta_2 H)$ are
$\nu$-integrable and $H$ is integrable against $\mu_{\nu,\beta_1,H}$, then the cross-temperature
relative entropy $D_{\mathrm{KL}}(\mu_{\nu,\beta_1,H} \Vert \mu_{\nu,\beta_2,H})$ is finite. -/
theorem klDiv_gibbsMeasure_gibbsMeasure_ne_top
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν)
    (hH₁ : Integrable H (gibbsMeasure ν β₁ H)) :
    InformationTheory.klDiv (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H) ≠ ∞ := by
  have : IsProbabilityMeasure (gibbsMeasure ν β₁ H) := isProbabilityMeasure_gibbsMeasure hZ₁
  rw [gibbsMeasure_eq_gibbsMeasure_sub hZ₁ β₂]
  exact klDiv_gibbsMeasure_ne_top (integrable_exp_gibbsMeasure_sub hZ₁ hZ₂) hH₁
    (by simp [InformationTheory.klDiv_self])

/-- **Cross-temperature relative entropy formula**: for a nonzero reference measure $\nu$ with
$\exp(-\beta_1 H), \exp(-\beta_2 H) \in L^1(\nu)$ and $H \in L^1(\mu_{\nu,\beta_1,H})$,
$D_{\mathrm{KL}}(\mu_{\nu,\beta_1,H} \Vert \mu_{\nu,\beta_2,H}) =
  (\beta_2 - \beta_1) \int H\,d\mu_{\nu,\beta_1,H} +
    \log Z_\nu(\beta_2, H) - \log Z_\nu(\beta_1, H)$. -/
theorem toReal_klDiv_gibbsMeasure_gibbsMeasure
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν)
    (hH₁ : Integrable H (gibbsMeasure ν β₁ H)) :
    (InformationTheory.klDiv (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H)).toReal =
      (β₂ - β₁) * (∫ x, H x ∂(gibbsMeasure ν β₁ H)) +
        logPartition ν β₂ H - logPartition ν β₁ H := by
  have : IsProbabilityMeasure (gibbsMeasure ν β₁ H) := isProbabilityMeasure_gibbsMeasure hZ₁
  have : IsProbabilityMeasure (gibbsMeasure ν β₂ H) := isProbabilityMeasure_gibbsMeasure hZ₂
  have hZ₁₂ : Integrable (fun x ↦ Real.exp (-((β₂ - β₁) * H x))) (gibbsMeasure ν β₁ H) :=
    integrable_exp_gibbsMeasure_sub hZ₁ hZ₂
  have h_sub_eq := gibbsMeasure_eq_gibbsMeasure_sub hZ₁ β₂
  have h_ac : gibbsMeasure ν β₁ H ≪ gibbsMeasure ν β₂ H := by
    rw [h_sub_eq]
    exact absolutelyContinuous_gibbsMeasure hZ₁₂
  have h_ne := klDiv_gibbsMeasure_gibbsMeasure_ne_top hZ₁ hZ₂ hH₁
  have h_int_llr : Integrable (llr (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H))
      (gibbsMeasure ν β₁ H) := (InformationTheory.klDiv_ne_top_iff.mp h_ne).2
  rw [InformationTheory.toReal_klDiv h_ac h_int_llr, probReal_univ, probReal_univ,
    add_sub_cancel_right, h_sub_eq, gibbsMeasure_def (gibbsMeasure ν β₁ H)]
  have hf_int : Integrable (fun x ↦ -((β₂ - β₁) * H x)) (gibbsMeasure ν β₁ H) :=
    (hH₁.const_mul (β₂ - β₁)).neg
  have h_llr_self : Integrable (llr (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₁ H))
      (gibbsMeasure ν β₁ H) := by
    rw [integrable_congr (llr_self _)]
    exact integrable_zero _ _ _
  rw [integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl hf_int hZ₁₂ h_llr_self,
    integral_congr_ae (llr_self _), Pi.zero_def, integral_zero, ← gibbsPartition_def,
    ← logPartition_def, logPartition_gibbsMeasure_sub hZ₁ hZ₂, integral_neg, integral_const_mul]
  ring

/-- **Jeffreys symmetrized divergence identity**: summing the cross-temperature relative entropies
between $\mu_{\nu,\beta_1,H}$ and $\mu_{\nu,\beta_2,H}$ cancels the log-partition terms and yields
$D_{\mathrm{KL}}(\mu_1 \Vert \mu_2) + D_{\mathrm{KL}}(\mu_2 \Vert \mu_1) =
  (\beta_2 - \beta_1)(\int H\,d\mu_1 - \int H\,d\mu_2)$. -/
theorem toReal_klDiv_add_symm_gibbsMeasure
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν)
    (hH₁ : Integrable H (gibbsMeasure ν β₁ H))
    (hH₂ : Integrable H (gibbsMeasure ν β₂ H)) :
    (InformationTheory.klDiv (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H)).toReal +
        (InformationTheory.klDiv (gibbsMeasure ν β₂ H) (gibbsMeasure ν β₁ H)).toReal =
      (β₂ - β₁) * ((∫ x, H x ∂(gibbsMeasure ν β₁ H)) - ∫ x, H x ∂(gibbsMeasure ν β₂ H)) := by
  rw [toReal_klDiv_gibbsMeasure_gibbsMeasure hZ₁ hZ₂ hH₁,
    toReal_klDiv_gibbsMeasure_gibbsMeasure hZ₂ hZ₁ hH₂]
  ring

/-- **Antitonicity of expected energy**: increasing inverse temperature $\beta_1 \le \beta_2$
decreases expected energy $\int H\,d\mu_{\nu,\beta_2,H} \le \int H\,d\mu_{\nu,\beta_1,H}$. -/
theorem integral_gibbsMeasure_le_of_le
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν)
    (hH₁ : Integrable H (gibbsMeasure ν β₁ H))
    (hH₂ : Integrable H (gibbsMeasure ν β₂ H))
    (hβ : β₁ ≤ β₂) :
    ∫ x, H x ∂(gibbsMeasure ν β₂ H) ≤ ∫ x, H x ∂(gibbsMeasure ν β₁ H) := by
  have h_jeff := toReal_klDiv_add_symm_gibbsMeasure hZ₁ hZ₂ hH₁ hH₂
  have h_nonneg : 0 ≤ (β₂ - β₁) *
      ((∫ x, H x ∂(gibbsMeasure ν β₁ H)) - ∫ x, H x ∂(gibbsMeasure ν β₂ H)) := by
    rw [← h_jeff]
    positivity
  rcases hβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h_sub_pos : 0 < β₂ - β₁ := sub_pos.mpr hlt
    linarith [nonneg_of_mul_nonneg_right h_nonneg h_sub_pos]

/-- **Strict antitonicity characterization**: for $\beta_1 < \beta_2$, the expected energies under
$\mu_{\nu,\beta_1,H}$ and $\mu_{\nu,\beta_2,H}$ coincide if and only if the two Gibbs measures
coincide. -/
theorem integral_gibbsMeasure_eq_iff_of_lt
    (hZ₁ : Integrable (fun x ↦ Real.exp (-(β₁ * H x))) ν)
    (hZ₂ : Integrable (fun x ↦ Real.exp (-(β₂ * H x))) ν)
    (hH₁ : Integrable H (gibbsMeasure ν β₁ H))
    (hH₂ : Integrable H (gibbsMeasure ν β₂ H))
    (hβ : β₁ < β₂) :
    ∫ x, H x ∂(gibbsMeasure ν β₁ H) = ∫ x, H x ∂(gibbsMeasure ν β₂ H) ↔
      gibbsMeasure ν β₁ H = gibbsMeasure ν β₂ H := by
  refine ⟨fun h_eq ↦ ?_, fun h_meas ↦ by rw [h_meas]⟩
  have : IsProbabilityMeasure (gibbsMeasure ν β₁ H) := isProbabilityMeasure_gibbsMeasure hZ₁
  have : IsProbabilityMeasure (gibbsMeasure ν β₂ H) := isProbabilityMeasure_gibbsMeasure hZ₂
  have h_pos : 0 < β₂ - β₁ := sub_pos.mpr hβ
  have h_kl_pos_le :
      (β₂ - β₁) * (InformationTheory.klDiv (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H)).toReal ≤
        0 := by
    have h_jeff := toReal_klDiv_add_symm_gibbsMeasure hZ₁ hZ₂ hH₁ hH₂
    rw [h_eq, sub_self, mul_zero] at h_jeff
    have h_kl₂ : 0 ≤ (InformationTheory.klDiv (gibbsMeasure ν β₂ H) (gibbsMeasure ν β₁ H)).toReal :=
      ENNReal.toReal_nonneg
    nlinarith
  have h_toReal_zero :
      (InformationTheory.klDiv (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H)).toReal = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h_kl_pos_le h_pos) ENNReal.toReal_nonneg
  have h_kl_zero : InformationTheory.klDiv (gibbsMeasure ν β₁ H) (gibbsMeasure ν β₂ H) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h_toReal_zero).resolve_right
      (klDiv_gibbsMeasure_gibbsMeasure_ne_top hZ₁ hZ₂ hH₁)
  exact InformationTheory.klDiv_eq_zero_iff.mp h_kl_zero

end JeffreysAndMonotonicity

section MaxEntropyDefinition

variable {X : Type*} [MeasurableSpace X]

/-! ### Maximum-entropy equilibrium predicate -/

/-- A measure $\mu$ is a **maximum-entropy measure** (minimum relative-entropy projection) relative
to $\nu$ for Hamiltonian $H$ at target energy $E \in \mathbb{R}$ if $\mu$ is a probability measure
with $\mu$-integrable $H$ satisfying $\int H\,d\mu = E$, and $D_{\mathrm{KL}}(\mu \Vert \nu) \le
D_{\mathrm{KL}}(\sigma \Vert \nu)$ for every probability measure $\sigma$ with $\sigma$-integrable
$H$ satisfying $\int H\,d\sigma = E$. -/
def IsMaxEntropyMeasure (ν : Measure X) (H : X → ℝ) (E : ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable H μ ∧ (∫ x, H x ∂μ = E) ∧
    ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable H σ → (∫ x, H x ∂σ = E) →
      InformationTheory.klDiv μ ν ≤ InformationTheory.klDiv σ ν

/-- Defining characterization of `MeasureTheory.IsMaxEntropyMeasure`. -/
theorem isMaxEntropyMeasure_def (ν : Measure X) (H : X → ℝ) (E : ℝ) (μ : Measure X) :
    IsMaxEntropyMeasure ν H E μ ↔
      IsProbabilityMeasure μ ∧ Integrable H μ ∧ (∫ x, H x ∂μ = E) ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable H σ → (∫ x, H x ∂σ = E) →
          InformationTheory.klDiv μ ν ≤ InformationTheory.klDiv σ ν :=
  Iff.rfl

/-- Simp characterization unfolding `MeasureTheory.IsMaxEntropyMeasure`. -/
@[simp, grind =]
theorem isMaxEntropyMeasure_iff {ν : Measure X} {H : X → ℝ} {E : ℝ} {μ : Measure X} :
    IsMaxEntropyMeasure ν H E μ ↔
      IsProbabilityMeasure μ ∧ Integrable H μ ∧ (∫ x, H x ∂μ = E) ∧
        ∀ σ : Measure X, IsProbabilityMeasure σ → Integrable H σ → (∫ x, H x ∂σ = E) →
          InformationTheory.klDiv μ ν ≤ InformationTheory.klDiv σ ν :=
  Iff.rfl

/-- Every maximum-entropy measure is a probability measure. -/
theorem IsMaxEntropyMeasure.isProbabilityMeasure {ν : Measure X} {H : X → ℝ} {E : ℝ}
    {μ : Measure X} (h : IsMaxEntropyMeasure ν H E μ) : IsProbabilityMeasure μ :=
  h.1

/-- The Hamiltonian $H$ is integrable against any maximum-entropy measure $\mu$. -/
theorem IsMaxEntropyMeasure.integrable {ν : Measure X} {H : X → ℝ} {E : ℝ} {μ : Measure X}
    (h : IsMaxEntropyMeasure ν H E μ) : Integrable H μ :=
  h.2.1

/-- Any maximum-entropy measure for target energy $E$ has expected energy $\int H\,d\mu = E$. -/
theorem IsMaxEntropyMeasure.integral_eq {ν : Measure X} {H : X → ℝ} {E : ℝ} {μ : Measure X}
    (h : IsMaxEntropyMeasure ν H E μ) : ∫ x, H x ∂μ = E :=
  h.2.2.1

/-- A maximum-entropy measure achieves at most the relative entropy
$D_{\mathrm{KL}}(\sigma \Vert \nu)$ of any competing probability measure $\sigma$ with integrable
$H$ and $\int H\,d\sigma = E$. -/
theorem IsMaxEntropyMeasure.klDiv_le {ν : Measure X} {H : X → ℝ} {E : ℝ} {μ σ : Measure X}
    (h : IsMaxEntropyMeasure ν H E μ) (hσ : IsProbabilityMeasure σ) (hHσ : Integrable H σ)
    (hEσ : ∫ x, H x ∂σ = E) :
    InformationTheory.klDiv μ ν ≤ InformationTheory.klDiv σ ν :=
  h.2.2.2 σ hσ hHσ hEσ

private lemma integral_neg_mul_sub_const {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ}
    {H : X → ℝ} (hHμ : Integrable H μ) (c : ℝ) :
    ∫ x, (-(β * H x) - c) ∂μ = -(β * ∫ x, H x ∂μ) - c := by
  have hneg : Integrable (fun x ↦ -(β * H x)) μ := (hHμ.const_mul β).neg
  rw [integral_sub hneg (integrable_const _), integral_neg, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

end MaxEntropyDefinition

section JaynesPrinciple

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {H : X → ℝ} {β : ℝ}

/-! ### Csiszár's Pythagorean identity and Jaynes' maximum-entropy principle -/

/-- Relative to a probability measure $\nu$, if $\exp(-\beta H) \in L^1(\nu)$ and
$H \in L^1(\mu_{\nu,\beta,H})$, then $D_{\mathrm{KL}}(\mu_{\nu,\beta,H} \Vert \nu) \neq \infty$. -/
theorem klDiv_gibbsMeasure_self_ne_top
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    InformationTheory.klDiv (gibbsMeasure ν β H) ν ≠ ∞ := by
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  exact (klDiv_gibbsMeasure_ne_top_iff hZ hHg).mp (by simp [InformationTheory.klDiv_self])

/-- Relative to a probability measure $\nu$, the equilibrium relative entropy of $\mu_{\nu,\beta,H}$
satisfies
$D_{\mathrm{KL}}(\mu_{\nu,\beta,H} \Vert \nu) =
  -\beta \int H\,d\mu_{\nu,\beta,H} - \log Z_\nu(\beta, H)$. -/
theorem toReal_klDiv_gibbsMeasure_self
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    (InformationTheory.klDiv (gibbsMeasure ν β H) ν).toReal =
      -(β * ∫ x, H x ∂(gibbsMeasure ν β H)) - logPartition ν β H := by
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have h_ac : gibbsMeasure ν β H ≪ ν := gibbsMeasure_absolutelyContinuous ν β H
  have h_ne := klDiv_gibbsMeasure_self_ne_top hZ hHg
  have h_llr : Integrable (llr (gibbsMeasure ν β H) ν) (gibbsMeasure ν β H) :=
    (InformationTheory.klDiv_ne_top_iff.mp h_ne).2
  have h_llr_ν : llr (gibbsMeasure ν β H) ν =ᵐ[ν] fun x ↦ -(β * H x) - logPartition ν β H := by
    simpa only [llr_def] using log_rnDeriv_gibbsMeasure_self hZ
  rw [InformationTheory.toReal_klDiv h_ac h_llr, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae (h_ac.ae_le h_llr_ν),
    integral_neg_mul_sub_const hHg]

/-- **Energy-hyperplane Pythagorean identity**: for any $\beta \in \mathbb{R}$, probability
measures $\nu$ and $\mu$ with $\exp(-\beta H) \in L^1(\nu)$, $H \in L^1(\mu_{\nu,\beta,H})$,
$H \in L^1(\mu)$, and $\int H\,d\mu = \int H\,d\mu_{\nu,\beta,H}$ satisfy
$D_{\mathrm{KL}}(\mu \Vert \nu) =
  D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H}) + D_{\mathrm{KL}}(\mu_{\nu,\beta,H} \Vert \nu)$
in `ℝ≥0∞` (including when both sides equal $\infty$). -/
theorem klDiv_eq_klDiv_gibbsMeasure_add_of_integral_eq
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H))
    {μ : Measure X} [IsProbabilityMeasure μ] (hHμ : Integrable H μ)
    (hE : ∫ x, H x ∂μ = ∫ x, H x ∂(gibbsMeasure ν β H)) :
    InformationTheory.klDiv μ ν =
      InformationTheory.klDiv μ (gibbsMeasure ν β H) +
        InformationTheory.klDiv (gibbsMeasure ν β H) ν := by
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have hγν : gibbsMeasure ν β H ≪ ν := gibbsMeasure_absolutelyContinuous ν β H
  have hνγ : ν ≪ gibbsMeasure ν β H := absolutelyContinuous_gibbsMeasure hZ
  by_cases hμν : μ ≪ ν
  · have hμγ : μ ≪ gibbsMeasure ν β H := hμν.trans hνγ
    have h_llr_ν : llr (gibbsMeasure ν β H) ν =ᵐ[ν] fun x ↦ -(β * H x) - logPartition ν β H := by
      simpa only [llr_def] using log_rnDeriv_gibbsMeasure_self hZ
    have h_llr_μ := hμν.ae_le h_llr_ν
    have h_llr_γ := hγν.ae_le h_llr_ν
    have hint_μ : Integrable (llr (gibbsMeasure ν β H) ν) μ :=
      (integrable_congr h_llr_μ).mpr (((hHμ.const_mul β).neg).sub (integrable_const _))
    have hint_γ : Integrable (llr (gibbsMeasure ν β H) ν) (gibbsMeasure ν β H) :=
      (integrable_congr h_llr_γ).mpr (((hHg.const_mul β).neg).sub (integrable_const _))
    refine TauCeti.klDiv_eq_klDiv_add_klDiv hμγ hγν hint_μ hint_γ ?_
    rw [integral_congr_ae h_llr_μ, integral_congr_ae h_llr_γ,
      integral_neg_mul_sub_const hHμ, integral_neg_mul_sub_const hHg, hE]
  · have hμγ : ¬ μ ≪ gibbsMeasure ν β H := fun h ↦ hμν (h.trans hγν)
    simp [InformationTheory.klDiv_of_not_ac hμν, InformationTheory.klDiv_of_not_ac hμγ]

/-- The Gibbs measure $\mu_{\nu,\beta,H}$ is a maximum-entropy measure relative to $\nu$ at its own
expected energy $\int H\,d\mu_{\nu,\beta,H}$. -/
theorem isMaxEntropyMeasure_gibbsMeasure
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsMaxEntropyMeasure ν H (∫ x, H x ∂(gibbsMeasure ν β H)) (gibbsMeasure ν β H) := by
  refine ⟨isProbabilityMeasure_gibbsMeasure hZ, hHg, rfl, fun σ hσ hHσ hEσ ↦ ?_⟩
  have : IsProbabilityMeasure σ := hσ
  rw [klDiv_eq_klDiv_gibbsMeasure_add_of_integral_eq hZ hHg hHσ hEσ]
  exact le_add_self

/-- **Jaynes' maximum-entropy principle**: for any $\beta \in \mathbb{R}$, a measure $\mu$ is a
maximum-entropy measure relative to $\nu$ for $H$ at energy $\int H\,d\mu_{\nu,\beta,H}$ if and
only if $\mu = \mu_{\nu,\beta,H}$. -/
theorem isMaxEntropyMeasure_iff_eq_gibbsMeasure
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) {μ : Measure X} :
    IsMaxEntropyMeasure ν H (∫ x, H x ∂(gibbsMeasure ν β H)) μ ↔ μ = gibbsMeasure ν β H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isMaxEntropyMeasure_gibbsMeasure hZ hHg⟩
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have hle := h.klDiv_le inferInstance hHg rfl
  rw [klDiv_eq_klDiv_gibbsMeasure_add_of_integral_eq hZ hHg h.integrable h.integral_eq] at hle
  have hne : InformationTheory.klDiv (gibbsMeasure ν β H) ν ≠ ∞ :=
    klDiv_gibbsMeasure_self_ne_top hZ hHg
  have hkl_le_zero : InformationTheory.klDiv μ (gibbsMeasure ν β H) ≤ 0 :=
    (ENNReal.add_le_add_iff_right hne).mp (by simpa only [zero_add] using hle)
  exact InformationTheory.klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hkl_le_zero)

/-- **Sublevel half-space optimality**: when $\beta \ge 0$, every probability measure $\mu$ with
$H \in L^1(\mu)$ and $\int H\,d\mu \le \int H\,d\mu_{\nu,\beta,H}$ satisfies
$D_{\mathrm{KL}}(\mu_{\nu,\beta,H} \Vert \nu) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem klDiv_gibbsMeasure_le_of_integral_le
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) (hβ : 0 ≤ β)
    {μ : Measure X} [IsProbabilityMeasure μ] (hHμ : Integrable H μ)
    (hE : ∫ x, H x ∂μ ≤ ∫ x, H x ∂(gibbsMeasure ν β H)) :
    InformationTheory.klDiv (gibbsMeasure ν β H) ν ≤ InformationTheory.klDiv μ ν := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simp
  by_cases hkl : InformationTheory.klDiv μ ν = ∞
  · simp [hkl]
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have hgap := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy hβ_pos hZ hHμ hkl
  have hne_g := klDiv_gibbsMeasure_self_ne_top hZ hHg
  have hgap_g := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy hβ_pos hZ hHg hne_g
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero] at hgap_g
  have h_inv_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
  have h_nonneg : 0 ≤ β⁻¹ * (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal :=
    mul_nonneg h_inv_pos.le ENNReal.toReal_nonneg
  have h_inv_le : β⁻¹ * (InformationTheory.klDiv (gibbsMeasure ν β H) ν).toReal ≤
      β⁻¹ * (InformationTheory.klDiv μ ν).toReal := by
    linarith
  have h_toReal_le : (InformationTheory.klDiv (gibbsMeasure ν β H) ν).toReal ≤
      (InformationTheory.klDiv μ ν).toReal :=
    le_of_mul_le_mul_left h_inv_le h_inv_pos
  exact (ENNReal.toReal_le_toReal hne_g hkl).mp h_toReal_le

/-- **Sublevel half-space uniqueness**: when $\beta \ge 0$, if a probability measure $\mu$ with
$H \in L^1(\mu)$ and $\int H\,d\mu \le \int H\,d\mu_{\nu,\beta,H}$ achieves
$D_{\mathrm{KL}}(\mu \Vert \nu) \le D_{\mathrm{KL}}(\mu_{\nu,\beta,H} \Vert \nu)$, then
$\mu = \mu_{\nu,\beta,H}$. -/
theorem eq_gibbsMeasure_of_klDiv_le_of_integral_le
    (hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) (hβ : 0 ≤ β)
    {μ : Measure X} [IsProbabilityMeasure μ] (hHμ : Integrable H μ)
    (hE : ∫ x, H x ∂μ ≤ ∫ x, H x ∂(gibbsMeasure ν β H))
    (hkl_le : InformationTheory.klDiv μ ν ≤ InformationTheory.klDiv (gibbsMeasure ν β H) ν) :
    μ = gibbsMeasure ν β H := by
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have hne_g := klDiv_gibbsMeasure_self_ne_top hZ hHg
  have hkl_ne : InformationTheory.klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top hne_g hkl_le
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · rw [gibbsMeasure_zero_temp] at hkl_le ⊢
    rw [InformationTheory.klDiv_self, nonpos_iff_eq_zero] at hkl_le
    exact InformationTheory.klDiv_eq_zero_iff.mp hkl_le
  have hgap := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy hβ_pos hZ hHμ hkl_ne
  have hgap_g := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy hβ_pos hZ hHg hne_g
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero] at hgap_g
  have h_toReal_le : (InformationTheory.klDiv μ ν).toReal ≤
      (InformationTheory.klDiv (gibbsMeasure ν β H) ν).toReal :=
    (ENNReal.toReal_le_toReal hkl_ne hne_g).mpr hkl_le
  have h_inv_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
  have h_inv_kl_le : β⁻¹ * (InformationTheory.klDiv μ ν).toReal ≤
      β⁻¹ * (InformationTheory.klDiv (gibbsMeasure ν β H) ν).toReal :=
    mul_le_mul_of_nonneg_left h_toReal_le h_inv_pos.le
  have h_prod_nonpos : β⁻¹ * (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal ≤ 0 := by
    linarith
  have h_toReal_zero : (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h_prod_nonpos h_inv_pos) ENNReal.toReal_nonneg
  have hkl_g_ne : InformationTheory.klDiv μ (gibbsMeasure ν β H) ≠ ∞ :=
    klDiv_gibbsMeasure_ne_top hZ hHμ hkl_ne
  have hkl_zero : InformationTheory.klDiv μ (gibbsMeasure ν β H) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h_toReal_zero).resolve_right hkl_g_ne
  exact InformationTheory.klDiv_eq_zero_iff.mp hkl_zero

end JaynesPrinciple

section Witnesses

/-! ### Quantitative two-point and `Bool` witnesses -/

private lemma isProbabilityMeasure_twoPoint {X : Type*} [MeasurableSpace X] (x₀ x₁ : X) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) := by
  refine ⟨?_⟩
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integrable_twoPoint {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x₀ x₁ : X) (f : X → ℝ) :
    Integrable f ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) :=
  ((integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)).smul_measure
    (by norm_num)

private lemma integral_twoPoint {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x₀ x₁ : X) (f : X → ℝ) :
    ∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) = 2⁻¹ * (f x₀ + f x₁) := by
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Against $\nu = \frac{1}{2}(\delta_{x_0} + \delta_{x_1})$ on a space with measurable singletons,
any $H : X \to \mathbb{R}$ with $H(x_0) = 0$ and $H(x_1) = 1$ has Gibbs expected energy
$(1 + e^\beta)^{-1}$ for every $\beta \in \mathbb{R}$. -/
theorem integral_gibbsMeasure_twoPoint_zero_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {x₀ x₁ : X} {H : X → ℝ} (hH₀ : H x₀ = 0) (hH₁ : H x₁ = 1)
    (β : ℝ) :
    ∫ x, H x ∂(gibbsMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H) =
      (1 + Real.exp β)⁻¹ := by
  rw [integral_gibbsMeasure, gibbsPartition_def, integral_twoPoint, integral_twoPoint]
  simp only [smul_eq_mul, hH₀, hH₁, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hden : 2⁻¹ * (1 + Real.exp (-β)) ≠ 0 := by positivity
  calc
    2⁻¹ * (0 + Real.exp (-β) / (2⁻¹ * (1 + Real.exp (-β))))
      = (Real.exp (-β) * Real.exp β) / ((1 + Real.exp (-β)) * Real.exp β) := by
        rw [mul_div_mul_right _ _ (Real.exp_pos β).ne']
        field_simp
        ring
    _ = (1 + Real.exp β)⁻¹ := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, add_comm (Real.exp β) 1, one_div]

/-- Against $\nu = \frac{1}{2}(\delta_{x_0} + \delta_{x_1})$, when $H(x_0) = 0$ and $H(x_1) = 1$,
$\mu_{\nu,\beta,H}$ is a maximum-entropy measure at energy $(1 + e^\beta)^{-1}$ for all
$\beta \in \mathbb{R}$. -/
theorem isMaxEntropyMeasure_twoPoint_zero_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {x₀ x₁ : X} {H : X → ℝ} (hH₀ : H x₀ = 0) (hH₁ : H x₁ = 1)
    (β : ℝ) :
    IsMaxEntropyMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁))
      H (1 + Real.exp β)⁻¹
      (gibbsMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) β H) := by
  set ν : Measure X := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint x₀ x₁
  have hZ : Integrable (fun x ↦ Real.exp (-(β * H x))) ν := integrable_twoPoint x₀ x₁ _
  have hHg : Integrable H (gibbsMeasure ν β H) :=
    (integrable_gibbsMeasure_iff hZ H).mpr (integrable_twoPoint x₀ x₁ _)
  rw [← integral_gibbsMeasure_twoPoint_zero_one hH₀ hH₁ β]
  exact isMaxEntropyMeasure_gibbsMeasure hZ hHg

/-- When $H(x_1) = 1$, the point mass $\delta_{x_1}$ has expected energy $1 \neq (1 + e^\beta)^{-1}$
and is not a maximum-entropy measure relative to $\frac{1}{2}(\delta_{x_0} + \delta_{x_1})$ at
energy $(1 + e^\beta)^{-1}$ for any $\beta \in \mathbb{R}$. -/
theorem not_isMaxEntropyMeasure_dirac_twoPoint_zero_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x₀ : X) {x₁ : X} {H : X → ℝ} (hH₁ : H x₁ = 1) (β : ℝ) :
    ¬ IsMaxEntropyMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁))
      H (1 + Real.exp β)⁻¹ (Measure.dirac x₁) := by
  intro h
  have hE := h.integral_eq
  rw [integral_dirac, hH₁] at hE
  have h_eq : 1 + Real.exp β = 1 := by simpa only [inv_one, inv_inv] using congrArg Inv.inv hE.symm
  linarith [Real.exp_pos β]

/-- Against $\nu = \frac{1}{2}(\delta_{x_0} + \delta_{x_1})$, when $H(x_0) = 0$, $H(x_1) = 1$, and
$\beta \neq 0$, the uniform prior $\nu$ has expected energy $\frac{1}{2} \neq (1 + e^\beta)^{-1}$
and is not a maximum-entropy measure at energy $(1 + e^\beta)^{-1}$. -/
theorem not_isMaxEntropyMeasure_uniform_twoPoint_zero_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {x₀ x₁ : X} {H : X → ℝ} (hH₀ : H x₀ = 0) (hH₁ : H x₁ = 1)
    {β : ℝ} (hβ : β ≠ 0) :
    ¬ IsMaxEntropyMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁))
      H (1 + Real.exp β)⁻¹ ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) := by
  intro h
  have hE := h.integral_eq
  rw [integral_twoPoint, hH₀, hH₁, zero_add, mul_one] at hE
  have h_eq : 1 + Real.exp β = 2 := by simpa only [inv_inv] using congrArg Inv.inv hE.symm
  exact hβ (Real.exp_injective (by simpa only [Real.exp_zero] using (by linarith : Real.exp β = 1)))

/-- For the identically zero Hamiltonian $H = 0$, $\nu = \frac{1}{2}(\delta_{x_0} + \delta_{x_1})$
is a maximum-entropy measure relative to itself at energy $0$. -/
theorem isMaxEntropyMeasure_zero_twoPoint {X : Type*} [MeasurableSpace X] (x₀ x₁ : X) :
    IsMaxEntropyMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) 0 0
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) :=
    isProbabilityMeasure_twoPoint x₀ x₁
  refine ⟨inferInstance, integrable_zero _ _ _, integral_zero _ _, fun σ _ _ _ ↦ ?_⟩
  simp only [InformationTheory.klDiv_self, zero_le]

/-- For distinct points $x_0 \neq x_1$ in a space with measurable singletons,
$D_{\mathrm{KL}}(\delta_{x_0} \Vert \frac{1}{2}(\delta_{x_0} + \delta_{x_1})) = \log 2$. -/
theorem klDiv_dirac_twoPoint_uniform {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) :
    InformationTheory.klDiv (Measure.dirac x₀)
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) = ENNReal.ofReal (Real.log 2) := by
  set ν : Measure X := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint x₀ x₁
  have hac : Measure.dirac x₀ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [ν, smul_apply, add_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
      ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
    exact hs.1
  have hν_x₀ : ν {x₀} = 2⁻¹ := by
    simp [ν, Measure.dirac_apply_of_mem (Set.mem_singleton x₀), Set.mem_singleton_iff, hx.symm]
  have hν_real : ν.real {x₀} = 2⁻¹ := by simp [Measure.real, hν_x₀]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac (integrable_dirac eNorm_lt_top),
    integral_dirac, probReal_univ, probReal_univ, add_sub_cancel_right,
    Measure.llr_eq_log_real_div_real_singleton _ _ x₀ (by simp [hν_x₀]) (measure_ne_top ν _),
    hν_real]
  have h_dirac_real : (Measure.dirac x₀ : Measure X).real {x₀} = 1 := by simp [Measure.real]
  rw [h_dirac_real]
  norm_num

/-- For distinct points $x_0 \neq x_1$ in a space with measurable singletons, $\delta_{x_0}$ is not
a maximum-entropy measure relative to $\frac{1}{2}(\delta_{x_0} + \delta_{x_1})$ for $H = 0$ at
energy $0$. -/
theorem not_isMaxEntropyMeasure_zero_dirac_twoPoint {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {x₀ x₁ : X} (hx : x₀ ≠ x₁) :
    ¬ IsMaxEntropyMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁))
      0 0 (Measure.dirac x₀) := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)) :=
    isProbabilityMeasure_twoPoint x₀ x₁
  intro h
  have hle := h.klDiv_le (isProbabilityMeasure_twoPoint x₀ x₁) (integrable_zero _ _ _)
    (integral_zero _ _)
  rw [klDiv_dirac_twoPoint_uniform hx, InformationTheory.klDiv_self, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hle
  linarith [Real.log_pos one_lt_two]

private noncomputable def maxEntPrior : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private def maxEntHam (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Positive non-vacuity witness on the nontrivial carrier `Bool`: there exist a probability
reference measure $\nu$ on `Bool`, an injective Hamiltonian $H : \mathrm{Bool} \to \mathbb{R}$, a
target energy $E \in \mathbb{R}$, and a measure $\mu$ satisfying `IsMaxEntropyMeasure ν H E μ`. -/
theorem exists_isMaxEntropyMeasure_bool :
    ∃ (ν : Measure Bool) (H : Bool → ℝ) (E : ℝ) (μ : Measure Bool),
      IsProbabilityMeasure ν ∧ Function.Injective H ∧ IsMaxEntropyMeasure ν H E μ := by
  refine ⟨maxEntPrior, maxEntHam, (1 + Real.exp 1)⁻¹, gibbsMeasure maxEntPrior 1 maxEntHam,
    isProbabilityMeasure_twoPoint false true, ?_,
    isMaxEntropyMeasure_twoPoint_zero_one (x₀ := false) (x₁ := true) (H := maxEntHam) rfl rfl 1⟩
  rintro (_ | _) (_ | _) h <;> simp [maxEntHam] at h ⊢

/-- Negative non-tautology separation witness on the nontrivial carrier `Bool`: there exist a
probability reference measure $\nu$ on `Bool`, a Hamiltonian $H : \mathrm{Bool} \to \mathbb{R}$, a
target energy $E \in \mathbb{R}$, and a feasible probability measure $\mu$ with $\int H\,d\mu = E$
such that `¬ IsMaxEntropyMeasure ν H E μ`. -/
theorem exists_not_isMaxEntropyMeasure_bool :
    ∃ (ν : Measure Bool) (H : Bool → ℝ) (E : ℝ) (μ : Measure Bool),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧ Integrable H μ ∧ (∫ b, H b ∂μ = E) ∧
        ¬ IsMaxEntropyMeasure ν H E μ :=
  ⟨maxEntPrior, 0, 0, Measure.dirac false, isProbabilityMeasure_twoPoint false true,
    inferInstance, integrable_zero _ _ _, integral_zero _ _,
    not_isMaxEntropyMeasure_zero_dirac_twoPoint Bool.false_ne_true⟩

end Witnesses

end MeasureTheory
