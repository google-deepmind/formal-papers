module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Levy.Basic

import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bochner Subordination of Euclidean Heat Kernels and the Cauchy--Poisson Jump Heat Kernel

This module formalizes Bochner subordination of the multivariate Euclidean Gauss--Weierstrass heat
kernel (`TauCeti.heatKernel`) against the one-sided $1/2$-stable Lévy subordinator density
(`TauCeti.Probability.levyPDFReal`), producing in closed form the rotationally invariant
Cauchy--Poisson jump heat kernel on any real inner product space $E$.

## Main declarations

- `ProbabilityTheory.cauchyPoissonConst`: the Cauchy--Poisson normalizing constant
  $c_d = \Gamma((d + 1)/2) / \pi^{(d + 1)/2}$ in dimension $d \in \mathbb{N}$, together with strict
  positivity, the two-step recurrence, and low-dimensional evaluations ($c_0 = 1$, $c_1 = 1 / \pi$,
  $c_2 = 1 / (2 \pi)$, $c_3 = 1 / \pi^2$).
- `ProbabilityTheory.cauchyPoissonHeatKernel`: the multivariate Cauchy--Poisson jump heat kernel
  $P_t^{\mathrm{C}}(x) = c_d t (t^2 + \|x\|^2)^{-(d + 1)/2}$ for $t > 0$ (and $0$ for $t \le 0$).
- `ProbabilityTheory.bochnerSubordinatedHeatKernel`: the $1/2$-stable Bochner-subordinated Gaussian
  heat kernel $P_t^{\mathrm{sub}}(x) = \int_{(0, \infty)} K_s(x)\,g_{t^2 / 2}(s)\,ds$ for $t > 0$
  (and $0$ for $t \le 0$).
- `ProbabilityTheory.integrableOn_heatKernel_mul_levyPDFReal`,
  `ProbabilityTheory.integrable_heatKernel_mul_levyPDFReal`, and
  `ProbabilityTheory.bochnerSubordinatedHeatKernel_eq_cauchyPoissonHeatKernel`: Lebesgue
  integrability of the subordination integrand and the exact Bochner subordination identity
  $P_t^{\mathrm{sub}}(x) = P_t^{\mathrm{C}}(x)$ for all $t \in \mathbb{R}$ and $x \in E$.
- `ProbabilityTheory.cauchyPoissonHeatKernel_real_of_pos`,
  `ProbabilityTheory.cauchyPoissonHeatKernel_eq_cauchyPDFReal`,
  `ProbabilityTheory.integrable_cauchyPoissonHeatKernel_mul_sub`, and
  `ProbabilityTheory.integral_cauchyPoissonHeatKernel_mul_sub`: one-dimensional specialization to
  the centred Cauchy density (`ProbabilityTheory.cauchyPDFReal`) and the pointwise
  Chapman--Kolmogorov convolution semigroup identity on $\mathbb{R}$.
- `ProbabilityTheory.cauchyPoissonHeatKernel_pos`, `ProbabilityTheory.cauchyPoissonHeatKernel_neg`,
  `ProbabilityTheory.cauchyPoissonHeatKernel_linearIsometryEquiv`,
  `ProbabilityTheory.contDiff_cauchyPoissonHeatKernel`,
  `ProbabilityTheory.continuous_cauchyPoissonHeatKernel`,
  `ProbabilityTheory.integrable_cauchyPoissonHeatKernel`,
  `ProbabilityTheory.integral_cauchyPoissonHeatKernel`, and
  `ProbabilityTheory.cauchyPoissonHeatKernel_smul`: positivity, radial/orthogonal invariance,
  smoothness, Bochner integrability with unit total mass, and order-$1$ self-similar scaling
  $P_{\lambda t}^{\mathrm{C}}(\lambda x) = \lambda^{-d} P_t^{\mathrm{C}}(x)$.
- `ProbabilityTheory.cauchyPoissonHeatKernel_zero_right`,
  `ProbabilityTheory.cauchyPoissonHeatKernel_le_onDiag`,
  `ProbabilityTheory.cauchyPoissonHeatKernel_le_offDiag`,
  `ProbabilityTheory.cauchyPoissonHeatKernel_le_min`,
  `ProbabilityTheory.min_le_cauchyPoissonHeatKernel`, and
  `ProbabilityTheory.not_integrable_exp_mul_cauchyPoissonHeatKernel`: Nash on-diagonal decay,
  sharp two-sided Chen--Kumagai jump heat-kernel bounds
  $\asymp \min(t^{-d}, t / \|x\|^{d + 1})$, and divergence of all nonzero exponential moments on
  $\mathbb{R}$.

## References

* Morris Ang, *JT gravity as a conformal scaling limit of random flat combinatorial disks*,
  arXiv:2610.40645 (2026) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Module Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Normalizing constant, Cauchy--Poisson heat kernel, and Bochner subordination -/

/-- The Cauchy--Poisson normalizing constant $c_d = \Gamma((d + 1)/2) / \pi^{(d + 1)/2}$ in
Euclidean dimension $d \in \mathbb{N}$. -/
noncomputable def cauchyPoissonConst (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)

/-- Unfolding formula for `ProbabilityTheory.cauchyPoissonConst`. -/
@[grind =]
lemma cauchyPoissonConst_def (d : ℕ) :
    cauchyPoissonConst d = Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) :=
  (rfl)

/-- The Cauchy--Poisson normalizing constant $c_d$ is strictly positive in every dimension
$d \in \mathbb{N}$. -/
theorem cauchyPoissonConst_pos (d : ℕ) : 0 < cauchyPoissonConst d := by
  rw [cauchyPoissonConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- The Cauchy--Poisson normalizing constant $c_d$ is nonnegative for all $d \in \mathbb{N}$. -/
theorem cauchyPoissonConst_nonneg (d : ℕ) : 0 ≤ cauchyPoissonConst d :=
  (cauchyPoissonConst_pos d).le

/-- The Cauchy--Poisson normalizing constant $c_d$ is nonzero for all $d \in \mathbb{N}$. -/
theorem cauchyPoissonConst_ne_zero (d : ℕ) : cauchyPoissonConst d ≠ 0 :=
  (cauchyPoissonConst_pos d).ne'

/-- In dimension $0$, the Cauchy--Poisson normalizing constant equals $1$. -/
@[simp]
theorem cauchyPoissonConst_zero : cauchyPoissonConst 0 = 1 := by
  rw [cauchyPoissonConst_def]
  simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  exact div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)

/-- In dimension $1$, the Cauchy--Poisson normalizing constant equals $1 / \pi$. -/
@[simp]
theorem cauchyPoissonConst_one : cauchyPoissonConst 1 = 1 / Real.pi := by
  rw [cauchyPoissonConst_def]
  norm_num [Real.Gamma_one]

/-- Two-step dimension recurrence $c_{d + 2} = \frac{d + 1}{2 \pi} c_d$ for the Cauchy--Poisson
normalizing constant. -/
theorem cauchyPoissonConst_add_two (d : ℕ) :
    cauchyPoissonConst (d + 2) = (((d : ℝ) + 1) / (2 * Real.pi)) * cauchyPoissonConst d := by
  rw [cauchyPoissonConst_def, cauchyPoissonConst_def]
  have hs : (((d + 2 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have hne : ((d : ℝ) + 1) / 2 ≠ 0 := by positivity
  rw [hs, Real.Gamma_add_one hne, Real.rpow_add_one Real.pi_pos.ne']
  ring

/-- In dimension $2$, the planar Poisson normalizing constant equals $1 / (2 \pi)$. -/
@[simp]
theorem cauchyPoissonConst_two : cauchyPoissonConst 2 = 1 / (2 * Real.pi) := by
  have h := cauchyPoissonConst_add_two 0
  rw [cauchyPoissonConst_zero] at h
  linarith [h]

/-- In dimension $3$, the Cauchy--Poisson normalizing constant equals $1 / \pi^2$. -/
@[simp]
theorem cauchyPoissonConst_three : cauchyPoissonConst 3 = 1 / Real.pi ^ 2 := by
  have h := cauchyPoissonConst_add_two 1
  rw [cauchyPoissonConst_one] at h
  push_cast at h
  calc
    cauchyPoissonConst 3 = ((1 + 1) / (2 * Real.pi)) * (1 / Real.pi) := h
    _ = 1 / Real.pi ^ 2 := by field_simp; ring

section KernelDefinitions

/-- The multivariate Euclidean Cauchy--Poisson jump heat kernel on a real inner
product space $E$ of dimension $d$: for $t > 0$,
$P_t^{\mathrm{C}}(x) = c_d t / (t^2 + \|x\|^2)^{(d + 1)/2}$, and for $t \le 0$,
$P_t^{\mathrm{C}}(x) = 0$. -/
noncomputable def cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : E) : ℝ :=
  if 0 < t then
    cauchyPoissonConst (finrank ℝ E) *
      (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2))
  else 0

/-- Unfolding formula for `ProbabilityTheory.cauchyPoissonHeatKernel`. -/
@[grind =]
lemma cauchyPoissonHeatKernel_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : E) :
    cauchyPoissonHeatKernel t x =
      if 0 < t then
        cauchyPoissonConst (finrank ℝ E) *
          (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2))
      else 0 :=
  (rfl)

/-- At positive time $t > 0$, `ProbabilityTheory.cauchyPoissonHeatKernel` evaluates to its rational
power formula $c_d t / (t^2 + \|x\|^2)^{(d + 1)/2}$. -/
theorem cauchyPoissonHeatKernel_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (x : E) :
    cauchyPoissonHeatKernel t x =
      cauchyPoissonConst (finrank ℝ E) *
        (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2)) := by
  rw [cauchyPoissonHeatKernel_def, ite_eq_left ht]

/-- At nonpositive time $t \le 0$, `ProbabilityTheory.cauchyPoissonHeatKernel` vanishes. -/
@[simp, grind =]
theorem cauchyPoissonHeatKernel_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : t ≤ 0) (x : E) :
    cauchyPoissonHeatKernel t x = 0 := by
  rw [cauchyPoissonHeatKernel_def, ite_eq_right (not_lt.mpr ht)]

/-- The $1/2$-stable Bochner-subordinated Gaussian heat kernel on a real inner
product space $E$: for $t > 0$, it integrates `TauCeti.heatKernel` against the one-sided
$1/2$-stable Lévy density `TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2)` over $(0, \infty)$, and
vanishes for $t \le 0$. -/
noncomputable def bochnerSubordinatedHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : E) : ℝ :=
  if 0 < t then
    ∫ s in Ioi (0 : ℝ),
      TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s
  else 0

/-- Unfolding formula for `ProbabilityTheory.bochnerSubordinatedHeatKernel`. -/
@[grind =]
lemma bochnerSubordinatedHeatKernel_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : E) :
    bochnerSubordinatedHeatKernel t x =
      if 0 < t then
        ∫ s in Ioi (0 : ℝ),
          TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s
      else 0 :=
  (rfl)

/-- At positive time $t > 0$, `ProbabilityTheory.bochnerSubordinatedHeatKernel` is given by the
Bochner subordination integral over $(0, \infty)$. -/
theorem bochnerSubordinatedHeatKernel_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t)
    (x : E) :
    bochnerSubordinatedHeatKernel t x =
      ∫ s in Ioi (0 : ℝ),
        TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s := by
  rw [bochnerSubordinatedHeatKernel_def, ite_eq_left ht]

/-- At nonpositive time $t \le 0$, `ProbabilityTheory.bochnerSubordinatedHeatKernel` vanishes. -/
@[simp, grind =]
theorem bochnerSubordinatedHeatKernel_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : t ≤ 0)
    (x : E) :
    bochnerSubordinatedHeatKernel t x = 0 := by
  rw [bochnerSubordinatedHeatKernel_def, ite_eq_right (not_lt.mpr ht)]

/-- For $t > 0$, because `TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2)` vanishes on $(-\infty, 0]$,
the Bochner subordination integral over $(0, \infty)$ agrees with the integral over the whole real
line $\mathbb{R}$. -/
theorem bochnerSubordinatedHeatKernel_eq_integral_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t)
    (x : E) :
    bochnerSubordinatedHeatKernel t x =
      ∫ s : ℝ, TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s := by
  rw [bochnerSubordinatedHeatKernel_of_pos ht]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
  rw [TauCeti.Probability.levyPDFReal_of_le (not_lt.mp hs), mul_zero]

end KernelDefinitions

/-- Active positive-time witness on the nontrivial carrier $\mathbb{R}$: at $t = 1$ and $x = 0$,
`ProbabilityTheory.cauchyPoissonHeatKernel 1 (0 : ℝ)` is strictly positive. -/
theorem cauchyPoissonHeatKernel_one_zero_real_pos :
    0 < cauchyPoissonHeatKernel 1 (0 : ℝ) := by
  rw [cauchyPoissonHeatKernel_of_pos one_pos]
  exact mul_pos (cauchyPoissonConst_pos _)
    (div_pos one_pos (Real.rpow_pos_of_pos (by positivity) _))

/-- Negative-time boundary witness on the nontrivial carrier $\mathbb{R}$: at $t = -1$ and $x = 0$,
`ProbabilityTheory.cauchyPoissonHeatKernel (-1) (0 : ℝ)` vanishes. -/
theorem cauchyPoissonHeatKernel_neg_one_zero_real :
    cauchyPoissonHeatKernel (-1) (0 : ℝ) = 0 :=
  cauchyPoissonHeatKernel_of_nonpos (by norm_num) 0

/-! ### Exact Bochner subordination identity -/

section SubordinationIdentity

private lemma image_div_Ioi {B : ℝ} (hB : 0 < B) :
    (fun u : ℝ ↦ B / u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext s
  simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ div_pos hB hu, fun hs ↦ ⟨B / s, div_pos hB hs, by field_simp⟩⟩

private lemma injOn_div_Ioi {B : ℝ} (hB : 0 < B) :
    InjOn (fun u : ℝ ↦ B / u) (Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
  have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
  nlinarith [(div_eq_div_iff hu0 hv0).mp huv, hB]

private lemma hasDerivWithinAt_div_Ioi (B : ℝ) {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun z : ℝ ↦ B / z) (-(B / u ^ 2)) (Ioi (0 : ℝ)) u := by
  have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
  have hfun : (fun z : ℝ ↦ B / z) = fun z : ℝ ↦ B * z⁻¹ := funext fun z ↦ div_eq_mul_inv B z
  rw [hfun]
  refine (((hasDerivAt_inv hu0).const_mul B).congr_deriv ?_).hasDerivWithinAt
  ring

private lemma subordination_integrand_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : E) :
    TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s =
      (4 : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) * Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) *
        (t / 2) * s ^ (-(((finrank ℝ E : ℝ) + 3) / 2)) *
        Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / (4 * s))) := by
  rw [TauCeti.heatKernel_apply, TauCeti.Probability.levyPDFReal_of_lt hs]
  have hsub : s - 0 = s := sub_zero s
  have hsqrt : √(t ^ 2 / 2 / (2 * Real.pi)) = t / 2 * Real.pi ^ (-(1 / 2 : ℝ)) := by
    have h1 : t ^ 2 / 2 / (2 * Real.pi) = (t / 2) ^ 2 * Real.pi⁻¹ := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (half_pos ht).le,
      Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le]
  have h4πs : (4 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) =
      (4 : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) * Real.pi ^ (-(finrank ℝ E : ℝ) / 2) *
        s ^ (-(finrank ℝ E : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) Real.pi_pos.le]
  have hpi : Real.pi ^ (-(finrank ℝ E : ℝ) / 2) * Real.pi ^ (-(1 / 2 : ℝ)) =
      Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hs_pow : s ^ (-(finrank ℝ E : ℝ) / 2) * s ^ (-(3 / 2 : ℝ)) =
      s ^ (-(((finrank ℝ E : ℝ) + 3) / 2)) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have hexp : Real.exp (-‖x‖ ^ 2 / (4 * s)) * Real.exp (-(t ^ 2 / 2) / (2 * s)) =
      Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / (4 * s))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hsub, hsqrt, h4πs]
  calc
    (4 : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) * Real.pi ^ (-(finrank ℝ E : ℝ) / 2) *
        s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) *
        (t / 2 * Real.pi ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(t ^ 2 / 2) / (2 * s)))
      = (4 : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) *
          (Real.pi ^ (-(finrank ℝ E : ℝ) / 2) * Real.pi ^ (-(1 / 2 : ℝ))) *
          (t / 2) * (s ^ (-(finrank ℝ E : ℝ) / 2) * s ^ (-(3 / 2 : ℝ))) *
          (Real.exp (-‖x‖ ^ 2 / (4 * s)) * Real.exp (-(t ^ 2 / 2) / (2 * s))) := by ring
    _ = (4 : ℝ) ^ (-(finrank ℝ E : ℝ) / 2) * Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) *
          (t / 2) * s ^ (-(((finrank ℝ E : ℝ) + 3) / 2)) *
          Real.exp (-((t ^ 2 + ‖x‖ ^ 2) / (4 * s))) := by
          rw [hpi, hs_pow, hexp]

private lemma subordination_pullback_eq (d : ℕ) {B t u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    |-(B / u ^ 2)| *
      ((4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
        (B / u) ^ (-(((d : ℝ) + 3) / 2)) * Real.exp (-(4 * B / (4 * (B / u))))) =
      ((4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
        B ^ (-(((d : ℝ) + 1) / 2))) * (Real.exp (-u) * u ^ (((d : ℝ) + 1) / 2 - 1)) := by
  rw [abs_neg, abs_of_pos (div_pos hB (sq_pos_of_pos hu))]
  have hBu : (B / u) ^ (-(((d : ℝ) + 3) / 2)) =
      B ^ (-(((d : ℝ) + 3) / 2)) * u ^ (((d : ℝ) + 3) / 2) := by
    rw [Real.div_rpow hB.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_neg]
  have hBpow : B * B ^ (-(((d : ℝ) + 3) / 2)) = B ^ (-(((d : ℝ) + 1) / 2)) := by
    rw [mul_comm, ← Real.rpow_add_one hB.ne']
    congr 1; ring
  have hupow : u ^ (((d : ℝ) + 3) / 2) / u ^ 2 = u ^ (((d : ℝ) + 1) / 2 - 1) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu]; congr 1; push_cast; ring
  have hexp : 4 * B / (4 * (B / u)) = u := by field_simp [hB.ne', hu.ne']
  rw [hBu, hexp]
  calc
    B / u ^ 2 * ((4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
        (B ^ (-(((d : ℝ) + 3) / 2)) * u ^ (((d : ℝ) + 3) / 2)) * Real.exp (-u))
      = (4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
          (B * B ^ (-(((d : ℝ) + 3) / 2))) *
          (Real.exp (-u) * (u ^ (((d : ℝ) + 3) / 2) / u ^ 2)) := by ring
    _ = ((4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
          B ^ (-(((d : ℝ) + 1) / 2))) * (Real.exp (-u) * u ^ (((d : ℝ) + 1) / 2 - 1)) := by
          rw [hBpow, hupow]

/-- For every positive time $t > 0$ and spatial vector $x \in E$, the Bochner subordination
integrand $s \mapsto K_s(x)\,g_{t^2 / 2}(s)$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_heatKernel_mul_levyPDFReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t)
    (x : E) :
    IntegrableOn (fun s ↦ TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s)
      (Ioi 0) volume := by
  set d := finrank ℝ E
  set B : ℝ := (t ^ 2 + ‖x‖ ^ 2) / 4
  have hB : 0 < B := by positivity
  let g : ℝ → ℝ := fun s ↦
    (4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
      s ^ (-(((d : ℝ) + 3) / 2)) * Real.exp (-(4 * B / (4 * s)))
  have hcongr : ∀ s ∈ Ioi (0 : ℝ),
      TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s = g s := by
    intro s hs
    rw [subordination_integrand_eq ht hs x]
    simp only [g, d, B]
    congr 2; ring
  refine IntegrableOn.congr_fun ?_ (fun s hs ↦ (hcongr s hs).symm) measurableSet_Ioi
  rw [← image_div_Ioi hB, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ hasDerivWithinAt_div_Ioi B hu) (injOn_div_Ioi hB)]
  have hpull : ∀ u ∈ Ioi (0 : ℝ), |-(B / u ^ 2)| • g (B / u) =
      ((4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
        B ^ (-(((d : ℝ) + 1) / 2))) * (Real.exp (-u) * u ^ (((d : ℝ) + 1) / 2 - 1)) := by
    intro u hu
    simpa only [smul_eq_mul, g] using subordination_pullback_eq d hB hu
  refine IntegrableOn.congr_fun ?_ (fun u hu ↦ (hpull u hu).symm) measurableSet_Ioi
  exact (Real.GammaIntegral_convergent (by positivity)).const_mul _

/-- For every positive time $t > 0$ and spatial vector $x \in E$, the Bochner subordination
integrand $s \mapsto K_s(x)\,g_{t^2 / 2}(s)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_heatKernel_mul_levyPDFReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t)
    (x : E) :
    Integrable (fun s ↦ TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s)
      volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, integrableOn_heatKernel_mul_levyPDFReal ht x⟩
  refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
  rw [TauCeti.Probability.levyPDFReal_of_le hs, mul_zero]

/-- **Exact Bochner subordination formula**: for every $t \in \mathbb{R}$ and $x \in E$,
subordinating the Euclidean Gaussian heat kernel against the one-sided $1/2$-stable Lévy law of
scale $t^2 / 2$ yields the multivariate Cauchy--Poisson jump heat kernel
$P_t^{\mathrm{sub}}(x) = P_t^{\mathrm{C}}(x)$. -/
theorem bochnerSubordinatedHeatKernel_eq_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ)
    (x : E) :
    bochnerSubordinatedHeatKernel t x = cauchyPoissonHeatKernel t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bochnerSubordinatedHeatKernel_of_nonpos ht, cauchyPoissonHeatKernel_of_nonpos ht]
  · rw [bochnerSubordinatedHeatKernel_of_pos ht, cauchyPoissonHeatKernel_of_pos ht]
    set d := finrank ℝ E
    set B : ℝ := (t ^ 2 + ‖x‖ ^ 2) / 4
    have hB : 0 < B := by positivity
    let g : ℝ → ℝ := fun s ↦
      (4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
        s ^ (-(((d : ℝ) + 3) / 2)) * Real.exp (-(4 * B / (4 * s)))
    have hcongr : ∀ s ∈ Ioi (0 : ℝ),
        TauCeti.heatKernel s x * TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s = g s := by
      intro s hs
      rw [subordination_integrand_eq ht hs x]
      simp only [g, d, B]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← image_div_Ioi hB,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u hu ↦ hasDerivWithinAt_div_Ioi B hu) (injOn_div_Ioi hB)]
    have hpull : ∀ u ∈ Ioi (0 : ℝ), |-(B / u ^ 2)| • g (B / u) =
        ((4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * (t / 2) *
          B ^ (-(((d : ℝ) + 1) / 2))) * (Real.exp (-u) * u ^ (((d : ℝ) + 1) / 2 - 1)) := by
      intro u hu
      simpa only [smul_eq_mul, g] using subordination_pullback_eq d hB hu
    rw [setIntegral_congr_fun measurableSet_Ioi hpull, integral_const_mul,
      ← Real.Gamma_eq_integral (by positivity : 0 < ((d : ℝ) + 1) / 2), cauchyPoissonConst_def]
    have hB_exp : B ^ (-(((d : ℝ) + 1) / 2)) =
        (4 : ℝ) ^ (((d : ℝ) + 1) / 2) / (t ^ 2 + ‖x‖ ^ 2) ^ (((d : ℝ) + 1) / 2) := by
      simp only [B]
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity), inv_div]
    have h4 : (4 : ℝ) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (((d : ℝ) + 1) / 2) = 2 := by
      rw [← Real.rpow_add (by positivity)]
      have hexp : -(d : ℝ) / 2 + ((d : ℝ) + 1) / 2 = 1 / 2 := by ring
      have hsq : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [hexp, hsq, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [hB_exp, Real.rpow_neg Real.pi_pos.le]
    calc
      (4 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ * (t / 2) *
          ((4 : ℝ) ^ (((d : ℝ) + 1) / 2) / (t ^ 2 + ‖x‖ ^ 2) ^ (((d : ℝ) + 1) / 2)) *
          Real.Gamma (((d : ℝ) + 1) / 2)
        = ((4 : ℝ) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (((d : ℝ) + 1) / 2) / 2) *
            (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
              (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((d : ℝ) + 1) / 2))) := by ring
      _ = Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
            (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((d : ℝ) + 1) / 2)) := by
            rw [h4]; ring

end SubordinationIdentity

/-! ### Positivity, symmetry, smoothness, total mass, and self-similar scaling -/

section AnalyticProperties

/-- At every positive time $t > 0$, `ProbabilityTheory.cauchyPoissonHeatKernel t x` is strictly
positive everywhere on $E$. -/
theorem cauchyPoissonHeatKernel_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (x : E) :
    0 < cauchyPoissonHeatKernel t x := by
  rw [cauchyPoissonHeatKernel_of_pos ht]
  exact mul_pos (cauchyPoissonConst_pos _) (div_pos ht (Real.rpow_pos_of_pos (by positivity) _))

/-- `ProbabilityTheory.cauchyPoissonHeatKernel t x` is nonnegative for all $t \in \mathbb{R}$ and
$x \in E$. -/
theorem cauchyPoissonHeatKernel_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : E) :
    0 ≤ cauchyPoissonHeatKernel t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [cauchyPoissonHeatKernel_of_nonpos ht]
  · exact (cauchyPoissonHeatKernel_pos ht x).le

/-- Symmetry of the Cauchy--Poisson jump heat kernel: $P_t^{\mathrm{C}}(-x) = P_t^{\mathrm{C}}(x)$
for all $t \in \mathbb{R}$ and $x \in E$. -/
@[simp]
theorem cauchyPoissonHeatKernel_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (x : E) :
    cauchyPoissonHeatKernel t (-x) = cauchyPoissonHeatKernel t x := by
  simp only [cauchyPoissonHeatKernel_def, norm_neg]

/-- Orthogonal/isometric invariance of the Cauchy--Poisson jump heat kernel across any linear
isometry equivalence $e : E \simeq_{\ell i} F$. -/
theorem cauchyPoissonHeatKernel_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (x : E) :
    cauchyPoissonHeatKernel t (e x) = cauchyPoissonHeatKernel t x := by
  have hdim : finrank ℝ F = finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  simp only [cauchyPoissonHeatKernel_def, hdim, e.norm_map]

/-- At every positive time $t > 0$, $x \mapsto P_t^{\mathrm{C}}(x)$ is $C^\infty$-smooth on $E$. -/
theorem contDiff_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ⊤ (cauchyPoissonHeatKernel t : E → ℝ) := by
  have hfun : (cauchyPoissonHeatKernel t : E → ℝ) = fun x ↦
      cauchyPoissonConst (finrank ℝ E) *
        (t * (t ^ 2 + ‖x‖ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2))) := by
    ext x
    rw [cauchyPoissonHeatKernel_of_pos ht, div_eq_mul_inv, Real.rpow_neg (by positivity)]
  rw [hfun]
  refine contDiff_const.mul (contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun x ↦ ?_))
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).rpow_const_of_ne (by positivity)

/-- Continuity of $x \mapsto P_t^{\mathrm{C}}(x)$ on $E$ for every $t \in \mathbb{R}$ (including
$t \le 0$, where it vanishes identically). -/
theorem continuous_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) :
    Continuous (cauchyPoissonHeatKernel t : E → ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · have h0 : (cauchyPoissonHeatKernel t : E → ℝ) = 0 :=
      funext (cauchyPoissonHeatKernel_of_nonpos ht)
    rw [h0]
    exact continuous_const
  · exact (contDiff_cauchyPoissonHeatKernel ht).continuous

/-- Order-$1$ self-similar scaling of the Cauchy--Poisson jump heat kernel: for all $t > 0$,
$c > 0$, and $x \in E$, $P_{c t}^{\mathrm{C}}(c \cdot x) = c^{-d} P_t^{\mathrm{C}}(x)$. -/
theorem cauchyPoissonHeatKernel_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (x : E) :
    cauchyPoissonHeatKernel (c * t) (c • x) =
      c ^ (-(finrank ℝ E : ℝ)) * cauchyPoissonHeatKernel t x := by
  rw [cauchyPoissonHeatKernel_of_pos (mul_pos hc ht), cauchyPoissonHeatKernel_of_pos ht]
  have hnorm : (c * t) ^ 2 + ‖c • x‖ ^ 2 = c ^ 2 * (t ^ 2 + ‖x‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    ring
  have hpow : (c ^ 2 * (t ^ 2 + ‖x‖ ^ 2)) ^ (((finrank ℝ E : ℝ) + 1) / 2) =
      c ^ ((finrank ℝ E : ℝ) + 1) * (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2) := by
    rw [Real.mul_rpow (sq_nonneg c) (by positivity),
      ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
    congr 2; push_cast; ring
  have hc_div : c / c ^ ((finrank ℝ E : ℝ) + 1) = c ^ (-(finrank ℝ E : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hc.le, mul_comm, ← Real.rpow_add_one hc.ne']
    congr 1; ring
  rw [hnorm, hpow]
  calc
    cauchyPoissonConst (finrank ℝ E) *
        (c * t / (c ^ ((finrank ℝ E : ℝ) + 1) *
          (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2)))
      = (c / c ^ ((finrank ℝ E : ℝ) + 1)) *
          (cauchyPoissonConst (finrank ℝ E) *
            (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2))) := by ring
    _ = c ^ (-(finrank ℝ E : ℝ)) *
          (cauchyPoissonConst (finrank ℝ E) *
            (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2))) := by rw [hc_div]

end AnalyticProperties

section TotalMass

private lemma measurable_heatKernel_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : E × ℝ ↦ TauCeti.heatKernel p.2 p.1 := by
  have heq : (fun p : E × ℝ ↦ TauCeti.heatKernel p.2 p.1) = fun p ↦
      (4 * Real.pi * p.2) ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) :=
    funext fun p ↦ TauCeti.heatKernel_apply p.2 p.1
  rw [heq]
  exact (((measurable_const.mul measurable_snd).pow_const _).mul
    (((measurable_norm.comp measurable_fst).pow_const 2).neg.div
      (measurable_const.mul measurable_snd)).exp)

private lemma setLIntegral_Ioi_levyPDF_eq_one {c : ℝ} (hc : 0 < c) :
    ∫⁻ s in Ioi (0 : ℝ), TauCeti.Probability.levyPDF 0 c s = 1 := by
  have huniv : ∫⁻ s in univ, TauCeti.Probability.levyPDF 0 c s = 1 := by
    simpa only [Measure.restrict_univ] using TauCeti.Probability.lintegral_levyPDF_eq_one hc 0
  have hzero : ∫⁻ s in Iic (0 : ℝ), TauCeti.Probability.levyPDF 0 c s = 0 :=
    setLIntegral_eq_zero measurableSet_Iic fun s hs ↦ TauCeti.Probability.levyPDF_of_le hs c
  rw [← Iic_union_Ioi (a := (0 : ℝ)), lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
    hzero, zero_add] at huniv
  exact huniv

/-- Lower Lebesgue integral normalization $\int_E^- \mathrm{ofReal}(P_t^{\mathrm{C}}(x))\,dx = 1$
for $t > 0$, proved via Tonelli's theorem on $E \times (0, \infty)$ applied to the Bochner
subordination representation. -/
theorem lintegral_ofReal_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ x : E, ENNReal.ofReal (cauchyPoissonHeatKernel t x) = 1 := by
  have hc : 0 < t ^ 2 / 2 := by positivity
  have hmeas : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (TauCeti.heatKernel p.2 p.1 *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) p.2)) :=
    (measurable_heatKernel_uncurry.mul
      ((TauCeti.Probability.measurable_levyPDFReal 0 (t ^ 2 / 2)).comp
        measurable_snd)).ennreal_ofReal
  have hpoint (x : E) : ENNReal.ofReal (cauchyPoissonHeatKernel t x) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (TauCeti.heatKernel s x *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) := by
    rw [← bochnerSubordinatedHeatKernel_eq_cauchyPoissonHeatKernel t x,
      bochnerSubordinatedHeatKernel_of_pos ht,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_heatKernel_mul_levyPDFReal ht x)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (TauCeti.heatKernel_pos hs x).le
      (TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2) s)
  simp_rw [hpoint]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫⁻ x : E, ENNReal.ofReal (TauCeti.heatKernel s x *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s)) =
        TauCeti.Probability.levyPDF 0 (t ^ 2 / 2) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hlevy_nn : 0 ≤ TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s :=
      TauCeti.Probability.levyPDFReal_nonneg 0 (t ^ 2 / 2) s
    have hmul (x : E) : ENNReal.ofReal (TauCeti.heatKernel s x *
        TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) =
        ENNReal.ofReal (TauCeti.Probability.levyPDFReal 0 (t ^ 2 / 2) s) *
          ENNReal.ofReal (TauCeti.heatKernel s x) := by
      rw [mul_comm, ENNReal.ofReal_mul hlevy_nn]
    simp_rw [hmul]
    rw [lintegral_const_mul _
        (TauCeti.contDiff_heatKernel (k := ⊤) s).continuous.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel hs)
        (.of_forall fun x ↦ (TauCeti.heatKernel_pos hs x).le),
      TauCeti.integral_heatKernel hs, ENNReal.ofReal_one, mul_one,
      TauCeti.Probability.levyPDF_eq_ofReal]
  rw [lintegral_congr_ae hinner]
  exact setLIntegral_Ioi_levyPDF_eq_one hc

/-- At every positive time $t > 0$, the multivariate Cauchy--Poisson jump heat kernel
$x \mapsto P_t^{\mathrm{C}}(x)$ is Bochner integrable with respect to Lebesgue measure on $E$. -/
theorem integrable_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ}
    (ht : 0 < t) :
    Integrable (cauchyPoissonHeatKernel t : E → ℝ) volume := by
  refine ⟨(continuous_cauchyPoissonHeatKernel t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (cauchyPoissonHeatKernel_nonneg t)),
    lintegral_ofReal_cauchyPoissonHeatKernel ht]
  exact ENNReal.one_lt_top

/-- At every positive time $t > 0$, the multivariate Cauchy--Poisson jump heat kernel has unit
total mass $\int_E P_t^{\mathrm{C}}(x)\,dx = 1$. -/
@[simp]
theorem integral_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {t : ℝ}
    (ht : 0 < t) :
    ∫ x : E, cauchyPoissonHeatKernel t x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (cauchyPoissonHeatKernel_nonneg t))
      (continuous_cauchyPoissonHeatKernel t).aestronglyMeasurable,
    lintegral_ofReal_cauchyPoissonHeatKernel ht, ENNReal.toReal_one]

end TotalMass

/-! ### One-dimensional specialization and Chapman--Kolmogorov convolution semigroup -/

/-- On $\mathbb{R}$ ($d = 1$), for $t > 0$ and $x \in \mathbb{R}$, the Cauchy--Poisson jump heat
kernel simplifies to the Lorentzian formula $P_t^{\mathrm{C}}(x) = \frac{t}{\pi (t^2 + x^2)}$. -/
theorem cauchyPoissonHeatKernel_real_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cauchyPoissonHeatKernel t x = t / (Real.pi * (t ^ 2 + x ^ 2)) := by
  rw [cauchyPoissonHeatKernel_of_pos ht, Module.finrank_self, cauchyPoissonConst_one]
  simp only [Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hexp : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  field_simp

/-- On $\mathbb{R}$, for $t > 0$ and $x \in \mathbb{R}$, `ProbabilityTheory.cauchyPoissonHeatKernel`
coincides with Mathlib's centred Cauchy probability density
`ProbabilityTheory.cauchyPDFReal 0 ⟨t, ht.le⟩ x`. -/
theorem cauchyPoissonHeatKernel_eq_cauchyPDFReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cauchyPoissonHeatKernel t x = cauchyPDFReal 0 ⟨t, ht.le⟩ x := by
  rw [cauchyPoissonHeatKernel_real_of_pos ht, cauchyPDFReal_def (0 : ℝ) ⟨t, ht.le⟩ x]
  change t / (Real.pi * (t ^ 2 + x ^ 2)) = Real.pi⁻¹ * t * ((x - 0) ^ 2 + t ^ 2)⁻¹
  field_simp
  ring

private lemma norm_cauchyPoissonHeatKernel_real_le {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ‖cauchyPoissonHeatKernel t z‖ ≤ (Real.pi * t)⁻¹ := by
  rw [cauchyPoissonHeatKernel_real_of_pos ht, Real.norm_of_nonneg (by positivity)]
  calc
    t / (Real.pi * (t ^ 2 + z ^ 2)) ≤ t / (Real.pi * t ^ 2) :=
      div_le_div_of_nonneg_left ht.le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) Real.pi_pos.le)
    _ = (Real.pi * t)⁻¹ := by field_simp

/-- For all $s > 0$, $t > 0$, and $x \in \mathbb{R}$, the Chapman--Kolmogorov convolution integrand
$y \mapsto P_s^{\mathrm{C}}(y)\,P_t^{\mathrm{C}}(x - y)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_cauchyPoissonHeatKernel_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ cauchyPoissonHeatKernel s y * cauchyPoissonHeatKernel t (x - y))
      volume := by
  have hconv : ConvolutionExistsAt (cauchyPoissonHeatKernel s : ℝ → ℝ)
      (cauchyPoissonHeatKernel t : ℝ → ℝ) x (mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le (mul ℝ ℝ)
      (integrable_cauchyPoissonHeatKernel hs)
      (continuous_cauchyPoissonHeatKernel t).aestronglyMeasurable
      (.of_forall (norm_cauchyPoissonHeatKernel_real_le ht)) x
  exact hconv.integrable

/-- **Pointwise Chapman--Kolmogorov convolution semigroup law on $\mathbb{R}$**: for all $s > 0$,
$t > 0$, and $x \in \mathbb{R}$,
$\int_{\mathbb{R}} P_s^{\mathrm{C}}(y)\,P_t^{\mathrm{C}}(x - y)\,dy = P_{s + t}^{\mathrm{C}}(x)$. -/
theorem integral_cauchyPoissonHeatKernel_mul_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, cauchyPoissonHeatKernel s y * cauchyPoissonHeatKernel t (x - y)) =
      cauchyPoissonHeatKernel (s + t) x := by
  set γs : ℝ≥0 := ⟨s, hs.le⟩
  set γt : ℝ≥0 := ⟨t, ht.le⟩
  have hγs : γs ≠ 0 := NNReal.coe_ne_zero.mp hs.ne'
  have hγt : γt ≠ 0 := NNReal.coe_ne_zero.mp ht.ne'
  have hst : 0 < s + t := add_pos hs ht
  have hγst : γs + γt ≠ 0 := NNReal.coe_ne_zero.mp hst.ne'
  have hf : (cauchyPoissonHeatKernel s : ℝ → ℝ) = cauchyPDFReal 0 γs :=
    funext (cauchyPoissonHeatKernel_eq_cauchyPDFReal hs)
  have hg : (cauchyPoissonHeatKernel t : ℝ → ℝ) = cauchyPDFReal 0 γt :=
    funext (cauchyPoissonHeatKernel_eq_cauchyPDFReal ht)
  have hfg : (cauchyPoissonHeatKernel (s + t) : ℝ → ℝ) = cauchyPDFReal 0 (γs + γt) := by
    ext z
    rw [cauchyPoissonHeatKernel_eq_cauchyPDFReal hst]
    rfl
  have hconv_ex : ConvolutionExists (cauchyPDFReal 0 γs) (cauchyPDFReal 0 γt) (mul ℝ ℝ) volume := by
    intro z
    rw [ConvolutionExistsAt, ← hf, ← hg]
    exact integrable_cauchyPoissonHeatKernel_mul_sub hs ht z
  have hcont_conv : Continuous (cauchyPDFReal 0 γs ⋆[mul ℝ ℝ] cauchyPDFReal 0 γt) := by
    refine BddAbove.continuous_convolution_right_of_integrable (mul ℝ ℝ)
      ⟨(Real.pi * t)⁻¹, forall_mem_range.2 fun z ↦ ?_⟩ (integrable_cauchyPDFReal 0)
      (TauCeti.Probability.contDiff_cauchyPDFReal 0 γt (n := ⊤)).continuous
    rw [← hg]
    exact norm_cauchyPoissonHeatKernel_real_le ht z
  have hf0 : 0 ≤ cauchyPDFReal 0 γs := fun z ↦ (cauchyPDF_pos 0 hγs z).le
  have hg0 : 0 ≤ cauchyPDFReal 0 γt := fun z ↦ (cauchyPDF_pos 0 hγt z).le
  have hmeas_eq :
      volume.withDensity (fun z ↦ ENNReal.ofReal
          ((cauchyPDFReal 0 γs ⋆[mul ℝ ℝ] cauchyPDFReal 0 γt) z)) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (cauchyPDFReal 0 (γs + γt) z)) := by
    rw [← conv_withDensity_ofReal_eq_withDensity_convolution (measurable_cauchyPDFReal 0 γs)
      (measurable_cauchyPDFReal 0 γt) hf0 hg0 (.of_forall hconv_ex)]
    simp only [← cauchyPDF_def]
    rw [← cauchyMeasure_of_scale_ne_zero 0 hγs, ← cauchyMeasure_of_scale_ne_zero 0 hγt,
      TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure, zero_add,
      cauchyMeasure_of_scale_ne_zero 0 hγst]
  have hfun_eq : cauchyPDFReal 0 γs ⋆[mul ℝ ℝ] cauchyPDFReal 0 γt = cauchyPDFReal 0 (γs + γt) := by
    refine continuous_eq_of_withDensity_ofReal_eq hcont_conv
      (TauCeti.Probability.contDiff_cauchyPDFReal 0 (γs + γt) (n := ⊤)).continuous
      (fun z ↦ ?_) (fun z ↦ (cauchyPDF_pos 0 hγst z).le) hmeas_eq
    rw [convolution_def]
    exact integral_nonneg fun y ↦ mul_nonneg (hf0 y) (hg0 (z - y))
  simpa only [convolution_def, mul_apply', hf, hg, hfg] using congrFun hfun_eq x

/-! ### Sharp two-sided Chen--Kumagai jump heat-kernel bounds and heavy-tail separation -/

section ChenKumagaiBounds

/-- Exact Nash on-diagonal value $P_t^{\mathrm{C}}(0) = c_d t^{-d}$ for every $t > 0$. -/
theorem cauchyPoissonHeatKernel_zero_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) :
    cauchyPoissonHeatKernel t (0 : E) =
      cauchyPoissonConst (finrank ℝ E) * t ^ (-(finrank ℝ E : ℝ)) := by
  rw [cauchyPoissonHeatKernel_of_pos ht, norm_zero]
  have hsq : (t ^ 2 + 0 ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2) =
      t ^ ((finrank ℝ E : ℝ) + 1) := by
    rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    congr 1; push_cast; ring
  have hdiv : t / t ^ ((finrank ℝ E : ℝ) + 1) = t ^ (-(finrank ℝ E : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_comm, ← Real.rpow_add_one ht.ne']
    congr 1; ring
  rw [hsq, hdiv]

/-- Global on-diagonal ultracontractive upper bound $P_t^{\mathrm{C}}(x) \le c_d t^{-d}$ for every
$t > 0$ and $x \in E$. -/
theorem cauchyPoissonHeatKernel_le_onDiag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (x : E) :
    cauchyPoissonHeatKernel t x ≤
      cauchyPoissonConst (finrank ℝ E) * t ^ (-(finrank ℝ E : ℝ)) := by
  rw [← cauchyPoissonHeatKernel_zero_right ht, cauchyPoissonHeatKernel_of_pos ht,
    cauchyPoissonHeatKernel_of_pos ht, norm_zero, zero_pow two_ne_zero, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (cauchyPoissonConst_nonneg _)
  refine div_le_div_of_nonneg_left ht.le (Real.rpow_pos_of_pos (sq_pos_of_pos ht) _) ?_
  exact Real.rpow_le_rpow (sq_nonneg t) (by linarith [sq_nonneg ‖x‖]) (by positivity)

/-- Off-diagonal polynomial upper bound $P_t^{\mathrm{C}}(x) \le c_d t / \|x\|^{d + 1}$ for every
$t > 0$ and $x \in E \setminus \{0\}$. -/
theorem cauchyPoissonHeatKernel_le_offDiag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) {x : E}
    (hx : x ≠ 0) :
    cauchyPoissonHeatKernel t x ≤
      cauchyPoissonConst (finrank ℝ E) * (t / ‖x‖ ^ (finrank ℝ E + 1)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [cauchyPoissonHeatKernel_of_pos ht]
  refine mul_le_mul_of_nonneg_left ?_ (cauchyPoissonConst_nonneg _)
  have hpow : (‖x‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2) = ‖x‖ ^ (finrank ℝ E + 1) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
    have hexp : (2 : ℕ) * (((finrank ℝ E : ℝ) + 1) / 2) = ((finrank ℝ E + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [← hpow]
  refine div_le_div_of_nonneg_left ht.le (Real.rpow_pos_of_pos (sq_pos_of_pos hxpos) _) ?_
  exact Real.rpow_le_rpow (sq_nonneg ‖x‖) (by linarith [sq_nonneg t]) (by positivity)

/-- **Sharp Chen--Kumagai jump heat-kernel upper bound**: for every $t > 0$ and $x \ne 0$,
$P_t^{\mathrm{C}}(x) \le c_d \min(t^{-d}, t / \|x\|^{d + 1})$. -/
theorem cauchyPoissonHeatKernel_le_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) {x : E}
    (hx : x ≠ 0) :
    cauchyPoissonHeatKernel t x ≤
      cauchyPoissonConst (finrank ℝ E) *
        min (t ^ (-(finrank ℝ E : ℝ))) (t / ‖x‖ ^ (finrank ℝ E + 1)) := by
  rw [mul_min_of_nonneg _ _ (cauchyPoissonConst_nonneg _)]
  exact le_min (cauchyPoissonHeatKernel_le_onDiag ht x)
    (cauchyPoissonHeatKernel_le_offDiag ht hx)

/-- **Sharp Chen--Kumagai jump heat-kernel lower bound**: for every $t > 0$ and $x \ne 0$,
$2^{-(d + 1)/2} c_d \min(t^{-d}, t / \|x\|^{d + 1}) \le P_t^{\mathrm{C}}(x)$. -/
theorem min_le_cauchyPoissonHeatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) {x : E}
    (hx : x ≠ 0) :
    (2 : ℝ) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) * cauchyPoissonConst (finrank ℝ E) *
        min (t ^ (-(finrank ℝ E : ℝ))) (t / ‖x‖ ^ (finrank ℝ E + 1)) ≤
      cauchyPoissonHeatKernel t x := by
  set d := finrank ℝ E
  set p : ℝ := ((d : ℝ) + 1) / 2
  have hp : 0 < p := by positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcpos : 0 < cauchyPoissonConst d := cauchyPoissonConst_pos d
  rw [cauchyPoissonHeatKernel_of_pos ht]
  rcases le_total ‖x‖ t with hxt | htx
  · have hsum : t ^ 2 + ‖x‖ ^ 2 ≤ 2 * t ^ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ t ^ 2 := (sq_le_sq₀ (norm_nonneg x) ht.le).mpr hxt
      linarith
    have hrpow : (t ^ 2 + ‖x‖ ^ 2) ^ p ≤ (2 : ℝ) ^ p * t ^ ((d : ℝ) + 1) := by
      calc
        (t ^ 2 + ‖x‖ ^ 2) ^ p ≤ (2 * t ^ 2) ^ p :=
          Real.rpow_le_rpow (by positivity) hsum hp.le
        _ = (2 : ℝ) ^ p * (t ^ 2) ^ p := Real.mul_rpow zero_le_two (sq_nonneg t)
        _ = (2 : ℝ) ^ p * t ^ ((d : ℝ) + 1) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
          congr 2; simp only [p]; push_cast; ring
    have hdiv : (2 : ℝ) ^ (-p) * t ^ (-(d : ℝ)) ≤ t / (t ^ 2 + ‖x‖ ^ 2) ^ p := by
      have h1 : t / ((2 : ℝ) ^ p * t ^ ((d : ℝ) + 1)) ≤ t / (t ^ 2 + ‖x‖ ^ 2) ^ p :=
        div_le_div_of_nonneg_left ht.le (by positivity) hrpow
      have ht_div : t / t ^ ((d : ℝ) + 1) = t ^ (-(d : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_comm, ← Real.rpow_add_one ht.ne']
        congr 1; ring
      have heq : (2 : ℝ) ^ (-p) * t ^ (-(d : ℝ)) = t / ((2 : ℝ) ^ p * t ^ ((d : ℝ) + 1)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv t ((2 : ℝ) ^ p), mul_comm t ((2 : ℝ) ^ p)⁻¹,
          mul_div_assoc, ← Real.rpow_neg zero_le_two, ht_div]
      exact heq.le.trans h1
    calc
      (2 : ℝ) ^ (-p) * cauchyPoissonConst d * min (t ^ (-(d : ℝ))) (t / ‖x‖ ^ (d + 1))
        ≤ (2 : ℝ) ^ (-p) * cauchyPoissonConst d * t ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = cauchyPoissonConst d * ((2 : ℝ) ^ (-p) * t ^ (-(d : ℝ))) := by ring
      _ ≤ cauchyPoissonConst d * (t / (t ^ 2 + ‖x‖ ^ 2) ^ p) :=
          mul_le_mul_of_nonneg_left hdiv hcpos.le
  · have hsum : t ^ 2 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
      have hsq : t ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ ht.le (norm_nonneg x)).mpr htx
      linarith
    have hrpow : (t ^ 2 + ‖x‖ ^ 2) ^ p ≤ (2 : ℝ) ^ p * ‖x‖ ^ (d + 1) := by
      calc
        (t ^ 2 + ‖x‖ ^ 2) ^ p ≤ (2 * ‖x‖ ^ 2) ^ p :=
          Real.rpow_le_rpow (by positivity) hsum hp.le
        _ = (2 : ℝ) ^ p * (‖x‖ ^ 2) ^ p := Real.mul_rpow zero_le_two (sq_nonneg ‖x‖)
        _ = (2 : ℝ) ^ p * ‖x‖ ^ (d + 1) := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
          have hexp : (2 : ℕ) * p = ((d + 1 : ℕ) : ℝ) := by simp only [p]; push_cast; ring
          rw [hexp, Real.rpow_natCast]
    have hdiv : (2 : ℝ) ^ (-p) * (t / ‖x‖ ^ (d + 1)) ≤ t / (t ^ 2 + ‖x‖ ^ 2) ^ p := by
      have h1 : t / ((2 : ℝ) ^ p * ‖x‖ ^ (d + 1)) ≤ t / (t ^ 2 + ‖x‖ ^ 2) ^ p :=
        div_le_div_of_nonneg_left ht.le (by positivity) hrpow
      have heq : (2 : ℝ) ^ (-p) * (t / ‖x‖ ^ (d + 1)) = t / ((2 : ℝ) ^ p * ‖x‖ ^ (d + 1)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv t ((2 : ℝ) ^ p), mul_comm t ((2 : ℝ) ^ p)⁻¹,
          mul_div_assoc, ← Real.rpow_neg zero_le_two]
      exact heq.le.trans h1
    calc
      (2 : ℝ) ^ (-p) * cauchyPoissonConst d * min (t ^ (-(d : ℝ))) (t / ‖x‖ ^ (d + 1))
        ≤ (2 : ℝ) ^ (-p) * cauchyPoissonConst d * (t / ‖x‖ ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = cauchyPoissonConst d * ((2 : ℝ) ^ (-p) * (t / ‖x‖ ^ (d + 1))) := by ring
      _ ≤ cauchyPoissonConst d * (t / (t ^ 2 + ‖x‖ ^ 2) ^ p) :=
          mul_le_mul_of_nonneg_left hdiv hcpos.le

end ChenKumagaiBounds

/-- **Heavy-tail exponential-moment divergence on $\mathbb{R}$**: for every positive time $t > 0$
and every nonzero exponential tilt rate $\alpha \ne 0$, the exponentially weighted Cauchy--Poisson
jump heat kernel $x \mapsto e^{\alpha x} P_t^{\mathrm{C}}(x)$ is not Lebesgue integrable on
$\mathbb{R}$, strictly separating polynomial stable jump heat kernels from bounded-range
Davies--Poisson jump kernels. -/
theorem not_integrable_exp_mul_cauchyPoissonHeatKernel {t α : ℝ} (ht : 0 < t) (hα : α ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (α * x) * cauchyPoissonHeatKernel t x) volume := by
  set γ : ℝ≥0 := ⟨t, ht.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp ht.ne'
  intro hint
  apply TauCeti.Probability.not_integrable_exp_mul_id_cauchyMeasure 0 hγ hα
  rw [TauCeti.Probability.integrable_cauchyMeasure_iff 0 hγ]
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [cauchyPoissonHeatKernel_eq_cauchyPDFReal ht x, smul_eq_mul, mul_comm]

end ProbabilityTheory
