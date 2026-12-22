module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Sinc Quadrature on Horizontal Analytic Strips and the Balakrishnan Resolvent Kernel

This module develops exponentially convergent infinite and truncated sinc (trapezoidal) quadrature
for analytic functions with bi-exponential decay on closed horizontal strips of `ℂ`, together with
the Balakrishnan–sinc resolvent kernel specialization for fractional negative powers $\lambda^{-s}$
($0 < s < 1$, $\lambda > 0$).

## Main declarations

- `Quadrature.openStrip`, `Quadrature.closedStrip`, `Quadrature.stripBoundaryL1`,
  `Quadrature.HasBiExpStripDecay`: horizontal strips, boundary $L^1$ norm, and bi-exponential
  strip-analytic predicate (`Quadrature.isOpen_openStrip`, `Quadrature.isClosed_closedStrip`,
  `Quadrature.openStrip_subset_closedStrip`).
- `Quadrature.HasBiExpStripDecay.integrable_horiz`, `Quadrature.HasBiExpStripDecay.integrable_real`,
  `Quadrature.HasBiExpStripDecay.stripBoundaryL1_le`,
  `Quadrature.HasBiExpStripDecay.summable_sample`: horizontal integrability, boundary $L^1$ bound,
  and grid summability.
- `Quadrature.sincQuadInf`, `Quadrature.sincQuadInfComplex`,
  `Quadrature.norm_integral_sub_sincQuadInf_le`, `Quadrature.abs_integral_re_sub_sincQuadInf_le`:
  infinite sinc quadrature and Poisson–Cauchy aliasing bounds.
- `Quadrature.sincQuadTrunc`, `Quadrature.sincQuadTruncComplex`,
  `Quadrature.norm_sincQuadInf_sub_sincQuadTrunc_le`,
  `Quadrature.norm_integral_sub_sincQuadTruncComplex_le`,
  `Quadrature.abs_integral_re_sub_sincQuadTrunc_le`: truncated sinc quadrature, step-uniform
  exponential tail bounds, and the full truncated Lund–Bowers error theorem.
- `Quadrature.balakrishnanSincSum`, `Quadrature.integral_balakrishnanLogKernel`,
  `Quadrature.balakrishnanStripIntegrand`,
  `Quadrature.hasBiExpStripDecay_balakrishnanStripIntegrand`: Balakrishnan–sinc sum, exact
  logarithmic integral identity for $\lambda^{-s}$, and uniform strip analyticity on
  $\overline{\mathcal{D}_{\pi / 2}}$.
- `Quadrature.balakrishnanSincErrorConst`,
  `Quadrature.abs_rpow_neg_sub_balakrishnanSincSum_le_explicit`,
  `Quadrature.exists_balakrishnanSincSum_error_le`,
  `Quadrature.balakrishnanSincSum_le_exp_mul_rpow_neg`,
  `Quadrature.exists_balakrishnanSincSum_stability_le`,
  `Quadrature.balakrishnanSincSum_sub_bounds`: balanced $O(e^{-\pi^2 / k} \lambda^{-r / 2})$ error
  bounds, exact-constant $e^{k_0} \lambda^{-s}$ stability, and relative Lipschitz perturbation.
- `Quadrature.zero_term_le_balakrishnanSincSum`, `Quadrature.tendsto_balakrishnanSincSum_atTop`,
  `Quadrature.hasBiExpStripDecay_inv_cosh`, `Quadrature.not_hasBiExpStripDecay_const_one`,
  `Quadrature.exists_and_exists_not_hasBiExpStripDecay`: unbounded-step divergence and
  `[Nontrivial]` strip-decay witnesses.
-/

@[expose] public section

noncomputable section

namespace Quadrature

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Real FourierTransform

/-! ### Horizontal strips, boundary $L^1$ norm, and bi-exponential strip decay -/

/-- Open horizontal strip $\mathcal{D}_d = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < d\}$. -/
def openStrip (d : ℝ) : Set ℂ := {z : ℂ | |z.im| < d}

/-- Closed horizontal strip
$\overline{\mathcal{D}_d} = \{z \in \mathbb{C} : |\mathrm{Im}\, z| \le d\}$. -/
def closedStrip (d : ℝ) : Set ℂ := {z : ℂ | |z.im| ≤ d}

theorem openStrip_def (d : ℝ) : openStrip d = {z : ℂ | |z.im| < d} := rfl

theorem closedStrip_def (d : ℝ) : closedStrip d = {z : ℂ | |z.im| ≤ d} := rfl

@[simp, grind =] theorem mem_openStrip_iff {d : ℝ} {z : ℂ} : z ∈ openStrip d ↔ |z.im| < d := Iff.rfl

@[simp, grind =] theorem mem_closedStrip_iff {d : ℝ} {z : ℂ} : z ∈ closedStrip d ↔ |z.im| ≤ d :=
  Iff.rfl

/-- `openStrip d` is open in `ℂ`. -/
theorem isOpen_openStrip (d : ℝ) : IsOpen (openStrip d) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- `closedStrip d` is closed in `ℂ`. -/
theorem isClosed_closedStrip (d : ℝ) : IsClosed (closedStrip d) :=
  isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const

/-- `openStrip d` is contained in `closedStrip d`. -/
theorem openStrip_subset_closedStrip (d : ℝ) : openStrip d ⊆ closedStrip d :=
  fun _ hz ↦ (mem_openStrip_iff.mp hz).le

/-- Sum of upper and lower horizontal boundary $L^1$ norms on $\partial \mathcal{D}_d$:
$N_1(g, d) = \int_{\mathbb{R}} \|g(x + i d)\|\,\mathrm{d}x +
\int_{\mathbb{R}} \|g(x - i d)\|\,\mathrm{d}x$. -/
def stripBoundaryL1 (g : ℂ → ℂ) (d : ℝ) : ℝ :=
  (∫ x : ℝ, ‖g (x + d * I)‖) + ∫ x : ℝ, ‖g (x - d * I)‖

theorem stripBoundaryL1_def (g : ℂ → ℂ) (d : ℝ) :
    stripBoundaryL1 g d = (∫ x : ℝ, ‖g (x + d * I)‖) + ∫ x : ℝ, ‖g (x - d * I)‖ := rfl

/-- `stripBoundaryL1 g d` is nonnegative for all $g$ and $d$. -/
theorem stripBoundaryL1_nonneg (g : ℂ → ℂ) (d : ℝ) : 0 ≤ stripBoundaryL1 g d :=
  add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
    (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

/-- Bi-exponential analytic strip class on $\overline{\mathcal{D}_d}$: $g$ is holomorphic on
$\mathcal{D}_d$, continuous on $\overline{\mathcal{D}_d}$, bounded by
$C e^{\alpha_- \mathrm{Re}\, z}$ for $\mathrm{Re}\, z \le 0$, and bounded by
$C e^{-\alpha_+ \mathrm{Re}\, z}$ for $\mathrm{Re}\, z \ge 0$ across $\overline{\mathcal{D}_d}$. -/
def HasBiExpStripDecay (g : ℂ → ℂ) (d α_neg α_pos C : ℝ) : Prop :=
  DifferentiableOn ℂ g (openStrip d) ∧ ContinuousOn g (closedStrip d) ∧
    (∀ z ∈ closedStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re)) ∧
    (∀ z ∈ closedStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))

theorem hasBiExpStripDecay_def (g : ℂ → ℂ) (d α_neg α_pos C : ℝ) :
    HasBiExpStripDecay g d α_neg α_pos C =
      (DifferentiableOn ℂ g (openStrip d) ∧ ContinuousOn g (closedStrip d) ∧
        (∀ z ∈ closedStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re)) ∧
        (∀ z ∈ closedStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))) := rfl

@[simp, grind =] theorem hasBiExpStripDecay_iff {g : ℂ → ℂ} {d α_neg α_pos C : ℝ} :
    HasBiExpStripDecay g d α_neg α_pos C ↔
      DifferentiableOn ℂ g (openStrip d) ∧ ContinuousOn g (closedStrip d) ∧
        (∀ z ∈ closedStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re)) ∧
        (∀ z ∈ closedStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re)) := Iff.rfl

private def biExpEnvelope (α_neg α_pos C x : ℝ) : ℝ :=
  if x ≤ 0 then C * Real.exp (α_neg * x) else C * Real.exp (-α_pos * x)

private lemma norm_le_biExpEnvelope {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) {z : ℂ} (hz : z ∈ closedStrip d) :
    ‖g z‖ ≤ biExpEnvelope α_neg α_pos C z.re := by
  dsimp [biExpEnvelope]; split_ifs with hx
  · exact hg.2.2.1 z hz hx
  · exact hg.2.2.2 z hz (le_of_not_ge hx)

private lemma integrableOn_biExpEnvelope_Iic {α_neg α_pos C : ℝ} (hα_neg : 0 < α_neg) :
    IntegrableOn (biExpEnvelope α_neg α_pos C) (Iic 0) :=
  IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hα_neg 0).const_mul C)
    (fun x (hx : x ≤ 0) ↦ by simp [biExpEnvelope, hx]) measurableSet_Iic

private lemma integrableOn_biExpEnvelope_Ioi {α_neg α_pos C : ℝ} (hα_pos : 0 < α_pos) :
    IntegrableOn (biExpEnvelope α_neg α_pos C) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0).const_mul C)
    (fun x (hx : 0 < x) ↦ by simp [biExpEnvelope, not_le_of_gt hx]) measurableSet_Ioi

private lemma integrable_biExpEnvelope {α_neg α_pos C : ℝ}
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) : Integrable (biExpEnvelope α_neg α_pos C) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_biExpEnvelope_Iic hα_neg).union (integrableOn_biExpEnvelope_Ioi hα_pos)

private lemma integral_biExpEnvelope {α_neg α_pos C : ℝ}
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) :
    ∫ x : ℝ, biExpEnvelope α_neg α_pos C x = C * (α_neg⁻¹ + α_pos⁻¹) := by
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_biExpEnvelope_Iic hα_neg) (integrableOn_biExpEnvelope_Ioi hα_pos),
    setIntegral_congr_fun measurableSet_Iic (g := fun x ↦ C * Real.exp (α_neg * x))
      fun x (hx : x ≤ 0) ↦ by simp [biExpEnvelope, hx],
    setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ C * Real.exp (-α_pos * x))
      fun x (hx : 0 < x) ↦ by simp [biExpEnvelope, not_le_of_gt hx],
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exp_mul_Iic hα_neg 0, integral_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0]
  simp [neg_div_neg_eq, mul_add]

/-- Every function satisfying `HasBiExpStripDecay g d α_neg α_pos C` with $\alpha_- > 0$ and
$\alpha_+ > 0$ is integrable along every horizontal line $x \mapsto g(x + i y)$ with $|y| \le d$. -/
theorem HasBiExpStripDecay.integrable_horiz {g : ℂ → ℂ} {d α_neg α_pos C y : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos)
    (hy : |y| ≤ d) : Integrable (fun x : ℝ ↦ g (x + y * I)) := by
  have hmem : ∀ x : ℝ, (x : ℂ) + y * I ∈ closedStrip d := fun _ ↦ by simpa using hy
  exact (integrable_biExpEnvelope hα_neg hα_pos).mono'
    (hg.2.1.comp_continuous (by fun_prop) hmem).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa using norm_le_biExpEnvelope hg (hmem x))

/-- Every function satisfying `HasBiExpStripDecay g d α_neg α_pos C` with $0 \le d$, $\alpha_- > 0$,
and $\alpha_+ > 0$ is integrable on $\mathbb{R}$. -/
theorem HasBiExpStripDecay.integrable_real {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) : Integrable (fun x : ℝ ↦ g x) := by
  simpa using hg.integrable_horiz hα_neg hα_pos (y := 0) (by simpa using hd)

/-- Under `HasBiExpStripDecay g d α_neg α_pos C` with $0 \le d$, $\alpha_- > 0$, and $\alpha_+ > 0$,
the boundary $L^1$ norm satisfies $N_1(g, d) \le 2 C (\alpha_-^{-1} + \alpha_+^{-1})$. -/
theorem HasBiExpStripDecay.stripBoundaryL1_le {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) :
    stripBoundaryL1 g d ≤ 2 * C * (α_neg⁻¹ + α_pos⁻¹) := by
  have h_line : ∀ y : ℝ, |y| ≤ d → ∫ x : ℝ, ‖g (x + y * I)‖ ≤ C * (α_neg⁻¹ + α_pos⁻¹) :=
    fun y hy ↦ (MeasureTheory.integral_mono (hg.integrable_horiz hα_neg hα_pos hy).norm
      (integrable_biExpEnvelope hα_neg hα_pos) fun x ↦ by
        simpa using norm_le_biExpEnvelope hg (z := (x : ℂ) + y * I) (by simpa using hy)).trans_eq
      (integral_biExpEnvelope hα_neg hα_pos)
  have h_up := h_line d (by simp [abs_of_nonneg hd])
  have h_dn : ∫ x : ℝ, ‖g (x - d * I)‖ ≤ C * (α_neg⁻¹ + α_pos⁻¹) := by
    simpa [sub_eq_add_neg, neg_mul] using h_line (-d) (by simp [abs_of_nonneg hd])
  rw [stripBoundaryL1_def]; linarith

/-! ### Infinite sinc quadrature and Poisson–Cauchy aliasing bound -/

/-- Infinite trapezoidal (sinc) quadrature sum $k \sum_{l \in \mathbb{Z}} f(l k)$. -/
def sincQuadInf (f : ℝ → ℝ) (k : ℝ) : ℝ := k * ∑' l : ℤ, f (l * k)

/-- Complex infinite trapezoidal (sinc) quadrature sum $k \sum_{l \in \mathbb{Z}} g(l k)$. -/
def sincQuadInfComplex (g : ℂ → ℂ) (k : ℝ) : ℂ := (k : ℂ) * ∑' l : ℤ, g (l * k)

theorem sincQuadInf_def (f : ℝ → ℝ) (k : ℝ) : sincQuadInf f k = k * ∑' l : ℤ, f (l * k) := rfl

theorem sincQuadInfComplex_def (g : ℂ → ℂ) (k : ℝ) :
    sincQuadInfComplex g k = (k : ℂ) * ∑' l : ℤ, g (l * k) := rfl

@[simp, grind =] theorem sincQuadInf_zero_left (k : ℝ) : sincQuadInf (fun _ ↦ 0) k = 0 := by
  simp [sincQuadInf]

@[simp, grind =] theorem sincQuadInf_zero_right (f : ℝ → ℝ) : sincQuadInf f 0 = 0 := by
  simp [sincQuadInf]

@[simp, grind =] theorem sincQuadInfComplex_zero_left (k : ℝ) :
    sincQuadInfComplex (fun _ ↦ 0) k = 0 := by simp [sincQuadInfComplex]

@[simp, grind =] theorem sincQuadInfComplex_zero_right (g : ℂ → ℂ) : sincQuadInfComplex g 0 = 0 :=
  by simp [sincQuadInfComplex]

private lemma summable_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ ↦ Real.exp (-a * (j : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun j ↦ by
      rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Every function satisfying `HasBiExpStripDecay g d α_neg α_pos C` with $0 \le d$, $\alpha_- > 0$,
and $\alpha_+ > 0$ has summable grid samples $l \mapsto g(l k)$ for every $k > 0$. -/
theorem HasBiExpStripDecay.summable_sample {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hk : 0 < k) :
    Summable (fun l : ℤ ↦ g (l * k)) := by
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ closedStrip d := fun _ ↦ by simpa using hd
  refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul (mul_pos hα_pos hk)).mul_left C)
    have hre : 0 ≤ (((n : ℤ) * k : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
    simpa [ofReal_mul, ofReal_intCast, mul_assoc, mul_left_comm, mul_comm] using
      hg.2.2.2 (((n : ℤ) * k : ℝ) : ℂ) (hmem _) hre
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul (mul_pos hα_neg hk)).mul_left (C * Real.exp (-α_neg * k)))
    have hre : (((-((n : ℤ) + 1)) * k : ℝ) : ℂ).re ≤ 0 := by
      rw [ofReal_re]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hk.le
    refine (show ‖g (((-((n : ℤ) + 1) : ℤ) : ℂ) * (k : ℂ))‖ ≤
        C * Real.exp (α_neg * ((-((n : ℤ) + 1) : ℝ) * k)) by
      simpa [ofReal_mul, ofReal_intCast] using
        hg.2.2.1 (((-((n : ℤ) + 1)) * k : ℝ) : ℂ) (hmem _) hre).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Real-part specialization of `HasBiExpStripDecay.summable_sample`. -/
theorem HasBiExpStripDecay.summable_re_sample {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hk : 0 < k) :
    Summable (fun l : ℤ ↦ (g (l * k)).re) :=
  Complex.reCLM.summable (hg.summable_sample hd hα_neg hα_pos hk)

/-- Under `HasBiExpStripDecay`, `(sincQuadInfComplex g k).re = sincQuadInf (fun x ↦ (g x).re) k`. -/
theorem HasBiExpStripDecay.re_sincQuadInfComplex {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hk : 0 < k) :
    (sincQuadInfComplex g k).re = sincQuadInf (fun x ↦ (g x).re) k := by
  rw [sincQuadInfComplex_def, sincQuadInf_def, Complex.re_ofReal_mul,
    Complex.re_tsum (hg.summable_sample hd hα_neg hα_pos hk)]
  exact congr_arg (k * ·) (tsum_congr fun l ↦ by simp)

private lemma biExp_norm_le_abs {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hC : 0 ≤ C) {z : ℂ} (hz : z ∈ closedStrip d) :
    ‖g z‖ ≤ C * Real.exp (-min α_neg α_pos * |z.re|) := by
  rcases le_total z.re 0 with hx | hx
  · exact (hg.2.2.1 z hz hx).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [abs_of_nonpos hx]; nlinarith [min_le_left α_neg α_pos])) hC)
  · exact (hg.2.2.2 z hz hx).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [abs_of_nonneg hx]; nlinarith [min_le_right α_neg α_pos])) hC)

private lemma locally_summable_biExp_rescale {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) :
    let f : C(ℝ, ℂ) := ⟨fun u : ℝ ↦ (k : ℂ) * g (u * k),
      continuous_const.mul (hg.2.1.comp_continuous (by fun_prop) fun _ ↦ by simpa using hd)⟩
    ∀ K : TopologicalSpace.Compacts ℝ,
      Summable (fun n : ℤ ↦ ‖(f.comp (ContinuousMap.addRight n)).restrict K‖) := by
  intro f K
  set α := min α_neg α_pos
  have hα : 0 < α := lt_min hα_neg hα_pos
  obtain ⟨M, hM⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max M 0
  have hK_le : ∀ u ∈ K, |u| ≤ R := fun u hu ↦
    (show |u| ≤ M by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hM hu)).trans
      (le_max_left M 0)
  set B : ℝ := k * C * Real.exp (α * R * k)
  have h_pt : ∀ n : ℤ, ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ ≤
      B * Real.exp (-α * k * |(n : ℝ)|) := fun n ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨u, hu⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
      ContinuousMap.coe_mk, f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, ← ofReal_mul]
    have hg_u := biExp_norm_le_abs hg hC (z := (((u + (n : ℝ)) * k : ℝ) : ℂ)) (by simpa using hd)
    rw [ofReal_re] at hg_u
    refine (mul_le_mul_of_nonneg_left hg_u hk.le).trans ?_
    rw [show B * Real.exp (-α * k * |(n : ℝ)|) =
      k * (C * Real.exp (α * R * k + (-α * k * |(n : ℝ)|))) by dsimp [B]; rw [Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC) hk.le
    have htri : |(n : ℝ)| * k - |u| * k ≤ |(u + (n : ℝ)) * k| := by
      rw [abs_mul, abs_of_pos hk]
      have := abs_sub_abs_le_abs_sub (n : ℝ) (-u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this; nlinarith
    nlinarith [hK_le u hu, mul_pos hα hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_pt
    ((Summable.of_nat_of_neg_add_one ?_ ?_).mul_left B)
  · exact (summable_exp_neg_mul (mul_pos hα hk)).congr fun j ↦ by simp [abs_of_nonneg]
  · refine ((summable_exp_neg_mul (mul_pos hα hk)).mul_left (Real.exp (-α * k))).congr fun j ↦ ?_
    rw [← Real.exp_add]; congr 1
    rw [abs_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    push_cast; ring

private noncomputable def fourierExpTerm (g : ℂ → ℂ) (ω : ℝ) (z : ℂ) : ℂ :=
  g z * Complex.exp ((ω : ℂ) * I * z)

private lemma norm_fourierExpTerm_add_mul_I (g : ℂ → ℂ) (ω x y : ℝ) :
    ‖fourierExpTerm g ω ((x : ℂ) + (y : ℂ) * I)‖ =
      ‖g ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-ω * y) := by
  rw [fourierExpTerm, norm_mul, Complex.norm_exp]; congr 2
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]; ring

private lemma abs_le_of_mem_uIcc_zero {c s : ℝ} (hs : s ∈ uIcc 0 c) : |s| ≤ |c| := by
  rcases le_total 0 c with hc0 | hc0
  · rw [uIcc_of_le hc0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hc0]; exact hs.2
  · rw [uIcc_of_ge hc0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hc0]; linarith [hs.1]

private lemma mul_nonneg_of_mem_uIcc_zero {ω c y : ℝ} (hωc : 0 ≤ ω * c) (hy : y ∈ uIcc 0 c) :
    0 ≤ ω * y := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [uIcc_of_ge hc.le] at hy; nlinarith [hy.1, hy.2]
  · simp_all
  · rw [uIcc_of_le hc.le] at hy; nlinarith [hy.1, hy.2]

private lemma norm_integral_fourierExpTerm_le_substrip {g : ℂ → ℂ} {d α_neg α_pos C ω c : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C)
    (hc : |c| < d) (hωc : 0 ≤ ω * c) :
    ‖∫ x : ℝ, fourierExpTerm g ω x‖ ≤ Real.exp (-ω * c) * ∫ x : ℝ, ‖g (x + c * I)‖ := by
  have heq : (∫ x : ℝ, fourierExpTerm g ω x) = ∫ x : ℝ, fourierExpTerm g ω (x + c * I) := by
    rcases eq_or_ne c 0 with rfl | _
    · simp
    have hd0 : 0 ≤ d := (abs_nonneg c).trans hc.le
    have h_int_y : ∀ y : ℝ, |y| ≤ d →
        Integrable (fun x : ℝ ↦ fourierExpTerm g ω ((x : ℂ) + (y : ℂ) * I)) := fun y hy ↦
      ((hg.integrable_horiz hα_neg hα_pos hy).norm.mul_const (Real.exp (-ω * y))).mono'
        ((hg.2.1.comp_continuous (by fun_prop) fun _ ↦ by simpa using hy).mul
          (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [norm_fourierExpTerm_add_mul_I])
    have h_lhs : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, fourierExpTerm g ω x)
        atTop (𝓝 (∫ x : ℝ, fourierExpTerm g ω x)) := by
      simpa using intervalIntegral_tendsto_integral (h_int_y 0 (by simpa using hd0))
        tendsto_neg_atTop_atBot tendsto_id
    have h_rhs := intervalIntegral_tendsto_integral (h_int_y c hc.le)
      tendsto_neg_atTop_atBot tendsto_id
    set α := min α_neg α_pos
    have hα : 0 < α := lt_min hα_neg hα_pos
    have hv_zero : Tendsto (fun R : ℝ ↦
        I * (∫ s : ℝ in (0 : ℝ)..c, fourierExpTerm g ω (R + s * I)) -
          I * (∫ s : ℝ in (0 : ℝ)..c, fourierExpTerm g ω (-R + s * I))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ 2 * C * |c| * Real.exp (-α * R)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have hside : ∀ x : ℝ, |x| = R →
            ‖∫ s : ℝ in (0 : ℝ)..c, fourierExpTerm g ω (x + s * I)‖ ≤
              C * Real.exp (-α * R) * |c| := fun x hxR ↦ by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := C * Real.exp (-α * R)) fun s hs ↦ ?_).trans_eq (by simp)
          have hs_mem : s ∈ uIcc 0 c := uIoc_subset_uIcc hs
          have hs_strip : (x : ℂ) + s * I ∈ closedStrip d := by
            simpa [mem_closedStrip_iff] using (abs_le_of_mem_uIcc_zero hs_mem).trans hc.le
          rw [norm_fourierExpTerm_add_mul_I]
          have hexp1 : Real.exp (-ω * s) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [mul_nonneg_of_mem_uIcc_zero hωc hs_mem])
          refine (mul_le_of_le_one_right (norm_nonneg _) hexp1).trans
            ((biExp_norm_le_abs hg hC hs_strip).trans_eq ?_)
          have hre_eq : ((x : ℂ) + s * I).re = x := by simp
          rw [hre_eq, hxR]
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, norm_I, one_mul]
        have hposR := hside R (abs_of_nonneg hR)
        have hnegR := hside (-R) (by rw [abs_neg, abs_of_nonneg hR])
        simp only [ofReal_neg] at hnegR; linarith
      · simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop hα))).congr fun R ↦ by simp).const_mul (2 * C * |c|)
    refine tendsto_nhds_unique (h_lhs.congr' ?_) (by simpa using h_rhs.sub hv_zero)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fourierExpTerm g ω) (-(R : ℂ)) ((R : ℂ) + (c : ℂ) * I)
      ((hg.1.mono fun _ hw ↦
        (abs_le_of_mem_uIcc_zero (by simpa using hw.2)).trans_lt hc).mul (by fun_prop))
    simp only [neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_im, neg_zero, add_im, mul_im, zero_add, smul_eq_mul,
      ofReal_zero, ofReal_neg, zero_mul] at hcauchy
    linear_combination hcauchy
  rw [heq]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_fourierExpTerm_add_mul_I, MeasureTheory.integral_mul_const, mul_comm]
  exact le_rfl

private lemma fourier_rescale_eq_integral_fourierExpTerm (g : ℂ → ℂ) {k : ℝ} (hk : 0 < k)
    (m : ℝ) :
    𝓕 (fun u : ℝ ↦ (k : ℂ) * g (u * k)) m =
      ∫ x : ℝ, fourierExpTerm g (-2 * Real.pi * m / k) x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h_sub := congr_arg (k • ·) (MeasureTheory.Measure.integral_comp_mul_right
    (fun x : ℝ ↦ fourierExpTerm g (-2 * Real.pi * m / k) x) k)
  rw [abs_of_pos (inv_pos.mpr hk), smul_inv_smul₀ hk.ne', ← MeasureTheory.integral_smul] at h_sub
  rw [← h_sub]
  congr 1 with u
  rw [Complex.real_smul, smul_eq_mul, fourierExpTerm]
  have h_exp : Complex.exp ((↑(-2 * Real.pi * u * m) : ℂ) * I) =
      Complex.exp (((-2 * Real.pi * m / k : ℝ) : ℂ) * I * ((u * k : ℝ) : ℂ)) := by
    congr 1; push_cast; field_simp [ofReal_ne_zero.mpr hk.ne']
  rw [h_exp, ofReal_mul]; ring

private lemma hasSum_exp_neg_two_pi_mul_div {y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    HasSum (fun j : ℕ ↦ Real.exp (-2 * Real.pi * (j + 1 : ℕ) * y / k))
      (Real.exp (-Real.pi * y / k) / (2 * Real.sinh (Real.pi * y / k))) := by
  let r : ℝ := Real.exp (-2 * Real.pi * y / k)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -2 * Real.pi * y / k = -(2 * Real.pi * y / k) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have h_eq : (fun j : ℕ ↦ Real.exp (-2 * Real.pi * (j + 1 : ℕ) * y / k)) = fun j ↦ r * r ^ j := by
    ext j; dsimp [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h_val : r * (1 - r)⁻¹ = Real.exp (-Real.pi * y / k) / (2 * Real.sinh (Real.pi * y / k)) := by
    dsimp [r]; rw [← div_eq_mul_inv, Real.sinh_eq]
    have hyk : 0 < Real.pi * y / k := by positivity
    have h_sinh : Real.exp (Real.pi * y / k) - Real.exp (-(Real.pi * y / k)) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono (by linarith)).ne'
    have h_exp2 : Real.exp (-2 * Real.pi * y / k) =
        Real.exp (-Real.pi * y / k) * Real.exp (-Real.pi * y / k) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_inv : Real.exp (Real.pi * y / k) * Real.exp (-Real.pi * y / k) = 1 := by
      rw [← Real.exp_add, show Real.pi * y / k + (-Real.pi * y / k) = 0 by ring, Real.exp_zero]
    rw [div_eq_div_iff (by linarith) (mul_ne_zero two_ne_zero (div_ne_zero h_sinh two_ne_zero)),
      show -(Real.pi * y / k) = -Real.pi * y / k by ring, h_exp2]
    linear_combination Real.exp (-Real.pi * y / k) * h_inv
  rw [h_eq, ← h_val]
  exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left r

private lemma norm_zero_sub_tsum_le {a : ℤ → ℂ} {b : ℕ → ℝ} {B₁ B₂ S : ℝ}
    (ha : Summable a) (hb : HasSum b S)
    (h_pos : ∀ j : ℕ, ‖a ((j : ℤ) + 1)‖ ≤ b j * B₁)
    (h_neg : ∀ j : ℕ, ‖a (-((j : ℤ) + 1))‖ ≤ b j * B₂) :
    ‖a 0 - ∑' m : ℤ, a m‖ ≤ S * (B₂ + B₁) := by
  have ha_pos : Summable (fun j : ℕ ↦ a ((j : ℤ) + 1)) :=
    ha.comp_injective ((add_left_injective 1).comp Nat.cast_injective)
  have ha_neg : Summable (fun j : ℕ ↦ a (-((j : ℤ) + 1))) :=
    ha.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  rw [show a 0 - ∑' m : ℤ, a m = -((∑' j : ℕ, a (-((j : ℤ) + 1))) + ∑' j : ℕ, a ((j : ℤ) + 1)) by
    rw [tsum_of_add_one_of_neg_add_one ha_pos ha_neg]; ring, norm_neg]
  have h1 : ‖∑' j : ℕ, a (-((j : ℤ) + 1))‖ ≤ S * B₂ :=
    (norm_tsum_le_tsum_norm ha_neg.norm).trans
      ((Summable.tsum_le_tsum h_neg ha_neg.norm (hb.summable.mul_right B₂)).trans_eq
        (by rw [tsum_mul_right, hb.tsum_eq]))
  have h2 : ‖∑' j : ℕ, a ((j : ℤ) + 1)‖ ≤ S * B₁ :=
    (norm_tsum_le_tsum_norm ha_pos.norm).trans
      ((Summable.tsum_le_tsum h_pos ha_pos.norm (hb.summable.mul_right B₁)).trans_eq
        (by rw [tsum_mul_right, hb.tsum_eq]))
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_integral_sub_sincQuadInf_le_substrip {g : ℂ → ℂ} {d α_neg α_pos C y k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C)
    (hy0 : 0 < y) (hyd : y < d) (hk : 0 < k) :
    ‖(∫ x : ℝ, g x) - (k : ℂ) * ∑' l : ℤ, g (l * k)‖ ≤
      (Real.exp (-Real.pi * y / k) / (2 * Real.sinh (Real.pi * y / k))) *
        stripBoundaryL1 g y := by
  have hd0 : 0 ≤ d := (hy0.trans hyd).le
  let f : C(ℝ, ℂ) := ⟨fun u : ℝ ↦ (k : ℂ) * g (u * k),
    continuous_const.mul (hg.2.1.comp_continuous (by fun_prop) fun _ ↦ by simpa using hd0)⟩
  have h_side : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ j : ℕ,
      ‖𝓕 (f : ℝ → ℂ) (σ * (j + 1 : ℕ))‖ ≤
        Real.exp (-2 * Real.pi * (j + 1 : ℕ) * y / k) * ∫ x : ℝ, ‖g (x + (-σ * y : ℝ) * I)‖ :=
    fun σ hσ j ↦ by
      rw [show (f : ℝ → ℂ) = fun u : ℝ ↦ (k : ℂ) * g (u * k) from rfl,
        fourier_rescale_eq_integral_fourierExpTerm g hk]
      have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
      have hωc : 0 ≤ (-2 * Real.pi * (σ * (j + 1 : ℕ)) / k) * (-σ * y) := by
        rw [show (-2 * Real.pi * (σ * (j + 1 : ℕ)) / k) * (-σ * y) =
          σ ^ 2 * (2 * Real.pi * (j + 1 : ℕ) * y / k) by ring, hσ, one_mul]
        positivity
      refine (norm_integral_fourierExpTerm_le_substrip (c := -σ * y)
        (ω := -2 * Real.pi * (σ * (j + 1 : ℕ)) / k) hg hα_neg hα_pos hC
        (by rw [abs_mul, abs_neg, hσ_abs, one_mul, abs_of_pos hy0]; exact hyd) hωc).trans_eq ?_
      congr 2
      rw [show -(-2 * Real.pi * (σ * (j + 1 : ℕ)) / k) * (-σ * y) =
        σ ^ 2 * (-2 * Real.pi * (j + 1 : ℕ) * y / k) by ring, hσ, one_mul]
  have hpos_le : ∀ j : ℕ, ‖𝓕 (f : ℝ → ℂ) (((j : ℤ) + 1 : ℤ) : ℝ)‖ ≤
      Real.exp (-2 * Real.pi * (j + 1 : ℕ) * y / k) * ∫ x : ℝ, ‖g (x - y * I)‖ := fun j ↦ by
    simpa [sub_eq_add_neg] using h_side 1 (by norm_num) j
  have hneg_le : ∀ j : ℕ, ‖𝓕 (f : ℝ → ℂ) ((-((j : ℤ) + 1) : ℤ) : ℝ)‖ ≤
      Real.exp (-2 * Real.pi * (j + 1 : ℕ) * y / k) * ∫ x : ℝ, ‖g (x + y * I)‖ := fun j ↦ by
    simpa [neg_add_rev, add_comm] using h_side (-1) (by norm_num) j
  have h_geom := hasSum_exp_neg_two_pi_mul_div hy0 hk
  have h_fsum : Summable (fun m : ℤ ↦ 𝓕 (f : ℝ → ℂ) (m : ℝ)) :=
    Summable.of_norm (Summable.of_add_one_of_neg_add_one
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpos_le (h_geom.summable.mul_right _))
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hneg_le (h_geom.summable.mul_right _)))
  have h_poisson := Real.tsum_eq_tsum_fourier (f := f)
    (locally_summable_biExp_rescale hg hd0 hα_neg hα_pos hC hk) h_fsum 0
  have h_lhs : (∑' n : ℤ, f (0 + (n : ℝ))) = (k : ℂ) * ∑' l : ℤ, g (l * k) := by
    simp only [zero_add, f, ContinuousMap.coe_mk, tsum_mul_left, ofReal_intCast]
  have h_rhs : (∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n * AddCircle.fourier n ((0 : ℝ) : UnitAddCircle)) =
      ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n := tsum_congr fun n ↦ by
    rw [show ((0 : ℝ) : UnitAddCircle) =
      0 from QuotientAddGroup.mk_zero _, AddCircle.fourier_eval_zero,
      mul_one]
  have h_zero : 𝓕 (f : ℝ → ℂ) ((0 : ℤ) : ℝ) = ∫ x : ℝ, g x := by
    rw [Int.cast_zero, show (f : ℝ → ℂ) = fun u : ℝ ↦ (k : ℂ) * g (u * k) from rfl,
      fourier_rescale_eq_integral_fourierExpTerm g hk 0]
    simp [fourierExpTerm]
  rw [← h_lhs, h_poisson, h_rhs, ← h_zero, stripBoundaryL1_def]
  exact norm_zero_sub_tsum_le h_fsum h_geom hpos_le hneg_le

private lemma tendsto_stripBoundaryL1_nhdsLT {g : ℂ → ℂ} {d α_neg α_pos C : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) :
    Tendsto (stripBoundaryL1 g) (𝓝[<] d) (𝓝 (stripBoundaryL1 g d)) := by
  have h_branch : ∀ σ : ℝ, σ ^ 2 = 1 →
      Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖g ((x : ℂ) + (σ * y : ℝ) * I)‖)
        (𝓝[<] d) (𝓝 (∫ x : ℝ, ‖g ((x : ℂ) + (σ * d : ℝ) * I)‖)) := fun σ hσ ↦ by
    have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
    have hmem_y : ∀ {y : ℝ}, y ∈ Ioo 0 d → ∀ x : ℝ,
        (x : ℂ) + (σ * y : ℝ) * I ∈ closedStrip d := fun hy x ↦ by
      rw [mem_closedStrip_iff]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
        zero_add]
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos hy.1]; exact hy.2.le
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (biExpEnvelope α_neg α_pos C) ?_ ?_ (integrable_biExpEnvelope hα_neg hα_pos)
      (Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsLT hd] with y hy
      exact ((hg.2.1.comp_continuous (by fun_prop) (hmem_y hy)).norm).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT hd] with y hy
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simpa using norm_le_biExpEnvelope hg (hmem_y hy x)
    · have hmem_d : (x : ℂ) + (σ * d : ℝ) * I ∈ closedStrip d := by
        rw [mem_closedStrip_iff]
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
          zero_add]
        rw [abs_mul, hσ_abs, one_mul, abs_of_pos hd]
      refine ((hg.2.1 _ hmem_d).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)).norm
      · exact ((by fun_prop : Continuous fun y : ℝ ↦
          (x : ℂ) + ((σ * y : ℝ) : ℂ) * I).tendsto d).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hd] with y hy using hmem_y hy x
  exact (show Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖g (x + y * I)‖) (𝓝[<] d) _ by
      simpa using h_branch 1 (by norm_num)).add
    (show Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖g (x - y * I)‖) (𝓝[<] d) _ by
      simpa [sub_eq_add_neg] using h_branch (-1) (by norm_num))

/-- **Infinite sinc quadrature aliasing bound** on a closed bi-exponential strip: for $0 < d$,
$\alpha_- > 0$, $\alpha_+ > 0$, $0 \le C$, $k > 0$, and `HasBiExpStripDecay g d α_neg α_pos C`,
$\left\|\int_{\mathbb{R}} g(x)\,\mathrm{d}x - k \sum_{l \in \mathbb{Z}} g(l k)\right\| \le
\frac{e^{-\pi d / k}}{2 \sinh(\pi d / k)} N_1(g, d)$. -/
theorem norm_integral_sub_sincQuadInf_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) :
    ‖(∫ x : ℝ, g x) - (k : ℂ) * ∑' l : ℤ, g (l * k)‖ ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) *
        stripBoundaryL1 g d := by
  have hfac : Tendsto (fun y : ℝ ↦ Real.exp (-Real.pi * y / k) / (2 * Real.sinh (Real.pi * y / k)))
      (𝓝[<] d) (𝓝 (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k)))) :=
    (((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-Real.pi * y / k)).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * Real.sinh (Real.pi * y / k)).continuousAt
      (mul_ne_zero two_ne_zero (Real.sinh_pos_iff.mpr (by positivity)).ne')).tendsto).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto (hfac.mul (tendsto_stripBoundaryL1_nhdsLT hg hd hα_neg hα_pos)) ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with y hy
  exact norm_integral_sub_sincQuadInf_le_substrip hg hα_neg hα_pos hC hy.1 hy.2 hk

/-- Wrapper form of `norm_integral_sub_sincQuadInf_le` in terms of `sincQuadInfComplex`. -/
theorem norm_integral_sub_sincQuadInfComplex_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) :
    ‖(∫ x : ℝ, g x) - sincQuadInfComplex g k‖ ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) *
        stripBoundaryL1 g d :=
  norm_integral_sub_sincQuadInf_le hg hd hα_neg hα_pos hC hk

/-- Real-slice infinite sinc quadrature aliasing bound: for $0 < d$, $\alpha_- > 0$,
$\alpha_+ > 0$, $0 \le C$, $k > 0$, and `HasBiExpStripDecay g d α_neg α_pos C`,
$\left|\int_{\mathbb{R}} \mathrm{Re}\, g(x)\,\mathrm{d}x -
\mathrm{sincQuadInf}(\mathrm{Re}\, g, k)\right|
\le \frac{e^{-\pi d / k}}{2 \sinh(\pi d / k)} N_1(g, d)$. -/
theorem abs_integral_re_sub_sincQuadInf_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) :
    |(∫ x : ℝ, (g x).re) - sincQuadInf (fun x ↦ (g x).re) k| ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) *
        stripBoundaryL1 g d := by
  have hre_int : ∫ x : ℝ, (g x).re = (∫ x : ℝ, g x).re := by
    simpa using Complex.reCLM.integral_comp_comm (hg.integrable_real hd.le hα_neg hα_pos)
  rw [hre_int, ← hg.re_sincQuadInfComplex hd.le hα_neg hα_pos hk, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_integral_sub_sincQuadInfComplex_le hg hd hα_neg hα_pos hC hk)

/-! ### Truncated sinc quadrature and step-uniform exponential tail bounds -/

/-- Truncated $(M, N)$-term sinc quadrature sum $k \sum_{l = -M}^{N} f(l k)$. -/
def sincQuadTrunc (f : ℝ → ℝ) (k : ℝ) (M N : ℕ) : ℝ :=
  k * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), f (l * k)

/-- Complex truncated $(M, N)$-term sinc quadrature sum $k \sum_{l = -M}^{N} g(l k)$. -/
def sincQuadTruncComplex (g : ℂ → ℂ) (k : ℝ) (M N : ℕ) : ℂ :=
  (k : ℂ) * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), g (l * k)

theorem sincQuadTrunc_def (f : ℝ → ℝ) (k : ℝ) (M N : ℕ) :
    sincQuadTrunc f k M N = k * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), f (l * k) := rfl

theorem sincQuadTruncComplex_def (g : ℂ → ℂ) (k : ℝ) (M N : ℕ) :
    sincQuadTruncComplex g k M N =
      (k : ℂ) * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), g (l * k) := rfl

@[simp, grind =] theorem sincQuadTrunc_zero_left (k : ℝ) (M N : ℕ) :
    sincQuadTrunc (fun _ ↦ 0) k M N = 0 := by simp [sincQuadTrunc]

@[simp, grind =] theorem sincQuadTrunc_zero_step (f : ℝ → ℝ) (M N : ℕ) :
    sincQuadTrunc f 0 M N = 0 := by simp [sincQuadTrunc]

@[simp] theorem sincQuadTrunc_add (f₁ f₂ : ℝ → ℝ) (k : ℝ) (M N : ℕ) :
    sincQuadTrunc (fun x ↦ f₁ x + f₂ x) k M N =
      sincQuadTrunc f₁ k M N + sincQuadTrunc f₂ k M N := by
  simp [sincQuadTrunc, Finset.sum_add_distrib, mul_add]

@[simp] theorem sincQuadTrunc_smul (c : ℝ) (f : ℝ → ℝ) (k : ℝ) (M N : ℕ) :
    sincQuadTrunc (fun x ↦ c * f x) k M N = c * sincQuadTrunc f k M N := by
  simp only [sincQuadTrunc, ← Finset.mul_sum]; ring

theorem sincQuadTrunc_congr {f₁ f₂ : ℝ → ℝ} {k : ℝ} {M N : ℕ}
    (h : ∀ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), f₁ (l * k) = f₂ (l * k)) :
    sincQuadTrunc f₁ k M N = sincQuadTrunc f₂ k M N := by
  rw [sincQuadTrunc_def, sincQuadTrunc_def, Finset.sum_congr rfl h]

@[simp, grind =] theorem sincQuadTruncComplex_zero_left (k : ℝ) (M N : ℕ) :
    sincQuadTruncComplex (fun _ ↦ 0) k M N = 0 := by simp [sincQuadTruncComplex]

@[simp, grind =] theorem sincQuadTruncComplex_zero_step (g : ℂ → ℂ) (M N : ℕ) :
    sincQuadTruncComplex g 0 M N = 0 := by simp [sincQuadTruncComplex]

@[simp] theorem sincQuadTruncComplex_add (g₁ g₂ : ℂ → ℂ) (k : ℝ) (M N : ℕ) :
    sincQuadTruncComplex (fun z ↦ g₁ z + g₂ z) k M N =
      sincQuadTruncComplex g₁ k M N + sincQuadTruncComplex g₂ k M N := by
  simp [sincQuadTruncComplex, Finset.sum_add_distrib, mul_add]

@[simp] theorem sincQuadTruncComplex_smul (c : ℂ) (g : ℂ → ℂ) (k : ℝ) (M N : ℕ) :
    sincQuadTruncComplex (fun z ↦ c * g z) k M N = c * sincQuadTruncComplex g k M N := by
  simp only [sincQuadTruncComplex, ← Finset.mul_sum]; ring

theorem sincQuadTruncComplex_congr {g₁ g₂ : ℂ → ℂ} {k : ℝ} {M N : ℕ}
    (h : ∀ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), g₁ (l * k) = g₂ (l * k)) :
    sincQuadTruncComplex g₁ k M N = sincQuadTruncComplex g₂ k M N := by
  rw [sincQuadTruncComplex_def, sincQuadTruncComplex_def, Finset.sum_congr rfl h]

@[simp, grind =] theorem re_sincQuadTruncComplex (g : ℂ → ℂ) (k : ℝ) (M N : ℕ) :
    (sincQuadTruncComplex g k M N).re = sincQuadTrunc (fun x ↦ (g x).re) k M N := by
  rw [sincQuadTruncComplex_def, sincQuadTrunc_def, Complex.re_ofReal_mul, Complex.re_sum]
  exact congr_arg (k * ·) (Finset.sum_congr rfl fun l _ ↦ by simp)

private lemma sum_Icc_int_eq_add {α : Type*} [AddCommGroup α] (a : ℤ → α) (M N : ℕ) :
    ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a l =
      (∑ j ∈ Finset.range M, a (-((j : ℤ) + 1))) + ∑ j ∈ Finset.range (N + 1), a (j : ℤ) := by
  let s_neg : Finset ℤ := (Finset.range M).image (fun j : ℕ ↦ -((j : ℤ) + 1))
  let s_pos : Finset ℤ := (Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ))
  have hdisj : Disjoint s_neg s_pos := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩; omega
  have hunion : Finset.Icc (-(M : ℤ)) (N : ℤ) = s_neg ∪ s_pos := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, s_neg, s_pos, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hx ↦ ?_, by rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega⟩
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact Or.inl ⟨(-x - 1).toNat, by omega, by omega⟩
    · exact Or.inr ⟨x.toNat, by omega, by omega⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ hij ↦ by omega),
    Finset.sum_image (fun _ _ _ _ hij ↦ Nat.cast_injective hij)]

private lemma tsum_int_sub_sum_Icc_eq {a : ℤ → ℂ} (ha : Summable a) (M N : ℕ) :
    (∑' l : ℤ, a l) - ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a l =
      (∑' j : ℕ, a (-(((j + M : ℕ) : ℤ) + 1))) + ∑' j : ℕ, a ((j + (N + 1) : ℕ) : ℤ) := by
  have ha_pos : Summable (fun j : ℕ ↦ a (j : ℤ)) := ha.comp_injective Nat.cast_injective
  have ha_neg : Summable (fun j : ℕ ↦ a (-((j : ℤ) + 1))) :=
    ha.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  rw [tsum_of_nat_of_neg_add_one ha_pos ha_neg, sum_Icc_int_eq_add]
  linear_combination -(ha_pos.sum_add_tsum_nat_add (N + 1)) - ha_neg.sum_add_tsum_nat_add M

private lemma mul_exp_le_div_sub {α k : ℝ} (hα : 0 < α) (hk : 0 < k) (y₀ : ℝ) :
    k * Real.exp (α * y₀) ≤ (Real.exp (α * (y₀ + k)) - Real.exp (α * y₀)) / α := by
  have h_int : ∫ y : ℝ in y₀..(y₀ + k), Real.exp (α * y₀) ≤
      ∫ y : ℝ in y₀..(y₀ + k), Real.exp (α * y) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (α * y)).intervalIntegrable _ _)
      fun y hy ↦ Real.exp_le_exp.mpr (by nlinarith [hy.1])
  have hderiv : ∀ y ∈ uIcc y₀ (y₀ + k),
      HasDerivAt (fun t : ℝ ↦ Real.exp (α * t) / α) (Real.exp (α * y)) y := fun y _ ↦
    (((hasDerivAt_id y).const_mul α).exp.div_const α).congr_deriv
      (by simp only [id_eq]; field_simp [hα.ne'])
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (α * y)).intervalIntegrable _ _)] at h_int
  exact h_int.trans_eq (sub_div _ _ _).symm

private lemma tsum_mul_exp_tail_le {α k : ℝ} (hα : 0 < α) (hk : 0 < k) (K : ℕ) :
    ∑' j : ℕ, k * Real.exp (-α * ((j + K + 1 : ℕ) : ℝ) * k) ≤
      (1 / α) * Real.exp (-α * (K : ℝ) * k) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun n ↦ ?_
  have h_step : ∀ j : ℕ, k * Real.exp (-α * ((j + K + 1 : ℕ) : ℝ) * k) ≤
      (Real.exp (-α * ((j + K : ℕ) : ℝ) * k) -
        Real.exp (-α * ((j + K + 1 : ℕ) : ℝ) * k)) / α := fun j ↦ by
    have h := mul_exp_le_div_sub hα hk (-(((j + K + 1 : ℕ) : ℝ) * k))
    rw [show α * -(((j + K + 1 : ℕ) : ℝ) * k) = -α * ((j + K + 1 : ℕ) : ℝ) * k by ring] at h
    exact h.trans_eq (by congr 2; congr 1; push_cast; ring)
  refine (Finset.sum_le_sum fun j _ ↦ h_step j).trans ?_
  have htel : ∑ j ∈ Finset.range n,
      (Real.exp (-α * ((j + K : ℕ) : ℝ) * k) -
        Real.exp (-α * ((j + K + 1 : ℕ) : ℝ) * k)) / α =
      (Real.exp (-α * (K : ℝ) * k) - Real.exp (-α * ((n + K : ℕ) : ℝ) * k)) / α := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show ((m + 1 + K : ℕ) : ℝ) = ((m + K + 1 : ℕ) : ℝ) by
        push_cast; ring]; ring
  rw [htel, sub_div, one_div_mul_eq_div]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hα.le)

private lemma norm_mul_tsum_le_exp_tail {u : ℕ → ℂ} {α C k : ℝ} (K : ℕ)
    (hu : Summable u) (hα : 0 < α) (hC : 0 ≤ C) (hk : 0 < k)
    (h_pt : ∀ j : ℕ, ‖u j‖ ≤ C * Real.exp (-α * ((j + K + 1 : ℕ) : ℝ) * k)) :
    ‖(k : ℂ) * ∑' j : ℕ, u j‖ ≤ (C / α) * Real.exp (-α * (K : ℝ) * k) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hu.norm) hk.le).trans ?_
  rw [← tsum_mul_left]
  have h_maj : Summable (fun j : ℕ ↦ k * Real.exp (-α * ((j + K + 1 : ℕ) : ℝ) * k)) :=
    ((summable_exp_neg_mul (mul_pos hα hk)).mul_left
      (k * Real.exp (-α * ((K + 1 : ℕ) : ℝ) * k))).congr fun j ↦ by
        rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  refine (Summable.tsum_le_tsum
    (fun j ↦ (mul_le_mul_of_nonneg_left (h_pt j) hk.le).trans_eq (by ring))
    (hu.norm.mul_left k) (h_maj.mul_left C)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (tsum_mul_exp_tail_le hα hk K) hC).trans_eq (by ring)

/-- **Step-uniform exponential truncation tail bound** for sinc quadrature on bi-exponential strips:
for $0 \le d$, $\alpha_- > 0$, $\alpha_+ > 0$, $0 \le C$, $k > 0$, and $M, N \in \mathbb{N}$,
$\left\|k \sum_{l \in \mathbb{Z}} g(l k) - k \sum_{l = -M}^{N} g(l k)\right\| \le
\frac{C}{\alpha_-} e^{-\alpha_- M k} + \frac{C}{\alpha_+} e^{-\alpha_+ N k}$ uniformly for all
$k > 0$. -/
theorem norm_sincQuadInf_sub_sincQuadTrunc_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    ‖(k : ℂ) * ∑' l : ℤ, g (l * k) -
        (k : ℂ) * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), g (l * k)‖ ≤
      (C / α_neg) * Real.exp (-α_neg * M * k) + (C / α_pos) * Real.exp (-α_pos * N * k) := by
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ closedStrip d := fun _ ↦ by simpa using hd
  have h_sum := hg.summable_sample hd hα_neg hα_pos hk
  rw [← mul_sub, tsum_int_sub_sum_Icc_eq (a := fun l : ℤ ↦ g (l * k)) h_sum M N, mul_add]
  have hs_neg : Summable (fun j : ℕ ↦ g ((-(((j + M : ℕ) : ℤ) + 1) : ℤ) * (k : ℂ))) :=
    h_sum.comp_injective fun _ _ hij ↦ by omega
  have hs_pos : Summable (fun j : ℕ ↦ g (((j + (N + 1) : ℕ) : ℤ) * (k : ℂ))) :=
    h_sum.comp_injective fun _ _ hij ↦ by omega
  have h_neg_bound := norm_mul_tsum_le_exp_tail M hs_neg hα_neg hC hk fun j ↦ by
    set m : ℤ := -(((j + M : ℕ) : ℤ) + 1)
    have hm : (m : ℝ) = -((j + M + 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
    have hre : (((m : ℝ) * k : ℝ) : ℂ).re ≤ 0 := by
      rw [ofReal_re, hm]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hk.le
    refine (show ‖g ((m : ℂ) * (k : ℂ))‖ ≤ C * Real.exp (α_neg * ((m : ℝ) * k)) by
      simpa [ofReal_mul, ofReal_intCast] using hg.2.2.1 _ (hmem _) hre).trans_eq ?_
    rw [hm]; congr 2; ring
  have h_pos_bound := norm_mul_tsum_le_exp_tail N hs_pos hα_pos hC hk fun j ↦ by
    set m : ℤ := ((j + (N + 1) : ℕ) : ℤ)
    have hm : (m : ℝ) = ((j + N + 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; ring
    have hre : 0 ≤ (((m : ℝ) * k : ℝ) : ℂ).re := by rw [ofReal_re, hm]; positivity
    refine (show ‖g ((m : ℂ) * (k : ℂ))‖ ≤ C * Real.exp (-α_pos * ((m : ℝ) * k)) by
      simpa [ofReal_mul, ofReal_intCast] using hg.2.2.2 _ (hmem _) hre).trans_eq ?_
    rw [hm]; congr 2; ring
  exact (norm_add_le _ _).trans (add_le_add h_neg_bound h_pos_bound)

/-- Wrapper form of `norm_sincQuadInf_sub_sincQuadTrunc_le` using `sincQuadInfComplex` and
`sincQuadTruncComplex`. -/
theorem norm_sincQuadInfComplex_sub_sincQuadTruncComplex_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    ‖sincQuadInfComplex g k - sincQuadTruncComplex g k M N‖ ≤
      (C / α_neg) * Real.exp (-α_neg * M * k) + (C / α_pos) * Real.exp (-α_pos * N * k) :=
  norm_sincQuadInf_sub_sincQuadTrunc_le hg hd hα_neg hα_pos hC hk M N

/-- Real-slice step-uniform truncation tail bound for `sincQuadInf` and `sincQuadTrunc`. -/
theorem abs_sincQuadInf_re_sub_sincQuadTrunc_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 ≤ d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    |sincQuadInf (fun x ↦ (g x).re) k - sincQuadTrunc (fun x ↦ (g x).re) k M N| ≤
      (C / α_neg) * Real.exp (-α_neg * M * k) + (C / α_pos) * Real.exp (-α_pos * N * k) := by
  rw [← hg.re_sincQuadInfComplex hd hα_neg hα_pos hk, ← re_sincQuadTruncComplex, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_sincQuadInfComplex_sub_sincQuadTruncComplex_le hg hd hα_neg hα_pos hC hk M N)

/-- **Full Truncated Lund–Bowers Sinc Quadrature Theorem** (complex-valued form): for $0 < d$,
$\alpha_- > 0$, $\alpha_+ > 0$, $0 \le C$, $k > 0$, $M, N \in \mathbb{N}$, and
`HasBiExpStripDecay g d α_neg α_pos C`,
$\left\|\int_{\mathbb{R}} g(x)\,\mathrm{d}x - k \sum_{l = -M}^{N} g(l k)\right\| \le
\frac{e^{-\pi d / k}}{2 \sinh(\pi d / k)} N_1(g, d) +
\frac{C}{\alpha_+} e^{-\alpha_+ N k} + \frac{C}{\alpha_-} e^{-\alpha_- M k}$. -/
theorem norm_integral_sub_sincQuadTruncComplex_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    ‖(∫ x : ℝ, g x) - sincQuadTruncComplex g k M N‖ ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) * stripBoundaryL1 g d +
        (C / α_pos) * Real.exp (-α_pos * N * k) + (C / α_neg) * Real.exp (-α_neg * M * k) := by
  have h1 := norm_integral_sub_sincQuadInfComplex_le hg hd hα_neg hα_pos hC hk
  have h2 := norm_sincQuadInfComplex_sub_sincQuadTruncComplex_le hg hd.le hα_neg hα_pos hC hk M N
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ x : ℝ, g x) (sincQuadInfComplex g k)
    (sincQuadTruncComplex g k M N)
  linarith

/-- **Full Truncated Lund–Bowers Sinc Quadrature Theorem** (real-slice form): for $0 < d$,
$\alpha_- > 0$, $\alpha_+ > 0$, $0 \le C$, $k > 0$, $M, N \in \mathbb{N}$, and
`HasBiExpStripDecay g d α_neg α_pos C`,
$\left|\int_{\mathbb{R}} \mathrm{Re}\, g(x)\,\mathrm{d}x -
\mathrm{sincQuadTrunc}(\mathrm{Re}\, g, k, M, N)\right| \le
\frac{e^{-\pi d / k}}{2 \sinh(\pi d / k)} N_1(g, d) +
\frac{C}{\alpha_+} e^{-\alpha_+ N k} + \frac{C}{\alpha_-} e^{-\alpha_- M k}$. -/
theorem abs_integral_re_sub_sincQuadTrunc_le {g : ℂ → ℂ} {d α_neg α_pos C k : ℝ}
    (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hk : 0 < k) (M N : ℕ) :
    |(∫ x : ℝ, (g x).re) - sincQuadTrunc (fun x ↦ (g x).re) k M N| ≤
      (Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) * stripBoundaryL1 g d +
        (C / α_pos) * Real.exp (-α_pos * N * k) + (C / α_neg) * Real.exp (-α_neg * M * k) := by
  have hre_int : ∫ x : ℝ, (g x).re = (∫ x : ℝ, g x).re := by
    simpa using Complex.reCLM.integral_comp_comm (hg.integrable_real hd.le hα_neg hα_pos)
  rw [hre_int, ← re_sincQuadTruncComplex, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_integral_sub_sincQuadTruncComplex_le hg hd hα_neg hα_pos hC hk M N)

/-! ### Balakrishnan–sinc fractional resolvent kernel specialization -/

/-- Truncated Balakrishnan–sinc quadrature approximation to $\lambda^{-s}$:
$\mathcal{Q}_k^{-s}(\lambda) = \frac{\sin(\pi s)}{\pi} k \sum_{l = -M}^{N}
\frac{e^{(1 - s) l k}}{e^{l k} + \lambda}$. -/
def balakrishnanSincSum (s k : ℝ) (M N : ℕ) (lam : ℝ) : ℝ :=
  (Real.sin (Real.pi * s) / Real.pi) *
    sincQuadTrunc (fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) k M N

theorem balakrishnanSincSum_def (s k : ℝ) (M N : ℕ) (lam : ℝ) :
    balakrishnanSincSum s k M N lam =
      (Real.sin (Real.pi * s) / Real.pi) *
        sincQuadTrunc (fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) k M N := rfl

@[simp, grind =] theorem balakrishnanSincSum_zero_step (s : ℝ) (M N : ℕ) (lam : ℝ) :
    balakrishnanSincSum s 0 M N lam = 0 := by simp [balakrishnanSincSum]

/-- Complex scaled Balakrishnan resolvent integrand on horizontal strips:
$g_{s, r, \lambda}(z) = e^{(1 - s) z} (e^z + \lambda)^{-1} \lambda^{r / 2}$. -/
def balakrishnanStripIntegrand (s r lam : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((1 - s : ℝ) : ℂ) * z) * (Complex.exp z + (lam : ℂ))⁻¹ * ((lam ^ (r / 2) : ℝ) : ℂ)

theorem balakrishnanStripIntegrand_def (s r lam : ℝ) (z : ℂ) :
    balakrishnanStripIntegrand s r lam z =
      Complex.exp (((1 - s : ℝ) : ℂ) * z) * (Complex.exp z + (lam : ℂ))⁻¹ *
        ((lam ^ (r / 2) : ℝ) : ℂ) := rfl

/-- On the real axis $z = y \in \mathbb{R}$, `balakrishnanStripIntegrand s r lam y` has real part
$e^{(1 - s) y} (e^y + \lambda)^{-1} \lambda^{r / 2}$. -/
@[simp, grind =] theorem re_balakrishnanStripIntegrand_ofReal (s r lam y : ℝ) :
    (balakrishnanStripIntegrand s r lam y).re =
      Real.exp ((1 - s) * y) / (Real.exp y + lam) * lam ^ (r / 2) := by
  have hcast : balakrishnanStripIntegrand s r lam y =
      ((Real.exp ((1 - s) * y) / (Real.exp y + lam) * lam ^ (r / 2) : ℝ) : ℂ) := by
    rw [balakrishnanStripIntegrand_def, div_eq_mul_inv]; push_cast; rfl
  rw [hcast, ofReal_re]

private lemma sin_pi_div_pi_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < Real.sin (Real.pi * s) / Real.pi :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos]))
    Real.pi_pos

/-- Nonnegativity of `balakrishnanSincSum`: for $0 < s < 1$, $0 \le k$, and $0 < \lambda$,
`0 ≤ balakrishnanSincSum s k M N lam`. -/
theorem balakrishnanSincSum_nonneg {s k lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hk : 0 ≤ k)
    (M N : ℕ) (hlam : 0 < lam) : 0 ≤ balakrishnanSincSum s k M N lam := by
  rw [balakrishnanSincSum_def, sincQuadTrunc_def]
  exact mul_nonneg (sin_pi_div_pi_pos hs0 hs1).le (mul_nonneg hk
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le (add_pos (Real.exp_pos _) hlam).le))

/-- Antitonicity of `balakrishnanSincSum` on $(0, \infty)$ for $0 < s < 1$ and $0 \le k$. -/
theorem balakrishnanSincSum_antitoneOn {s k : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hk : 0 ≤ k)
    (M N : ℕ) : AntitoneOn (balakrishnanSincSum s k M N) (Ioi 0) := fun lam₁ hlam₁ _ _ hle ↦ by
  rw [mem_Ioi] at hlam₁
  rw [balakrishnanSincSum_def, balakrishnanSincSum_def, sincQuadTrunc_def, sincQuadTrunc_def]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦
      div_le_div_of_nonneg_left (Real.exp_pos _).le (add_pos (Real.exp_pos _) hlam₁) (by linarith))
    hk) (sin_pi_div_pi_pos hs0 hs1).le

/-- Integrability of the log-transformed Balakrishnan kernel
$y \mapsto e^{(1 - s) y} / (e^y + \lambda)$ over $\mathbb{R}$ for $0 < s < 1$ and $0 < \lambda$. -/
theorem integrable_balakrishnanLogKernel {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 < lam) :
    Integrable (fun y : ℝ ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) := by
  have hIoi := TauCeti.integrableOn_rpow_div_add (1 - s) lam (by linarith) (by linarith) hlam
  rw [← integrable_comp_exp] at hIoi
  refine hIoi.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]; rw [← Real.exp_mul, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring

/-- **Exact Balakrishnan log-change-of-variables identity** ($y = \log \mu$): for $0 < s < 1$ and
$0 < \lambda$,
$\frac{\sin(\pi s)}{\pi} \int_{\mathbb{R}} \frac{e^{(1 - s) y}}{e^y + \lambda}\,\mathrm{d}y
= \lambda^{-s}$. -/
theorem integral_balakrishnanLogKernel {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 < lam) :
    (Real.sin (Real.pi * s) / Real.pi) *
      (∫ y : ℝ, Real.exp ((1 - s) * y) / (Real.exp y + lam)) = lam ^ (-s) := by
  have heq : (∫ y : ℝ, Real.exp ((1 - s) * y) / (Real.exp y + lam)) =
      ∫ μ : ℝ in Ioi 0, μ ^ ((1 - s) - 1) / (μ + lam) := by
    rw [← integral_comp_exp (fun μ : ℝ ↦ μ ^ ((1 - s) - 1) / (μ + lam))]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul]; rw [← Real.exp_mul, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq, TauCeti.integral_rpow_div_add (1 - s) lam (by linarith) (by linarith) hlam,
    show (1 - s) - 1 = -s by ring, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring,
    Real.sin_pi_sub]
  have hsin_ne : Real.sin (Real.pi * s) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma max_le_norm_exp_add_of_mem_closedStrip {z : ℂ} (hz : z ∈ closedStrip (Real.pi / 2))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    max (Real.exp z.re) lam ≤ ‖Complex.exp z + (lam : ℂ)‖ := by
  have him := abs_le.mp (mem_closedStrip_iff.mp hz)
  have hcos : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : Real.exp z.re ^ 2 + lam ^ 2 ≤ ‖Complex.exp z + (lam : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, exp_re, ofReal_re, add_im, exp_im, ofReal_im, add_zero]
    have hsc := Real.sin_sq_add_cos_sq z.im
    have hcross : 0 ≤ 2 * Real.exp z.re * Real.cos z.im * lam := by positivity
    nlinarith
  exact max_le (le_of_sq_le_sq (by linarith [sq_nonneg lam]) (norm_nonneg _))
    (le_of_sq_le_sq (by linarith [sq_nonneg (Real.exp z.re)]) (norm_nonneg _))

/-- **Uniform closed-strip bi-exponential analyticity of the Balakrishnan kernel**: for $s < 1$,
$0 \le r < 2 s$, and $0 < \lambda_0 \le \lambda$ (which together imply $0 < s < 1$ and
$1 - r / 2 > 0$), `balakrishnanStripIntegrand s r lam` belongs to `HasBiExpStripDecay` on
`closedStrip (π / 2)` with decay exponents $\alpha_- = 1 - s$, $\alpha_+ = s - r / 2$, and
$\lambda$-independent constant $\max(1, \lambda_0^{r / 2 - 1})$. -/
theorem hasBiExpStripDecay_balakrishnanStripIntegrand {s r lam₀ lam : ℝ}
    (hs1 : s < 1) (hr0 : 0 ≤ r) (hrs : r < 2 * s) (hlam₀ : 0 < lam₀) (hlam : lam₀ ≤ lam) :
    HasBiExpStripDecay (balakrishnanStripIntegrand s r lam) (Real.pi / 2)
      (1 - s) (s - r / 2) (max 1 (lam₀ ^ (r / 2 - 1))) := by
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  have hne : ∀ z ∈ closedStrip (Real.pi / 2), Complex.exp z + (lam : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hle := max_le_norm_exp_add_of_mem_closedStrip hz hlam_pos.le
    rw [h0, norm_zero] at hle; linarith [le_max_right (Real.exp z.re) lam]
  refine ⟨((Differentiable.differentiableOn (by fun_prop)).mul
      (DifferentiableOn.inv (Differentiable.differentiableOn (by fun_prop))
        fun z hz ↦ hne z (openStrip_subset_closedStrip _ hz))).mul
      (Differentiable.differentiableOn (by fun_prop)),
    ((Continuous.continuousOn (by fun_prop)).mul
      (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) hne)).mul
      (Continuous.continuousOn (by fun_prop)), ?_, ?_⟩
  · intro z hz _
    rw [balakrishnanStripIntegrand_def, norm_mul, norm_mul, norm_inv, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam_pos.le _),
      show (((1 - s : ℝ) : ℂ) * z).re = (1 - s) * z.re by simp]
    have hinv : ‖Complex.exp z + (lam : ℂ)‖⁻¹ ≤ lam⁻¹ :=
      inv_anti₀ hlam_pos ((le_max_right _ _).trans
        (max_le_norm_exp_add_of_mem_closedStrip hz hlam_pos.le))
    have hpow_eq : lam⁻¹ * lam ^ (r / 2) = lam ^ (r / 2 - 1) := by
      rw [mul_comm, ← div_eq_mul_inv, ← Real.rpow_sub_one hlam_pos.ne']
    calc
      Real.exp ((1 - s) * z.re) * ‖Complex.exp z + (lam : ℂ)‖⁻¹ * lam ^ (r / 2)
          ≤ Real.exp ((1 - s) * z.re) * lam⁻¹ * lam ^ (r / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le)
              (Real.rpow_nonneg hlam_pos.le _)
      _ = lam ^ (r / 2 - 1) * Real.exp ((1 - s) * z.re) := by rw [mul_assoc, hpow_eq, mul_comm]
      _ ≤ max 1 (lam₀ ^ (r / 2 - 1)) * Real.exp ((1 - s) * z.re) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_nonpos hlam₀ hlam (by linarith)).trans (le_max_right _ _))
              (Real.exp_pos _).le
  · intro z hz _
    rw [balakrishnanStripIntegrand_def, norm_mul, norm_mul, norm_inv, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam_pos.le _),
      show (((1 - s : ℝ) : ℂ) * z).re = (1 - s) * z.re by simp]
    set M := max (Real.exp z.re) lam
    have hM_pos : 0 < M := lt_max_of_lt_left (Real.exp_pos _)
    have hprod_le : Real.exp z.re ^ (1 - r / 2) * lam ^ (r / 2) ≤ M :=
      (mul_le_mul (Real.rpow_le_rpow (Real.exp_pos _).le (le_max_left _ _) (by linarith))
        (Real.rpow_le_rpow hlam_pos.le (le_max_right _ _) (by positivity))
        (Real.rpow_nonneg hlam_pos.le _) (Real.rpow_nonneg hM_pos.le _)).trans_eq
        (by rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one])
    have hM_le := max_le_norm_exp_add_of_mem_closedStrip hz hlam_pos.le
    have hratio : ‖Complex.exp z + (lam : ℂ)‖⁻¹ * lam ^ (r / 2) ≤
        Real.exp (-(1 - r / 2) * z.re) := by
      rw [inv_mul_le_iff₀ (hM_pos.trans_le hM_le)]
      have hexp_pow : Real.exp z.re ^ (1 - r / 2) * Real.exp (-(1 - r / 2) * z.re) = 1 := by
        rw [← Real.exp_mul, ← Real.exp_add,
          show z.re * (1 - r / 2) + -(1 - r / 2) * z.re = 0 by ring, Real.exp_zero]
      exact (le_of_eq (by linear_combination -(lam ^ (r / 2)) * hexp_pow)).trans
        (mul_le_mul_of_nonneg_right (hprod_le.trans hM_le) (Real.exp_pos _).le)
    calc
      Real.exp ((1 - s) * z.re) * ‖Complex.exp z + (lam : ℂ)‖⁻¹ * lam ^ (r / 2)
          ≤ Real.exp ((1 - s) * z.re) * Real.exp (-(1 - r / 2) * z.re) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ = 1 * Real.exp (-(s - r / 2) * z.re) := by rw [← Real.exp_add, one_mul]; congr 1; ring
      _ ≤ max 1 (lam₀ ^ (r / 2 - 1)) * Real.exp (-(s - r / 2) * z.re) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Explicit prefactor constant for the balanced Balakrishnan–sinc quadrature error bound. -/
def balakrishnanSincErrorConst (s r lam₀ k₀ : ℝ) : ℝ :=
  (Real.sin (Real.pi * s) / Real.pi) * max 1 (lam₀ ^ (r / 2 - 1)) *
    (2 * ((1 - s)⁻¹ + (s - r / 2)⁻¹) / (1 - Real.exp (-Real.pi ^ 2 / k₀)) +
      (s - r / 2)⁻¹ + (1 - s)⁻¹)

theorem balakrishnanSincErrorConst_def (s r lam₀ k₀ : ℝ) :
    balakrishnanSincErrorConst s r lam₀ k₀ =
      (Real.sin (Real.pi * s) / Real.pi) * max 1 (lam₀ ^ (r / 2 - 1)) *
        (2 * ((1 - s)⁻¹ + (s - r / 2)⁻¹) / (1 - Real.exp (-Real.pi ^ 2 / k₀)) +
          (s - r / 2)⁻¹ + (1 - s)⁻¹) := rfl

/-- Strict positivity of `balakrishnanSincErrorConst s r lam₀ k₀` for $0 < s < 1$,
$r < 2 s$, and $0 < k_0$. -/
theorem balakrishnanSincErrorConst_pos {s r : ℝ} (lam₀ : ℝ) {k₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hrs : r < 2 * s) (hk₀ : 0 < k₀) :
    0 < balakrishnanSincErrorConst s r lam₀ k₀ := by
  rw [balakrishnanSincErrorConst_def]
  have h1s : 0 < 1 - s := by linarith
  have hsr : 0 < s - r / 2 := by linarith
  have hden : 0 < 1 - Real.exp (-Real.pi ^ 2 / k₀) := by
    rw [sub_pos, Real.exp_lt_one_iff, show -Real.pi ^ 2 / k₀ = -(Real.pi ^ 2 / k₀) by ring]
    exact neg_lt_zero.mpr (by positivity)
  exact mul_pos (mul_pos (sin_pi_div_pi_pos hs0 hs1)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (by positivity)

private lemma exp_div_two_sinh_pi_half_le {k k₀ : ℝ} (hk0 : 0 < k) (hkk₀ : k ≤ k₀) :
    Real.exp (-Real.pi * (Real.pi / 2) / k) /
        (2 * Real.sinh (Real.pi * (Real.pi / 2) / k)) ≤
      Real.exp (-Real.pi ^ 2 / k) / (1 - Real.exp (-Real.pi ^ 2 / k₀)) := by
  have hk₀_pos : 0 < k₀ := hk0.trans_le hkk₀
  have h_eq := (hasSum_exp_neg_two_pi_mul_div (y := Real.pi / 2) (by positivity) hk0).tsum_eq
  let r : ℝ := Real.exp (-Real.pi ^ 2 / k)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -Real.pi ^ 2 / k = -(Real.pi ^ 2 / k) by ring]
    exact neg_lt_zero.mpr (by positivity))
  have h_geom := ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left r).congr_fun
    fun j : ℕ ↦ (show Real.exp (-2 * Real.pi * (j + 1 : ℕ) * (Real.pi / 2) / k) = r * r ^ j by
      dsimp [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring)
  rw [← h_eq, h_geom.tsum_eq, ← div_eq_mul_inv]
  have hexp_le : r ≤ Real.exp (-Real.pi ^ 2 / k₀) := Real.exp_le_exp.mpr (by
    rw [show -Real.pi ^ 2 / k = -(Real.pi ^ 2 / k) by ring,
      show -Real.pi ^ 2 / k₀ = -(Real.pi ^ 2 / k₀) by ring, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hk0 hkk₀)
  have hden0 : 0 < 1 - Real.exp (-Real.pi ^ 2 / k₀) := by
    rw [sub_pos, Real.exp_lt_one_iff, show -Real.pi ^ 2 / k₀ = -(Real.pi ^ 2 / k₀) by ring]
    exact neg_lt_zero.mpr (by positivity)
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hden0 (by linarith)

/-- **Explicit balanced exponential error bound for Balakrishnan–sinc quadrature**: for $0 < s < 1$,
$0 \le r < 2 s$, $0 < \lambda_0 \le \lambda$, $0 < k \le k_0$, and truncation counts satisfying
$N \ge \pi^2 / ((s - r / 2) k^2)$ and $M \ge \pi^2 / ((1 - s) k^2)$,
$|\lambda^{-s} - \mathcal{Q}_k^{-s}(\lambda)| \le
C(s, r, \lambda_0, k_0)\, e^{-\pi^2 / k}\, \lambda^{-r / 2}$. -/
theorem abs_rpow_neg_sub_balakrishnanSincSum_le_explicit {s r lam₀ k₀ k lam : ℝ} {M N : ℕ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 ≤ r) (hrs : r < 2 * s)
    (hlam₀ : 0 < lam₀) (hlam : lam₀ ≤ lam) (hk0 : 0 < k) (hkk₀ : k ≤ k₀)
    (hN : Real.pi ^ 2 / ((s - r / 2) * k ^ 2) ≤ (N : ℝ))
    (hM : Real.pi ^ 2 / ((1 - s) * k ^ 2) ≤ (M : ℝ)) :
    |lam ^ (-s) - balakrishnanSincSum s k M N lam| ≤
      balakrishnanSincErrorConst s r lam₀ k₀ * Real.exp (-Real.pi ^ 2 / k) * lam ^ (-r / 2) := by
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  have hk₀_pos : 0 < k₀ := hk0.trans_le hkk₀
  have hα_neg : 0 < 1 - s := by linarith
  have hα_pos : 0 < s - r / 2 := by linarith
  let C₀ : ℝ := max 1 (lam₀ ^ (r / 2 - 1))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg : HasBiExpStripDecay (balakrishnanStripIntegrand s r lam) (Real.pi / 2)
      (1 - s) (s - r / 2) C₀ :=
    hasBiExpStripDecay_balakrishnanStripIntegrand hs1 hr0 hrs hlam₀ hlam
  have hd : 0 < Real.pi / 2 := by positivity
  have h_lb := abs_integral_re_sub_sincQuadTrunc_le hg hd hα_neg hα_pos hC₀.le hk0 M N
  have h_int_eq : ∫ y : ℝ, (balakrishnanStripIntegrand s r lam y).re =
      (∫ y : ℝ, Real.exp ((1 - s) * y) / (Real.exp y + lam)) * lam ^ (r / 2) := by
    simp_rw [re_balakrishnanStripIntegrand_ofReal, MeasureTheory.integral_mul_const]
  have h_sum_eq : sincQuadTrunc (fun y ↦ (balakrishnanStripIntegrand s r lam y).re) k M N =
      sincQuadTrunc (fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) k M N *
        lam ^ (r / 2) := by
    simp_rw [re_balakrishnanStripIntegrand_ofReal, mul_comm _ (lam ^ (r / 2)), sincQuadTrunc_smul]
  rw [h_int_eq, h_sum_eq, ← sub_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hlam_pos _)] at h_lb
  have h_exp_tail : ∀ {α : ℝ} (K : ℕ), 0 < α → Real.pi ^ 2 / (α * k ^ 2) ≤ (K : ℝ) →
      Real.exp (-α * (K : ℝ) * k) ≤ Real.exp (-Real.pi ^ 2 / k) := fun {α} K hα hK ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hK (mul_nonneg hα.le hk0.le)
    rw [show α * k * (Real.pi ^ 2 / (α * k ^ 2)) = Real.pi ^ 2 / k by
      field_simp [hα.ne', hk0.ne']] at hmul
    rw [show -α * (K : ℝ) * k = -(α * k * (K : ℝ)) by ring,
      show -Real.pi ^ 2 / k = -(Real.pi ^ 2 / k) by ring]; linarith
  have hden0 : 0 < 1 - Real.exp (-Real.pi ^ 2 / k₀) := by
    rw [sub_pos, Real.exp_lt_one_iff, show -Real.pi ^ 2 / k₀ = -(Real.pi ^ 2 / k₀) by ring]
    exact neg_lt_zero.mpr (by positivity)
  have h_term1 := (mul_le_mul (exp_div_two_sinh_pi_half_le hk0 hkk₀)
    (hg.stripBoundaryL1_le hd.le hα_neg hα_pos) (stripBoundaryL1_nonneg _ _)
    (div_nonneg (Real.exp_pos _).le hden0.le)).trans_eq
    (show (Real.exp (-Real.pi ^ 2 / k) / (1 - Real.exp (-Real.pi ^ 2 / k₀))) *
        (2 * C₀ * ((1 - s)⁻¹ + (s - r / 2)⁻¹)) =
      (2 * C₀ * ((1 - s)⁻¹ + (s - r / 2)⁻¹) / (1 - Real.exp (-Real.pi ^ 2 / k₀))) *
        Real.exp (-Real.pi ^ 2 / k) by ring)
  have h_term2 := mul_le_mul_of_nonneg_left (h_exp_tail N hα_pos hN) (div_nonneg hC₀.le hα_pos.le)
  have h_term3 := mul_le_mul_of_nonneg_left (h_exp_tail M hα_neg hM) (div_nonneg hC₀.le hα_neg.le)
  have h_comb : |(∫ y : ℝ, Real.exp ((1 - s) * y) / (Real.exp y + lam)) -
      sincQuadTrunc (fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) k M N| *
      lam ^ (r / 2) ≤
      C₀ * (2 * ((1 - s)⁻¹ + (s - r / 2)⁻¹) / (1 - Real.exp (-Real.pi ^ 2 / k₀)) +
        (s - r / 2)⁻¹ + (1 - s)⁻¹) * Real.exp (-Real.pi ^ 2 / k) :=
    (h_lb.trans (add_le_add (add_le_add h_term1 h_term2) h_term3)).trans_eq
      (by rw [div_eq_mul_inv, div_eq_mul_inv (a := C₀)]; ring)
  have h_target_eq : |lam ^ (-s) - balakrishnanSincSum s k M N lam| =
      (Real.sin (Real.pi * s) / Real.pi) *
        |(∫ y : ℝ, Real.exp ((1 - s) * y) / (Real.exp y + lam)) -
          sincQuadTrunc (fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) k M N| := by
    rw [← integral_balakrishnanLogKernel hs0 hs1 hlam_pos, balakrishnanSincSum_def, ← mul_sub,
      abs_mul, abs_of_pos (sin_pi_div_pi_pos hs0 hs1)]
  have h_rpow_cancel : lam ^ (r / 2) * lam ^ (-r / 2) = 1 := by
    rw [← Real.rpow_add hlam_pos, show r / 2 + -r / 2 = 0 by ring, Real.rpow_zero]
  rw [h_target_eq, balakrishnanSincErrorConst_def]
  have h_mul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h_comb (Real.rpow_nonneg hlam_pos.le (-r / 2)))
    (sin_pi_div_pi_pos hs0 hs1).le
  refine (le_of_eq ?_).trans (h_mul.trans_eq (by dsimp [C₀]; ring))
  linear_combination (Real.sin (Real.pi * s) / Real.pi) *
    |(∫ y : ℝ, Real.exp ((1 - s) * y) / (Real.exp y + lam)) -
      sincQuadTrunc (fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)) k M N| *
    (-h_rpow_cancel)

/-- **Balanced exponential error bound for Balakrishnan–sinc quadrature** (existential constant
form): for $0 < s < 1$, $0 \le r < 2 s$, $0 < \lambda_0$, and $0 < k_0$, there exists $C > 0$
depending only on $(s, r, \lambda_0, k_0)$ such that for all $\lambda \ge \lambda_0$,
$0 < k \le k_0$, and $M, N \in \mathbb{N}$ satisfying $N \ge \pi^2 / ((s - r / 2) k^2)$ and
$M \ge \pi^2 / ((1 - s) k^2)$,
$|\lambda^{-s} - \mathcal{Q}_k^{-s}(\lambda)| \le C e^{-\pi^2 / k} \lambda^{-r / 2}$. -/
theorem exists_balakrishnanSincSum_error_le {s r lam₀ k₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : 0 ≤ r) (hrs : r < 2 * s)
    (hlam₀ : 0 < lam₀) (hk₀ : 0 < k₀) :
    ∃ C > 0, ∀ ⦃lam k : ℝ⦄ ⦃M N : ℕ⦄,
      lam₀ ≤ lam → 0 < k → k ≤ k₀ →
      Real.pi ^ 2 / ((s - r / 2) * k ^ 2) ≤ (N : ℝ) →
      Real.pi ^ 2 / ((1 - s) * k ^ 2) ≤ (M : ℝ) →
      |lam ^ (-s) - balakrishnanSincSum s k M N lam| ≤
        C * Real.exp (-Real.pi ^ 2 / k) * lam ^ (-r / 2) :=
  ⟨balakrishnanSincErrorConst s r lam₀ k₀,
    balakrishnanSincErrorConst_pos lam₀ hs0 hs1 hrs hk₀,
    fun {_ _ _ _} hlam hk0 hkk₀ hN hM ↦
      abs_rpow_neg_sub_balakrishnanSincSum_le_explicit hs0 hs1 hr0 hrs hlam₀ hlam hk0 hkk₀ hN hM⟩

/-- **Exact-constant uniform stability bound for Balakrishnan–sinc quadrature**: for $0 < s < 1$,
$0 \le k \le k_0$, $0 < \lambda$, and all $M, N \in \mathbb{N}$,
$\mathcal{Q}_k^{-s}(\lambda) \le e^{k_0} \lambda^{-s}$. -/
theorem balakrishnanSincSum_le_exp_mul_rpow_neg {s k₀ k lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hk0 : 0 ≤ k) (hkk₀ : k ≤ k₀) (M N : ℕ) (hlam : 0 < lam) :
    balakrishnanSincSum s k M N lam ≤ Real.exp k₀ * lam ^ (-s) := by
  rcases eq_or_lt_of_le hk0 with rfl | hk_pos
  · rw [balakrishnanSincSum_zero_step]; positivity
  have hint_full := integrable_balakrishnanLogKernel hs0 hs1 hlam
  let F : ℝ → ℝ := fun y ↦ Real.exp ((1 - s) * y) / (Real.exp y + lam)
  have hF_nn : ∀ y : ℝ, 0 ≤ F y := fun _ ↦
    div_nonneg (Real.exp_pos _).le (add_pos (Real.exp_pos _) hlam).le
  have h_panel : ∀ l : ℤ, k * F (l * k) ≤
      Real.exp k₀ * ∫ y in Ioc ((l : ℝ) * k) (((l : ℝ) + 1) * k), F y := fun l ↦ by
    have h_pt : ∀ y ∈ Icc ((l : ℝ) * k) (((l : ℝ) + 1) * k),
        F (l * k) ≤ Real.exp k₀ * F y := fun y hy ↦ by
      dsimp [F]
      have hnum : Real.exp ((1 - s) * ((l : ℝ) * k)) ≤ Real.exp ((1 - s) * y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.1 (by linarith))
      have hden_pos : 0 < Real.exp ((l : ℝ) * k) + lam := add_pos (Real.exp_pos _) hlam
      have hden_pos2 : 0 < Real.exp y + lam := add_pos (Real.exp_pos _) hlam
      have hden : Real.exp y + lam ≤ Real.exp k₀ * (Real.exp ((l : ℝ) * k) + lam) := by
        have hy_le : Real.exp y ≤ Real.exp k₀ * Real.exp ((l : ℝ) * k) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hy.2])
        nlinarith [Real.one_le_exp (hk0.trans hkk₀)]
      rw [← mul_div_assoc, le_div_iff₀ hden_pos2, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      exact (mul_le_mul hnum hden hden_pos2.le (Real.exp_pos _).le).trans_eq (by ring)
    have h_ivl := intervalIntegral.integral_mono_on (by linarith : (l : ℝ) * k ≤ ((l : ℝ) + 1) * k)
      intervalIntegrable_const (hint_full.const_mul (Real.exp k₀)).intervalIntegrable h_pt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((l : ℝ) + 1) * k - (l : ℝ) * k = k by ring,
      intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_const_mul] at h_ivl
    exact h_ivl
  have hdisj : (Finset.Icc (-(M : ℤ)) (N : ℤ) : Set ℤ).PairwiseDisjoint
      (fun l : ℤ ↦ Ioc ((l : ℝ) * k) (((l : ℝ) + 1) * k)) := fun l₁ _ l₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_iff]; rintro y ⟨hy₁, hy₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((l₁ : ℝ) + 1) ≤ (l₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [mul_le_mul_of_nonneg_right hle hk_pos.le, hy₁.2, hy₂.1]
    · have hle : ((l₂ : ℝ) + 1) ≤ (l₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [mul_le_mul_of_nonneg_right hle hk_pos.le, hy₂.2, hy₁.1]
  have hsum_le : sincQuadTrunc F k M N ≤ Real.exp k₀ * ∫ y : ℝ, F y := by
    rw [sincQuadTrunc_def, Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ ↦ h_panel l).trans ?_
    rw [← Finset.mul_sum, ← MeasureTheory.integral_biUnion_finset (Finset.Icc (-(M : ℤ)) (N : ℤ))
      (fun _ _ ↦ measurableSet_Ioc) hdisj (fun _ _ ↦ hint_full.integrableOn)]
    exact mul_le_mul_of_nonneg_left
      (MeasureTheory.setIntegral_le_integral hint_full (Eventually.of_forall hF_nn))
      (Real.exp_pos _).le
  rw [balakrishnanSincSum_def, ← integral_balakrishnanLogKernel hs0 hs1 hlam]
  exact (mul_le_mul_of_nonneg_left hsum_le (sin_pi_div_pi_pos hs0 hs1).le).trans_eq (by ring)

/-- **Uniform stability bound for Balakrishnan–sinc quadrature**: for $0 < s < 1$ and
$k_0 \in \mathbb{R}$, there exists $C_{\mathrm{stab}} > 0$ independent of $\lambda, k, M, N$ such
that for all $0 < k \le k_0$, $0 < \lambda$, and $M, N \in \mathbb{N}$,
$0 \le \mathcal{Q}_k^{-s}(\lambda) \le C_{\mathrm{stab}} \lambda^{-s}$. -/
theorem exists_balakrishnanSincSum_stability_le {s : ℝ} (k₀ : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C_stab > 0, ∀ ⦃k lam : ℝ⦄ (M N : ℕ),
      0 < k → k ≤ k₀ → 0 < lam →
      0 ≤ balakrishnanSincSum s k M N lam ∧
        balakrishnanSincSum s k M N lam ≤ C_stab * lam ^ (-s) :=
  ⟨Real.exp k₀, Real.exp_pos k₀, fun {_ _} M N hk0 hkk₀ hlam ↦
    ⟨balakrishnanSincSum_nonneg hs0 hs1 hk0.le M N hlam,
      balakrishnanSincSum_le_exp_mul_rpow_neg hs0 hs1 hk0.le hkk₀ M N hlam⟩⟩

/-- **Eigenvalue-perturbation relative Lipschitz bound** for `balakrishnanSincSum`: for $0 < s < 1$,
$0 \le k$, $M, N \in \mathbb{N}$, and $0 < \lambda_1 \le \lambda_2$,
$0 \le \mathcal{Q}_k^{-s}(\lambda_1) - \mathcal{Q}_k^{-s}(\lambda_2) \le
\frac{\lambda_2 - \lambda_1}{\lambda_2} \mathcal{Q}_k^{-s}(\lambda_1)$. -/
theorem balakrishnanSincSum_sub_bounds {s k lam₁ lam₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hk : 0 ≤ k) (M N : ℕ) (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    0 ≤ balakrishnanSincSum s k M N lam₁ - balakrishnanSincSum s k M N lam₂ ∧
      balakrishnanSincSum s k M N lam₁ - balakrishnanSincSum s k M N lam₂ ≤
        ((lam₂ - lam₁) / lam₂) * balakrishnanSincSum s k M N lam₁ := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hle
  refine ⟨sub_nonneg.mpr (balakrishnanSincSum_antitoneOn hs0 hs1 hk M N hlam₁ hlam₂ hle), ?_⟩
  let F₁ : ℤ → ℝ := fun l ↦ Real.exp ((1 - s) * ((l : ℝ) * k)) / (Real.exp ((l : ℝ) * k) + lam₁)
  let F₂ : ℤ → ℝ := fun l ↦ Real.exp ((1 - s) * ((l : ℝ) * k)) / (Real.exp ((l : ℝ) * k) + lam₂)
  change (Real.sin (Real.pi * s) / Real.pi) * (k * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), F₁ l) -
      (Real.sin (Real.pi * s) / Real.pi) * (k * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), F₂ l) ≤
    ((lam₂ - lam₁) / lam₂) *
      ((Real.sin (Real.pi * s) / Real.pi) * (k * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), F₁ l))
  have h_sum_le : ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), (F₁ l - F₂ l) ≤
      ((lam₂ - lam₁) / lam₂) * ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), F₁ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    dsimp [F₁, F₂]
    set a : ℝ := Real.exp ((l : ℝ) * k)
    set num : ℝ := Real.exp ((1 - s) * ((l : ℝ) * k))
    have ha : 0 < a := Real.exp_pos _
    have hd1 : 0 < a + lam₁ := add_pos ha hlam₁
    have hd2 : 0 < a + lam₂ := add_pos ha hlam₂
    rw [show num / (a + lam₁) - num / (a + lam₂) =
      ((lam₂ - lam₁) / (a + lam₂)) * (num / (a + lam₁)) by field_simp [hd1.ne', hd2.ne']; ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hlam₂ (by linarith))
      (div_nonneg (Real.exp_pos _).le hd1.le)
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sum_le hk)
    (sin_pi_div_pi_pos hs0 hs1).le).trans_eq (by ring)

/-! ### Unbounded-step divergence and nontrivial witnesses -/

/-- Lower bound from the $l = 0$ node: for $0 < s < 1$, $0 \le k$, $0 < \lambda$, and all
$M, N \in \mathbb{N}$,
$\mathcal{Q}_k^{-s}(\lambda) \ge \frac{\sin(\pi s)}{\pi (1 + \lambda)} k$. -/
theorem zero_term_le_balakrishnanSincSum {s k lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hk : 0 ≤ k) (M N : ℕ) (hlam : 0 < lam) :
    (Real.sin (Real.pi * s) / Real.pi) * k / (1 + lam) ≤ balakrishnanSincSum s k M N lam := by
  rw [balakrishnanSincSum_def, sincQuadTrunc_def]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (N : ℤ) := by simp
  have h_sum_ge : 1 / (1 + lam) ≤
      ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        Real.exp ((1 - s) * ((l : ℝ) * k)) / (Real.exp ((l : ℝ) * k) + lam) := by
    simpa using Finset.single_le_sum
      (f := fun l : ℤ ↦ Real.exp ((1 - s) * ((l : ℝ) * k)) / (Real.exp ((l : ℝ) * k) + lam))
      (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (add_pos (Real.exp_pos _) hlam).le) h0_mem
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h_sum_ge hk) (sin_pi_div_pi_pos hs0 hs1).le)

/-- **Unbounded-step divergence**: if $k \to +\infty$ without an upper step bound $k \le k_0$,
`balakrishnanSincSum s k (M k) (N k) lam` diverges to $+\infty$ for every choice of truncation
schedules $M, N : \mathbb{R} \to \mathbb{N}$, proving sharpness of the $k \le k_0$ hypothesis in
uniform stability. -/
theorem tendsto_balakrishnanSincSum_atTop {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (M N : ℝ → ℕ) :
    Tendsto (fun k : ℝ ↦ balakrishnanSincSum s k (M k) (N k) lam) atTop atTop := by
  have hc_pos : 0 < (Real.sin (Real.pi * s) / Real.pi) / (1 + lam) :=
    div_pos (sin_pi_div_pi_pos hs0 hs1) (by linarith)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc_pos)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
  exact (le_of_eq (by dsimp; ring)).trans
    (zero_term_le_balakrishnanSincSum hs0 hs1 hk (M k) (N k) hlam)

/-- Positive `[Nontrivial]` witness: $z \mapsto (\cosh z)^{-1}$ belongs to `HasBiExpStripDecay` on
`closedStrip (π / 4)` with symmetric decay exponents $\alpha_- = \alpha_+ = 1$ and constant
$2 \sqrt{2}$. -/
theorem hasBiExpStripDecay_inv_cosh :
    HasBiExpStripDecay (fun z : ℂ ↦ (Complex.cosh z)⁻¹) (Real.pi / 4) 1 1 (2 * Real.sqrt 2) := by
  have hbound : ∀ z ∈ closedStrip (Real.pi / 4),
      Real.exp |z.re| / (2 * Real.sqrt 2) ≤ ‖Complex.cosh z‖ := fun z hz ↦ by
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos z.im := by
      rw [← Real.cos_pi_div_four, ← Real.cos_abs z.im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        (mem_closedStrip_iff.mp hz)
    have hre_cosh : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
      rw [Complex.cosh, Real.cosh_eq]
      simp only [div_ofNat_re, add_re, exp_re, neg_re, neg_im, Real.cos_neg]; ring
    have hcosh_ge : Real.exp |z.re| / 2 ≤ Real.cosh z.re := by
      rw [Real.cosh_eq]
      rcases le_total 0 z.re with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-z.re)]
      · rw [abs_of_nonpos hx]; linarith [Real.exp_pos z.re]
    calc
      Real.exp |z.re| / (2 * Real.sqrt 2) = (Real.exp |z.re| / 2) * (Real.sqrt 2 / 2) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero two_ne_zero hne) (by norm_num)]
        linear_combination -Real.exp |z.re| * 2 * hsq2
      _ ≤ Real.cosh z.re * Real.cos z.im :=
        mul_le_mul hcosh_ge hcos_ge (by positivity) (Real.cosh_pos _).le
      _ = (Complex.cosh z).re := hre_cosh.symm
      _ ≤ ‖Complex.cosh z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hne : ∀ z ∈ closedStrip (Real.pi / 4), Complex.cosh z ≠ 0 := fun z hz h0 ↦ by
    have h := hbound z hz; rw [h0, norm_zero] at h
    linarith [show 0 < Real.exp |z.re| / (2 * Real.sqrt 2) by positivity]
  refine ⟨DifferentiableOn.inv (Differentiable.differentiableOn Complex.differentiable_cosh)
      fun z hz ↦ hne z (openStrip_subset_closedStrip _ hz),
    ContinuousOn.inv₀ (Continuous.continuousOn Complex.continuous_cosh) hne, ?_, ?_⟩
  · intro z hz hz_re; rw [norm_inv]
    refine (inv_anti₀ (by positivity) (hbound z hz)).trans_eq ?_
    rw [inv_div, abs_of_nonpos hz_re, div_eq_mul_inv, ← Real.exp_neg, neg_neg, one_mul]
  · intro z hz hz_re; rw [norm_inv]
    refine (inv_anti₀ (by positivity) (hbound z hz)).trans_eq ?_
    rw [inv_div, abs_of_nonneg hz_re, div_eq_mul_inv, ← Real.exp_neg, neg_one_mul]

/-- Negative `[Nontrivial]` witness: the constant function $z \mapsto 1$ fails `HasBiExpStripDecay`
for all $d \ge 0$, $\alpha_+ > 0$, and $C \in \mathbb{R}$. -/
theorem not_hasBiExpStripDecay_const_one {d α_neg α_pos C : ℝ}
    (hd : 0 ≤ d) (hα_pos : 0 < α_pos) :
    ¬ HasBiExpStripDecay (fun _ : ℂ ↦ (1 : ℂ)) d α_neg α_pos C := fun hg ↦ by
  have hlim : Tendsto (fun x : ℝ ↦ C * Real.exp (-α_pos * x)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hα_pos))).congr fun x ↦ by simp).const_mul C
  have hle : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ C * Real.exp (-α_pos * x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa using hg.2.2.2 (x : ℂ) (by simpa using hd) (by simpa using hx)
  linarith [ge_of_tendsto hlim hle]

/-- Combined `[Nontrivial]` non-vacuity and non-tautology witness for `HasBiExpStripDecay` on
`closedStrip (π / 4)`. -/
theorem exists_and_exists_not_hasBiExpStripDecay :
    (∃ g : ℂ → ℂ, HasBiExpStripDecay g (Real.pi / 4) 1 1 (2 * Real.sqrt 2)) ∧
      ∃ g : ℂ → ℂ, ¬ HasBiExpStripDecay g (Real.pi / 4) 1 1 (2 * Real.sqrt 2) :=
  ⟨⟨fun z ↦ (Complex.cosh z)⁻¹, hasBiExpStripDecay_inv_cosh⟩,
    ⟨fun _ ↦ 1, not_hasBiExpStripDecay_const_one (by positivity) zero_lt_one⟩⟩

end Quadrature

end
