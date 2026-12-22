module

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Split Mellin Continuations for Shintani Ray and Cone Zeta Functions

This module constructs the split Mellin continuations `Shintani.rayMellin` and
`Shintani.coneMellin` of the 1D ray zeta and 2D Shintani cone zeta series and establishes their
holomorphy on the punctured right half-plane (`{Re(s) > 0} \ {1/2}` for `Shintani.rayMellin`
when $r \in (0, 1]$, and `{Re(s) > 0} \ {1/2, 1}` for `Shintani.coneMellin` when $r_1 \in [0, 1]$,
$r_2 \in (0, 1]$, and $\varepsilon > 1$):

1. **Bernoulli generating kernels and Taylor remainder bounds**: `Shintani.rayKernel`
   ($g(r, -u)$), first-order remainder `Shintani.rayRem` ($O(u^2)$ on $[0, 1]$),
   convex-combination weight `Shintani.coneWeight` ($a(v) = \varepsilon v + \varepsilon^{-1}
   (1 - v)$), 2D kernel `Shintani.coneKernel` ($g(r_1, -u) g(r_2, -a(v) u) / a(v)$), Taylor
   coefficients `Shintani.conePoly0`, `Shintani.conePoly1`, `Shintani.conePoly2`, and uniform
   cubic remainder `Shintani.coneRem` ($O(u^3)$ on $[0, \varepsilon^{-1}]$).
2. **Split Mellin definitions and holomorphy**: `Shintani.rayMellin` (splitting $u$ at $1$,
   holomorphic on $\{\mathrm{Re}(s) > 0\} \setminus \{1/2\}$ via
   `Shintani.differentiableOn_rayMellin`) and `Shintani.coneMellin` (splitting $u$ at
   $\delta = \varepsilon^{-1}$, holomorphic on $\{\mathrm{Re}(s) > 0\} \setminus \{1/2, 1\}$ via
   `Shintani.differentiableOn_coneMellin`).

## Main declarations

- `Shintani.rayKernel`, `Shintani.rayRem`, `Shintani.coneWeight`, `Shintani.coneKernel`,
  `Shintani.conePoly0`, `Shintani.conePoly1`, `Shintani.conePoly2`, `Shintani.coneRem`
- `Shintani.norm_rayRem_le`, `Shintani.norm_coneRem_le`,
  `Shintani.norm_coneKernel_le_of_inv_le_of_nonneg`, `Shintani.norm_coneKernel_le_of_inv_le`
- `Shintani.rayMellin`, `Shintani.coneMellin`
- `Shintani.differentiableOn_rayMellin`, `Shintani.differentiableOn_coneMellin`

## References

* Elizabeth Athaide, Emma Cardwell, Christina Thompson, *Class Number Formulas for Certain
  Biquadratic Fields*, arXiv:2309.04066 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Shintani

open Complex MeasureTheory Topology

/-! ### 1. Kernel Definitions and Uniform Remainder Bounds -/

section Kernels

/-- Exponential generating kernel evaluated on the negative real ray:
$g(r, -u) = \frac{u e^{-r u}}{1 - e^{-u}}$ for $u \ne 0$ and $1$ at $u = 0$. -/
@[expose] noncomputable def rayKernel (r u : ℝ) : ℂ :=
  Bernoulli.bernoulliGenKernel (r : ℂ) (-u : ℂ)

/-- Definitional formula for `Shintani.rayKernel`. -/
theorem rayKernel_def (r u : ℝ) :
    rayKernel r u = Bernoulli.bernoulliGenKernel (r : ℂ) (-u : ℂ) := rfl

@[simp, grind =]
theorem rayKernel_zero (r : ℝ) : rayKernel r 0 = 1 := by
  simp [rayKernel]

/-- First-order subtracted remainder $g(r, -u) - (1 - B_1(r) u)$ for the ray Mellin kernel. -/
@[expose] noncomputable def rayRem (r u : ℝ) : ℂ :=
  rayKernel r u - (1 - (bernoulliFun 1 r : ℂ) * (u : ℂ))

/-- Definitional formula for `Shintani.rayRem`. -/
theorem rayRem_def (r u : ℝ) :
    rayRem r u = rayKernel r u - (1 - (bernoulliFun 1 r : ℂ) * (u : ℂ)) := rfl

@[simp, grind =]
theorem rayRem_zero (r : ℝ) : rayRem r 0 = 0 := by
  simp [rayRem]

/-- Convex-combination weight $a(v) = \varepsilon v + \varepsilon^{-1} (1 - v)$ on $[0, 1]$. -/
@[expose] noncomputable def coneWeight (ε v : ℝ) : ℝ :=
  ε * v + ε⁻¹ * (1 - v)

/-- Definitional formula for `Shintani.coneWeight`. -/
theorem coneWeight_def (ε v : ℝ) : coneWeight ε v = ε * v + ε⁻¹ * (1 - v) := rfl

@[simp, grind =]
theorem coneWeight_zero (ε : ℝ) : coneWeight ε 0 = ε⁻¹ := by
  simp [coneWeight]

@[simp, grind =]
theorem coneWeight_one (ε : ℝ) : coneWeight ε 1 = ε := by
  simp [coneWeight]

/-- Two-dimensional Bernoulli generating kernel
$K(v, u) = \frac{g(r_1, -u)\,g(r_2, -a(v) u)}{a(v)}$ for the Shintani cone. -/
@[expose] noncomputable def coneKernel (r₁ r₂ ε v u : ℝ) : ℂ :=
  Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-u : ℂ) *
    Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ) /
    (coneWeight ε v : ℂ)

/-- Definitional formula for `Shintani.coneKernel`. -/
theorem coneKernel_def (r₁ r₂ ε v u : ℝ) :
    coneKernel r₁ r₂ ε v u =
      Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-u : ℂ) *
        Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ) /
        (coneWeight ε v : ℂ) := rfl

/-- Degree-$0$ Taylor coefficient $P_0(v) = a(v)^{-1}$ of `Shintani.coneKernel`. -/
@[expose] noncomputable def conePoly0 (ε v : ℝ) : ℂ :=
  ((coneWeight ε v : ℝ) : ℂ)⁻¹

/-- Definitional formula for `Shintani.conePoly0`. -/
theorem conePoly0_def (ε v : ℝ) : conePoly0 ε v = ((coneWeight ε v : ℝ) : ℂ)⁻¹ := rfl

/-- Degree-$1$ Taylor coefficient $P_1(v) = -B_1(r_1)/a(v) - B_1(r_2)$ of
`Shintani.coneKernel`. -/
@[expose] noncomputable def conePoly1 (r₁ r₂ ε v : ℝ) : ℂ :=
  -((bernoulliFun 1 r₁ : ℂ) / (coneWeight ε v : ℂ)) - (bernoulliFun 1 r₂ : ℂ)

/-- Definitional formula for `Shintani.conePoly1`. -/
theorem conePoly1_def (r₁ r₂ ε v : ℝ) :
    conePoly1 r₁ r₂ ε v = -((bernoulliFun 1 r₁ : ℂ) / (coneWeight ε v : ℂ)) -
      (bernoulliFun 1 r₂ : ℂ) := rfl

/-- Degree-$2$ Taylor coefficient
$P_2(v) = \frac{B_2(r_1)}{2 a(v)} + B_1(r_1) B_1(r_2) + \frac{B_2(r_2)}{2} a(v)$
of `Shintani.coneKernel`. -/
@[expose] noncomputable def conePoly2 (r₁ r₂ ε v : ℝ) : ℂ :=
  (bernoulliFun 2 r₁ : ℂ) / (2 * (coneWeight ε v : ℂ)) +
    (bernoulliFun 1 r₁ : ℂ) * (bernoulliFun 1 r₂ : ℂ) +
    (bernoulliFun 2 r₂ : ℂ) / 2 * (coneWeight ε v : ℂ)

/-- Definitional formula for `Shintani.conePoly2`. -/
theorem conePoly2_def (r₁ r₂ ε v : ℝ) :
    conePoly2 r₁ r₂ ε v =
      (bernoulliFun 2 r₁ : ℂ) / (2 * (coneWeight ε v : ℂ)) +
        (bernoulliFun 1 r₁ : ℂ) * (bernoulliFun 1 r₂ : ℂ) +
        (bernoulliFun 2 r₂ : ℂ) / 2 * (coneWeight ε v : ℂ) := rfl

/-- Cubic-order subtracted remainder $K(v, u) - (P_0(v) + P_1(v) u + P_2(v) u^2)$ on
$(0, \varepsilon^{-1}]$. -/
@[expose] noncomputable def coneRem (r₁ r₂ ε v u : ℝ) : ℂ :=
  coneKernel r₁ r₂ ε v u -
    (conePoly0 ε v + conePoly1 r₁ r₂ ε v * (u : ℂ) + conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2)

/-- Definitional formula for `Shintani.coneRem`. -/
theorem coneRem_def (r₁ r₂ ε v u : ℝ) :
    coneRem r₁ r₂ ε v u =
      coneKernel r₁ r₂ ε v u -
        (conePoly0 ε v + conePoly1 r₁ r₂ ε v * (u : ℂ) + conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2) := rfl

/-- Split Mellin continuation of `Shintani.rayZeta r`. -/
@[expose] noncomputable def rayMellin (r : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma (2 * s))⁻¹ *
    (1 / (2 * s - 1) - (bernoulliFun 1 r : ℂ) / (2 * s) +
      (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * s - 2) * rayRem r u) +
      (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * s - 2) * rayKernel r u))

/-- Definitional formula for `Shintani.rayMellin`. -/
theorem rayMellin_def (r : ℝ) (s : ℂ) :
    rayMellin r s =
      (Complex.Gamma (2 * s))⁻¹ *
        (1 / (2 * s - 1) - (bernoulliFun 1 r : ℂ) / (2 * s) +
          (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * s - 2) * rayRem r u) +
          (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * s - 2) * rayKernel r u)) := rfl

/-- Split Mellin continuation of `Shintani.coneZeta r₁ r₂ ε` splitting $u$ at
$\delta = \varepsilon^{-1}$. -/
@[expose] noncomputable def coneMellin (r₁ r₂ ε : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma s ^ 2)⁻¹ *
    ((((ε⁻¹ : ℝ) : ℂ) ^ (2 * s - 2) / (2 * s - 2)) *
        (∫ v in Set.Ioo (0 : ℝ) 1,
          (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * conePoly0 ε v) +
      (((ε⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) / (2 * s - 1)) *
        (∫ v in Set.Ioo (0 : ℝ) 1,
          (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * conePoly1 r₁ r₂ ε v) +
      (((ε⁻¹ : ℝ) : ℂ) ^ (2 * s) / (2 * s)) *
        (∫ v in Set.Ioo (0 : ℝ) 1,
          (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * conePoly2 r₁ r₂ ε v) +
      (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹,
        (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3) *
          coneRem r₁ r₂ ε p.1 p.2) +
      (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹,
        (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3) *
          coneKernel r₁ r₂ ε p.1 p.2))

/-- Definitional formula for `Shintani.coneMellin`. -/
theorem coneMellin_def (r₁ r₂ ε : ℝ) (s : ℂ) :
    coneMellin r₁ r₂ ε s =
      (Complex.Gamma s ^ 2)⁻¹ *
        ((((ε⁻¹ : ℝ) : ℂ) ^ (2 * s - 2) / (2 * s - 2)) *
            (∫ v in Set.Ioo (0 : ℝ) 1,
              (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * conePoly0 ε v) +
          (((ε⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) / (2 * s - 1)) *
            (∫ v in Set.Ioo (0 : ℝ) 1,
              (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * conePoly1 r₁ r₂ ε v) +
          (((ε⁻¹ : ℝ) : ℂ) ^ (2 * s) / (2 * s)) *
            (∫ v in Set.Ioo (0 : ℝ) 1,
              (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * conePoly2 r₁ r₂ ε v) +
          (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹,
            (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3) *
              coneRem r₁ r₂ ε p.1 p.2) +
          (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹,
            (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3) *
              coneKernel r₁ r₂ ε p.1 p.2)) := rfl

private lemma geom_bernoulli_tail_le (N : ℕ) (hN : 2 ≤ N) :
    (∑' m : ℕ, (4 : ℝ) / (2 * Real.pi) ^ (m + N)) ≤ 1 := by
  have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hgeom : (∑' m : ℕ, (4 : ℝ) / (2 * Real.pi) ^ (m + N)) =
      (4 / (2 * Real.pi) ^ N) * (1 - (2 * Real.pi)⁻¹)⁻¹ := by
    have hfun : (fun m : ℕ ↦ (4 : ℝ) / (2 * Real.pi) ^ (m + N)) =
        fun m : ℕ ↦ (4 / (2 * Real.pi) ^ N) * ((2 * Real.pi)⁻¹) ^ m := by
      ext m; rw [add_comm m N, pow_add, inv_pow]; ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ (by linarith))]
  rw [hgeom]
  have hpow : (36 : ℝ) ≤ (2 * Real.pi) ^ N :=
    calc (36 : ℝ) = 6 ^ 2 := by norm_num
      _ ≤ (2 * Real.pi) ^ 2 := pow_le_pow_left₀ (by norm_num) hpi.le 2
      _ ≤ (2 * Real.pi) ^ N := pow_le_pow_right₀ (by linarith) hN
  have hinv_le : (1 - (2 * Real.pi)⁻¹)⁻¹ ≤ 6 / 5 := by
    have h1 : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hpi.le
    rw [show (6 / 5 : ℝ) = (5 / 6 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hfrac : (4 : ℝ) / (2 * Real.pi) ^ N ≤ 4 / 36 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
  have hnn : 0 ≤ (1 - (2 * Real.pi)⁻¹)⁻¹ := by
    have : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); positivity
  calc (4 / (2 * Real.pi) ^ N) * (1 - (2 * Real.pi)⁻¹)⁻¹
    _ ≤ (4 / 36) * (6 / 5) := mul_le_mul hfrac hinv_le hnn (by norm_num)
    _ ≤ 1 := by norm_num

private lemma bernoulliGenKernel_taylor_bound (N : ℕ) (hN : 2 ≤ N) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Bernoulli.bernoulliGenKernel (y : ℂ) z -
        ∑ k ∈ Finset.range N, (bernoulliFun k y : ℂ) / (k.factorial : ℂ) * z ^ k‖ ≤
      ‖z‖ ^ N := by
  have hz2pi : ‖z‖ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsum := (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (y : ℂ) hz2pi).congr_fun
    fun k ↦ by rw [← ofReal_bernoulliFun_eq_aeval, mul_div_right_comm]
  have hshift := (hasSum_nat_add_iff' N).mpr hsum
  have hmaj_sum : Summable (fun m : ℕ ↦ ‖z‖ ^ N * ((4 : ℝ) / (2 * Real.pi) ^ (m + N))) := by
    refine Summable.mul_left _ ?_
    have hfun : (fun m : ℕ ↦ (4 : ℝ) / (2 * Real.pi) ^ (m + N)) =
        fun m : ℕ ↦ (4 / (2 * Real.pi) ^ N) * ((2 * Real.pi)⁻¹) ^ m := by
      ext m; rw [add_comm m N, pow_add, inv_pow]; ring
    rw [hfun]
    exact (summable_geometric_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three]))).mul_left _
  have hbound : ∀ m : ℕ,
      ‖(bernoulliFun (m + N) y : ℂ) / ((m + N).factorial : ℂ) * z ^ (m + N)‖ ≤
        ‖z‖ ^ N * ((4 : ℝ) / (2 * Real.pi) ^ (m + N)) := fun m ↦ by
    have hcast : ‖(bernoulliFun (m + N) y : ℂ) / ((m + N).factorial : ℂ)‖ =
        |bernoulliFun (m + N) y / ((m + N).factorial : ℝ)| := by
      rw [show (bernoulliFun (m + N) y : ℂ) / ((m + N).factorial : ℂ) =
        ((bernoulliFun (m + N) y / ((m + N).factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    have hpow_z : ‖z ^ (m + N)‖ = ‖z‖ ^ m * ‖z‖ ^ N := by rw [norm_pow, pow_add]
    rw [norm_mul, hcast, hpow_z]
    have hm_le : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    have h4 := Bernoulli.abs_bernoulliFun_div_factorial_le_of_mem_Icc (m + N) hy
    calc |bernoulliFun (m + N) y / ((m + N).factorial : ℝ)| * (‖z‖ ^ m * ‖z‖ ^ N)
      _ ≤ (4 / (2 * Real.pi) ^ (m + N)) * (1 * ‖z‖ ^ N) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_right hm_le (pow_nonneg (norm_nonneg z) N))
            (by positivity) (by positivity)
      _ = ‖z‖ ^ N * (4 / (2 * Real.pi) ^ (m + N)) := by ring
  have hs_norm : Summable (fun m : ℕ ↦
      ‖(bernoulliFun (m + N) y : ℂ) / ((m + N).factorial : ℂ) * z ^ (m + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hmaj_sum
  rw [← hshift.tsum_eq]
  calc ‖∑' m : ℕ, (bernoulliFun (m + N) y : ℂ) / ((m + N).factorial : ℂ) * z ^ (m + N)‖
    _ ≤ ∑' m : ℕ, ‖(bernoulliFun (m + N) y : ℂ) / ((m + N).factorial : ℂ) * z ^ (m + N)‖ :=
        norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' m : ℕ, ‖z‖ ^ N * ((4 : ℝ) / (2 * Real.pi) ^ (m + N)) :=
        hs_norm.tsum_le_tsum hbound hmaj_sum
    _ = ‖z‖ ^ N * ∑' m : ℕ, (4 : ℝ) / (2 * Real.pi) ^ (m + N) := tsum_mul_left
    _ ≤ ‖z‖ ^ N * 1 := mul_le_mul_of_nonneg_left (geom_bernoulli_tail_le N hN)
        (pow_nonneg (norm_nonneg z) N)
    _ = ‖z‖ ^ N := mul_one _

private lemma norm_bernoulliGenKernel_le_three {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖Bernoulli.bernoulliGenKernel (y : ℂ) z‖ ≤ 3 := by
  have h2 := bernoulliGenKernel_taylor_bound 2 le_rfl hy hz
  have hsum : ∑ k ∈ Finset.range 2, (bernoulliFun k y : ℂ) / (k.factorial : ℂ) * z ^ k =
      1 + (bernoulliFun 1 y : ℂ) * z := by simp [Finset.sum_range_succ]
  rw [hsum] at h2
  have hb1 : ‖(bernoulliFun 1 y : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, bernoulliFun_one]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have htri : ‖1 + (bernoulliFun 1 y : ℂ) * z‖ ≤ 3 / 2 := by
    calc ‖1 + (bernoulliFun 1 y : ℂ) * z‖
      _ ≤ ‖(1 : ℂ)‖ + ‖(bernoulliFun 1 y : ℂ)‖ * ‖z‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 + (1 / 2) * 1 := by rw [norm_one]; gcongr
      _ = 3 / 2 := by norm_num
  have hsq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  calc ‖Bernoulli.bernoulliGenKernel (y : ℂ) z‖
    _ = ‖(Bernoulli.bernoulliGenKernel (y : ℂ) z - (1 + (bernoulliFun 1 y : ℂ) * z)) +
          (1 + (bernoulliFun 1 y : ℂ) * z)‖ := by ring_nf
    _ ≤ ‖Bernoulli.bernoulliGenKernel (y : ℂ) z - (1 + (bernoulliFun 1 y : ℂ) * z)‖ +
          ‖1 + (bernoulliFun 1 y : ℂ) * z‖ := norm_add_le _ _
    _ ≤ ‖z‖ ^ 2 + 3 / 2 := add_le_add h2 htri
    _ ≤ 3 := by linarith

/-- Explicit evaluation of `Shintani.rayKernel r u` for `0 < u`. -/
theorem rayKernel_eq_of_pos (r : ℝ) {u : ℝ} (hu : 0 < u) :
    rayKernel r u = (u : ℂ) * Complex.exp (-(r : ℂ) * u) / (1 - Complex.exp (-u : ℂ)) := by
  have hu0 : (-u : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu.ne')
  rw [rayKernel, Bernoulli.bernoulliGenKernel_of_ne_zero _ hu0]
  have hne : Complex.exp (-u : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      Ne, Complex.ofReal_inj]
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).ne
  have hne' : 1 - Complex.exp (-u : ℂ) ≠ 0 := fun h ↦ hne (by linear_combination -h)
  field_simp [hne, hne']; ring

/-- Quadratic remainder bound `‖Shintani.rayRem r u‖ ≤ u ^ 2` for `r ∈ [0, 1]` and
`u ∈ [0, 1]`. -/
theorem norm_rayRem_le {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : ‖rayRem r u‖ ≤ u ^ 2 := by
  have hz : ‖(-u : ℂ)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1
  have h2 := bernoulliGenKernel_taylor_bound 2 le_rfl hr hz
  have hsum : ∑ k ∈ Finset.range 2, (bernoulliFun k r : ℂ) / (k.factorial : ℂ) * (-u : ℂ) ^ k =
      1 - (bernoulliFun 1 r : ℂ) * (u : ℂ) := by simp [Finset.sum_range_succ]; ring
  rw [hsum, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0] at h2
  exact h2

/-- Exponential decay bound for `Shintani.rayKernel r u` when `1 ≤ u`. -/
theorem norm_rayKernel_le_of_one_le {r u : ℝ} (hu : 1 ≤ u) :
    ‖rayKernel r u‖ ≤ u * Real.exp (-r * u) / (1 - Real.exp (-1)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  rw [rayKernel_eq_of_pos r hu_pos, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu_pos, show -(r : ℂ) * (u : ℂ) = ((-r * u : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, show (1 : ℂ) - Complex.exp (-u : ℂ) = ((1 - Real.exp (-u) : ℝ) : ℂ)
      by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hden_le : 1 - Real.exp (-1) ≤ 1 - Real.exp (-u) := by gcongr
  rw [abs_of_pos (lt_of_lt_of_le hden_pos hden_le)]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Range enclosure `ε⁻¹ ≤ coneWeight ε v ≤ ε` for `1 < ε` and `v ∈ [0, 1]`. -/
theorem coneWeight_mem_Icc {ε : ℝ} (hε : 1 < ε) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ε⁻¹ ≤ coneWeight ε v ∧ coneWeight ε v ≤ ε := by
  have hε_inv : ε⁻¹ ≤ ε := (inv_lt_one_of_one_lt₀ hε).le.trans hε.le
  rw [coneWeight]; exact ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩

/-- Explicit evaluation of `Shintani.coneKernel r₁ r₂ ε v u` for `1 < ε`, `v ∈ [0, 1]`,
and `0 < u`. -/
theorem coneKernel_eq_of_pos {ε : ℝ} (hε : 1 < ε) (r₁ r₂ : ℝ) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    coneKernel r₁ r₂ ε v u =
      (u : ℂ) ^ 2 * Complex.exp (-(r₁ : ℂ) * u) / (1 - Complex.exp (-u : ℂ)) *
        (Complex.exp (-(r₂ : ℂ) * (coneWeight ε v * u : ℝ)) /
          (1 - Complex.exp (-(coneWeight ε v * u : ℝ) : ℂ))) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have ha_pos : 0 < coneWeight ε v := (inv_pos.mpr hε0).trans_le (coneWeight_mem_Icc hε hv).1
  have h1 := rayKernel_eq_of_pos r₁ hu
  have h2 := rayKernel_eq_of_pos r₂ (mul_pos ha_pos hu)
  have ha0 : (coneWeight ε v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  rw [coneKernel]
  change rayKernel r₁ u * rayKernel r₂ (coneWeight ε v * u) / (coneWeight ε v : ℂ) = _
  rw [h1, h2, Complex.ofReal_mul]; field_simp [ha0]

/-- Uniform cubic remainder bound `‖Shintani.coneRem r₁ r₂ ε v u‖ ≤ C(ε) * u ^ 3` on
`v ∈ [0, 1]`, `u ∈ [0, ε⁻¹]`. -/
theorem norm_coneRem_le {r₁ r₂ ε : ℝ} (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1) (hε : 1 < ε) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ ε⁻¹) :
    ‖coneRem r₁ r₂ ε v u‖ ≤ ε * (2 * ε ^ 3 + ε ^ 2 + ε + 3) * u ^ 3 := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have ha_bounds := coneWeight_mem_Icc hε hv
  have ha_pos : 0 < coneWeight ε v := (inv_pos.mpr hε0).trans_le ha_bounds.1
  have hu_le1 : u ≤ 1 := hu1.trans (inv_lt_one_of_one_lt₀ hε).le
  have hau_le1 : coneWeight ε v * u ≤ 1 :=
    (mul_le_mul ha_bounds.2 hu1 hu0 hε0.le).trans_eq (mul_inv_cancel₀ hε0.ne')
  have hz1 : ‖(-u : ℂ)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu_le1
  have hz2 : ‖(-(coneWeight ε v * u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_pos.le hu0)]
    exact hau_le1
  let Q₁ : ℂ := 1 - (bernoulliFun 1 r₁ : ℂ) * u + (bernoulliFun 2 r₁ : ℂ) / 2 * u ^ 2
  let Q₂ : ℂ := 1 - (bernoulliFun 1 r₂ : ℂ) * (coneWeight ε v * u : ℝ) +
    (bernoulliFun 2 r₂ : ℂ) / 2 * ((coneWeight ε v * u : ℝ) : ℂ) ^ 2
  let E₁ : ℂ := Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-u : ℂ) - Q₁
  let E₂ : ℂ := Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ) - Q₂
  have hE1 : ‖E₁‖ ≤ u ^ 3 := by
    have h3 := bernoulliGenKernel_taylor_bound 3 (by norm_num) hr₁ hz1
    have hsum : ∑ k ∈ Finset.range 3,
        (bernoulliFun k r₁ : ℂ) / (k.factorial : ℂ) * (-u : ℂ) ^ k = Q₁ := by
      simp [Q₁, Finset.sum_range_succ]; ring
    rw [hsum, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0] at h3; exact h3
  have hE2 : ‖E₂‖ ≤ (coneWeight ε v * u) ^ 3 := by
    have h3 := bernoulliGenKernel_taylor_bound 3 (by norm_num) hr₂ hz2
    have hsum : ∑ k ∈ Finset.range 3,
        (bernoulliFun k r₂ : ℂ) / (k.factorial : ℂ) * (-(coneWeight ε v * u : ℝ) : ℂ) ^ k = Q₂ := by
      simp [Q₂, Finset.sum_range_succ]; ring
    rw [hsum, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ha_pos.le hu0)] at h3; exact h3
  have hb1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖(bernoulliFun 1 r : ℂ)‖ ≤ 1 / 2 := fun r hr ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, bernoulliFun_one]
    exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hb2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖(bernoulliFun 2 r : ℂ)‖ ≤ 1 := fun r hr ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, bernoulliFun_two]
    exact abs_le.mpr ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  have hu_n : ‖(u : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu_le1
  have ha_n : ‖(coneWeight ε v : ℂ)‖ ≤ ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]; exact ha_bounds.2
  have hQ1 : ‖Q₁‖ ≤ 2 := calc ‖Q₁‖
    _ ≤ ‖(1 : ℂ) - (bernoulliFun 1 r₁ : ℂ) * u‖ + ‖(bernoulliFun 2 r₁ : ℂ) / 2 * u ^ 2‖ :=
        norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖(bernoulliFun 1 r₁ : ℂ)‖ * ‖(u : ℂ)‖) +
          ‖(bernoulliFun 2 r₁ : ℂ)‖ / 2 * ‖(u : ℂ)‖ ^ 2 := by
        gcongr
        · exact (norm_sub_le _ _).trans (by rw [norm_mul])
        · rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow]
    _ ≤ (1 + (1 / 2) * 1) + (1 / 2) * 1 ^ 2 := by
        rw [norm_one]; gcongr
        · exact hb1 r₁ hr₁
        · exact hb2 r₁ hr₁
    _ = 2 := by norm_num
  have hha0 : (coneWeight ε v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  let remTerm : ℂ := -(bernoulliFun 1 r₁ : ℂ) * ((bernoulliFun 2 r₂ : ℂ) / 2) *
      (coneWeight ε v : ℂ) ^ 2 -
    ((bernoulliFun 2 r₁ : ℂ) / 2) * (bernoulliFun 1 r₂ : ℂ) * (coneWeight ε v : ℂ) +
    ((bernoulliFun 2 r₁ : ℂ) / 2) * ((bernoulliFun 2 r₂ : ℂ) / 2) *
      (coneWeight ε v : ℂ) ^ 2 * (u : ℂ)
  have hQalg : Q₁ * Q₂ - (coneWeight ε v : ℂ) * (conePoly0 ε v + conePoly1 r₁ r₂ ε v * (u : ℂ) +
        conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2) = (u : ℂ) ^ 3 * remTerm := by
    simp only [Q₁, Q₂, conePoly0, conePoly1, conePoly2, remTerm]; field_simp [hha0]; push_cast; ring
  have ht1 : ‖-(bernoulliFun 1 r₁ : ℂ) * ((bernoulliFun 2 r₂ : ℂ) / 2) *
      (coneWeight ε v : ℂ) ^ 2‖ ≤ 1 / 4 * ε ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_ofNat, norm_pow]
    calc ‖(bernoulliFun 1 r₁ : ℂ)‖ * (‖(bernoulliFun 2 r₂ : ℂ)‖ / 2) *
          ‖(coneWeight ε v : ℂ)‖ ^ 2
      _ ≤ (1 / 2) * (1 / 2) * ε ^ 2 := by
          gcongr
          · exact hb1 r₁ hr₁
          · exact hb2 r₂ hr₂
      _ = 1 / 4 * ε ^ 2 := by ring
  have ht2 : ‖((bernoulliFun 2 r₁ : ℂ) / 2) * (bernoulliFun 1 r₂ : ℂ) * (coneWeight ε v : ℂ)‖ ≤
      1 / 4 * ε := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat]
    calc ‖(bernoulliFun 2 r₁ : ℂ)‖ / 2 * ‖(bernoulliFun 1 r₂ : ℂ)‖ * ‖(coneWeight ε v : ℂ)‖
      _ ≤ (1 / 2) * (1 / 2) * ε := by
          gcongr
          · exact hb2 r₁ hr₁
          · exact hb1 r₂ hr₂
      _ = 1 / 4 * ε := by ring
  have ht3 : ‖((bernoulliFun 2 r₁ : ℂ) / 2) * ((bernoulliFun 2 r₂ : ℂ) / 2) *
      (coneWeight ε v : ℂ) ^ 2 * (u : ℂ)‖ ≤ 1 / 4 * ε ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, Complex.norm_ofNat, norm_pow]
    calc ‖(bernoulliFun 2 r₁ : ℂ)‖ / 2 * (‖(bernoulliFun 2 r₂ : ℂ)‖ / 2) *
          ‖(coneWeight ε v : ℂ)‖ ^ 2 * ‖(u : ℂ)‖
      _ ≤ (1 / 2) * (1 / 2) * ε ^ 2 * 1 := by
          gcongr
          · exact hb2 r₁ hr₁
          · exact hb2 r₂ hr₂
      _ = 1 / 4 * ε ^ 2 := by ring
  have hQnorm : ‖Q₁ * Q₂ - (coneWeight ε v : ℂ) * (conePoly0 ε v + conePoly1 r₁ r₂ ε v * (u : ℂ) +
        conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2)‖ ≤ (ε ^ 2 + ε) * u ^ 3 := by
    rw [hQalg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    have hle : ‖remTerm‖ ≤ ε ^ 2 + ε := by
      have h_a : ‖-(bernoulliFun 1 r₁ : ℂ) * ((bernoulliFun 2 r₂ : ℂ) / 2) *
            (coneWeight ε v : ℂ) ^ 2 -
          ((bernoulliFun 2 r₁ : ℂ) / 2) * (bernoulliFun 1 r₂ : ℂ) * (coneWeight ε v : ℂ)‖ ≤
          1 / 4 * ε ^ 2 + 1 / 4 * ε :=
        (norm_sub_le _ _).trans (add_le_add ht1 ht2)
      have h_b : ‖remTerm‖ ≤
          (1 / 4 * ε ^ 2 + 1 / 4 * ε) + 1 / 4 * ε ^ 2 :=
        (norm_add_le _ _).trans (add_le_add h_a ht3)
      have hε_sq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith
    calc u ^ 3 * ‖remTerm‖ ≤ u ^ 3 * (ε ^ 2 + ε) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (ε ^ 2 + ε) * u ^ 3 := by ring
  let num : ℂ := Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-u : ℂ) *
    Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ) -
    (coneWeight ε v : ℂ) * (conePoly0 ε v + conePoly1 r₁ r₂ ε v * (u : ℂ) +
      conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2)
  have hnum_norm : ‖num‖ ≤ (2 * ε ^ 3 + ε ^ 2 + ε + 3) * u ^ 3 := by
    have halg : num = (Q₁ * Q₂ - (coneWeight ε v : ℂ) * (conePoly0 ε v +
        conePoly1 r₁ r₂ ε v * (u : ℂ) + conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2)) +
        Q₁ * E₂ + E₁ * Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ) := by
      dsimp [num, E₁, E₂]; ring
    rw [halg]
    have hE2' : ‖Q₁ * E₂‖ ≤ 2 * ε ^ 3 * u ^ 3 := by
      rw [norm_mul]
      have ha3 : (coneWeight ε v * u) ^ 3 ≤ ε ^ 3 * u ^ 3 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ha_pos.le ha_bounds.2 3) (by positivity)
      calc ‖Q₁‖ * ‖E₂‖ ≤ 2 * (coneWeight ε v * u) ^ 3 :=
            mul_le_mul hQ1 hE2 (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (ε ^ 3 * u ^ 3) := by linarith
        _ = 2 * ε ^ 3 * u ^ 3 := by ring
    have hE1' : ‖E₁ * Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ)‖ ≤
        3 * u ^ 3 := by
      rw [norm_mul]
      calc ‖E₁‖ * ‖Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ)‖
        _ ≤ u ^ 3 * 3 := mul_le_mul hE1 (norm_bernoulliGenKernel_le_three hr₂ hz2)
            (norm_nonneg _) (by positivity)
        _ = 3 * u ^ 3 := by ring
    linarith [norm_add_le ((Q₁ * Q₂ - (coneWeight ε v : ℂ) * (conePoly0 ε v +
      conePoly1 r₁ r₂ ε v * (u : ℂ) + conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2)) + Q₁ * E₂)
      (E₁ * Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε v * u : ℝ) : ℂ)),
      norm_add_le (Q₁ * Q₂ - (coneWeight ε v : ℂ) * (conePoly0 ε v +
        conePoly1 r₁ r₂ ε v * (u : ℂ) + conePoly2 r₁ r₂ ε v * (u : ℂ) ^ 2)) (Q₁ * E₂)]
  have hrem_div : coneRem r₁ r₂ ε v u = num / (coneWeight ε v : ℂ) := by
    dsimp [num]; rw [coneRem, coneKernel]; field_simp [hha0]
  rw [hrem_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
  calc ‖num‖ / coneWeight ε v ≤ ((2 * ε ^ 3 + ε ^ 2 + ε + 3) * u ^ 3) / ε⁻¹ :=
        div_le_div₀ (by positivity) hnum_norm (inv_pos.mpr hε0) ha_bounds.1
    _ = ε * (2 * ε ^ 3 + ε ^ 2 + ε + 3) * u ^ 3 := by rw [div_inv_eq_mul]; ring

/-- Exponential decay bound for `Shintani.coneKernel r₁ r₂ ε v u` on `v ∈ [0, 1]` and
`ε⁻¹ ≤ u` under `0 ≤ r₂`. -/
theorem norm_coneKernel_le_of_inv_le_of_nonneg {r₁ r₂ ε : ℝ} (hr₂ : 0 ≤ r₂)
    (hε : 1 < ε) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : ε⁻¹ ≤ u) :
    ‖coneKernel r₁ r₂ ε v u‖ ≤
      u ^ 2 * Real.exp (-(r₁ + r₂ * ε⁻¹) * u) /
        ((1 - Real.exp (-ε⁻¹)) * (1 - Real.exp (-(ε⁻¹ ^ 2)))) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hδ0 : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hu_pos : 0 < u := hδ0.trans_le hu
  have ha_bounds := coneWeight_mem_Icc hε hv
  have ha_pos : 0 < coneWeight ε v := hδ0.trans_le ha_bounds.1
  have hau_ge : ε⁻¹ ^ 2 ≤ coneWeight ε v * u :=
    (sq ε⁻¹).symm ▸ mul_le_mul ha_bounds.1 hu hδ0.le ha_pos.le
  have hd1_pos : 0 < 1 - Real.exp (-ε⁻¹) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0))
  have hd2_pos : 0 < 1 - Real.exp (-(ε⁻¹ ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hδ0)))
  have hd1_le : 1 - Real.exp (-ε⁻¹) ≤ 1 - Real.exp (-u) := by gcongr
  have hd2_le : 1 - Real.exp (-(ε⁻¹ ^ 2)) ≤ 1 - Real.exp (-(coneWeight ε v * u)) := by gcongr
  have hd1u_pos : 0 < 1 - Real.exp (-u) := lt_of_lt_of_le hd1_pos hd1_le
  have hd2u_pos : 0 < 1 - Real.exp (-(coneWeight ε v * u)) := lt_of_lt_of_le hd2_pos hd2_le
  have hsub1 : (1 : ℂ) - Complex.exp (-u : ℂ) = ((1 - Real.exp (-u) : ℝ) : ℂ) := by push_cast; rfl
  have hsub2 : (1 : ℂ) - Complex.exp (-(coneWeight ε v * u : ℝ) : ℂ) =
      ((1 - Real.exp (-(coneWeight ε v * u)) : ℝ) : ℂ) := by push_cast; rfl
  rw [coneKernel_eq_of_pos hε r₁ r₂ hv hu_pos, norm_mul, norm_div, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos,
    show -(r₁ : ℂ) * (u : ℂ) = ((-r₁ * u : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal,
    show -(r₂ : ℂ) * ((coneWeight ε v * u : ℝ) : ℂ) =
      ((-r₂ * (coneWeight ε v * u) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, hsub1, hsub2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hd1u_pos, abs_of_pos hd2u_pos]
  have hexp_le : Real.exp (-r₁ * u) * Real.exp (-r₂ * (coneWeight ε v * u)) ≤
      Real.exp (-(r₁ + r₂ * ε⁻¹) * u) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hmul : r₂ * ε⁻¹ * u ≤ r₂ * (coneWeight ε v * u) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_bounds.1 hu_pos.le) hr₂
    linarith
  have hdiv_mul : u ^ 2 * Real.exp (-r₁ * u) / (1 - Real.exp (-u)) *
      (Real.exp (-r₂ * (coneWeight ε v * u)) / (1 - Real.exp (-(coneWeight ε v * u)))) =
      u ^ 2 * (Real.exp (-r₁ * u) * Real.exp (-r₂ * (coneWeight ε v * u))) /
        ((1 - Real.exp (-u)) * (1 - Real.exp (-(coneWeight ε v * u)))) := by
    field_simp [hd1u_pos.ne', hd2u_pos.ne']
  rw [hdiv_mul]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg u))
    (mul_pos hd1_pos hd2_pos) (mul_le_mul hd1_le hd2_le hd2_pos.le hd1u_pos.le)

/-- Exponential decay bound for `Shintani.coneKernel r₁ r₂ ε v u` on `v ∈ [0, 1]` and
`ε⁻¹ ≤ u`. -/
theorem norm_coneKernel_le_of_inv_le {r₁ r₂ ε : ℝ} (hr₂ : 0 < r₂)
    (hε : 1 < ε) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : ε⁻¹ ≤ u) :
    ‖coneKernel r₁ r₂ ε v u‖ ≤
      u ^ 2 * Real.exp (-(r₁ + r₂ * ε⁻¹) * u) /
        ((1 - Real.exp (-ε⁻¹)) * (1 - Real.exp (-(ε⁻¹ ^ 2)))) :=
  norm_coneKernel_le_of_inv_le_of_nonneg hr₂.le hε hv hu

end Kernels

/-! ### 2. Integrability Helpers and Holomorphy of Split Mellin Continuations -/

section Analyticity

private lemma abs_log_le_rpow_neg_half {a v : ℝ} (ha : 0 < a) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    |Real.log v| ≤ (2 / a) * v ^ (-(a / 2)) := by
  rw [abs_of_nonpos (Real.log_nonpos hv0.le hv1)]
  have hle : Real.log (v ^ (-(a / 2))) ≤ v ^ (-(a / 2)) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv0 _)).trans (by linarith)
  calc -Real.log v = (2 / a) * (-(a / 2) * Real.log v) := by field_simp [ha.ne']
    _ = (2 / a) * Real.log (v ^ (-(a / 2))) := by rw [Real.log_rpow hv0]
    _ ≤ (2 / a) * v ^ (-(a / 2)) := mul_le_mul_of_nonneg_left hle (by positivity)

/-- Beta-weight integrability `v ^ (a - 1) * (1 - v) ^ (a - 1)` on `(0, 1)` for `0 < a`. -/
theorem integrableOn_Ioo_beta {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ ↦ v ^ (a - 1) * (1 - v) ^ (a - 1)) (Set.Ioo 0 1) := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (a : ℂ))
    (by simpa using ha) (by simpa using ha)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hc
  refine (hc.norm).congr ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
    show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hv.2)]
  simp

private lemma integrableOn_Ioo_log_beta {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ ↦
      (1 + |Real.log v| + |Real.log (1 - v)|) * v ^ (a - 1) * (1 - v) ^ (a - 1))
      (Set.Ioo 0 1) := by
  have hmaj : IntegrableOn (fun v : ℝ ↦
      (1 + 4 / a) * (v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1))) (Set.Ioo 0 1) :=
    (integrableOn_Ioo_beta (half_pos ha)).const_mul _
  have hcont : ContinuousOn (fun v : ℝ ↦
      (1 + |Real.log v| + |Real.log (1 - v)|) * v ^ (a - 1) * (1 - v) ^ (a - 1))
      (Set.Ioo 0 1) := by
    have hlog1 : ContinuousOn (fun v : ℝ ↦ |Real.log v|) (Set.Ioo 0 1) :=
      continuous_abs.comp_continuousOn (Real.continuousOn_log.mono fun _ h ↦ h.1.ne')
    have hlog2 : ContinuousOn (fun v : ℝ ↦ |Real.log (1 - v)|) (Set.Ioo 0 1) :=
      continuous_abs.comp_continuousOn (Real.continuousOn_log.comp
        (continuous_const.sub continuous_id).continuousOn fun _ h ↦ (sub_pos.mpr h.2).ne')
    have hp1 : ContinuousOn (fun v : ℝ ↦ v ^ (a - 1)) (Set.Ioo 0 1) :=
      ContinuousOn.rpow_const continuousOn_id fun _ h ↦ Or.inl h.1.ne'
    have hp2 : ContinuousOn (fun v : ℝ ↦ (1 - v) ^ (a - 1)) (Set.Ioo 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ h ↦ Or.inl (sub_pos.mpr h.2).ne'
    exact (((continuousOn_const.add hlog1).add hlog2).mul hp1).mul hp2
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ ?_
  have hv0 : 0 < v := hv.1; have h1v0 : 0 < 1 - v := sub_pos.mpr hv.2
  have h1v1 : 1 - v ≤ 1 := by linarith
  have hl1 := abs_log_le_rpow_neg_half ha hv0 hv.2.le
  have hl2 := abs_log_le_rpow_neg_half ha h1v0 h1v1
  have h1_le1 : 1 ≤ v ^ (-(a / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv0 hv.2.le (by linarith)
  have hp_v : v ^ (-(a / 2)) * v ^ (a - 1) = v ^ (a / 2 - 1) := by
    rw [← Real.rpow_add hv0]; congr 1; ring
  have hp_1v : (1 - v) ^ (-(a / 2)) * (1 - v) ^ (a - 1) = (1 - v) ^ (a / 2 - 1) := by
    rw [← Real.rpow_add h1v0]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity)]
  have hpre : 1 + |Real.log v| + |Real.log (1 - v)| ≤
      (1 + 2 / a) * v ^ (-(a / 2)) + (2 / a) * (1 - v) ^ (-(a / 2)) := by linarith
  have t1 : (1 + 2 / a) * v ^ (-(a / 2)) * v ^ (a - 1) * (1 - v) ^ (a - 1) ≤
      (1 + 2 / a) * v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1) := by
    rw [mul_assoc (1 + 2 / a), hp_v]
    have : (1 - v) ^ (a - 1) ≤ (1 - v) ^ (a / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1v0 h1v1 (by linarith)
    gcongr
  have t2 : (2 / a) * (1 - v) ^ (-(a / 2)) * v ^ (a - 1) * (1 - v) ^ (a - 1) ≤
      (2 / a) * v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1) := by
    rw [show (2 / a) * (1 - v) ^ (-(a / 2)) * v ^ (a - 1) * (1 - v) ^ (a - 1) =
      (2 / a) * v ^ (a - 1) * ((1 - v) ^ (-(a / 2)) * (1 - v) ^ (a - 1)) by ring, hp_1v]
    have : v ^ (a - 1) ≤ v ^ (a / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hv0 hv.2.le (by linarith)
    gcongr
  have hsplit : (1 + 2 / a) * v ^ (-(a / 2)) * v ^ (a - 1) * (1 - v) ^ (a - 1) +
      (2 / a) * (1 - v) ^ (-(a / 2)) * v ^ (a - 1) * (1 - v) ^ (a - 1) =
      ((1 + 2 / a) * v ^ (-(a / 2)) + (2 / a) * (1 - v) ^ (-(a / 2))) *
        v ^ (a - 1) * (1 - v) ^ (a - 1) := by ring
  have hsum_r : (1 + 2 / a) * v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1) +
      (2 / a) * v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1) =
      (1 + 4 / a) * (v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1)) := by ring
  calc (1 + |Real.log v| + |Real.log (1 - v)|) * v ^ (a - 1) * (1 - v) ^ (a - 1)
    _ ≤ ((1 + 2 / a) * v ^ (-(a / 2)) + (2 / a) * (1 - v) ^ (-(a / 2))) *
          v ^ (a - 1) * (1 - v) ^ (a - 1) := by gcongr
    _ ≤ (1 + 4 / a) * (v ^ (a / 2 - 1) * (1 - v) ^ (a / 2 - 1)) := by linarith

private lemma integrableOn_Ioc_log_rpow {a δ : ℝ} (ha : 0 < a) (hδ1 : δ ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ (1 + |Real.log u|) * u ^ (2 * a)) (Set.Ioc 0 δ) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 + 1 / a : ℝ)) (Set.Ioc 0 δ) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 + |Real.log u|) * u ^ (2 * a)) (Set.Ioc 0 δ) :=
    (continuousOn_const.add (continuous_abs.comp_continuousOn
      (Real.continuousOn_log.mono fun (_ : ℝ) h ↦ (Set.mem_Ioc.mp h).1.ne'))).mul
      (ContinuousOn.rpow_const continuousOn_id fun (_ : ℝ) h ↦ Or.inl (Set.mem_Ioc.mp h).1.ne')
  refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
  have hu1 : u ≤ 1 := hu.2.trans hδ1
  have hl := abs_log_le_rpow_neg_half (a := 2 * a) (by positivity) hu.1 hu1
  rw [show 2 / (2 * a) = 1 / a by field_simp, show -(2 * a / 2) = -a by ring] at hl
  have hp2a_nn : 0 ≤ u ^ (2 * a) := Real.rpow_nonneg hu.1.le _
  have hp1 : u ^ (2 * a) ≤ 1 := Real.rpow_le_one hu.1.le hu1 (by positivity)
  have hp2 : u ^ (-a) * u ^ (2 * a) = u ^ a := by rw [← Real.rpow_add hu.1]; congr 1; ring
  have hp3 : u ^ a ≤ 1 := Real.rpow_le_one hu.1.le hu1 ha.le
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + |Real.log u|) * u ^ (2 * a)
    _ ≤ (1 + (1 / a) * u ^ (-a)) * u ^ (2 * a) := mul_le_mul_of_nonneg_right (by linarith) hp2a_nn
    _ = u ^ (2 * a) + (1 / a) * (u ^ (-a) * u ^ (2 * a)) := by ring
    _ ≤ 1 + (1 / a) * 1 := by rw [hp2]; gcongr
    _ = 1 + 1 / a := by ring

/-- Integrability of `u ^ k * exp (-c * u)` on `(0, ∞)` for `0 < c` and `0 ≤ k`. -/
theorem integrableOn_Ioi_rpow_exp {c : ℝ} (hc : 0 < c) {k : ℝ} (hk : 0 ≤ k) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u)) * (c * u) ^ k) (Set.Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent (by linarith : 0 < k + 1)
    simpa only [mul_zero, add_sub_cancel_right] using
      (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ ((k + 1) - 1)) 0 hc).mpr
        (by simpa only [mul_zero] using h0)
  refine (hg.const_mul (c ^ (-k))).congr ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
  dsimp only; rw [Real.mul_rpow hc.le hu.le]
  have hinv : c ^ (-k) * c ^ k = 1 := by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  calc c ^ (-k) * (Real.exp (-(c * u)) * (c ^ k * u ^ k))
    _ = (c ^ (-k) * c ^ k) * (u ^ k * Real.exp (-c * u)) := by ring_nf
    _ = u ^ k * Real.exp (-c * u) := by rw [hinv, one_mul]

private lemma integrableOn_Ioi_log_rpow_exp {c b δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hb : 0 ≤ b) :
    IntegrableOn
      (fun u : ℝ ↦ (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) * Real.exp (-c * u))
      (Set.Ioi δ) := by
  let K : ℝ := (1 + |Real.log δ|) * (δ ^ (-3 : ℝ) + 1) + 4
  have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Set.Ioi δ) :=
    ((integrableOn_Ioi_rpow_exp hc (k := 0) le_rfl).mono_set (Set.Ioi_subset_Ioi hδ.le)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by simp)
  have hi2 := (integrableOn_Ioi_rpow_exp hc (by linarith : 0 ≤ 2 * b + 1)).mono_set
    (Set.Ioi_subset_Ioi hδ.le)
  have hmaj : IntegrableOn
      (fun u : ℝ ↦ K * (Real.exp (-c * u) + u ^ (2 * b + 1) * Real.exp (-c * u))) (Set.Ioi δ) :=
    (hi0.add hi2).const_mul K
  have hcont : ContinuousOn
      (fun u : ℝ ↦ (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) * Real.exp (-c * u))
      (Set.Ioi δ) := by
    have hlog : ContinuousOn (fun u : ℝ ↦ |Real.log u|) (Set.Ioi δ) :=
      continuous_abs.comp_continuousOn (Real.continuousOn_log.mono fun _ h ↦ (hδ.trans h).ne')
    have hp1 : ContinuousOn (fun u : ℝ ↦ u ^ (-3 : ℝ)) (Set.Ioi δ) :=
      ContinuousOn.rpow_const continuousOn_id fun _ h ↦ Or.inl (hδ.trans h).ne'
    have hp2 : ContinuousOn (fun u : ℝ ↦ u ^ (2 * b)) (Set.Ioi δ) :=
      ContinuousOn.rpow_const continuousOn_id fun _ h ↦ Or.inl (hδ.trans h).ne'
    exact ((continuousOn_const.add hlog).mul (hp1.add hp2)).mul
      (continuous_const.mul continuous_id).rexp.continuousOn
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
  have hu0 : 0 < u := hδ.trans hu
  have hexp_pos : 0 < Real.exp (-c * u) := Real.exp_pos _
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog : |Real.log u| ≤ |Real.log δ| := by
      rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1),
        abs_of_nonpos (Real.log_nonpos hδ.le (hu.le.trans hu1))]
      exact neg_le_neg (Real.log_le_log hδ hu.le)
    have hp1 : u ^ (-3 : ℝ) ≤ δ ^ (-3 : ℝ) := Real.rpow_le_rpow_of_nonpos hδ hu.le (by norm_num)
    have hp2 : u ^ (2 * b) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by linarith)
    have hpre : (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) ≤ K := by
      have h1 : (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) ≤
          (1 + |Real.log δ|) * (δ ^ (-3 : ℝ) + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      linarith [show (0 : ℝ) ≤ 4 by norm_num]
    have : 0 ≤ u ^ (2 * b + 1) * Real.exp (-c * u) := by positivity
    have hK : 0 ≤ K := by positivity
    calc (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) * Real.exp (-c * u)
      _ ≤ K * Real.exp (-c * u) := mul_le_mul_of_nonneg_right hpre hexp_pos.le
      _ ≤ K * (Real.exp (-c * u) + u ^ (2 * b + 1) * Real.exp (-c * u)) := by nlinarith
  · have hlog : 1 + |Real.log u| ≤ 2 * u := by
      rw [abs_of_nonneg (Real.log_nonneg hu1.le)]; linarith [Real.log_le_sub_one_of_pos hu0]
    have hp1 : u ^ (-3 : ℝ) ≤ u ^ (2 * b) := Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
    have hpow : 2 * u * (2 * u ^ (2 * b)) = 4 * u ^ (2 * b + 1) := by
      rw [Real.rpow_add hu0, Real.rpow_one]; ring
    have hpre : (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) ≤ K * u ^ (2 * b + 1) := by
      have h4 : 4 ≤ K := by dsimp [K]; linarith [show 0 ≤ (1 + |Real.log δ|) *
        (δ ^ (-3 : ℝ) + 1) by positivity]
      calc (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b))
        _ ≤ (2 * u) * (u ^ (2 * b) + u ^ (2 * b)) :=
            mul_le_mul hlog (add_le_add hp1 le_rfl) (by positivity) (by positivity)
        _ = 4 * u ^ (2 * b + 1) := by rw [← two_mul, hpow]
        _ ≤ K * u ^ (2 * b + 1) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu0.le _)
    have hK : 0 ≤ K := by positivity
    calc (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) * Real.exp (-c * u)
      _ ≤ (K * u ^ (2 * b + 1)) * Real.exp (-c * u) :=
          mul_le_mul_of_nonneg_right hpre hexp_pos.le
      _ ≤ K * (Real.exp (-c * u) + u ^ (2 * b + 1) * Real.exp (-c * u)) := by nlinarith

/-- Continuity of `Shintani.rayKernel r` on `[0, ∞)`. -/
theorem continuousOn_rayKernel_Ici (r : ℝ) :
    ContinuousOn (fun u : ℝ ↦ rayKernel r u) (Set.Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hu0
  · have hcont : ContinuousAt (Bernoulli.bernoulliGenKernel (r : ℂ)) (-(0 : ℝ) : ℂ) := by
      simpa using
        (Bernoulli.differentiableAt_bernoulliGenKernel (r : ℂ) (by simp [Real.pi_pos])).continuousAt
    exact (ContinuousAt.comp (g := Bernoulli.bernoulliGenKernel (r : ℂ))
      (f := fun x : ℝ ↦ (-x : ℂ)) hcont
      (continuous_ofReal.neg.continuousAt (x := 0))).continuousWithinAt
  · have heq : (fun v : ℝ ↦ rayKernel r v) =ᶠ[𝓝 u]
        fun v : ℝ ↦ (v : ℂ) * Complex.exp (-(r : ℂ) * v) / (1 - Complex.exp (-v : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu0) fun v hv ↦ rayKernel_eq_of_pos r hv
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (heq.filter_mono nhdsWithin_le_nhds)
      (rayKernel_eq_of_pos r hu0)
    have hden : 1 - Complex.exp (-u : ℂ) ≠ 0 := by
      rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, Ne,
        Complex.ofReal_inj]
      exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0)).ne.symm
    exact ((continuous_ofReal.continuousAt.mul
      ((continuous_const.mul continuous_ofReal).cexp.continuousAt)).div
      (continuousAt_const.sub continuous_ofReal.neg.cexp.continuousAt) hden).continuousWithinAt

private lemma continuousOn_Ioo_beta_cpow (s : ℂ) :
    ContinuousOn (fun v : ℝ ↦ (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1)) (Set.Ioo 0 1) :=
  (continuous_ofReal.continuousOn.cpow continuousOn_const fun _ hv ↦
    Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioo.mp hv).1).mul
    ((continuousOn_const.sub continuous_ofReal.continuousOn).cpow continuousOn_const fun v hv ↦ by
      change (1 : ℂ) - (v : ℂ) ∈ slitPlane
      rw [show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_mem_slitPlane.2 (sub_pos.mpr (Set.mem_Ioo.mp hv).2))

private lemma hasDerivAt_ofReal_cpow_affine {x : ℝ} (hx : 0 < x) (c b s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (c * z - b))
      ((x : ℂ) ^ (c * s - b) * (c * (Real.log x : ℂ))) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd : HasDerivAt (fun z : ℂ ↦ c * z - b) c s := by
    simpa [mul_one] using ((hasDerivAt_id' s).const_mul c).sub_const b
  convert hd.const_cpow (Or.inl hx0) using 1
  rw [Complex.ofReal_log hx.le]; ring

private lemma differentiableAt_betaWeightedIntegral {P : ℝ → ℂ}
    (hP : ContinuousOn P (Set.Icc 0 1)) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * P v) s₀ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  let M₀ : ℝ := max M 0
  let a : ℝ := s₀.re / 2
  have ha_def : a = s₀.re / 2 := rfl
  have ha : 0 < a := half_pos hs₀
  let F : ℂ → ℝ → ℂ := fun s v ↦ (v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * P v
  let F' : ℂ → ℝ → ℂ := fun s v ↦
    ((Real.log v : ℂ) + Real.log (1 - v)) * ((v : ℂ) ^ (s - 1) * (1 - (v : ℂ)) ^ (s - 1) * P v)
  let bound : ℝ → ℝ := fun v ↦
    M₀ * ((1 + |Real.log v| + |Real.log (1 - v)|) * v ^ (a - 1) * (1 - v) ^ (a - 1))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioo 0 1)) := fun s ↦
    ((continuousOn_Ioo_beta_cpow s).mul (hP.mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioo
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioo 0 1)) := by
    have hlog : ContinuousOn (fun v : ℝ ↦ (Real.log v : ℂ) + Real.log (1 - v)) (Set.Ioo 0 1) :=
      (continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun (_ : ℝ) h ↦ (Set.mem_Ioo.mp h).1.ne')).add
        (continuous_ofReal.comp_continuousOn (Real.continuousOn_log.comp
          (continuous_const.sub continuous_id).continuousOn fun (_ : ℝ) h ↦
            (sub_pos.mpr (Set.mem_Ioo.mp h).2).ne'))
    exact (hlog.mul ((continuousOn_Ioo_beta_cpow s₀).mul
      (hP.mono Set.Ioo_subset_Icc_self))).aestronglyMeasurable measurableSet_Ioo
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo 0 1)) :=
    (integrableOn_Ioo_log_beta ha).const_mul M₀
  have h_all : ∀ s ∈ Metric.ball s₀ a, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      ‖F s v‖ ≤ bound v ∧ ‖F' s v‖ ≤ bound v := by
    intro s hs v hv
    have hs_re : a ≤ s.re := by
      have := abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans (mem_ball_iff_norm.mp hs).le)
      rw [Complex.sub_re] at this; linarith [this.1, ha_def]
    have h1v0 : 0 < 1 - v := sub_pos.mpr hv.2
    have hv_pow := Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2.le (by linarith : a - 1 ≤ s.re - 1)
    have h1v_pow := Real.rpow_le_rpow_of_exponent_ge h1v0 (by linarith [hv.1])
      (by linarith : a - 1 ≤ s.re - 1)
    have hv_nn : 0 ≤ v ^ (a - 1) := Real.rpow_nonneg hv.1.le _
    have h1v_nn : 0 ≤ (1 - v) ^ (a - 1) := Real.rpow_nonneg h1v0.le _
    have hvs_nn : 0 ≤ v ^ (s.re - 1) := Real.rpow_nonneg hv.1.le _
    have h1vs_nn : 0 ≤ (1 - v) ^ (s.re - 1) := Real.rpow_nonneg h1v0.le _
    have hPv : ‖P v‖ ≤ M₀ := (hM v (Set.Ioo_subset_Icc_self hv)).trans (le_max_left M 0)
    have hlog1 : 1 ≤ 1 + |Real.log v| + |Real.log (1 - v)| := by
      linarith [abs_nonneg (Real.log v), abs_nonneg (Real.log (1 - v))]
    have hlog : ‖(Real.log v : ℂ) + Real.log (1 - v)‖ ≤ 1 + |Real.log v| + |Real.log (1 - v)| := by
      calc ‖(Real.log v : ℂ) + Real.log (1 - v)‖
        _ ≤ ‖(Real.log v : ℂ)‖ + ‖(Real.log (1 - v) : ℂ)‖ := norm_add_le _ _
        _ = |Real.log v| + |Real.log (1 - v)| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := by linarith
    have hFn : ‖F s v‖ = v ^ (s.re - 1) * (1 - v) ^ (s.re - 1) * ‖P v‖ := by
      dsimp [F]; rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
        show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h1v0]; simp
    have hprod_le : v ^ (s.re - 1) * (1 - v) ^ (s.re - 1) * ‖P v‖ ≤
        v ^ (a - 1) * (1 - v) ^ (a - 1) * M₀ :=
      mul_le_mul (mul_le_mul hv_pow h1v_pow h1vs_nn hv_nn) hPv (norm_nonneg _)
        (mul_nonneg hv_nn h1v_nn)
    refine ⟨?_, ?_⟩
    · rw [hFn]
      calc v ^ (s.re - 1) * (1 - v) ^ (s.re - 1) * ‖P v‖
        _ ≤ v ^ (a - 1) * (1 - v) ^ (a - 1) * M₀ := hprod_le
        _ = M₀ * (1 * v ^ (a - 1) * (1 - v) ^ (a - 1)) := by ring
        _ ≤ M₀ * ((1 + |Real.log v| + |Real.log (1 - v)|) * v ^ (a - 1) * (1 - v) ^ (a - 1)) := by
            have : 0 ≤ M₀ := le_max_right M 0
            gcongr
    · dsimp [F']; rw [norm_mul, hFn]
      calc ‖(Real.log v : ℂ) + Real.log (1 - v)‖ * (v ^ (s.re - 1) * (1 - v) ^ (s.re - 1) * ‖P v‖)
        _ ≤ (1 + |Real.log v| + |Real.log (1 - v)|) * (v ^ (a - 1) * (1 - v) ^ (a - 1) * M₀) :=
            mul_le_mul hlog hprod_le (by positivity) (by positivity)
        _ = bound v := by dsimp [bound]; ring
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioo 0 1)) :=
    hbound_int.mono (hmeas s₀) ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦
      (h_all s₀ (Metric.mem_ball_self ha) v hv).1.trans (le_abs_self _))
  have h_deriv_le : ∀ᵐ v ∂volume.restrict (Set.Ioo 0 1), ∀ s ∈ Metric.ball s₀ a,
      ‖F' s v‖ ≤ bound v :=
    (ae_restrict_mem measurableSet_Ioo).mono fun v hv s hs ↦ (h_all s hs v hv).2
  have h_diff : ∀ᵐ v ∂volume.restrict (Set.Ioo 0 1), ∀ s ∈ Metric.ball s₀ a,
      HasDerivAt (F · v) (F' s v) s := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv s _ ↦ ?_
    have hd1 : HasDerivAt (fun z : ℂ ↦ (v : ℂ) ^ (z - 1))
        ((v : ℂ) ^ (s - 1) * (Real.log v : ℂ)) s := by
      simpa [one_mul] using hasDerivAt_ofReal_cpow_affine hv.1 1 1 s
    have hd2 : HasDerivAt (fun z : ℂ ↦ (1 - (v : ℂ)) ^ (z - 1))
        ((1 - (v : ℂ)) ^ (s - 1) * (Real.log (1 - v) : ℂ)) s := by
      simpa [one_mul] using hasDerivAt_ofReal_cpow_affine (sub_pos.mpr hv.2) 1 1 s
    convert ((hd1.fun_mul hd2).mul_const (P v)).congr_deriv ?_ using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ ha)
    (Filter.Eventually.of_forall hmeas) hF_int hF'_meas h_deriv_le hbound_int
    h_diff).2.differentiableAt

private lemma differentiableAt_ray_integral {T : Set ℝ} (hT : MeasurableSet T)
    (hT_pos : ∀ u ∈ T, 0 < u) {K : ℝ → ℂ} {g_bd : ℝ → ℝ} {C : ℝ}
    (hK_cont : ContinuousOn K T) (hg_int : IntegrableOn g_bd T) {s₀ : ℂ} (hs₀ : 0 < s₀.re)
    (h_le : ∀ s ∈ Metric.ball s₀ (s₀.re / 2), ∀ u ∈ T,
      u ^ (2 * s.re - 2) * ‖K u‖ * (1 + |Real.log u|) ≤ C * g_bd u) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ u in T, (u : ℂ) ^ (2 * s - 2) * K u) s₀ := by
  let a : ℝ := s₀.re / 2
  have ha : 0 < a := half_pos hs₀
  let F : ℂ → ℝ → ℂ := fun s u ↦ (u : ℂ) ^ (2 * s - 2) * K u
  let F' : ℂ → ℝ → ℂ := fun s u ↦ 2 * (Real.log u : ℂ) * ((u : ℂ) ^ (2 * s - 2) * K u)
  let bound : ℝ → ℝ := fun u ↦ 2 * C * g_bd u
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict T) := fun s ↦
    ContinuousOn.aestronglyMeasurable ((continuous_ofReal.continuousOn.cpow continuousOn_const
      fun u hu ↦ Complex.ofReal_mem_slitPlane.2 (hT_pos u hu)).mul hK_cont) hT
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict T) :=
    ContinuousOn.aestronglyMeasurable ((continuousOn_const.mul (continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun u hu ↦ (hT_pos u hu).ne'))).mul
      ((continuous_ofReal.continuousOn.cpow continuousOn_const fun u hu ↦
        Complex.ofReal_mem_slitPlane.2 (hT_pos u hu)).mul hK_cont)) hT
  have hb_int : Integrable bound (volume.restrict T) := hg_int.const_mul (2 * C)
  have hF_le : ∀ s ∈ Metric.ball s₀ a, ∀ u ∈ T, ‖F s u‖ ≤ bound u ∧ ‖F' s u‖ ≤ bound u := by
    intro s hs u hu
    have hu0 : 0 < u := hT_pos u hu
    have h1log : 1 ≤ 1 + |Real.log u| := by linarith [abs_nonneg (Real.log u)]
    have hre : (2 * s - 2).re = 2 * s.re - 2 := by simp
    have hFn : ‖F s u‖ = u ^ (2 * s.re - 2) * ‖K u‖ := by
      dsimp [F]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre]
    have hbu := h_le s hs u hu
    have hnn : 0 ≤ u ^ (2 * s.re - 2) * ‖K u‖ := by positivity
    have hle1 : u ^ (2 * s.re - 2) * ‖K u‖ ≤ u ^ (2 * s.re - 2) * ‖K u‖ * (1 + |Real.log u|) := by
      nlinarith
    have hCg_nn : 0 ≤ C * g_bd u := le_trans hnn (hle1.trans hbu)
    refine ⟨?_, ?_⟩
    · rw [hFn]; linarith
    · dsimp [F']
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, hFn]
      calc 2 * |Real.log u| * (u ^ (2 * s.re - 2) * ‖K u‖)
        _ ≤ 2 * (1 + |Real.log u|) * (u ^ (2 * s.re - 2) * ‖K u‖) := by gcongr; linarith
        _ = 2 * (u ^ (2 * s.re - 2) * ‖K u‖ * (1 + |Real.log u|)) := by ring
        _ ≤ 2 * (C * g_bd u) := by gcongr
        _ = bound u := by dsimp [bound]; ring
  have hF_int : Integrable (F s₀) (volume.restrict T) :=
    hb_int.mono (hmeas s₀) ((ae_restrict_mem hT).mono fun u hu ↦
      (hF_le s₀ (Metric.mem_ball_self ha) u hu).1.trans (le_abs_self _))
  have h_deriv_le : ∀ᵐ u ∂volume.restrict T, ∀ s ∈ Metric.ball s₀ a, ‖F' s u‖ ≤ bound u :=
    (ae_restrict_mem hT).mono fun u hu s hs ↦ (hF_le s hs u hu).2
  have h_diff : ∀ᵐ u ∂volume.restrict T, ∀ s ∈ Metric.ball s₀ a, HasDerivAt (F · u) (F' s u) s := by
    refine (ae_restrict_mem hT).mono fun u hu s _ ↦ ?_
    have hd := hasDerivAt_ofReal_cpow_affine (hT_pos u hu) 2 2 s
    convert (hd.mul_const (K u)).congr_deriv ?_ using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ ha)
    (Filter.Eventually.of_forall hmeas) hF_int hF'_meas h_deriv_le hb_int h_diff).2.differentiableAt

private lemma differentiableAt_cone_prod {T : Set ℝ} (hT : MeasurableSet T)
    (hT_pos : ∀ u ∈ T, 0 < u) {K : ℝ → ℝ → ℂ} {g₂ : ℝ → ℝ} {C : ℝ}
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Ioo 0 1 ×ˢ T))
    (hg₂_int : IntegrableOn g₂ T) {s₀ : ℂ} (hs₀ : 0 < s₀.re)
    (h_le : ∀ s ∈ Metric.ball s₀ (s₀.re / 2), ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ T,
      p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖ * (1 + |Real.log p.2|) ≤ C * g₂ p.2) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ T,
      (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3) * K p.1 p.2)
      s₀ := by
  let a : ℝ := s₀.re / 2
  have ha_def : a = s₀.re / 2 := rfl
  have ha : 0 < a := half_pos hs₀
  let S := Set.Ioo (0 : ℝ) 1 ×ˢ T
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod hT
  let F : ℂ → ℝ × ℝ → ℂ := fun s p ↦
    (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3) * K p.1 p.2
  let F' : ℂ → ℝ × ℝ → ℂ := fun s p ↦
    ((Real.log p.1 : ℂ) + Real.log (1 - p.1) + 2 * Real.log p.2) * F s p
  let g₁ : ℝ → ℝ := fun v ↦
    (1 + |Real.log v| + |Real.log (1 - v)|) * v ^ (a - 1) * (1 - v) ^ (a - 1)
  let bound : ℝ × ℝ → ℝ := fun p ↦ 2 * C * (g₁ p.1 * g₂ p.2)
  have hcpow_cont : ∀ s : ℂ, ContinuousOn (fun p : ℝ × ℝ ↦
      (p.1 : ℂ) ^ (s - 1) * (1 - (p.1 : ℂ)) ^ (s - 1) * (p.2 : ℂ) ^ (2 * s - 3)) S := fun s ↦
    ((continuousOn_Ioo_beta_cpow s).comp continuousOn_fst
      fun (_ : ℝ × ℝ) h ↦ (Set.mem_prod.mp h).1).mul
      ((continuous_ofReal.comp continuous_snd).continuousOn.cpow continuousOn_const fun p hp ↦
        Complex.ofReal_mem_slitPlane.2 (hT_pos p.2 hp.2))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict S) := fun s ↦
    ((hcpow_cont s).mul hK_cont).aestronglyMeasurable hS_meas
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict S) := by
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦
        (Real.log p.1 : ℂ) + Real.log (1 - p.1) + 2 * Real.log p.2) S :=
      ((continuous_ofReal.comp_continuousOn (Real.continuousOn_log.comp continuousOn_fst
        fun (_ : ℝ × ℝ) h ↦ (Set.mem_Ioo.mp (Set.mem_prod.mp h).1).1.ne')).add
        (continuous_ofReal.comp_continuousOn (Real.continuousOn_log.comp
          (continuous_const.sub continuous_fst).continuousOn fun (_ : ℝ × ℝ) h ↦
            (sub_pos.mpr (Set.mem_Ioo.mp (Set.mem_prod.mp h).1).2).ne'))).add
        (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp continuousOn_snd
            fun (_ : ℝ × ℝ) h ↦ (hT_pos _ (Set.mem_prod.mp h).2).ne')))
    exact (hlog.mul ((hcpow_cont s₀).mul hK_cont)).aestronglyMeasurable hS_meas
  have hb_int : Integrable bound (volume.restrict S) := by
    change Integrable (fun p : ℝ × ℝ ↦ 2 * C * (g₁ p.1 * g₂ p.2)) (volume.restrict S)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((integrableOn_Ioo_log_beta ha).mul_prod hg₂_int).const_mul _
  have h_all : ∀ s ∈ Metric.ball s₀ a, ∀ p ∈ S, ‖F s p‖ ≤ bound p ∧ ‖F' s p‖ ≤ bound p := by
    intro s hs p hp
    have hs_re : a ≤ s.re := by
      have := abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans (mem_ball_iff_norm.mp hs).le)
      rw [Complex.sub_re] at this; linarith [this.1, ha_def]
    have h1p1 : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
    have hp20 : 0 < p.2 := hT_pos p.2 hp.2
    have hpow1 := Real.rpow_le_rpow_of_exponent_ge hp.1.1 hp.1.2.le (by linarith : a - 1 ≤ s.re - 1)
    have hpow2 := Real.rpow_le_rpow_of_exponent_ge h1p1 (by linarith [hp.1.1])
      (by linarith : a - 1 ≤ s.re - 1)
    have hpa_nn : 0 ≤ p.1 ^ (a - 1) := Real.rpow_nonneg hp.1.1.le _
    have h1pa_nn : 0 ≤ (1 - p.1) ^ (a - 1) := Real.rpow_nonneg h1p1.le _
    have hg1 : p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1) ≤ g₁ p.1 := by
      have h1l : 1 ≤ 1 + |Real.log p.1| + |Real.log (1 - p.1)| := by
        linarith [abs_nonneg (Real.log p.1), abs_nonneg (Real.log (1 - p.1))]
      have hpr_nn : 0 ≤ p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1) := mul_nonneg hpa_nn h1pa_nn
      calc p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1)
        _ = 1 * (p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1)) := (one_mul _).symm
        _ ≤ (1 + |Real.log p.1| + |Real.log (1 - p.1)|) *
              (p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1)) := mul_le_mul_of_nonneg_right h1l hpr_nn
        _ = g₁ p.1 := by dsimp [g₁]; ring
    have hFn : ‖F s p‖ = p.1 ^ (s.re - 1) * (1 - p.1) ^ (s.re - 1) * p.2 ^ (2 * s.re - 3) *
        ‖K p.1 p.2‖ := by
      dsimp [F]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp.1.1,
        show (1 : ℂ) - (p.1 : ℂ) = ((1 - p.1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h1p1, Complex.norm_cpow_eq_rpow_re_of_pos hp20]
      simp
    have hbu := h_le s hs p hp
    have h1log2 : 1 ≤ 1 + |Real.log p.2| := by linarith [abs_nonneg (Real.log p.2)]
    have hg1_nn : 0 ≤ g₁ p.1 := by dsimp [g₁]; positivity
    have hK_nn : 0 ≤ p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖ := by positivity
    have hK_le : p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖ ≤
        p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖ * (1 + |Real.log p.2|) := by nlinarith
    have hCg2_nn : 0 ≤ C * g₂ p.2 := le_trans hK_nn (hK_le.trans hbu)
    have hlog : ‖(Real.log p.1 : ℂ) + Real.log (1 - p.1) + 2 * Real.log p.2‖ ≤
        2 * (1 + |Real.log p.1| + |Real.log (1 - p.1)|) * (1 + |Real.log p.2|) := by
      have h1 : ‖(Real.log p.1 : ℂ) + Real.log (1 - p.1) + 2 * Real.log p.2‖ ≤
          |Real.log p.1| + |Real.log (1 - p.1)| + 2 * |Real.log p.2| := by
        calc _ ≤ ‖(Real.log p.1 : ℂ) + Real.log (1 - p.1)‖ + ‖2 * (Real.log p.2 : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ (‖(Real.log p.1 : ℂ)‖ + ‖(Real.log (1 - p.1) : ℂ)‖) +
                ‖(2 : ℂ)‖ * ‖(Real.log p.2 : ℂ)‖ := add_le_add (norm_add_le _ _) (norm_mul _ _).le
          _ = |Real.log p.1| + |Real.log (1 - p.1)| + 2 * |Real.log p.2| := by
              simp [Complex.norm_real, Real.norm_eq_abs]
      have := abs_nonneg (Real.log p.1); have := abs_nonneg (Real.log (1 - p.1))
      have := abs_nonneg (Real.log p.2); nlinarith
    have hpow12 : p.1 ^ (s.re - 1) * (1 - p.1) ^ (s.re - 1) ≤
        p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1) :=
      mul_le_mul hpow1 hpow2 (Real.rpow_nonneg h1p1.le _) hpa_nn
    refine ⟨?_, ?_⟩
    · rw [hFn]
      calc p.1 ^ (s.re - 1) * (1 - p.1) ^ (s.re - 1) * p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖
        _ = (p.1 ^ (s.re - 1) * (1 - p.1) ^ (s.re - 1)) * (p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖) := by
            ring
        _ ≤ (p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1)) * (p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖) :=
            mul_le_mul_of_nonneg_right hpow12 hK_nn
        _ ≤ g₁ p.1 * (p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖ * (1 + |Real.log p.2|)) :=
            mul_le_mul hg1 hK_le hK_nn hg1_nn
        _ ≤ g₁ p.1 * (C * g₂ p.2) := mul_le_mul_of_nonneg_left hbu hg1_nn
        _ ≤ bound p := by dsimp [bound]; nlinarith [mul_nonneg hg1_nn hCg2_nn]
    · dsimp [F']; rw [norm_mul, hFn]
      calc ‖(Real.log p.1 : ℂ) + Real.log (1 - p.1) + 2 * Real.log p.2‖ *
            (p.1 ^ (s.re - 1) * (1 - p.1) ^ (s.re - 1) * p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖)
        _ = ‖(Real.log p.1 : ℂ) + Real.log (1 - p.1) + 2 * Real.log p.2‖ *
              ((p.1 ^ (s.re - 1) * (1 - p.1) ^ (s.re - 1)) *
                (p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖)) := by ring
        _ ≤ (2 * (1 + |Real.log p.1| + |Real.log (1 - p.1)|) * (1 + |Real.log p.2|)) *
              ((p.1 ^ (a - 1) * (1 - p.1) ^ (a - 1)) * (p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖)) :=
            mul_le_mul hlog (mul_le_mul_of_nonneg_right hpow12 hK_nn)
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.1.1.le _)
                (Real.rpow_nonneg h1p1.le _)) hK_nn) (by positivity)
        _ = 2 * g₁ p.1 * (p.2 ^ (2 * s.re - 3) * ‖K p.1 p.2‖ * (1 + |Real.log p.2|)) := by
            dsimp [g₁]; ring
        _ ≤ 2 * g₁ p.1 * (C * g₂ p.2) := mul_le_mul_of_nonneg_left hbu (by positivity)
        _ = bound p := by dsimp [bound]; ring
  have hF_int : Integrable (F s₀) (volume.restrict S) :=
    hb_int.mono (hmeas s₀) ((ae_restrict_mem hS_meas).mono fun p hp ↦
      (h_all s₀ (Metric.mem_ball_self ha) p hp).1.trans (le_abs_self _))
  have h_deriv_le : ∀ᵐ p ∂volume.restrict S, ∀ s ∈ Metric.ball s₀ a, ‖F' s p‖ ≤ bound p :=
    (ae_restrict_mem hS_meas).mono fun p hp s hs ↦ (h_all s hs p hp).2
  have h_diff : ∀ᵐ p ∂volume.restrict S, ∀ s ∈ Metric.ball s₀ a, HasDerivAt (F · p) (F' s p) s := by
    refine (ae_restrict_mem hS_meas).mono fun p hp s _ ↦ ?_
    have hd1 : HasDerivAt (fun z : ℂ ↦ (p.1 : ℂ) ^ (z - 1))
        ((p.1 : ℂ) ^ (s - 1) * (Real.log p.1 : ℂ)) s := by
      simpa [one_mul] using hasDerivAt_ofReal_cpow_affine hp.1.1 1 1 s
    have hd2 : HasDerivAt (fun z : ℂ ↦ (1 - (p.1 : ℂ)) ^ (z - 1))
        ((1 - (p.1 : ℂ)) ^ (s - 1) * (Real.log (1 - p.1) : ℂ)) s := by
      simpa [one_mul] using hasDerivAt_ofReal_cpow_affine (sub_pos.mpr hp.1.2) 1 1 s
    have hd3 := hasDerivAt_ofReal_cpow_affine (hT_pos p.2 hp.2) 2 3 s
    convert (((hd1.fun_mul hd2).fun_mul hd3).mul_const (K p.1 p.2)).congr_deriv ?_ using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ ha)
    (Filter.Eventually.of_forall hmeas) hF_int hF'_meas h_deriv_le hb_int h_diff).2.differentiableAt

/-- Holomorphy of `Shintani.rayMellin r` on `{s : ℂ | 0 < s.re} \ {1 / 2}` for
`r ∈ Set.Ioc 0 1`. -/
theorem differentiableOn_rayMellin_compl_half {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    DifferentiableOn ℂ (rayMellin r) ({s : ℂ | 0 < s.re} \ {1 / 2}) := by
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  intro s₀ hs₀
  have hs0_re : 0 < s₀.re := hs₀.1
  have hs0_half : s₀ ≠ 1 / 2 := hs₀.2
  let a : ℝ := s₀.re / 2
  have ha_def : a = s₀.re / 2 := rfl
  have ha : 0 < a := half_pos hs0_re
  let b : ℝ := max (2 * s₀.re) 0
  have hb_def : b = max (2 * s₀.re) 0 := rfl
  have hd_gam : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma (2 * s))⁻¹) s₀ := by
    have h2s_ne : ∀ m : ℕ, 2 * s₀ ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre; linarith
    exact ((Complex.differentiableAt_Gamma (2 * s₀) h2s_ne).comp s₀
      ((hasDerivAt_id' s₀).const_mul 2).differentiableAt).inv
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hd_pol : DifferentiableAt ℂ
      (fun s : ℂ ↦ 1 / (2 * s - 1) - (bernoulliFun 1 r : ℂ) / (2 * s)) s₀ := by
    have h21 : 2 * s₀ - 1 ≠ 0 := fun h ↦ hs0_half (by linear_combination h / 2)
    have h20 : 2 * s₀ ≠ 0 := fun h ↦ hs0_re.ne' (by simp [show s₀ = 0 by linear_combination h / 2])
    exact ((differentiableAt_const (1 : ℂ)).div
      ((((hasDerivAt_id' s₀).const_mul 2).sub_const 1).differentiableAt) h21).sub
      ((differentiableAt_const _).div (((hasDerivAt_id' s₀).const_mul 2).differentiableAt) h20)
  have hmem_re : ∀ s ∈ Metric.ball s₀ a, a ≤ s.re ∧ s.re ≤ b := fun s hs ↦ by
    have := abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans (mem_ball_iff_norm.mp hs).le)
    rw [Complex.sub_re] at this
    exact ⟨by linarith [this.1, ha_def],
      le_trans (by linarith [this.2, ha_def, hs0_re]) (hb_def ▸ le_max_left _ _)⟩
  have hd_ioc := differentiableAt_ray_integral (T := Set.Ioc 0 1) measurableSet_Ioc
    (fun _ h ↦ h.1) (K := rayRem r)
    (g_bd := fun u ↦ (1 + |Real.log u|) * u ^ (2 * a)) (C := 1)
    (((continuousOn_rayKernel_Ici r).mono fun (_ : ℝ) h ↦ (Set.mem_Ioc.mp h).1.le).sub
      (continuousOn_const.sub (continuousOn_const.mul continuous_ofReal.continuousOn)))
    (integrableOn_Ioc_log_rpow ha le_rfl) hs0_re fun s hs u hu ↦ by
      have hs_re := (hmem_re s hs).1
      have hpow := Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2
        (by linarith : 2 * a - 2 ≤ 2 * s.re - 2)
      have ha2 : 0 ≤ u ^ (2 * a - 2) := Real.rpow_nonneg hu.1.le _
      have h2a : u ^ (2 * a - 2) * u ^ 2 = u ^ (2 * a) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1]; congr 1; ring
      have hrem : ‖rayRem r u‖ ≤ u ^ 2 := norm_rayRem_le hr_icc hu.1.le hu.2
      rw [one_mul]
      calc u ^ (2 * s.re - 2) * ‖rayRem r u‖ * (1 + |Real.log u|)
        _ ≤ u ^ (2 * a - 2) * u ^ 2 * (1 + |Real.log u|) := by gcongr
        _ = (1 + |Real.log u|) * u ^ (2 * a) := by rw [h2a]; ring
  have hd_ioi := differentiableAt_ray_integral (T := Set.Ioi 1) measurableSet_Ioi
    (fun _ h ↦ zero_lt_one.trans h) (K := rayKernel r)
    (g_bd := fun u ↦ (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) * Real.exp (-r * u))
    (C := (1 - Real.exp (-1))⁻¹)
    ((continuousOn_rayKernel_Ici r).mono fun _ h ↦ (zero_lt_one.trans h).le)
    (integrableOn_Ioi_log_rpow_exp hr.1 zero_lt_one (hb_def ▸ le_max_right _ _)) hs0_re
    fun s hs u hu ↦ by
      have hs_re := (hmem_re s hs).2
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      have hpow : u ^ (2 * s.re - 2) * u ≤ u ^ (-3 : ℝ) + u ^ (2 * b) := by
        nth_rw 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu0]
        exact le_add_of_nonneg_of_le (Real.rpow_nonneg hu0.le _)
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by linarith))
      calc u ^ (2 * s.re - 2) * ‖rayKernel r u‖ * (1 + |Real.log u|)
        _ ≤ u ^ (2 * s.re - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-1))) *
              (1 + |Real.log u|) := by gcongr; exact norm_rayKernel_le_of_one_le (le_of_lt hu)
        _ = (1 - Real.exp (-1))⁻¹ * ((1 + |Real.log u|) * (u ^ (2 * s.re - 2) * u) *
              Real.exp (-r * u)) := by ring
        _ ≤ _ := by gcongr
  exact (hd_gam.mul ((hd_pol.add hd_ioc).add hd_ioi)).differentiableWithinAt

/-- Holomorphy of `Shintani.rayMellin r` on `{s : ℂ | 0 < s.re} \ {1 / 2, 1}` for
`r ∈ Set.Ioc 0 1`. -/
theorem differentiableOn_rayMellin {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    DifferentiableOn ℂ (rayMellin r) ({s : ℂ | 0 < s.re} \ {1 / 2, 1}) :=
  (differentiableOn_rayMellin_compl_half hr).mono fun _ hs ↦
    ⟨hs.1, fun h ↦ hs.2 ((Set.mem_singleton_iff.mp h).symm ▸ Set.mem_insert (1 / 2 : ℂ) {1})⟩

/-- Holomorphy of `Shintani.coneMellin r₁ r₂ ε` on `{s : ℂ | 0 < s.re} \ {1 / 2, 1}` for
`r₁, r₂ ∈ Set.Ioc 0 1` and `1 < ε`. -/
theorem differentiableOn_coneMellin {r₁ r₂ ε : ℝ} (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1) (hε : 1 < ε) :
    DifferentiableOn ℂ (coneMellin r₁ r₂ ε) ({s : ℂ | 0 < s.re} \ {1 / 2, 1}) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hδ0 : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hδ1 : ε⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hε).le
  have hr₁_icc : r₁ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr₁
  have hr₂_icc : r₂ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr₂
  have hr12_pos : 0 < r₁ + r₂ * ε⁻¹ := add_pos hr₁.1 (mul_pos hr₂.1 hδ0)
  have hcw_cont : ContinuousOn (fun v : ℝ ↦ (coneWeight ε v : ℂ)) (Set.Icc 0 1) :=
    continuous_ofReal.comp_continuousOn
      ((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hcw_ne : ∀ v ∈ Set.Icc (0 : ℝ) 1, (coneWeight ε v : ℂ) ≠ 0 := fun v hv ↦
    Complex.ofReal_ne_zero.mpr (hδ0.trans_le (coneWeight_mem_Icc hε hv).1).ne'
  have hP0_cont : ContinuousOn (conePoly0 ε) (Set.Icc 0 1) :=
    fun v hv ↦ (hcw_cont v hv).inv₀ (hcw_ne v hv)
  have hP1_cont : ContinuousOn (conePoly1 r₁ r₂ ε) (Set.Icc 0 1) :=
    ((continuousOn_const.div hcw_cont hcw_ne).neg).sub continuousOn_const
  have hP2_cont : ContinuousOn (conePoly2 r₁ r₂ ε) (Set.Icc 0 1) :=
    ((continuousOn_const.div (continuousOn_const.mul hcw_cont) fun v hv ↦
      mul_ne_zero two_ne_zero (hcw_ne v hv)).add continuousOn_const).add
      (continuousOn_const.mul hcw_cont)
  have hrem_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coneRem r₁ r₂ ε p.1 p.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) := by
    have hk1 : ContinuousOn (fun p : ℝ × ℝ ↦ Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-p.2 : ℂ))
        (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
      Bernoulli.continuousOn_uncurry_bernoulliGenKernel.comp
        (continuousOn_const.prodMk (continuous_ofReal.neg.comp continuous_snd).continuousOn)
        fun p hp ↦ ⟨Set.mem_univ _, by
          change ‖(-p.2 : ℂ)‖ < 2 * Real.pi
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.2.1]
          linarith [hp.2.2, hδ1, Real.pi_gt_three]⟩
    have hk2 : ContinuousOn (fun p : ℝ × ℝ ↦
        Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε p.1 * p.2 : ℝ) : ℂ))
        (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
      Bernoulli.continuousOn_uncurry_bernoulliGenKernel.comp
        (continuousOn_const.prodMk (continuous_ofReal.neg.comp
          ((continuous_const.mul continuous_fst |>.add
            (continuous_const.mul (continuous_const.sub continuous_fst))).mul
            continuous_snd)).continuousOn)
        fun p hp ↦ ⟨Set.mem_univ _, by
          have ha := coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)
          change ‖(-(coneWeight ε p.1 * p.2 : ℝ) : ℂ)‖ < 2 * Real.pi
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (mul_pos (hδ0.trans_le ha.1) hp.2.1)]
          have h1 := (mul_le_mul ha.2 hp.2.2 hp.2.1.le hε0.le).trans_eq (mul_inv_cancel₀ hε0.ne')
          linarith [Real.pi_gt_three]⟩
    have hcw_prod : ContinuousOn (fun p : ℝ × ℝ ↦ (coneWeight ε p.1 : ℂ))
        (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
      hcw_cont.comp continuousOn_fst fun _ h ↦ Set.Ioo_subset_Icc_self h.1
    exact ((hk1.mul hk2).div hcw_prod fun _ h ↦ hcw_ne _ (Set.Ioo_subset_Icc_self h.1)).sub
      (((hP0_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) h ↦
          Set.Ioo_subset_Icc_self (Set.mem_prod.mp h).1).add
        ((hP1_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) h ↦
          Set.Ioo_subset_Icc_self (Set.mem_prod.mp h).1).mul
          (continuous_ofReal.comp continuous_snd).continuousOn)).add
        ((hP2_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) h ↦
          Set.Ioo_subset_Icc_self (Set.mem_prod.mp h).1).mul
          ((continuous_ofReal.comp continuous_snd).pow 2).continuousOn))
  have htail_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coneKernel r₁ r₂ ε p.1 p.2)
      (Set.Ioo 0 1 ×ˢ Set.Ioi ε⁻¹) := by
    have hden1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹, 1 - Complex.exp (-p.2 : ℂ) ≠ 0 :=
      fun p hp ↦ by
        rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, Ne,
          Complex.ofReal_inj]
        exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hδ0.trans hp.2))).ne.symm
    have hden2 : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹,
        1 - Complex.exp (-(coneWeight ε p.1 * p.2 : ℝ) : ℂ) ≠ 0 := fun p hp ↦ by
      have ha0 : 0 < coneWeight ε p.1 :=
        hδ0.trans_le (coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)).1
      rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, Ne,
        Complex.ofReal_inj]
      exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha0 (hδ0.trans hp.2)))).ne.symm
    have hcw_r : ContinuousOn (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2)
        (Set.Ioo 0 1 ×ˢ Set.Ioi ε⁻¹) :=
      ((continuous_const.mul continuous_fst |>.add
        (continuous_const.mul (continuous_const.sub continuous_fst))).mul
        continuous_snd).continuousOn
    refine ContinuousOn.congr (((((continuous_ofReal.comp continuous_snd).pow 2).continuousOn.mul
        (continuousOn_const.mul (continuous_ofReal.comp continuous_snd).continuousOn).cexp).div
        (continuousOn_const.sub (continuous_ofReal.comp continuous_snd).continuousOn.neg.cexp)
        hden1).mul
        (((continuousOn_const.mul (continuous_ofReal.comp_continuousOn hcw_r)).cexp).div
        (continuousOn_const.sub (continuous_ofReal.comp_continuousOn hcw_r).neg.cexp) hden2))
      fun p hp ↦ coneKernel_eq_of_pos hε r₁ r₂ (Set.Ioo_subset_Icc_self hp.1) (hδ0.trans hp.2)
  intro s₀ hs₀
  have hs0_re : 0 < s₀.re := hs₀.1
  have hs0_half : s₀ ≠ 1 / 2 := fun h ↦ hs₀.2 (by simp [h])
  have hs0_one : s₀ ≠ 1 := fun h ↦ hs₀.2 (by simp [h])
  let a : ℝ := s₀.re / 2
  have ha_def : a = s₀.re / 2 := rfl
  have ha : 0 < a := half_pos hs0_re
  let b : ℝ := max (2 * s₀.re) 0
  have hb_def : b = max (2 * s₀.re) 0 := rfl
  have hmem_re : ∀ s ∈ Metric.ball s₀ a, a ≤ s.re ∧ s.re ≤ b := fun s hs ↦ by
    have := abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans (mem_ball_iff_norm.mp hs).le)
    rw [Complex.sub_re] at this
    exact ⟨by linarith [this.1, ha_def],
      le_trans (by linarith [this.2, ha_def, hs0_re]) (hb_def ▸ le_max_left _ _)⟩
  have hd_gam : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma s ^ 2)⁻¹) s₀ := by
    have hs_ne : ∀ m : ℕ, s₀ ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre; linarith
    exact ((Complex.differentiableAt_Gamma s₀ hs_ne).pow 2).inv
      (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos hs0_re))
  have hδC0 : ((ε⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have hd_pre0 : DifferentiableAt ℂ (fun s : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (2 * s - 2) / (2 * s - 2)) s₀ :=
    (DifferentiableAt.const_cpow ((differentiableAt_id.const_mul 2).sub_const 2) (Or.inl hδC0)).div
      ((differentiableAt_id.const_mul 2).sub_const 2)
      (fun h ↦ hs0_one (by linear_combination h / 2))
  have hd_pre1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) / (2 * s - 1)) s₀ :=
    (DifferentiableAt.const_cpow ((differentiableAt_id.const_mul 2).sub_const 1) (Or.inl hδC0)).div
      ((differentiableAt_id.const_mul 2).sub_const 1)
      (fun h ↦ hs0_half (by linear_combination h / 2))
  have hd_pre2 : DifferentiableAt ℂ (fun s : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (2 * s) / (2 * s)) s₀ :=
    (DifferentiableAt.const_cpow (differentiableAt_id.const_mul 2) (Or.inl hδC0)).div
      (differentiableAt_id.const_mul 2)
      (fun h ↦ hs0_re.ne' (by simp [show s₀ = 0 by linear_combination h / 2]))
  let C_rem : ℝ := ε * (2 * ε ^ 3 + ε ^ 2 + ε + 3)
  have hd_rem := differentiableAt_cone_prod (T := Set.Ioc 0 ε⁻¹) measurableSet_Ioc
    (fun _ h ↦ h.1) (K := coneRem r₁ r₂ ε) (g₂ := fun u ↦ (1 + |Real.log u|) * u ^ (2 * a))
    (C := C_rem) hrem_cont (integrableOn_Ioc_log_rpow ha hδ1) hs0_re
    fun s hs p hp ↦ by
      have hs_re := (hmem_re s hs).1
      have hpow := Real.rpow_le_rpow_of_exponent_ge hp.2.1 (hp.2.2.trans hδ1)
        (by linarith : 2 * a - 3 ≤ 2 * s.re - 3)
      have ha3 : 0 ≤ p.2 ^ (2 * a - 3) := Real.rpow_nonneg hp.2.1.le _
      have h2a : p.2 ^ (2 * a - 3) * p.2 ^ 3 = p.2 ^ (2 * a) := by
        rw [← Real.rpow_natCast p.2 3, ← Real.rpow_add hp.2.1]; congr 1; ring
      have hrm := norm_coneRem_le hr₁_icc hr₂_icc hε (Set.Ioo_subset_Icc_self hp.1) hp.2.1.le hp.2.2
      calc p.2 ^ (2 * s.re - 3) * ‖coneRem r₁ r₂ ε p.1 p.2‖ * (1 + |Real.log p.2|)
        _ ≤ p.2 ^ (2 * a - 3) * (C_rem * p.2 ^ 3) * (1 + |Real.log p.2|) := by gcongr
        _ = C_rem * ((1 + |Real.log p.2|) * (p.2 ^ (2 * a - 3) * p.2 ^ 3)) := by ring
        _ = C_rem * ((1 + |Real.log p.2|) * p.2 ^ (2 * a)) := by rw [h2a]
  have hd_den_pos : 0 < (1 - Real.exp (-ε⁻¹)) * (1 - Real.exp (-(ε⁻¹ ^ 2))) :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hδ0))))
  let C_tail : ℝ := ((1 - Real.exp (-ε⁻¹)) * (1 - Real.exp (-(ε⁻¹ ^ 2))))⁻¹
  have hd_tail := differentiableAt_cone_prod (T := Set.Ioi ε⁻¹) measurableSet_Ioi
    (fun _ h ↦ hδ0.trans h) (K := coneKernel r₁ r₂ ε)
    (g₂ := fun u ↦ (1 + |Real.log u|) * (u ^ (-3 : ℝ) + u ^ (2 * b)) *
      Real.exp (-(r₁ + r₂ * ε⁻¹) * u))
    (C := C_tail) htail_cont
    (integrableOn_Ioi_log_rpow_exp hr12_pos hδ0 (hb_def ▸ le_max_right _ _)) hs0_re
    fun s hs p hp ↦ by
      have hs_re := hmem_re s hs
      have hp20 : 0 < p.2 := hδ0.trans hp.2
      have hpow : p.2 ^ (2 * s.re - 3) * p.2 ^ 2 ≤ p.2 ^ (-3 : ℝ) + p.2 ^ (2 * b) := by
        rw [← Real.rpow_natCast p.2 2, ← Real.rpow_add hp20, Nat.cast_ofNat]
        rcases le_or_gt 1 p.2 with h1 | h1
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hp20.le _)
            (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs_re.2]))
        · exact le_add_of_le_of_nonneg
            (Real.rpow_le_rpow_of_exponent_ge hp20 h1.le (by linarith [hs_re.1, ha]))
            (Real.rpow_nonneg hp20.le _)
      have hker := norm_coneKernel_le_of_inv_le (r₁ := r₁) hr₂.1 hε
        (Set.Ioo_subset_Icc_self hp.1) (le_of_lt hp.2)
      have hker' : ‖coneKernel r₁ r₂ ε p.1 p.2‖ ≤
          C_tail * (p.2 ^ 2 * Real.exp (-(r₁ + r₂ * ε⁻¹) * p.2)) := by
        simpa [C_tail, div_eq_inv_mul, mul_assoc] using hker
      have hp2_nn : 0 ≤ p.2 ^ (2 * s.re - 3) := Real.rpow_nonneg hp20.le _
      have hC_nn : 0 ≤ C_tail := inv_nonneg.mpr hd_den_pos.le
      have h1log_nn : 0 ≤ 1 + |Real.log p.2| := by positivity
      calc p.2 ^ (2 * s.re - 3) * ‖coneKernel r₁ r₂ ε p.1 p.2‖ * (1 + |Real.log p.2|)
        _ ≤ p.2 ^ (2 * s.re - 3) * (C_tail * (p.2 ^ 2 * Real.exp (-(r₁ + r₂ * ε⁻¹) * p.2))) *
              (1 + |Real.log p.2|) := by gcongr
        _ = C_tail * ((1 + |Real.log p.2|) * (p.2 ^ (2 * s.re - 3) * p.2 ^ 2) *
              Real.exp (-(r₁ + r₂ * ε⁻¹) * p.2)) := by ring
        _ ≤ C_tail * ((1 + |Real.log p.2|) * (p.2 ^ (-3 : ℝ) + p.2 ^ (2 * b)) *
              Real.exp (-(r₁ + r₂ * ε⁻¹) * p.2)) := by
            have := (Real.exp_pos (-(r₁ + r₂ * ε⁻¹) * p.2)).le
            gcongr
  exact (hd_gam.mul ((((hd_pre0.mul (differentiableAt_betaWeightedIntegral hP0_cont hs0_re)).add
    (hd_pre1.mul (differentiableAt_betaWeightedIntegral hP1_cont hs0_re))).add
    (hd_pre2.mul (differentiableAt_betaWeightedIntegral hP2_cont hs0_re))).add hd_rem |>.add
    hd_tail)).differentiableWithinAt

end Analyticity

end Shintani
