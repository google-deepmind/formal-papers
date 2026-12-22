module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Centered Fractional Riesz Difference Weights and Sinc Frequency Response

Domain-agnostic theory of the Ortigueira--Çelik--Duman centered fractional binomial weights and
scaled spatial finite-difference Riesz kernels for the one-dimensional fractional Laplacian
$(-\Delta)^{\alpha/2}$ on uniform lattices:

1. **Centered fractional weights and scaled kernels**: `rieszCentralWeight` and
   `rieszCentralKernel`, reflection symmetry (`w (-n) = w n`), diagonal evaluation at `n = 0`,
   and exact reduction to the identity stencil at $\alpha = 0$ and the classical three-point
   discrete negative Laplacian $(-1, 2, -1) / h^2$ at $\alpha = 2$.
2. **Three-term recurrence, sign structure, and polynomial decay**: unconditional recurrence
   identities `rieszCentralWeight_succ` and `rieszCentralWeight_int_recurrence`, strict diagonal
   positivity `rieszCentralWeight_zero_pos`, strict off-diagonal negativity
   `rieszCentralWeight_neg_of_pos` throughout $0 < \alpha < 2$, $O(|n|^{-1-\alpha})$ polynomial
   decay `abs_rieszCentralWeight_le` and $\ell^1(\mathbb{Z})$ summability
   `summable_rieszCentralWeight` for all $\alpha > 0$, and the zero-mean conservation law
   `tsum_rieszCentralWeight_eq_zero`.
3. **Fourier generating identity and scaled sinc symbol**: Fourier coefficient identification
   `rieszCentralWeight_eq_fourierCoeff` on $\mathrm{AddCircle}(2\pi)$ via Euler's beta integral
   and Legendre's duplication formula, pointwise Fourier series convergence
   `hasSum_rieszCentralWeight_fourier` to $|2\sin(\theta/2)|^\alpha$, and scaled mesh symbol
   `hasSum_rieszCentralKernel_fourier` converging to $|\omega\,\mathrm{sinc}(\omega h / 2)|^\alpha$.
4. **Exact half-Laplacian evaluations and sign-sharpness witnesses**: closed-form weights
   $w_0^{(1)} = 4/\pi$ and $w_1^{(1)} = -4/(3\pi)$ at $\alpha = 1$, and strict positivity
   $w_2^{(4)} = 1 > 0$ demonstrating sharpness of $\alpha < 2$ for off-diagonal negativity.

## Main declarations

* `NumericalAnalysis.rieszCentralWeight`, `NumericalAnalysis.rieszCentralWeight_def`,
  `NumericalAnalysis.rieszCentralKernel`, `NumericalAnalysis.rieszCentralKernel_def`,
  `NumericalAnalysis.rieszCentralWeight_neg`, `NumericalAnalysis.rieszCentralKernel_neg`,
  `NumericalAnalysis.rieszCentralWeight_zero`, `NumericalAnalysis.rieszCentralKernel_zero`,
  `NumericalAnalysis.rieszCentralKernel_one`, `NumericalAnalysis.rieszCentralWeight_zero_order`,
  `NumericalAnalysis.rieszCentralWeight_two_order`.
* `NumericalAnalysis.rieszCentralWeight_succ`,
  `NumericalAnalysis.rieszCentralWeight_int_recurrence`,
  `NumericalAnalysis.rieszCentralWeight_zero_pos`,
  `NumericalAnalysis.rieszCentralWeight_neg_of_pos`,
  `NumericalAnalysis.abs_rieszCentralWeight_le`, `NumericalAnalysis.summable_rieszCentralWeight`,
  `NumericalAnalysis.summable_norm_rieszCentralWeight`,
  `NumericalAnalysis.summable_rieszCentralKernel`,
  `NumericalAnalysis.tsum_rieszCentralWeight_eq_zero`,
  `NumericalAnalysis.tsum_rieszCentralKernel_eq_zero`.
* `NumericalAnalysis.rieszCentralWeight_eq_fourierCoeff`,
  `NumericalAnalysis.hasSum_rieszCentralWeight_fourier`,
  `NumericalAnalysis.tsum_rieszCentralWeight_fourier`,
  `NumericalAnalysis.hasSum_rieszCentralWeight_cos`,
  `NumericalAnalysis.hasSum_rieszCentralKernel_fourier`,
  `NumericalAnalysis.tsum_rieszCentralKernel_fourier`,
  `NumericalAnalysis.hasSum_rieszCentralKernel_cos`.
* `NumericalAnalysis.rieszCentralWeight_one_zero`, `NumericalAnalysis.rieszCentralWeight_one_one`,
  `NumericalAnalysis.rieszCentralWeight_four_two`,
  `NumericalAnalysis.rieszCentralWeight_four_two_pos`.

## References

* Pui Ho Lam, Hing Cheung So, Cheung Fat Chan, *Arbitrary order of convergence for Riesz
  fractional derivative via central difference method*, arXiv:2108.03772 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval Real

namespace NumericalAnalysis

/-! ### 1. Centered Fractional Binomial Weights and Scaled Kernel -/

/-- Centered fractional binomial weight
$$w_n^{(\alpha)} = \frac{(-1)^n \Gamma(\alpha + 1)}
  {\Gamma(\alpha/2 + n + 1)\,\Gamma(\alpha/2 - n + 1)}$$
of fractional order $\alpha \in \mathbb{R}$ at integer offset $n \in \mathbb{Z}$. -/
@[expose] noncomputable def rieszCentralWeight (α : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * Real.Gamma (α + 1) /
    (Real.Gamma (α / 2 + (n : ℝ) + 1) * Real.Gamma (α / 2 - (n : ℝ) + 1))

/-- Definitional unfolding of `rieszCentralWeight`. -/
theorem rieszCentralWeight_def (α : ℝ) (n : ℤ) :
    rieszCentralWeight α n = (-1 : ℝ) ^ n * Real.Gamma (α + 1) /
      (Real.Gamma (α / 2 + (n : ℝ) + 1) * Real.Gamma (α / 2 - (n : ℝ) + 1)) :=
  rfl

/-- Scaled fractional Riesz central difference kernel
$$K_h^{(\alpha)}(n) = h^{-\alpha} w_n^{(\alpha)}$$
on a uniform mesh of spacing $h \in \mathbb{R}$. -/
@[expose] noncomputable def rieszCentralKernel (α h : ℝ) (n : ℤ) : ℝ :=
  h ^ (-α) * rieszCentralWeight α n

/-- Definitional unfolding of `rieszCentralKernel`. -/
theorem rieszCentralKernel_def (α h : ℝ) (n : ℤ) :
    rieszCentralKernel α h n = h ^ (-α) * rieszCentralWeight α n :=
  rfl

private lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- Even reflection symmetry $w_{-n}^{(\alpha)} = w_n^{(\alpha)}$ for all $\alpha \in \mathbb{R}$
and $n \in \mathbb{Z}$. -/
@[simp]
theorem rieszCentralWeight_neg (α : ℝ) (n : ℤ) :
    rieszCentralWeight α (-n) = rieszCentralWeight α n := by
  simp only [rieszCentralWeight_def, Int.cast_neg, neg_one_zpow_neg]
  congr 1
  rw [mul_comm (Real.Gamma (α / 2 + -(n : ℝ) + 1))]
  ring_nf

/-- Even reflection symmetry $K_h^{(\alpha)}(-n) = K_h^{(\alpha)}(n)$ of the scaled kernel. -/
@[simp]
theorem rieszCentralKernel_neg (α h : ℝ) (n : ℤ) :
    rieszCentralKernel α h (-n) = rieszCentralKernel α h n := by
  simp only [rieszCentralKernel_def, rieszCentralWeight_neg]

/-- Diagonal weight at $n = 0$: $w_0^{(\alpha)} = \Gamma(\alpha + 1) / \Gamma(\alpha / 2 + 1)^2$. -/
@[simp]
theorem rieszCentralWeight_zero (α : ℝ) :
    rieszCentralWeight α 0 = Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2 := by
  simp only [rieszCentralWeight_def, zpow_zero, one_mul, Int.cast_zero, add_zero, sub_zero, sq]

/-- Diagonal entry of the scaled Riesz kernel at $n = 0$. -/
@[simp]
theorem rieszCentralKernel_zero (α h : ℝ) :
    rieszCentralKernel α h 0 =
      h ^ (-α) * (Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2) := by
  simp only [rieszCentralKernel_def, rieszCentralWeight_zero]

/-- At unit mesh spacing $h = 1$, the scaled kernel coincides with `rieszCentralWeight`. -/
@[simp]
theorem rieszCentralKernel_one (α : ℝ) (n : ℤ) :
    rieszCentralKernel α 1 n = rieszCentralWeight α n := by
  simp only [rieszCentralKernel_def, Real.one_rpow, one_mul]

private lemma rieszCentralWeight_zero_order_of_pos {n : ℤ} (hn : 0 < n) :
    rieszCentralWeight 0 n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
  rw [rieszCentralWeight_def]
  have harg : (0 : ℝ) / 2 - (((k + 1 : ℕ) : ℤ) : ℝ) + 1 = -(k : ℝ) := by
    push_cast
    ring
  rw [harg, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

/-- At fractional order $\alpha = 0$, the weights reduce to the Kronecker delta $\delta_{n,0}$. -/
theorem rieszCentralWeight_zero_order (n : ℤ) :
    rieszCentralWeight 0 n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp [rieszCentralWeight_zero]
  · rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · rw [← rieszCentralWeight_neg]
      exact rieszCentralWeight_zero_order_of_pos (neg_pos.mpr hneg)
    · exact absurd rfl hn
    · exact rieszCentralWeight_zero_order_of_pos hpos

/-- At $\alpha = 0$, the diagonal weight equals $1$. -/
theorem rieszCentralWeight_zero_order_zero :
    rieszCentralWeight 0 0 = 1 := by
  rw [rieszCentralWeight_zero_order]
  simp

/-- At $\alpha = 0$, every off-diagonal weight vanishes. -/
theorem rieszCentralWeight_zero_order_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    rieszCentralWeight 0 n = 0 := by
  rw [rieszCentralWeight_zero_order]
  split_ifs with h
  · exact absurd h hn
  · rfl

/-- At $\alpha = 2$, the diagonal weight equals $2$. -/
theorem rieszCentralWeight_two_order_zero :
    rieszCentralWeight 2 0 = 2 := by
  rw [rieszCentralWeight_zero]
  have h3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 2
  have h2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num
  rw [h3, h2]
  norm_num

/-- At $\alpha = 2$, the nearest-neighbor weight at $n = 1$ equals $-1$. -/
@[simp]
theorem rieszCentralWeight_two_order_one :
    rieszCentralWeight 2 1 = -1 := by
  rw [rieszCentralWeight_def]
  have h3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 2
  have harg1 : (2 : ℝ) / 2 + (1 : ℤ) + 1 = (2 : ℝ) + 1 := by norm_num
  have harg2 : (2 : ℝ) / 2 - (1 : ℤ) + 1 = 1 := by norm_num
  rw [harg1, harg2, h3, Real.Gamma_one]
  norm_num

/-- At $\alpha = 2$, the nearest-neighbor weight at $n = -1$ equals $-1$. -/
theorem rieszCentralWeight_two_order_neg_one :
    rieszCentralWeight 2 (-1) = -1 := by
  rw [rieszCentralWeight_neg, rieszCentralWeight_two_order_one]

private lemma rieszCentralWeight_two_order_of_two_le {n : ℤ} (hn : 2 ≤ n) :
    rieszCentralWeight 2 n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 2 : ℕ) := ⟨(n - 2).toNat, by omega⟩
  rw [rieszCentralWeight_def]
  have harg : (2 : ℝ) / 2 - (((k + 2 : ℕ) : ℤ) : ℝ) + 1 = -(k : ℝ) := by
    push_cast
    ring
  rw [harg, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

/-- At $\alpha = 2$, every weight with $|n| \ge 2$ vanishes. -/
theorem rieszCentralWeight_two_order_of_two_le_abs {n : ℤ} (hn : 2 ≤ |n|) :
    rieszCentralWeight 2 n = 0 := by
  rcases le_total 0 n with h0 | h0
  · rw [abs_of_nonneg h0] at hn
    exact rieszCentralWeight_two_order_of_two_le hn
  · rw [abs_of_nonpos h0] at hn
    rw [← rieszCentralWeight_neg]
    exact rieszCentralWeight_two_order_of_two_le hn

/-- At fractional order $\alpha = 2$, the weights reproduce the standard three-point stencil
$(-1, 2, -1)$ for $-\partial_x^2$. -/
theorem rieszCentralWeight_two_order (n : ℤ) :
    rieszCentralWeight 2 n = if n = 0 then 2 else if |n| = 1 then -1 else 0 := by
  split_ifs with hn0 h1
  · subst hn0
    exact rieszCentralWeight_two_order_zero
  · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with rfl | rfl
    · exact rieszCentralWeight_two_order_one
    · exact rieszCentralWeight_two_order_neg_one
  · have h2 : 2 ≤ |n| := by
      rcases le_total 0 n with h0 | h0
      · rw [abs_of_nonneg h0] at h1 ⊢
        omega
      · rw [abs_of_nonpos h0] at h1 ⊢
        omega
    exact rieszCentralWeight_two_order_of_two_le_abs h2

/-- At $\alpha = 2$, the scaled kernel diagonal entry is $2 h^{-2}$. -/
theorem rieszCentralKernel_two_order_zero (h : ℝ) :
    rieszCentralKernel 2 h 0 = 2 * h ^ (-(2 : ℝ)) := by
  rw [rieszCentralKernel_def, rieszCentralWeight_two_order_zero, mul_comm]

/-- At $\alpha = 2$, the scaled kernel nearest-neighbor entry at $n = 1$ is $-h^{-2}$. -/
theorem rieszCentralKernel_two_order_one (h : ℝ) :
    rieszCentralKernel 2 h 1 = -(h ^ (-(2 : ℝ))) := by
  rw [rieszCentralKernel_def, rieszCentralWeight_two_order_one, mul_neg_one]

/-- At $\alpha = 2$, the scaled kernel nearest-neighbor entry at $n = -1$ is $-h^{-2}$. -/
theorem rieszCentralKernel_two_order_neg_one (h : ℝ) :
    rieszCentralKernel 2 h (-1) = -(h ^ (-(2 : ℝ))) := by
  rw [rieszCentralKernel_def, rieszCentralWeight_two_order_neg_one, mul_neg_one]

/-- At $\alpha = 2$, the scaled kernel vanishes for all $|n| \ge 2$. -/
theorem rieszCentralKernel_two_order_of_two_le_abs (h : ℝ) {n : ℤ} (hn : 2 ≤ |n|) :
    rieszCentralKernel 2 h n = 0 := by
  rw [rieszCentralKernel_def, rieszCentralWeight_two_order_of_two_le_abs hn, mul_zero]

/-! ### 2. Three-Term Recurrence, Sign Structure, and Summability -/

/-- Forward recurrence relation for `rieszCentralWeight`: for all $\alpha \in \mathbb{R}$ and
$k \in \mathbb{N}$,
$$w_{k+1}^{(\alpha)} = -\frac{\alpha/2 - k}{\alpha/2 + k + 1} w_k^{(\alpha)}.$$ -/
theorem rieszCentralWeight_succ (α : ℝ) (k : ℕ) :
    rieszCentralWeight α (k + 1) =
      -((α / 2 - (k : ℝ)) / (α / 2 + (k : ℝ) + 1)) * rieszCentralWeight α k := by
  set a : ℝ := α / 2 + (k : ℝ) + 1
  set b : ℝ := α / 2 - (k : ℝ)
  have h1 : α / 2 + ((k + 1 : ℤ) : ℝ) + 1 = a + 1 := by
    simp only [a, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  have h2 : α / 2 - ((k + 1 : ℤ) : ℝ) + 1 = b := by
    simp only [b, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  have h3 : α / 2 + ((k : ℤ) : ℝ) + 1 = a := by
    simp only [a, Int.cast_natCast]
  have h4 : α / 2 - ((k : ℤ) : ℝ) + 1 = b + 1 := by
    simp only [b, Int.cast_natCast]
  have hpow : (-1 : ℝ) ^ ((k + 1 : ℤ)) = -((-1 : ℝ) ^ (k : ℤ)) := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  by_cases ha : a = 0
  · have hb_neg : b = -((2 * k + 1 : ℕ) : ℝ) := by
      have ha' : α / 2 + (k : ℝ) + 1 = 0 := ha
      simp only [b]
      push_cast
      linarith
    rw [rieszCentralWeight_def, rieszCentralWeight_def, h1, h2, h3, h4, ha, hb_neg,
      Real.Gamma_neg_nat_eq_zero, Real.Gamma_zero]
    simp
  · by_cases hb : b = 0
    · rw [rieszCentralWeight_def, rieszCentralWeight_def, h1, h2, hb, Real.Gamma_zero]
      simp
    · rw [rieszCentralWeight_def, rieszCentralWeight_def, h1, h2, h3, h4, hpow,
        Real.Gamma_add_one ha, Real.Gamma_add_one hb]
      field_simp [ha, hb]

/-- Unified two-sided recurrence on $\mathbb{Z}$: for all $\alpha \in \mathbb{R}$ and
$n \in \mathbb{Z}$,
$$(n + \alpha / 2)\,w_n^{(\alpha)} = (n - 1 - \alpha / 2)\,w_{n-1}^{(\alpha)}.$$ -/
theorem rieszCentralWeight_int_recurrence (α : ℝ) (n : ℤ) :
    ((n : ℝ) + α / 2) * rieszCentralWeight α n =
      ((n : ℝ) - 1 - α / 2) * rieszCentralWeight α (n - 1) := by
  rcases le_or_gt 1 n with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hsub : ((k + 1 : ℤ) - 1 : ℤ) = (k : ℤ) := by ring
    rw [hsub, rieszCentralWeight_succ]
    by_cases ha : α / 2 + (k : ℝ) + 1 = 0
    · push_cast
      have h0 : (k : ℝ) + 1 + α / 2 = 0 := by linarith
      rw [h0, zero_mul, rieszCentralWeight_def, Int.cast_natCast, ha, Real.Gamma_zero]
      simp
    · push_cast
      have hden : (k : ℝ) + 1 + α / 2 ≠ 0 := fun h ↦ ha (by linarith)
      have hden' : α / 2 + (k : ℝ) + 1 = (k : ℝ) + 1 + α / 2 := by ring
      rw [hden']
      calc
        ((k : ℝ) + 1 + α / 2) * (-((α / 2 - (k : ℝ)) / ((k : ℝ) + 1 + α / 2)) *
            rieszCentralWeight α ↑k)
          = -(((k : ℝ) + 1 + α / 2) * ((α / 2 - (k : ℝ)) / ((k : ℝ) + 1 + α / 2))) *
              rieszCentralWeight α ↑k := by ring
        _ = -(α / 2 - (k : ℝ)) * rieszCentralWeight α ↑k := by
            rw [mul_div_cancel₀ _ hden]
        _ = ((k : ℝ) + 1 - 1 - α / 2) * rieszCentralWeight α ↑k := by ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    subst hk
    have hsub : (-(k : ℤ) - 1 : ℤ) = -((k + 1 : ℤ)) := by ring
    rw [hsub, rieszCentralWeight_neg, rieszCentralWeight_neg, rieszCentralWeight_succ]
    by_cases ha : α / 2 + (k : ℝ) + 1 = 0
    · have hb_neg : α / 2 - (k : ℝ) = -((2 * k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      rw [rieszCentralWeight_def, Int.cast_natCast, hb_neg, ha]
      simp
    · push_cast
      have hden : (k : ℝ) + 1 + α / 2 ≠ 0 := fun h ↦ ha (by linarith)
      have hden' : α / 2 + (k : ℝ) + 1 = (k : ℝ) + 1 + α / 2 := by ring
      rw [hden']
      calc
        (-(k : ℝ) + α / 2) * rieszCentralWeight α ↑k
          = ((k : ℝ) + 1 + α / 2) * ((α / 2 - (k : ℝ)) / ((k : ℝ) + 1 + α / 2)) *
              rieszCentralWeight α ↑k := by
            rw [mul_div_cancel₀ _ hden]
            ring
        _ = (-(k : ℝ) - 1 - α / 2) *
              (-((α / 2 - (k : ℝ)) / ((k : ℝ) + 1 + α / 2)) * rieszCentralWeight α ↑k) := by
            ring

/-- For every $\alpha > 0$, the diagonal weight $w_0^{(\alpha)}$ is strictly positive. -/
theorem rieszCentralWeight_zero_pos {α : ℝ} (hα : 0 < α) :
    0 < rieszCentralWeight α 0 := by
  rw [rieszCentralWeight_zero]
  have h1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma rieszCentralWeight_nat_succ_neg {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (k : ℕ) :
    rieszCentralWeight α ((k : ℤ) + 1) < 0 := by
  induction k with
  | zero =>
    rw [rieszCentralWeight_succ]
    have hw0 := rieszCentralWeight_zero_pos hα₀
    have hpos : 0 < (α / 2 - (0 : ℝ)) / (α / 2 + (0 : ℝ) + 1) := by
      simp only [sub_zero, add_zero]
      positivity
    simpa using mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hw0
  | succ k ih =>
    rw [rieszCentralWeight_succ]
    have hnum : α / 2 - ((k + 1 : ℕ) : ℝ) < 0 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : 0 < α / 2 + ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hfac : 0 < -((α / 2 - ((k + 1 : ℕ) : ℝ)) / (α / 2 + ((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [← neg_div]
      exact div_pos (neg_pos.mpr hnum) hden
    have ih' : rieszCentralWeight α ((k + 1 : ℕ) : ℤ) < 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using ih
    exact mul_neg_of_pos_of_neg hfac ih'

/-- For every $0 < \alpha < 2$ and every nonzero integer offset $n \ne 0$, the centered fractional
weight $w_n^{(\alpha)}$ is strictly negative. -/
theorem rieszCentralWeight_neg_of_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) {n : ℤ} (hn : n ≠ 0) :
    rieszCentralWeight α n < 0 := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    rw [hk, rieszCentralWeight_neg]
    exact rieszCentralWeight_nat_succ_neg hα₀ hα₂ k
  · exact absurd rfl hn
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [hk]
    exact rieszCentralWeight_nat_succ_neg hα₀ hα₂ k

private lemma bernoulli_rpow_neg_step {p t : ℝ} (hp : 1 ≤ p) (ht0 : -1 < t) (ht1 : t ≤ 0) :
    1 + p * t ≤ (1 + t) ^ p := by
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ p - (1 + p * s)
  have hderiv : ∀ s ∈ Ioc (-1 : ℝ) 0,
      HasDerivAt g (p * (1 + s) ^ (p - 1) - p) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (1 * p * (1 + s) ^ (p - 1)) s :=
      ((hasDerivAt_id s).const_add 1).rpow_const (Or.inl h1s.ne')
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + p * x) (p * 1) s :=
      ((hasDerivAt_id s).const_mul p).const_add 1
    convert hpow.sub hlin using 1
    ring
  have hantitone : AntitoneOn g (Ioc (-1 : ℝ) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1 : ℝ) 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ ?_
      exact Or.inl (by linarith [hs.1] : 1 + s ≠ 0)
    · intro s hs
      rw [interior_Ioc] at hs
      exact (hderiv s (Ioo_subset_Ioc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      rw [(hderiv s (Ioo_subset_Ioc_self hs)).deriv]
      have h1s : 0 < 1 + s := by linarith [hs.1]
      have hle : (1 + s) ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one h1s.le (by linarith [hs.2]) (by linarith)
      nlinarith
  have hmem_t : t ∈ Ioc (-1 : ℝ) 0 := ⟨ht0, ht1⟩
  have hmem_0 : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have hg := hantitone hmem_t hmem_0 ht1
  simp only [g, add_zero, Real.one_rpow, mul_zero, sub_self, sub_nonneg] at hg
  exact hg

private lemma ratio_le_rpow_step {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ((k : ℝ) - α / 2) / ((k : ℝ) + 1 + α / 2) ≤
      (((k : ℝ) + α / 2) / ((k : ℝ) + 1 + α / 2)) ^ (1 + α) := by
  set x : ℝ := (k : ℝ) + α / 2
  have hx : 0 < x := by positivity
  have hx1 : 0 < x + 1 := by linarith
  have ht0 : -1 < -(1 / (x + 1)) := by
    have hlt1 : 1 / (x + 1) < 1 := by
      rw [div_lt_iff₀ hx1]
      linarith
    linarith
  have ht1 : -(1 / (x + 1)) ≤ 0 := by
    have hnonneg : 0 ≤ 1 / (x + 1) := by positivity
    linarith
  have hbern := bernoulli_rpow_neg_step (p := 1 + α) (t := -(1 / (x + 1))) (by linarith) ht0 ht1
  have hfrac : 1 + (-(1 / (x + 1))) = x / (x + 1) := by
    field_simp [hx1.ne']
    ring
  have hlhs : 1 + (1 + α) * (-(1 / (x + 1))) = ((k : ℝ) - α / 2) / ((k : ℝ) + 1 + α / 2) := by
    simp only [x]
    field_simp [hx1.ne']
    ring
  have hrhs : x / (x + 1) = ((k : ℝ) + α / 2) / ((k : ℝ) + 1 + α / 2) := by
    simp only [x]
    ring
  rw [hlhs, hfrac, hrhs] at hbern
  exact hbern

private lemma weighted_abs_rieszCentralWeight_antitone {α : ℝ} (hα : 0 < α) (K : ℕ)
    (hK : α / 2 ≤ (K : ℝ)) (m : ℕ) :
    (((K + m : ℕ) : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α (K + m : ℕ)| ≤
      ((K : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α (K : ℕ)| := by
  induction m with
  | zero => simp
  | succ m ih =>
    set k : ℕ := K + m
    have hk : α / 2 ≤ (k : ℝ) := by
      have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_add_right K m)
      linarith
    have hden_pos : 0 < α / 2 + (k : ℝ) + 1 := by positivity
    have hstep : |rieszCentralWeight α ((k + 1 : ℕ) : ℤ)| =
        (((k : ℝ) - α / 2) / ((k : ℝ) + 1 + α / 2)) * |rieszCentralWeight α (k : ℤ)| := by
      rw [Nat.cast_add, Nat.cast_one, rieszCentralWeight_succ, abs_mul, abs_neg, abs_div,
        abs_of_nonpos (sub_nonpos.mpr hk), neg_sub, abs_of_pos hden_pos]
      ring
    have hbase : 0 < ((k : ℝ) + 1 + α / 2) ^ (1 + α) := Real.rpow_pos_of_pos (by positivity) _
    have hdiv :
        (((k : ℝ) + α / 2) / ((k : ℝ) + 1 + α / 2)) ^ (1 + α) =
          ((k : ℝ) + α / 2) ^ (1 + α) / ((k : ℝ) + 1 + α / 2) ^ (1 + α) :=
      Real.div_rpow (by positivity) (by positivity) (1 + α)
    have hmul :
        (((k + 1 : ℕ) : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α ((k + 1 : ℕ) : ℤ)| ≤
          ((k : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α (k : ℤ)| := by
      rw [hstep, show ((k + 1 : ℕ) : ℝ) + α / 2 = (k : ℝ) + 1 + α / 2 by push_cast; ring]
      calc
        ((k : ℝ) + 1 + α / 2) ^ (1 + α) *
            ((((k : ℝ) - α / 2) / ((k : ℝ) + 1 + α / 2)) * |rieszCentralWeight α (k : ℤ)|)
          ≤ ((k : ℝ) + 1 + α / 2) ^ (1 + α) *
              ((((k : ℝ) + α / 2) / ((k : ℝ) + 1 + α / 2)) ^ (1 + α) *
                |rieszCentralWeight α (k : ℤ)|) := by
            gcongr
            exact ratio_le_rpow_step hα k
        _ = ((k : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α (k : ℤ)| := by
            rw [hdiv, ← mul_assoc]
            exact congrArg (· * |rieszCentralWeight α (k : ℤ)|) (mul_div_cancel₀ _ hbase.ne')
    have hmul' :
        (((K + (m + 1) : ℕ) : ℝ) + α / 2) ^ (1 + α) *
          |rieszCentralWeight α ((K + (m + 1) : ℕ) : ℤ)| ≤
          ((k : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α (k : ℤ)| := by
      simpa [k, Nat.add_assoc] using hmul
    exact hmul'.trans ih

/-- Polynomial decay bound: for every $\alpha > 0$, there exists $C > 0$ such that
$|w_n^{(\alpha)}| \le C / |n|^{1 + \alpha}$ for all $n \ne 0$. -/
theorem abs_rieszCentralWeight_le {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → |rieszCentralWeight α n| ≤ C / (|n| : ℝ) ^ (1 + α) := by
  let K : ℕ := Nat.ceil (α / 2) + 1
  have hK : α / 2 ≤ (K : ℝ) := by
    have := Nat.le_ceil (α / 2)
    push_cast [K]
    linarith
  let M0 : ℝ := ((K : ℝ) + α / 2) ^ (1 + α) * |rieszCentralWeight α (K : ℕ)|
  let C : ℝ :=
    M0 + ∑ j ∈ Finset.range K, ((j : ℝ) ^ (1 + α) * |rieszCentralWeight α (j : ℕ)|) + 1
  have hC : 0 < C := by
    have hM0 : 0 ≤ M0 := by positivity
    have hsum : 0 ≤
        ∑ j ∈ Finset.range K, ((j : ℝ) ^ (1 + α) * |rieszCentralWeight α (j : ℕ)|) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have h_nat (m : ℕ) (hm : m ≠ 0) :
      |rieszCentralWeight α (m : ℤ)| ≤ C / (m : ℝ) ^ (1 + α) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hm_pos _
    rw [le_div_iff₀ hpow_pos, mul_comm]
    rcases lt_or_ge m K with hlt | hge
    · have hterm : (m : ℝ) ^ (1 + α) * |rieszCentralWeight α (m : ℤ)| ≤
          ∑ j ∈ Finset.range K, ((j : ℝ) ^ (1 + α) * |rieszCentralWeight α (j : ℕ)|) :=
        Finset.single_le_sum
          (f := fun j : ℕ ↦ (j : ℝ) ^ (1 + α) * |rieszCentralWeight α (j : ℕ)|)
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr hlt)
      have hM0 : 0 ≤ M0 := by positivity
      linarith
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, m = K + d := ⟨m - K, by omega⟩
      subst hd
      have h1 : ((K + d : ℕ) : ℝ) ^ (1 + α) ≤ (((K + d : ℕ) : ℝ) + α / 2) ^ (1 + α) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have h2 := weighted_abs_rieszCentralWeight_antitone hα K hK d
      have hsum : 0 ≤
          ∑ j ∈ Finset.range K, ((j : ℝ) ^ (1 + α) * |rieszCentralWeight α (j : ℕ)|) :=
        Finset.sum_nonneg fun j _ ↦ by positivity
      calc
        ((K + d : ℕ) : ℝ) ^ (1 + α) * |rieszCentralWeight α ((K + d : ℕ) : ℤ)|
          ≤ (((K + d : ℕ) : ℝ) + α / 2) ^ (1 + α) *
              |rieszCentralWeight α ((K + d : ℕ) : ℤ)| := by gcongr
        _ ≤ M0 := h2
        _ ≤ C := by linarith
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have habs : |(((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ))| = ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_neg, abs_of_pos (by positivity)]
    rw [rieszCentralWeight_neg, habs]
    exact h_nat (m + 1) (Nat.succ_ne_zero m)
  · exact absurd rfl hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have habs : |(((m + 1 : ℕ) : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_of_pos (by positivity)]
    rw [habs]
    exact h_nat (m + 1) (Nat.succ_ne_zero m)

/-- For every $\alpha > 0$, the sequence $(w_n^{(\alpha)})_{n \in \mathbb{Z}}$ is summable in
$\mathbb{R}$. -/
theorem summable_rieszCentralWeight {α : ℝ} (hα : 0 < α) :
    Summable (rieszCentralWeight α) := by
  obtain ⟨C, _, hbound⟩ := abs_rieszCentralWeight_le hα
  have hnat_base : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ (1 + α)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hnat : Summable (fun m : ℕ ↦ rieszCentralWeight α (m : ℤ)) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ ↦ C * (1 / (m : ℝ) ^ (1 + α)))
      (hnat_base.mul_left C) ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hm' := hbound (m : ℤ) (Int.natCast_ne_zero.mpr hm)
    simp only [Int.cast_natCast, abs_of_pos hm_pos] at hm'
    rw [Real.norm_eq_abs, mul_one_div]
    exact hm'
  refine Summable.of_nat_of_neg hnat ?_
  simpa only [rieszCentralWeight_neg] using hnat

/-- For every $\alpha > 0$, the sequence $(w_n^{(\alpha)})_{n \in \mathbb{Z}}$ is absolutely
summable ($\ell^1(\mathbb{Z})$). -/
theorem summable_norm_rieszCentralWeight {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℤ ↦ ‖rieszCentralWeight α n‖) :=
  (summable_rieszCentralWeight hα).norm

/-- For every $\alpha > 0$ and $h \in \mathbb{R}$, the scaled Riesz kernel
$(K_h^{(\alpha)}(n))_{n \in \mathbb{Z}}$ is summable. -/
theorem summable_rieszCentralKernel {α : ℝ} (hα : 0 < α) (h : ℝ) :
    Summable (rieszCentralKernel α h) := by
  have h1 : Summable (fun n : ℤ ↦ h ^ (-α) * rieszCentralWeight α n) :=
    (summable_rieszCentralWeight hα).mul_left (h ^ (-α))
  exact h1

/-- Zero-mean conservation law: for every $\alpha > 0$,
$$\sum_{n \in \mathbb{Z}} w_n^{(\alpha)} = 0.$$ -/
theorem tsum_rieszCentralWeight_eq_zero {α : ℝ} (hα : 0 < α) :
    ∑' n : ℤ, rieszCentralWeight α n = 0 := by
  obtain ⟨C, _, hbound⟩ := abs_rieszCentralWeight_le hα
  let a : ℤ → ℝ := fun n ↦ ((n : ℝ) - α / 2) * rieszCentralWeight α n
  have htele : ∀ n : ℤ, α * rieszCentralWeight α n = a (n - 1) - a n := by
    intro n
    have hrec := rieszCentralWeight_int_recurrence α n
    simp only [a, Int.cast_sub, Int.cast_one]
    linarith
  have ha_tendsto_top : Tendsto (fun M : ℕ ↦ a (M : ℤ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun M : ℕ ↦ (1 + α / 2) * C * ((M : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa [Function.comp_def] using h1.const_mul ((1 + α / 2) * C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_one : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have hw := hbound (M : ℤ) (Int.natCast_ne_zero.mpr (by omega))
    simp only [Int.cast_natCast, abs_of_pos hM_pos] at hw
    have habs_lin : |(M : ℝ) - α / 2| ≤ (1 + α / 2) * (M : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    have hpow_split : (M : ℝ) ^ (1 + α) = (M : ℝ) * (M : ℝ) ^ α := by
      rw [Real.rpow_add hM_pos, Real.rpow_one]
    rw [Real.norm_eq_abs]
    calc
      |a (M : ℤ)| = |(M : ℝ) - α / 2| * |rieszCentralWeight α (M : ℤ)| := by
        simp [a, abs_mul]
      _ ≤ ((1 + α / 2) * (M : ℝ)) * (C / (M : ℝ) ^ (1 + α)) := by gcongr
      _ = (1 + α / 2) * C * ((M : ℝ) ^ α)⁻¹ := by
        rw [hpow_split]
        field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hM_pos α).ne']
  have ha_tendsto_neg : Tendsto (fun M : ℕ ↦ a (-((M + 1 : ℕ) : ℤ))) atTop (𝓝 0) := by
    have hneg_eq : ∀ M : ℕ, a (-((M + 1 : ℕ) : ℤ)) =
        -(((M + 1 : ℕ) : ℝ) + α / 2) * rieszCentralWeight α ((M + 1 : ℕ) : ℤ) := by
      intro M
      simp only [a, Int.cast_neg, Int.cast_natCast, rieszCentralWeight_neg]
      ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom :
        Tendsto (fun M : ℕ ↦ (1 + α / 2) * C * (((M + 1 : ℕ) : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
      have hshift : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa using (((tendsto_rpow_atTop hα).comp hshift).inv_tendsto_atTop).const_mul
        ((1 + α / 2) * C)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards with M
    rw [hneg_eq]
    have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hM_one : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos M)
    have hw := hbound ((M + 1 : ℕ) : ℤ) (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero M))
    simp only [Int.cast_natCast, abs_of_pos hM_pos] at hw
    have habs_lin : |-(((M + 1 : ℕ) : ℝ) + α / 2)| ≤ (1 + α / 2) * ((M + 1 : ℕ) : ℝ) := by
      rw [abs_neg, abs_of_pos (by positivity)]
      nlinarith
    have hpow_split : ((M + 1 : ℕ) : ℝ) ^ (1 + α) =
        ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ α := by
      rw [Real.rpow_add hM_pos, Real.rpow_one]
    rw [Real.norm_eq_abs]
    calc
      |-(((M + 1 : ℕ) : ℝ) + α / 2) * rieszCentralWeight α ((M + 1 : ℕ) : ℤ)|
        = |-(((M + 1 : ℕ) : ℝ) + α / 2)| * |rieszCentralWeight α ((M + 1 : ℕ) : ℤ)| := by
          simp [abs_mul]
      _ ≤ ((1 + α / 2) * ((M + 1 : ℕ) : ℝ)) * (C / ((M + 1 : ℕ) : ℝ) ^ (1 + α)) := by gcongr
      _ = (1 + α / 2) * C * (((M + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
          rw [hpow_split]
          field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hM_pos α).ne']
  have hpart : ∀ M : ℕ,
      α * ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), rieszCentralWeight α n =
        a (-((M + 1 : ℕ) : ℤ)) - a (M : ℤ) := by
    intro M
    rw [Finset.mul_sum]
    simp_rw [htele]
    induction M with
    | zero =>
      simp
    | succ M ih =>
      have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ))
            (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
        omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
      have hsub1 : (-((M + 1 : ℕ) : ℤ) - 1 : ℤ) = -((M + 2 : ℕ) : ℤ) := by push_cast; ring
      have hsub2 : (((M + 1 : ℕ) : ℤ) - 1 : ℤ) = (M : ℤ) := by push_cast; ring
      rw [hsub1, hsub2]
      ring
  have hexh : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    refine Filter.tendsto_atTop_finset_of_monotone (fun M N hMN ↦ ?_) (fun z ↦ ?_)
    · exact Finset.Icc_subset_Icc (Int.neg_le_neg (Int.ofNat_le.mpr hMN)) (Int.ofNat_le.mpr hMN)
    · exact ⟨z.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsum_tendsto : Tendsto
      (fun M : ℕ ↦ α * ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), rieszCentralWeight α n)
      atTop (𝓝 (α * ∑' n : ℤ, rieszCentralWeight α n)) :=
    ((summable_rieszCentralWeight hα).hasSum.comp hexh).const_mul α
  have hdiff_tendsto :
      Tendsto (fun M : ℕ ↦ a (-((M + 1 : ℕ) : ℤ)) - a (M : ℤ)) atTop (𝓝 0) := by
    simpa using ha_tendsto_neg.sub ha_tendsto_top
  simp_rw [hpart] at hsum_tendsto
  have heq : α * ∑' n : ℤ, rieszCentralWeight α n = 0 :=
    tendsto_nhds_unique hsum_tendsto hdiff_tendsto
  exact (mul_eq_zero.mp heq).resolve_left hα.ne'

/-- Zero-mean conservation law for the scaled kernel:
$\sum_{n \in \mathbb{Z}} K_h^{(\alpha)}(n) = 0$ for all $\alpha > 0$ and $h \in \mathbb{R}$. -/
theorem tsum_rieszCentralKernel_eq_zero {α : ℝ} (hα : 0 < α) (h : ℝ) :
    ∑' n : ℤ, rieszCentralKernel α h n = 0 := by
  simp only [rieszCentralKernel_def, tsum_mul_left, tsum_rieszCentralWeight_eq_zero hα, mul_zero]

/-! ### 3. Fourier Generating Identity and Scaled Sinc Frequency Response -/

private noncomputable def rieszSymbolReal (α θ : ℝ) : ℝ :=
  |2 * Real.sin (θ / 2)| ^ α

private lemma rieszSymbolReal_periodic (α : ℝ) :
    Function.Periodic (rieszSymbolReal α) (2 * Real.pi) := by
  intro θ
  simp only [rieszSymbolReal]
  have harg : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  rw [harg, Real.sin_add_pi, mul_neg, abs_neg]

private lemma rieszSymbolReal_even (α θ : ℝ) :
    rieszSymbolReal α (-θ) = rieszSymbolReal α θ := by
  simp only [rieszSymbolReal, neg_div, Real.sin_neg, mul_neg, abs_neg]

private lemma continuous_rieszSymbolReal {α : ℝ} (hα : 0 < α) :
    Continuous (rieszSymbolReal α) :=
  ((continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).abs).rpow_const
    fun _ ↦ Or.inr hα.le

private lemma integral_sin_rpow_half_pi {α : ℝ} (hα : 0 < α) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ α =
      (1 / 2 : ℝ) * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
    (by linarith : (0 : ℝ) < (α + 1) / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hchart :
      (fun u : ℝ ↦ (Real.sin u) ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hupi⟩, rfl⟩
      have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
      have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hupi⟩
      refine ⟨sq_pos_of_pos hs, ?_⟩
      nlinarith [Real.sin_sq_add_cos_sq u, sq_pos_of_pos hc]
    · rintro ⟨ht0, ht1⟩
      have hsqrt1 : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt ht0.le ht1
      refine ⟨Real.arcsin (Real.sqrt t), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ht0)
      · exact Real.arcsin_lt_pi_div_two.mpr hsqrt1
      · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg t]) hsqrt1.le, Real.sq_sqrt ht0.le]
  have hinj : InjOn (fun u : ℝ ↦ (Real.sin u) ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hs1 : 0 ≤ Real.sin u₁ := (Real.sin_pos_of_pos_of_lt_pi hu₁.1 (by linarith [hu₁.2])).le
    have hs2 : 0 ≤ Real.sin u₂ := (Real.sin_pos_of_pos_of_lt_pi hu₂.1 (by linarith [hu₂.2])).le
    have hsin : Real.sin u₁ = Real.sin u₂ := (sq_eq_sq₀ hs1 hs2).mp heq
    exact Real.injOn_sin ⟨by linarith [hu₁.1], hu₁.2.le⟩ ⟨by linarith [hu₂.1], hu₂.2.le⟩ hsin
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun x : ℝ ↦ (Real.sin x) ^ 2) (2 * Real.sin u * Real.cos u)
        (Ioo (0 : ℝ) (Real.pi / 2)) u := by
    intro u _
    have h := ((Real.hasDerivAt_sin u).pow 2).hasDerivWithinAt (s := Ioo 0 (Real.pi / 2))
    convert h using 1
    ring
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hchart,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj] at hbeta
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ |2 * Real.sin u * Real.cos u| •
        (((Real.sin u) ^ 2) ^ ((α + 1) / 2 - 1) * (1 - (Real.sin u) ^ 2) ^ ((1 / 2 : ℝ) - 1)))
      (fun u : ℝ ↦ 2 * (Real.sin u) ^ α) (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro u hu
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2])
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
    have h1s : 1 - (Real.sin u) ^ 2 = (Real.cos u) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u]
    have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by positivity), h1s,
      ← Real.rpow_natCast (Real.sin u) 2, ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast (Real.cos u) 2, ← Real.rpow_mul hc.le, htwo]
    have hexp1 : (2 : ℝ) * ((α + 1) / 2 - 1) = α - 1 := by ring
    have hexp2 : (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 := by ring
    rw [hexp1, hexp2, Real.rpow_sub_one hs.ne', Real.rpow_neg_one]
    field_simp [hs.ne', hc.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul] at hbeta
  linarith

private lemma half_pi_cos_integral_base {α : ℝ} (hα : 0 < α) :
    (2 / Real.pi) *
      ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (0 : ℕ) * u) =
      rieszCentralWeight α 0 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  have hsplit : ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α =
      (2 : ℝ) ^ α * ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ α := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2])
    exact Real.mul_rpow zero_le_two hs
  rw [hsplit, integral_sin_rpow_half_pi hα, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hdup := Real.Gamma_mul_Gamma_add_half ((α + 1) / 2)
  have harg1 : (α + 1) / 2 + 1 / 2 = α / 2 + 1 := by ring
  have harg2 : 2 * ((α + 1) / 2) = α + 1 := by ring
  have harg3 : 1 - 2 * ((α + 1) / 2) = -α := by ring
  rw [harg3, harg2, harg1, Real.rpow_neg zero_le_two] at hdup
  have hΓhalf : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2pow : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
  have hpi : Real.pi ≠ 0 := hpi_pos.ne'
  rw [rieszCentralWeight_zero, sq, harg1, mul_comm (Real.Gamma ((α + 1) / 2)) (√Real.pi)]
  calc
    (2 / Real.pi) * ((2 : ℝ) ^ α * ((1 / 2) * (√Real.pi * Real.Gamma ((α + 1) / 2) /
        Real.Gamma (α / 2 + 1))))
      = ((2 : ℝ) ^ α * (√Real.pi * (Real.Gamma ((α + 1) / 2) * Real.Gamma (α / 2 + 1)))) /
          (Real.pi * (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1))) := by
        field_simp [hpi, hΓhalf]
    _ = ((2 : ℝ) ^ α * (√Real.pi * (Real.Gamma (α + 1) * ((2 : ℝ) ^ α)⁻¹ * √Real.pi))) /
          (Real.pi * (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1))) := by
        rw [hdup]
    _ = Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1)) := by
        have hsqrt : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
        calc
          ((2 : ℝ) ^ α * (√Real.pi * (Real.Gamma (α + 1) * ((2 : ℝ) ^ α)⁻¹ * √Real.pi))) /
              (Real.pi * (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1)))
            = (((2 : ℝ) ^ α * ((2 : ℝ) ^ α)⁻¹) * (√Real.pi * √Real.pi) * Real.Gamma (α + 1)) /
                (Real.pi * (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1))) := by ring
          _ = (1 * Real.pi * Real.Gamma (α + 1)) /
                (Real.pi * (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1))) := by
              rw [mul_inv_cancel₀ h2pow, hsqrt]
          _ = Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1) * Real.Gamma (α / 2 + 1)) := by
              field_simp [hpi, hΓhalf]

private lemma half_pi_cos_integral_rec {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ((k : ℝ) + 1 + α / 2) *
      (∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) =
    ((k : ℝ) - α / 2) *
      (∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (k : ℝ) * u)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let F : ℝ → ℝ := fun u ↦ (Real.sin u) ^ (α + 1) * Real.cos (((2 * k + 1 : ℕ) : ℝ) * u)
  let f : ℝ → ℝ := fun u ↦ (Real.sin u) ^ α *
    (((k : ℝ) + 1 + α / 2) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u) -
      ((k : ℝ) - α / 2) * Real.cos (2 * (k : ℝ) * u))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (f u) u := by
    intro u hu
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])
    have h1 : HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ (α + 1))
        (Real.cos u * (α + 1) * (Real.sin u) ^ ((α + 1) - 1)) u :=
      (Real.hasDerivAt_sin u).rpow_const (Or.inr (by linarith : 1 ≤ α + 1))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (((2 * k + 1 : ℕ) : ℝ) * x))
        (-Real.sin (((2 * k + 1 : ℕ) : ℝ) * u) * (((2 * k + 1 : ℕ) : ℝ) * 1)) u :=
      (Real.hasDerivAt_cos (((2 * k + 1 : ℕ) : ℝ) * u)).comp u
        ((hasDerivAt_id u).const_mul ((2 * k + 1 : ℕ) : ℝ))
    refine (h1.mul h2).congr_deriv ?_
    have hα1 : (α + 1) - 1 = α := add_sub_cancel_right α 1
    have hsin_pow : (Real.sin u) ^ (α + 1) = (Real.sin u) ^ α * Real.sin u :=
      Real.rpow_add_one' hsin_nn (by linarith)
    have hcos_prod :
        2 * Real.cos u * Real.cos (((2 * k + 1 : ℕ) : ℝ) * u) =
          Real.cos (2 * (k : ℝ) * u) + Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u) := by
      have ha : u - ((2 * k + 1 : ℕ) : ℝ) * u = -(2 * (k : ℝ) * u) := by
        push_cast
        ring
      have hb : u + ((2 * k + 1 : ℕ) : ℝ) * u = 2 * ((k + 1 : ℕ) : ℝ) * u := by
        push_cast
        ring
      have h := Real.two_mul_cos_mul_cos u (((2 * k + 1 : ℕ) : ℝ) * u)
      rw [ha, hb, Real.cos_neg] at h
      exact h
    have hsin_prod :
        2 * Real.sin u * Real.sin (((2 * k + 1 : ℕ) : ℝ) * u) =
          Real.cos (2 * (k : ℝ) * u) - Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u) := by
      have ha : u - ((2 * k + 1 : ℕ) : ℝ) * u = -(2 * (k : ℝ) * u) := by
        push_cast
        ring
      have hb : u + ((2 * k + 1 : ℕ) : ℝ) * u = 2 * ((k + 1 : ℕ) : ℝ) * u := by
        push_cast
        ring
      have h := Real.two_mul_sin_mul_sin u (((2 * k + 1 : ℕ) : ℝ) * u)
      rw [ha, hb, Real.cos_neg] at h
      exact h
    simp only [f, hα1, hsin_pow]
    push_cast at hcos_prod hsin_prod ⊢
    linear_combination
      ((α + 1) / 2 * (Real.sin u) ^ α) * hcos_prod -
        (((2 * (k : ℝ) + 1) / 2) * (Real.sin u) ^ α) * hsin_prod
  have hsin_cont : Continuous fun u : ℝ ↦ (Real.sin u) ^ α :=
    Real.continuous_sin.rpow_const fun _ ↦ Or.inr hα.le
  have hint : IntervalIntegrable f volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact hsin_cont.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by
    simp [F, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  have hFpi : F (Real.pi / 2) = 0 := by
    have hcos_odd : Real.cos (((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
      have harg : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by
        push_cast
        ring
      rw [harg, Real.cos_add_pi_div_two]
      simp
    simp only [F, hcos_odd, mul_zero]
  rw [hF0, hFpi, sub_zero] at hftc
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ (Real.sin u) ^ α *
        (((k : ℝ) + 1 + α / 2) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)))
      volume 0 (Real.pi / 2) :=
    (hsin_cont.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (Real.sin u) ^ α * (((k : ℝ) - α / 2) * Real.cos (2 * (k : ℝ) * u)))
      volume 0 (Real.pi / 2) :=
    (hsin_cont.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hsub :
      ∫ u in (0 : ℝ)..(Real.pi / 2), f u =
        ((k : ℝ) + 1 + α / 2) *
          (∫ u in (0 : ℝ)..(Real.pi / 2),
            (Real.sin u) ^ α * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) -
        ((k : ℝ) - α / 2) *
          (∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ α * Real.cos (2 * (k : ℝ) * u)) := by
    have h1 := intervalIntegral.integral_sub hint1 hint2
    have h2 : (fun u : ℝ ↦
        (Real.sin u) ^ α * (((k : ℝ) + 1 + α / 2) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) -
        (Real.sin u) ^ α * (((k : ℝ) - α / 2) * Real.cos (2 * (k : ℝ) * u))) = f := by
      ext u
      simp [f, mul_sub]
    rw [h2] at h1
    rw [h1,
      show (fun u : ℝ ↦
        (Real.sin u) ^ α * (((k : ℝ) + 1 + α / 2) * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u))) =
        fun u : ℝ ↦
          ((k : ℝ) + 1 + α / 2) * ((Real.sin u) ^ α * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) by
          ext u; ring,
      show (fun u : ℝ ↦ (Real.sin u) ^ α * (((k : ℝ) - α / 2) * Real.cos (2 * (k : ℝ) * u))) =
        fun u : ℝ ↦ ((k : ℝ) - α / 2) * ((Real.sin u) ^ α * Real.cos (2 * (k : ℝ) * u)) by
          ext u; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsin_eq :
      ((k : ℝ) + 1 + α / 2) *
        (∫ u in (0 : ℝ)..(Real.pi / 2),
          (Real.sin u) ^ α * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u)) =
      ((k : ℝ) - α / 2) *
        (∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ α * Real.cos (2 * (k : ℝ) * u)) := by
    linarith [hftc, hsub]
  have hscale : ∀ m : ℕ,
      ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (m : ℝ) * u) =
        (2 : ℝ) ^ α *
          ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ α * Real.cos (2 * (m : ℝ) * u) := by
    intro m
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
    have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2])
    rw [Real.mul_rpow zero_le_two hs]
    ring
  rw [hscale (k + 1), hscale k]
  linear_combination (2 : ℝ) ^ α * hsin_eq

private lemma half_pi_cos_integral_eq_weight {α : ℝ} (hα : 0 < α) (n : ℤ) :
    (2 / Real.pi) *
      ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (n : ℝ) * u) =
      rieszCentralWeight α n := by
  have hnat : ∀ m : ℕ,
      (2 / Real.pi) *
        ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (m : ℝ) * u) =
        rieszCentralWeight α (m : ℤ) := by
    intro m
    induction m with
    | zero => exact half_pi_cos_integral_base hα
    | succ k ih =>
      have hden : (k : ℝ) + 1 + α / 2 ≠ 0 := by positivity
      have hrec := half_pi_cos_integral_rec hα k
      have hstep :
          ∫ u in (0 : ℝ)..(Real.pi / 2),
            (2 * Real.sin u) ^ α * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u) =
            -(((α / 2 - (k : ℝ)) / (α / 2 + (k : ℝ) + 1))) *
              ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (k : ℝ) * u) := by
        have hden' : α / 2 + (k : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hden, hden'] at hrec ⊢
        linarith
      rw [hstep, Nat.cast_add, Nat.cast_one, rieszCentralWeight_succ]
      linear_combination -((α / 2 - (k : ℝ)) / (α / 2 + (k : ℝ) + 1)) * ih
  rcases le_total 0 n with h0 | h0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    exact hnat m
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [rieszCentralWeight_neg]
    simpa [Real.cos_neg] using hnat m

/-- Fourier coefficient representation of the centered fractional weights on $[-\pi, \pi]$:
for every $\alpha > 0$ and $n \in \mathbb{Z}$,
$$w_n^{(\alpha)} = \frac{1}{2\pi} \int_{-\pi}^{\pi}
  e^{-i n \theta} |2\sin(\theta/2)|^\alpha \, d\theta.$$ -/
theorem rieszCentralWeight_eq_fourierCoeff {α : ℝ} (hα : 0 < α) (n : ℤ) :
    (rieszCentralWeight α n : ℂ) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_cont : Continuous fun θ : ℝ ↦ rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) :=
    (continuous_rieszSymbolReal hα).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsin_cont : Continuous fun θ : ℝ ↦ rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ) :=
    (continuous_rieszSymbolReal hα).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ))
      volume (-Real.pi) Real.pi :=
    hcos_cont.intervalIntegrable _ _
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ))
      volume (-Real.pi) Real.pi :=
    hsin_cont.intervalIntegrable _ _
  have hint_cos_c : IntervalIntegrable
      (fun θ : ℝ ↦ ((rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp hcos_cont).intervalIntegrable _ _
  have hint_sin_c : IntervalIntegrable
      (fun θ : ℝ ↦ ((rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp hsin_cont).intervalIntegrable _ _
  have hsplit :
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((rieszSymbolReal α θ : ℝ) : ℂ) =
      ((∫ θ in (-Real.pi)..Real.pi, rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) -
        Complex.I *
          ((∫ θ in (-Real.pi)..Real.pi, rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) := by
    have hfun : (fun θ : ℝ ↦
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((rieszSymbolReal α θ : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ((rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) -
          Complex.I * ((rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) := by
      ext θ
      have harg : -Complex.I * (n : ℂ) * (θ : ℂ) = (-((n : ℝ) * θ) : ℝ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_sub hint_cos_c (hint_sin_c.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hodd : ∫ θ in (-Real.pi)..Real.pi, rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ) = 0 := by
    have heven_odd : ∀ θ : ℝ,
        rieszSymbolReal α (-θ) * Real.sin ((n : ℝ) * (-θ)) =
          -(rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ)) := by
      intro θ
      rw [rieszSymbolReal_even, mul_neg, Real.sin_neg, mul_neg]
    have h1 := intervalIntegral.integral_comp_neg
      (fun θ : ℝ ↦ rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ))
      (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg, heven_odd] at h1
    have hneg_int :
        ∫ θ in (-Real.pi)..Real.pi, -(rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ)) =
          -(∫ θ in (-Real.pi)..Real.pi, rieszSymbolReal α θ * Real.sin ((n : ℝ) * θ)) :=
      intervalIntegral.integral_neg
    rw [hneg_int] at h1
    linarith
  have heven : ∫ θ in (-Real.pi)..Real.pi, rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) := by
    have hzero_mem : (0 : ℝ) ∈ [[-Real.pi, Real.pi]] :=
      Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hpi_pos.le⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_cos.mono_set (uIcc_subset_uIcc_left hzero_mem))
      (hint_cos.mono_set (uIcc_subset_uIcc_right hzero_mem))]
    have hleft : ∫ θ in (-Real.pi)..0, rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) =
        ∫ θ in (0 : ℝ)..Real.pi, rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun θ : ℝ ↦ rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ))
        (a := -Real.pi) (b := 0)
      simp only [neg_zero, neg_neg, rieszSymbolReal_even, mul_neg, Real.cos_neg] at h1
      exact h1
    linarith
  have hsubst : ∫ θ in (0 : ℝ)..Real.pi, rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ) =
      2 * ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (n : ℝ) * u) := by
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ rieszSymbolReal α θ * Real.cos ((n : ℝ) * θ)) (two_ne_zero : (2 : ℝ) ≠ 0)
      (a := 0) (b := Real.pi / 2)
    have hbounds : 2 * (0 : ℝ) = 0 ∧ 2 * (Real.pi / 2) = Real.pi := ⟨by ring, by ring⟩
    rw [hbounds.1, hbounds.2, smul_eq_mul] at h1
    have hcongr : ∫ u in (0 : ℝ)..(Real.pi / 2),
        rieszSymbolReal α (2 * u) * Real.cos ((n : ℝ) * (2 * u)) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), (2 * Real.sin u) ^ α * Real.cos (2 * (n : ℝ) * u) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
      have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2])
      simp only [rieszSymbolReal, show 2 * u / 2 = u by ring,
        abs_of_nonneg (mul_nonneg zero_le_two hs)]
      ring_nf
    rw [hcongr] at h1
    rw [eq_inv_mul_iff_mul_eq₀ two_ne_zero] at h1
    linarith
  rw [show (fun θ : ℝ ↦
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ)) =
      fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * ((rieszSymbolReal α θ : ℝ) : ℂ)
      from rfl]
  rw [hsplit, hodd, heven, hsubst]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  have hmain := half_pi_cos_integral_eq_weight hα n
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hreal : (2 * Real.pi)⁻¹ * (2 * (2 * ∫ u in (0 : ℝ)..(Real.pi / 2),
      (2 * Real.sin u) ^ α * Real.cos (2 * (n : ℝ) * u))) = rieszCentralWeight α n := by
    calc
      (2 * Real.pi)⁻¹ * (2 * (2 * ∫ u in (0 : ℝ)..(Real.pi / 2),
          (2 * Real.sin u) ^ α * Real.cos (2 * (n : ℝ) * u)))
        = (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
            (2 * Real.sin u) ^ α * Real.cos (2 * (n : ℝ) * u) := by
          field_simp [hpi_ne]
      _ = rieszCentralWeight α n := hmain
  simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    congrArg Complex.ofReal hreal.symm

/-- Fourier generating identity on $[-\pi, \pi]$: for every $\alpha > 0$ and
$\theta \in \mathbb{R}$, the two-sided Fourier series
$\sum_{n \in \mathbb{Z}} w_n^{(\alpha)} e^{-i n \theta}$ converges to
$|2\sin(\theta / 2)|^\alpha$. -/
theorem hasSum_rieszCentralWeight_fourier {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ (rieszCentralWeight α n : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let g : ℝ → ℂ := fun t ↦ ((rieszSymbolReal α t : ℝ) : ℂ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    simp only [g, rieszSymbolReal_periodic α t]
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (continuous_rieszSymbolReal hα)
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hg_per.lift, hg_cont.quotient_lift _⟩
  have hf_coeff : ∀ n : ℤ, AddCircle.fourierCoeff (T :=
    2 * Real.pi) f n = (rieszCentralWeight α n : ℂ) := by
    intro n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral f n (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul,
      rieszCentralWeight_eq_fourierCoeff hα n]
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    have hlift : f (t : AddCircle (2 * Real.pi)) = g t := rfl
    rw [hlift, smul_eq_mul, AddCircle.fourier_coe_apply]
    simp only [g, Int.cast_neg, rieszSymbolReal]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (t : ℂ) := by
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
      push_cast
      field_simp [hpi]
    rw [harg]
  have hsumm : Summable (AddCircle.fourierCoeff (T := 2 * Real.pi) f) := by
    rw [show AddCircle.fourierCoeff (T :=
      2 * Real.pi) f = fun n : ℤ ↦ (rieszCentralWeight α n : ℂ) from
      funext hf_coeff]
    exact Complex.ofRealCLM.summable (summable_rieszCentralWeight hα)
  have hpt :=
    AddCircle.hasSum_fourier_series_apply_of_summable hsumm ((-θ : ℝ) : AddCircle (2 * Real.pi))
  have heval : f ((-θ : ℝ) : AddCircle (2 * Real.pi)) =
      ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ) := by
    have hlift : f ((-θ : ℝ) : AddCircle (2 * Real.pi)) = g (-θ) := rfl
    rw [hlift, Complex.ofReal_inj]
    exact rieszSymbolReal_even α θ
  rw [heval] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  rw [hf_coeff, smul_eq_mul, AddCircle.fourier_coe_apply]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((-θ : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (θ : ℂ) := by
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
    push_cast
    field_simp [hpi]
  rw [harg]

/-- `tsum` form of the Fourier generating identity for `rieszCentralWeight`. -/
theorem tsum_rieszCentralWeight_fourier {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    ∑' n : ℤ, (rieszCentralWeight α n : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      ((|2 * Real.sin (θ / 2)| ^ α : ℝ) : ℂ) :=
  (hasSum_rieszCentralWeight_fourier hα θ).tsum_eq

/-- Real cosine series representation of $|2\sin(\theta/2)|^\alpha$: for every $\alpha > 0$ and
$\theta \in \mathbb{R}$,
$$\sum_{n \in \mathbb{Z}} w_n^{(\alpha)} \cos(n \theta) = |2\sin(\theta/2)|^\alpha.$$ -/
theorem hasSum_rieszCentralWeight_cos {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ rieszCentralWeight α n * Real.cos ((n : ℝ) * θ))
      (|2 * Real.sin (θ / 2)| ^ α) := by
  have hre := Complex.reCLM.hasSum (hasSum_rieszCentralWeight_fourier hα θ)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have harg : -Complex.I * (n : ℂ) * (θ : ℂ) = (-((n : ℝ) * θ) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Scaled sinc Fourier frequency response of the centered fractional Riesz difference kernel:
for every $\alpha > 0$, $h > 0$, and $\omega \in \mathbb{R}$,
$$\sum_{n \in \mathbb{Z}} K_h^{(\alpha)}(n)\,e^{-i \omega n h} =
  \bigl|\omega\,\mathrm{sinc}(\omega h / 2)\bigr|^\alpha.$$ -/
theorem hasSum_rieszCentralKernel_fourier {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (ω : ℝ) :
    HasSum (fun n : ℤ ↦ (rieszCentralKernel α h n : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)))
      ((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ) := by
  have hw := (hasSum_rieszCentralWeight_fourier hα (ω * h)).mul_left ((h ^ (-α) : ℝ) : ℂ)
  have hsym : h ^ (-α) * |2 * Real.sin (ω * h / 2)| ^ α = |ω * Real.sinc (ω * h / 2)| ^ α := by
    rcases eq_or_ne ω 0 with rfl | hω
    · simp [Real.zero_rpow hα.ne']
    · have harg_ne : ω * h / 2 ≠ 0 := by positivity
      have hsinc : Real.sinc (ω * h / 2) = Real.sin (ω * h / 2) / (ω * h / 2) :=
        Real.sinc_of_ne_zero harg_ne
      have habs : |ω * Real.sinc (ω * h / 2)| = |2 * Real.sin (ω * h / 2)| / h := by
        rw [hsinc, show ω * (Real.sin (ω * h / 2) / (ω * h / 2)) = (2 * Real.sin (ω * h / 2)) / h by
          field_simp [hω, hh.ne'], abs_div, abs_of_pos hh]
      rw [habs, Real.div_rpow (abs_nonneg _) hh.le, Real.rpow_neg hh.le, inv_mul_eq_div]
  rw [← Complex.ofReal_mul, hsym] at hw
  refine hw.congr_fun fun n ↦ ?_
  have hexp : -Complex.I * (n : ℂ) * ((ω * h : ℝ) : ℂ) =
      -Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ) := by
    push_cast
    ring
  rw [rieszCentralKernel_def, Complex.ofReal_mul, hexp]
  ring

/-- `tsum` form of the scaled sinc Fourier frequency response of `rieszCentralKernel`. -/
theorem tsum_rieszCentralKernel_fourier {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (ω : ℝ) :
    ∑' n : ℤ, (rieszCentralKernel α h n : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ)) =
      ((|ω * Real.sinc (ω * h / 2)| ^ α : ℝ) : ℂ) :=
  (hasSum_rieszCentralKernel_fourier hα hh ω).tsum_eq

/-- Real cosine series form of the scaled sinc frequency response:
$$\sum_{n \in \mathbb{Z}} K_h^{(\alpha)}(n) \cos(\omega n h) =
  \bigl|\omega\,\mathrm{sinc}(\omega h / 2)\bigr|^\alpha.$$ -/
theorem hasSum_rieszCentralKernel_cos {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (ω : ℝ) :
    HasSum (fun n : ℤ ↦ rieszCentralKernel α h n * Real.cos (ω * (n : ℝ) * h))
      (|ω * Real.sinc (ω * h / 2)| ^ α) := by
  have hre := Complex.reCLM.hasSum (hasSum_rieszCentralKernel_fourier hα hh ω)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have harg : -Complex.I * (ω : ℂ) * (n : ℂ) * (h : ℂ) = (-(ω * (n : ℝ) * h) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-! ### 4. Half-Laplacian Evaluations and Sign-Sharpness Witnesses -/

/-- Exact diagonal weight $w_0^{(1)} = 4 / \pi$ for the half-Laplacian ($\alpha = 1$). -/
theorem rieszCentralWeight_one_zero :
    rieszCentralWeight 1 0 = 4 / Real.pi := by
  rw [rieszCentralWeight_zero]
  have h2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  have h32 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  rw [h2, h32, sq]
  have hsqrt : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc
    1 / ((1 / 2 : ℝ) * √Real.pi * ((1 / 2 : ℝ) * √Real.pi))
      = 4 / (√Real.pi * √Real.pi) := by ring
    _ = 4 / Real.pi := by rw [hsqrt]

/-- Exact nearest-neighbor weight $w_1^{(1)} = -4 / (3 \pi)$ for the half-Laplacian
($\alpha = 1$). -/
theorem rieszCentralWeight_one_one :
    rieszCentralWeight 1 1 = -(4 / (3 * Real.pi)) := by
  have h := rieszCentralWeight_succ 1 0
  rw [Nat.cast_zero, rieszCentralWeight_one_zero] at h
  norm_num at h
  rw [h]
  ring

/-- Concrete evaluation $w_2^{(4)} = 1$ at supercritical order $\alpha = 4$. -/
theorem rieszCentralWeight_four_two :
    rieszCentralWeight 4 2 = 1 := by
  have h0 : rieszCentralWeight 4 0 = 6 := by
    rw [rieszCentralWeight_zero]
    have h5 : Real.Gamma ((4 : ℝ) + 1) = 24 := by
      simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 4
    have h3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 2
    rw [h5, show (4 : ℝ) / 2 + 1 = (2 : ℝ) + 1 by norm_num, h3]
    norm_num
  have h1 := rieszCentralWeight_succ 4 0
  have h2 := rieszCentralWeight_succ 4 1
  norm_num [h0] at h1 h2
  norm_num [h1] at h2
  exact h2

/-- Sharpness witness for `rieszCentralWeight_neg_of_pos`: at supercritical order $\alpha = 4 > 2$,
the off-diagonal weight $w_2^{(4)} = 1$ is strictly positive. -/
theorem rieszCentralWeight_four_two_pos :
    0 < rieszCentralWeight 4 2 := by
  rw [rieszCentralWeight_four_two]
  exact zero_lt_one

end NumericalAnalysis
