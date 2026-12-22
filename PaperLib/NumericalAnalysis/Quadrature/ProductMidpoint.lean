module

public import PaperLib.NumericalAnalysis.Quadrature.TaylorMidpoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Product Midpoint Quadrature and Complex 1D Bounds

Reusable numerical quadrature extending
`PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint` and
`Quadrature.TaylorMidpoint` to complex-valued $1$D integrands and multivariate tensor-product
midpoint rules on boxes $\prod_{i = 0}^{N - 1} [a_i, b_i]$:

1. **Complex $1$D composite midpoint quadrature**: `Quadrature.compositeMidpointSumℂ`, algebraic
   APIs, and sharp $O(N^{-2})$ error bounds with constant $1/24$ under `HasDerivAt` and
   `ContDiffOn ℝ 2`.
2. **Product midpoint sums**: Banach-space-valued `Quadrature.productMidpointSum` over
   `Quadrature.midpointNode`, base-dimension/linearity APIs, and coordinatewise recursions
   (`Fin.insertNth`, `Fin.cons`, `Fin.snoc`).
3. **Box measure and Haber-type error bounds**: `Quadrature.boxMeasure`, Fubini decomposition,
   and coordinatewise $C^2$ error bounds on boxes and uniform cubes with constant $1/24$.
4. **Exactness and sharpness witnesses**: complex affine exactness, separable product factoring,
   multiaffine and affine exactness, and $2$D quadratic saturation on $[0, 1]^2$.

## References

* Zhongzhichao Wan, Jieao Zhu, Linglong Dai, *Can Continuous Aperture MIMO Achieve Much Better
  Performance than Discrete MIMO?*, arXiv:2301.08411 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace Quadrature

open scoped BigOperators
open MeasureTheory Set
open PaperLib.Quadrature (compositeMidpointSum compositeMidpointSum_def
  compositeMidpointSum_affine compositeMidpointSum_const
  abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second
  integral_sq_sub_compositeMidpointSum_sq)

/-! ### Complex-Valued 1D Composite Midpoint Quadrature -/

/-- The $N$-panel composite midpoint quadrature sum of $f : \mathbb{R} \to \mathbb{C}$ over
$[a, b]$, vanishing at $N = 0$. -/
def compositeMidpointSumℂ (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) : ℂ :=
  (((b - a) / N : ℝ) : ℂ) *
    ∑ j ∈ Finset.range N, f (a + ((j : ℝ) + 1 / 2) * ((b - a) / N))

theorem compositeMidpointSumℂ_def (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ f a b N =
      (((b - a) / N : ℝ) : ℂ) *
        ∑ j ∈ Finset.range N, f (a + ((j : ℝ) + 1 / 2) * ((b - a) / N)) := by rfl

@[simp] theorem compositeMidpointSumℂ_zero_steps (f : ℝ → ℂ) (a b : ℝ) :
    compositeMidpointSumℂ f a b 0 = 0 := by simp [compositeMidpointSumℂ_def]

@[simp] theorem compositeMidpointSumℂ_self (f : ℝ → ℂ) (a : ℝ) (N : ℕ) :
    compositeMidpointSumℂ f a a N = 0 := by simp [compositeMidpointSumℂ_def]

@[simp] theorem compositeMidpointSumℂ_one (f : ℝ → ℂ) (a b : ℝ) :
    compositeMidpointSumℂ f a b 1 = ((b - a : ℝ) : ℂ) * f ((a + b) / 2) := by
  rw [compositeMidpointSumℂ_def]; simp only [Nat.cast_one, div_one, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, zero_add]; congr 2; ring

@[simp] theorem compositeMidpointSumℂ_zero (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ (fun _ ↦ 0) a b N = 0 := by simp [compositeMidpointSumℂ_def]

/-- Exactness of `compositeMidpointSumℂ` on constants for $N \ge 1$. -/
theorem compositeMidpointSumℂ_const (c : ℂ) (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    compositeMidpointSumℂ (fun _ ↦ c) a b N = ((b - a : ℝ) : ℂ) * c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [compositeMidpointSumℂ_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1; norm_cast; field_simp [hN0]

theorem compositeMidpointSumℂ_add (f g : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ (fun x ↦ f x + g x) a b N =
      compositeMidpointSumℂ f a b N + compositeMidpointSumℂ g a b N := by
  simp only [compositeMidpointSumℂ_def, Finset.sum_add_distrib, mul_add]

theorem compositeMidpointSumℂ_sub (f g : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ (fun x ↦ f x - g x) a b N =
      compositeMidpointSumℂ f a b N - compositeMidpointSumℂ g a b N := by
  simp only [compositeMidpointSumℂ_def, Finset.sum_sub_distrib, mul_sub]

theorem compositeMidpointSumℂ_smul (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ (fun x ↦ c * f x) a b N = c * compositeMidpointSumℂ f a b N := by
  rw [compositeMidpointSumℂ_def, compositeMidpointSumℂ_def, ← Finset.mul_sum]; ring

@[simp] theorem compositeMidpointSumℂ_neg (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ (fun x ↦ -f x) a b N = -compositeMidpointSumℂ f a b N := by
  simp only [compositeMidpointSumℂ_def, Finset.sum_neg_distrib, mul_neg]

theorem compositeMidpointSumℂ_congr {f g : ℝ → ℂ} {a b : ℝ} {N : ℕ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x = g x) :
    compositeMidpointSumℂ f a b N = compositeMidpointSumℂ g a b N := by
  rw [compositeMidpointSumℂ_def, compositeMidpointSumℂ_def]; congr 1
  refine Finset.sum_congr rfl fun _ hj ↦ ?_
  rw [← midpointNode_def]; exact hfg _ (midpointNode_mem_Icc hab (Finset.mem_range.mp hj))

theorem re_compositeMidpointSumℂ (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    (compositeMidpointSumℂ f a b N).re = compositeMidpointSum (fun x ↦ (f x).re) a b N := by
  rw [compositeMidpointSumℂ_def, compositeMidpointSum_def, Complex.re_ofReal_mul, Complex.re_sum]

theorem im_compositeMidpointSumℂ (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) :
    (compositeMidpointSumℂ f a b N).im = compositeMidpointSum (fun x ↦ (f x).im) a b N := by
  rw [compositeMidpointSumℂ_def, compositeMidpointSum_def, Complex.im_ofReal_mul, Complex.im_sum]

theorem compositeMidpointSumℂ_ofReal (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeMidpointSumℂ (fun x ↦ (f x : ℂ)) a b N = (compositeMidpointSum f a b N : ℂ) := by
  rw [compositeMidpointSumℂ_def, compositeMidpointSum_def]; push_cast; rfl

private lemma hasDerivAt_of_contDiffOn_two_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    (∀ x ∈ Ioo a b, HasDerivAt f (deriv f x) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) := by
  have hderiv_oo : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
    (hf.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨fun _ hx ↦
      ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)).hasDerivAt,
    fun x hx ↦ ?_⟩
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    ((hderiv_oo.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt

private theorem norm_integral_sub_midpointSum_le_of_hasDerivAt_second
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' f'' : ℝ → E} {a b M₂ : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    (hcont : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x) (hbound : ∀ x ∈ Ioo a b, ‖f'' x‖ ≤ M₂) :
    ‖(∫ x in a..b, f x) - ((b - a) / N) • ∑ j : Fin N, f (midpointNode a b N j)‖ ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) := by
  set Q : E := ((b - a) / N) • ∑ j : Fin N, f (midpointNode a b N j)
  set Δ : E := (∫ x in a..b, f x) - Q with hΔ_def
  rcases eq_or_lt_of_le hab with rfl | _
  · simp [hΔ_def, Q]
  by_cases hΔ : Δ = 0
  · rw [hΔ, norm_zero]
    have hM : 0 ≤ M₂ := (norm_nonneg _).trans (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab; positivity
  · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ Δ (norm_ne_zero_iff.mpr hΔ)
    have h1d : |(∫ x in a..b, φ (f x)) - compositeMidpointSum (fun x ↦ φ (f x)) a b N| ≤
        M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) :=
      abs_integral_sub_compositeMidpointSum_le_of_hasDerivAt_second hab hN
        (φ.continuous.comp_continuousOn hcont)
        (fun x hx ↦ HasFDerivAt.comp_hasDerivAt x φ.hasFDerivAt (hf x hx))
        (fun x hx ↦ HasFDerivAt.comp_hasDerivAt x φ.hasFDerivAt (hf' x hx))
        fun x hx ↦ by
          calc |φ (f'' x)| = ‖φ (f'' x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖φ‖ * ‖f'' x‖ := φ.le_opNorm _
            _ = ‖f'' x‖ := by rw [hφ_norm, one_mul]
            _ ≤ M₂ := hbound x hx
    have hint_f : IntervalIntegrable f volume a b :=
      (by rw [uIcc_of_le hab]; exact hcont : ContinuousOn f (uIcc a b)).intervalIntegrable
    have hsum_φ : compositeMidpointSum (fun x ↦ φ (f x)) a b N = φ Q := by
      rw [compositeMidpointSum_def, ← Fin.sum_univ_eq_sum_range]
      simp only [Q, map_smul, map_sum, smul_eq_mul, midpointNode_def]
    have hdiff : (∫ x in a..b, φ (f x)) - compositeMidpointSum (fun x ↦ φ (f x)) a b N = ‖Δ‖ := by
      rw [φ.intervalIntegral_comp_comm hint_f, hsum_φ, ← map_sub, ← hΔ_def]; simpa using hφ_val
    rwa [hdiff, abs_of_nonneg (norm_nonneg _)] at h1d

/-- Complex $1$D composite $C^2$ midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$) via
`HasDerivAt`, with sharp constant $1/24$. -/
theorem norm_integral_sub_compositeMidpointSumℂ_le_of_hasDerivAt_second
    {f f' f'' : ℝ → ℂ} {a b M₂ : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    (hcont : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x) (hbound : ∀ x ∈ Ioo a b, ‖f'' x‖ ≤ M₂) :
    ‖(∫ x in a..b, f x) - compositeMidpointSumℂ f a b N‖ ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) := by
  have hq : compositeMidpointSumℂ f a b N =
      ((b - a) / N) • ∑ j : Fin N, f (midpointNode a b N j) := by
    rw [compositeMidpointSumℂ_def, Complex.real_smul, ← Fin.sum_univ_eq_sum_range]
    simp_rw [midpointNode_def]
  rw [hq]; exact norm_integral_sub_midpointSum_le_of_hasDerivAt_second hab hN hcont hf hf' hbound

/-- Complex $1$D composite $C^2$ midpoint error bound on $[a, b]$ ($a \le b$, $N \ge 1$) via
`ContDiffOn ℝ 2`. -/
theorem norm_integral_sub_compositeMidpointSumℂ_le_of_contDiffOn_two
    {f : ℝ → ℂ} {a b M₂ : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hbound : ∀ x ∈ Ioo a b, ‖iteratedDeriv 2 f x‖ ≤ M₂) :
    ‖(∫ x in a..b, f x) - compositeMidpointSumℂ f a b N‖ ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) :=
  let ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffOn_two_normed hf
  norm_integral_sub_compositeMidpointSumℂ_le_of_hasDerivAt_second hab hN hf.continuousOn hd1 hd2
    hbound

private theorem norm_integral_sub_midpointSum_le_of_contDiffOn_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b M₂ : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hbound : ∀ x ∈ Ioo a b, ‖iteratedDeriv 2 f x‖ ≤ M₂) :
    ‖(∫ x in a..b, f x) - ((b - a) / N) • ∑ j : Fin N, f (midpointNode a b N j)‖ ≤
      M₂ * (b - a) ^ 3 / (24 * (N : ℝ) ^ 2) :=
  let ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffOn_two_normed hf
  norm_integral_sub_midpointSum_le_of_hasDerivAt_second hab hN hf.continuousOn hd1 hd2 hbound

/-! ### Multivariate Product Midpoint Quadrature Sums -/

/-- The $N$-dimensional tensor-product composite midpoint quadrature sum of $f : (\mathrm{Fin}\,N
\to \mathbb{R}) \to E$ on the box $\prod_{i = 0}^{N - 1} [a_i, b_i]$ with panel counts $m_i$. -/
def productMidpointSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f : (Fin N → ℝ) → E) (a b : Fin N → ℝ) (m : Fin N → ℕ) : E :=
  (∏ i : Fin N, (b i - a i) / m i) •
    ∑ j : (i : Fin N) → Fin (m i), f (fun i ↦ midpointNode (a i) (b i) (m i) (j i))

theorem productMidpointSum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f : (Fin N → ℝ) → E) (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum f a b m =
      (∏ i : Fin N, (b i - a i) / m i) •
        ∑ j : (i : Fin N) → Fin (m i), f (fun i ↦ midpointNode (a i) (b i) (m i) (j i)) := by rfl

@[simp] theorem productMidpointSum_zero_dim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin 0 → ℝ) → E) (a b : Fin 0 → ℝ) (m : Fin 0 → ℕ) :
    productMidpointSum f a b m = f Fin.elim0 := by
  rw [productMidpointSum_def, Fin.prod_univ_zero, one_smul, Fintype.sum_unique]
  congr 1; exact Subsingleton.elim _ Fin.elim0

/-- In dimension $1$, the real product midpoint sum coincides with `compositeMidpointSum`. -/
theorem productMidpointSum_one_dim_real (f : (Fin 1 → ℝ) → ℝ) (a b : Fin 1 → ℝ)
    (m : Fin 1 → ℕ) :
    productMidpointSum f a b m =
      compositeMidpointSum (fun t ↦ f (fun _ ↦ t)) (a 0) (b 0) (m 0) := by
  rw [productMidpointSum_def, compositeMidpointSum_def, Fin.prod_univ_one, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range]; congr 1
  refine Fintype.sum_equiv (Equiv.piUnique fun i : Fin 1 ↦ Fin (m i)) _ _ fun j ↦ ?_
  congr 1; ext i; rw [Subsingleton.elim i 0, midpointNode_def]; rfl

/-- In dimension $1$, the complex product midpoint sum coincides with `compositeMidpointSumℂ`. -/
theorem productMidpointSum_one_dim_complex (f : (Fin 1 → ℝ) → ℂ) (a b : Fin 1 → ℝ)
    (m : Fin 1 → ℕ) :
    productMidpointSum f a b m =
      compositeMidpointSumℂ (fun t ↦ f (fun _ ↦ t)) (a 0) (b 0) (m 0) := by
  rw [productMidpointSum_def, compositeMidpointSumℂ_def, Fin.prod_univ_one, Complex.real_smul,
    ← Fin.sum_univ_eq_sum_range]; congr 1
  refine Fintype.sum_equiv (Equiv.piUnique fun i : Fin 1 ↦ Fin (m i)) _ _ fun j ↦ ?_
  congr 1; ext i; rw [Subsingleton.elim i 0, midpointNode_def]; rfl

@[simp] theorem productMidpointSum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum (fun _ ↦ (0 : E)) a b m = 0 := by simp [productMidpointSum_def]

theorem productMidpointSum_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (c : E) (a b : Fin N → ℝ) {m : Fin N → ℕ} (hm : ∀ i, 1 ≤ m i) :
    productMidpointSum (fun _ ↦ c) a b m = (∏ i : Fin N, (b i - a i)) • c := by
  rw [productMidpointSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_prod, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by have := hm i; omega))

theorem productMidpointSum_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f g : (Fin N → ℝ) → E) (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum (fun x ↦ f x + g x) a b m =
      productMidpointSum f a b m + productMidpointSum g a b m := by
  simp only [productMidpointSum_def, Finset.sum_add_distrib, smul_add]

theorem productMidpointSum_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f g : (Fin N → ℝ) → E) (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum (fun x ↦ f x - g x) a b m =
      productMidpointSum f a b m - productMidpointSum g a b m := by
  simp only [productMidpointSum_def, Finset.sum_sub_distrib, smul_sub]

theorem productMidpointSum_smul {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Semiring 𝕜] [Module 𝕜 E] [SMulCommClass ℝ 𝕜 E] {N : ℕ} (c : 𝕜) (f : (Fin N → ℝ) → E)
    (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum (fun x ↦ c • f x) a b m = c • productMidpointSum f a b m := by
  simp only [productMidpointSum_def, ← Finset.smul_sum, smul_comm]

@[simp] theorem productMidpointSum_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : (Fin N → ℝ) → E) (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum (fun x ↦ -f x) a b m = -productMidpointSum f a b m := by
  simp only [productMidpointSum_def, Finset.sum_neg_distrib, smul_neg]

theorem productMidpointSum_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {f g : (Fin N → ℝ) → E} {a b : Fin N → ℝ} {m : Fin N → ℕ} (hab : ∀ i, a i ≤ b i)
    (hfg : ∀ x ∈ Set.pi Set.univ (fun i ↦ Icc (a i) (b i)), f x = g x) :
    productMidpointSum f a b m = productMidpointSum g a b m := by
  rw [productMidpointSum_def, productMidpointSum_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hfg _ fun i _ ↦ midpointNode_mem_Icc (hab i) (j i).isLt

/-- Recursive decomposition of `productMidpointSum` along an arbitrary coordinate `i`. -/
theorem productMidpointSum_succ_insertNth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : (Fin (N + 1) → ℝ) → E) (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ)
    (i : Fin (N + 1)) :
    productMidpointSum f a b m =
      ((b i - a i) / m i) • ∑ k : Fin (m i),
        productMidpointSum
          (fun y ↦ f (Fin.insertNth i (midpointNode (a i) (b i) (m i) k) y))
          (i.removeNth a) (i.removeNth b) (i.removeNth m) := by
  simp only [productMidpointSum_def, ← Finset.smul_sum, smul_smul]
  rw [Fin.prod_univ_succAbove (fun r ↦ (b r - a r) / m r) i]; congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.insertNthEquiv (fun r ↦ Fin (m r)) i).symm _ _ fun j ↦ ?_
  congr 1; ext r
  induction r using Fin.succAboveCases i with
  | x => simp
  | p l => simp [Fin.removeNth_apply]

/-- Recursive decomposition of `productMidpointSum` along coordinate $0$ via `Fin.cons`. -/
theorem productMidpointSum_succ_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : (Fin (N + 1) → ℝ) → E) (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ) :
    productMidpointSum f a b m =
      ((b 0 - a 0) / m 0) • ∑ k : Fin (m 0),
        productMidpointSum (fun y ↦ f (Fin.cons (midpointNode (a 0) (b 0) (m 0) k) y))
          (Fin.tail a) (Fin.tail b) (Fin.tail m) := by
  simpa only [Fin.insertNth_zero', Fin.removeNth_zero] using
    productMidpointSum_succ_insertNth f a b m 0

theorem productMidpointSum_succ_cons_real {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℝ)
    (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ) :
    productMidpointSum f a b m =
      compositeMidpointSum (fun t ↦ productMidpointSum (fun y ↦ f (Fin.cons t y))
        (Fin.tail a) (Fin.tail b) (Fin.tail m)) (a 0) (b 0) (m 0) := by
  rw [productMidpointSum_succ_cons, compositeMidpointSum_def, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range]; simp only [midpointNode_def]

theorem productMidpointSum_succ_cons_complex {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℂ)
    (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ) :
    productMidpointSum f a b m =
      compositeMidpointSumℂ (fun t ↦ productMidpointSum (fun y ↦ f (Fin.cons t y))
        (Fin.tail a) (Fin.tail b) (Fin.tail m)) (a 0) (b 0) (m 0) := by
  rw [productMidpointSum_succ_cons, compositeMidpointSumℂ_def, Complex.real_smul,
    ← Fin.sum_univ_eq_sum_range]; simp only [midpointNode_def]

/-- Recursive decomposition of `productMidpointSum` along the last coordinate via `Fin.snoc`. -/
theorem productMidpointSum_succ_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : (Fin (N + 1) → ℝ) → E) (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ) :
    productMidpointSum f a b m =
      ((b (Fin.last N) - a (Fin.last N)) / m (Fin.last N)) • ∑ k : Fin (m (Fin.last N)),
        productMidpointSum (fun y ↦ f (Fin.snoc y
          (midpointNode (a (Fin.last N)) (b (Fin.last N)) (m (Fin.last N)) k)))
          (Fin.init a) (Fin.init b) (Fin.init m) := by
  simpa only [Fin.insertNth_last', Fin.removeNth_last] using
    productMidpointSum_succ_insertNth f a b m (Fin.last N)

theorem productMidpointSum_succ_snoc_real {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℝ)
    (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ) :
    productMidpointSum f a b m =
      compositeMidpointSum (fun t ↦ productMidpointSum (fun y ↦ f (Fin.snoc y t))
        (Fin.init a) (Fin.init b) (Fin.init m))
        (a (Fin.last N)) (b (Fin.last N)) (m (Fin.last N)) := by
  rw [productMidpointSum_succ_snoc, compositeMidpointSum_def, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range]; simp only [midpointNode_def]

theorem productMidpointSum_succ_snoc_complex {N : ℕ} (f : (Fin (N + 1) → ℝ) → ℂ)
    (a b : Fin (N + 1) → ℝ) (m : Fin (N + 1) → ℕ) :
    productMidpointSum f a b m =
      compositeMidpointSumℂ (fun t ↦ productMidpointSum (fun y ↦ f (Fin.snoc y t))
        (Fin.init a) (Fin.init b) (Fin.init m))
        (a (Fin.last N)) (b (Fin.last N)) (m (Fin.last N)) := by
  rw [productMidpointSum_succ_snoc, compositeMidpointSumℂ_def, Complex.real_smul,
    ← Fin.sum_univ_eq_sum_range]; simp only [midpointNode_def]

/-! ### Box Measure, Fubini Decomposition, and Haber-Type Error Bounds -/

/-- The product Lebesgue measure restricted to the box $\prod_{i = 0}^{N - 1} [a_i, b_i]$. -/
def boxMeasure {N : ℕ} (a b : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun i ↦ volume.restrict (Icc (a i) (b i))

theorem boxMeasure_def {N : ℕ} (a b : Fin N → ℝ) :
    boxMeasure a b = Measure.pi fun i ↦ volume.restrict (Icc (a i) (b i)) := by rfl

theorem boxMeasure_eq_volume_restrict {N : ℕ} (a b : Fin N → ℝ) :
    boxMeasure a b = volume.restrict (Set.pi Set.univ fun i ↦ Icc (a i) (b i)) := by
  rw [boxMeasure_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]

private lemma isFiniteMeasure_restrict_Icc (u v : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc u v)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Icc_lt_top⟩

theorem isFiniteMeasure_boxMeasure {N : ℕ} (a b : Fin N → ℝ) :
    IsFiniteMeasure (boxMeasure a b) := by
  rw [boxMeasure_def]
  let _ : ∀ i : Fin N, IsFiniteMeasure (volume.restrict (Icc (a i) (b i))) :=
    fun i ↦ isFiniteMeasure_restrict_Icc (a i) (b i)
  infer_instance

/-- The total measure of $\prod_{i = 0}^{N - 1} [a_i, b_i]$ equals $\prod_{i = 0}^{N - 1}
(b_i - a_i)$ when $a_i \le b_i$. -/
theorem boxMeasure_real_univ {N : ℕ} {a b : Fin N → ℝ} (hab : ∀ i, a i ≤ b i) :
    (boxMeasure a b).real Set.univ = ∏ i : Fin N, (b i - a i) := by
  let _ : ∀ i : Fin N, IsFiniteMeasure (volume.restrict (Icc (a i) (b i))) :=
    fun i ↦ isFiniteMeasure_restrict_Icc (a i) (b i)
  rw [boxMeasure_def, measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))]

theorem integral_boxMeasure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : (Fin 0 → ℝ) → E) (a b : Fin 0 → ℝ) :
    (∫ x, f x ∂boxMeasure a b) = f Fin.elim0 := by
  rw [boxMeasure_def, Measure.pi_of_empty (x := Fin.elim0), integral_dirac]

private lemma continuous_fin_cons {N : ℕ} :
    Continuous (fun p : ℝ × (Fin N → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ)) := by
  rw [continuous_pi_iff]; intro i
  exact Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private lemma fin_cons_mem_box {N : ℕ} {a b : Fin (N + 1) → ℝ} {t : ℝ} {y : Fin N → ℝ}
    (ht : t ∈ Icc (a 0) (b 0))
    (hy : y ∈ Set.pi Set.univ fun j ↦ Icc (Fin.tail a j) (Fin.tail b j)) :
    (Fin.cons t y : Fin (N + 1) → ℝ) ∈ Set.pi Set.univ fun i ↦ Icc (a i) (b i) := by
  intro i _
  exact Fin.cases (by simpa using ht) (fun j ↦ by simpa [Fin.tail] using hy j (mem_univ j)) i

private lemma integrable_boxMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    {f : (Fin N → ℝ) → E} {a b : Fin N → ℝ}
    (hcont : ContinuousOn f (Set.pi Set.univ fun i ↦ Icc (a i) (b i))) :
    Integrable f (boxMeasure a b) := by
  have hint := hcont.integrableOn_compact (μ := volume) (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rwa [IntegrableOn, ← boxMeasure_eq_volume_restrict] at hint

private lemma integrable_cons_box {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    {f : (Fin (N + 1) → ℝ) → E} {a b : Fin (N + 1) → ℝ}
    (hcont : ContinuousOn f (Set.pi Set.univ fun i ↦ Icc (a i) (b i))) :
    Integrable (fun p : ℝ × (Fin N → ℝ) ↦ f (Fin.cons p.1 p.2))
      ((volume.restrict (Icc (a 0) (b 0))).prod (boxMeasure (Fin.tail a) (Fin.tail b))) := by
  have hint := (hcont.comp (Continuous.continuousOn continuous_fin_cons)
    (fun ⟨_, _⟩ ⟨ht, hy⟩ ↦ fin_cons_mem_box ht hy)).integrableOn_compact
      (μ := volume.prod volume) (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  rwa [IntegrableOn, ← Measure.prod_restrict, ← boxMeasure_eq_volume_restrict] at hint

private lemma integrable_slice_of_continuousOn {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    {f : (Fin (N + 1) → ℝ) → E} {a b : Fin (N + 1) → ℝ} {t : ℝ} (ht : t ∈ Icc (a 0) (b 0))
    (hcont : ContinuousOn f (Set.pi Set.univ fun i ↦ Icc (a i) (b i))) :
    Integrable (fun y ↦ f (Fin.cons t y)) (boxMeasure (Fin.tail a) (Fin.tail b)) :=
  integrable_boxMeasure_of_continuousOn <|
    hcont.comp (Continuous.continuousOn (continuous_fin_cons.comp (Continuous.prodMk_right t)))
      fun _ hy ↦ fin_cons_mem_box ht hy

/-- Fubini decomposition of a box integral along coordinate $0$ for continuous integrands. -/
theorem integral_boxMeasure_succ_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : (Fin (N + 1) → ℝ) → E} {a b : Fin (N + 1) → ℝ} (hab : a 0 ≤ b 0)
    (hcont : ContinuousOn f (Set.pi Set.univ fun i ↦ Icc (a i) (b i))) :
    (∫ x, f x ∂boxMeasure a b) =
      ∫ t in (a 0)..(b 0), ∫ y, f (Fin.cons t y) ∂boxMeasure (Fin.tail a) (Fin.tail b) := by
  let μ : Fin (N + 1) → Measure ℝ := fun i ↦ volume.restrict (Icc (a i) (b i))
  have : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ isFiniteMeasure_restrict_Icc (a i) (b i)
  have : IsFiniteMeasure (boxMeasure (Fin.tail a) (Fin.tail b)) := isFiniteMeasure_boxMeasure _ _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm ((μ 0).prod (boxMeasure (Fin.tail a) (Fin.tail b)))
      (boxMeasure a b) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
  have he_symm : ∀ p : ℝ × (Fin N → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by simp [e]
  rw [← hmp.integral_comp' f]; simp_rw [he_symm]
  rw [integral_prod _ (integrable_cons_box hcont), intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma prod_univ_erase_zero {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∏ r ∈ Finset.univ.erase (0 : Fin (N + 1)), g r = ∏ l : Fin N, g l.succ := by
  rw [Fin.univ_succAbove N 0, Finset.erase_cons, Finset.prod_map]; simp

private lemma prod_univ_erase_succ_eq {N : ℕ} (g : Fin (N + 1) → ℝ) (j : Fin N) :
    ∏ r ∈ Finset.univ.erase j.succ, g r = g 0 * ∏ l ∈ Finset.univ.erase j, g l.succ := by
  have h0 : (0 : Fin (N + 1)) ∈ Finset.univ.erase j.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j.succ) g h0]; congr 1
  refine Finset.prod_bij (fun r hr ↦ Fin.pred r (Finset.mem_erase.mp hr).1)
    (fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp
      (Finset.mem_erase.mp hr).2).1 (by simpa [Fin.succ_pred] using congrArg Fin.succ h),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
    (fun l hl ↦ ⟨l.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l,
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.succ_inj.mp h),
        Finset.mem_univ _⟩⟩, by simp⟩)
    fun _ _ ↦ by simp [Fin.succ_pred]

/-- **Haber-type multivariate midpoint error bound on boxes**: if $f$ is continuous on
$\prod_i [a_i, b_i]$ and each $1$D slice $t \mapsto f(\mathrm{update}(x, i, t))$ is $C^2$ on
$[a_i, b_i]$ with $\|f_i''\| \le M_i$ on $(a_i, b_i)$, then the error is bounded by $\sum_i
(\prod_{j \ne i} (b_j - a_j)) M_i (b_i - a_i)^3 / (24 m_i^2)$. -/
theorem norm_integral_sub_productMidpointSum_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {f : (Fin N → ℝ) → E} {a b : Fin N → ℝ} {m : Fin N → ℕ} {M : Fin N → ℝ}
    (hab : ∀ i, a i ≤ b i) (hm : ∀ i, 1 ≤ m i)
    (hcont : ContinuousOn f (Set.pi Set.univ fun i ↦ Icc (a i) (b i)))
    (hslice : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun j ↦ Icc (a j) (b j)),
      ContDiffOn ℝ 2 (fun t ↦ f (Function.update x i t)) (Icc (a i) (b i)))
    (hbound : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun j ↦ Icc (a j) (b j)),
      ∀ t ∈ Ioo (a i) (b i), ‖iteratedDeriv 2 (fun s ↦ f (Function.update x i s)) t‖ ≤ M i) :
    ‖(∫ x, f x ∂boxMeasure a b) - productMidpointSum f a b m‖ ≤
      ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, (b j - a j)) *
        (M i * (b i - a i) ^ 3 / (24 * (m i : ℝ) ^ 2)) := by
  induction N generalizing E with
  | zero =>
    rw [integral_boxMeasure_zero, productMidpointSum_zero_dim, sub_self, norm_zero,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ N ih =>
    let a' := Fin.tail a; let b' := Fin.tail b; let m' := Fin.tail m; let M' := Fin.tail M
    let μ' := boxMeasure a' b'
    let B' : Set (Fin N → ℝ) := Set.pi Set.univ fun j ↦ Icc (a' j) (b' j)
    let tnode : Fin (m 0) → ℝ := fun k ↦ midpointNode (a 0) (b 0) (m 0) k
    have htnode_mem : ∀ k, tnode k ∈ Icc (a 0) (b 0) :=
      fun k ↦ midpointNode_mem_Icc (hab 0) k.isLt
    let S : E := ((b 0 - a 0) / m 0) • ∑ k : Fin (m 0), ∫ y, f (Fin.cons (tnode k) y) ∂μ'
    have hfinite' : IsFiniteMeasure μ' := isFiniteMeasure_boxMeasure a' b'
    have hint_prod_uIoc : Integrable (Function.uncurry fun t y ↦ f (Fin.cons t y))
        ((volume.restrict (uIoc (a 0) (b 0))).prod μ') :=
      (integrable_cons_box hcont).mono_measure (Measure.prod_mono
        (Measure.restrict_mono (by rw [uIoc_of_le (hab 0)]; exact Ioc_subset_Icc_self) le_rfl)
        le_rfl)
    have hterm_A : ‖(∫ x, f x ∂boxMeasure a b) - S‖ ≤
        (∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), (b j - a j)) *
          (M 0 * (b 0 - a 0) ^ 3 / (24 * (m 0 : ℝ) ^ 2)) := by
      have hint_swap := MeasureTheory.intervalIntegral_integral_swap hint_prod_uIoc
      have hint_int : Integrable (fun y ↦ ∫ t in (a 0)..(b 0), f (Fin.cons t y)) μ' := by
        refine hint_prod_uIoc.swap.integral_prod_left.congr <|
          Filter.Eventually.of_forall fun y ↦ ?_
        change ∫ t in uIoc (a 0) (b 0), f (Fin.cons t y) = ∫ t in (a 0)..(b 0), f (Fin.cons t y)
        rw [uIoc_of_le (hab 0), intervalIntegral.integral_of_le (hab 0)]
      have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (m 0))),
          Integrable (fun y ↦ f (Fin.cons (tnode k) y)) μ' :=
        fun k _ ↦ integrable_slice_of_continuousOn (htnode_mem k) hcont
      have hS_eq : S = ∫ y, (((b 0 - a 0) / m 0) •
          ∑ k : Fin (m 0), f (Fin.cons (tnode k) y)) ∂μ' := by
        dsimp only [S]
        rw [← MeasureTheory.integral_finsetSum Finset.univ hint_k, ← integral_smul]
      let g : (Fin N → ℝ) → E := fun y ↦ (∫ t in (a 0)..(b 0), f (Fin.cons t y)) -
        ((b 0 - a 0) / m 0) • ∑ k : Fin (m 0), f (Fin.cons (tnode k) y)
      have hsub_eq : (∫ x, f x ∂boxMeasure a b) - S = ∫ y, g y ∂μ' := by
        rw [integral_boxMeasure_succ_cons (hab 0) hcont, hint_swap, hS_eq,
          ← integral_sub hint_int]
        exact (MeasureTheory.integrable_finsetSum Finset.univ hint_k).smul ((b 0 - a 0) / m 0)
      have hg_int : Integrable g μ' :=
        hint_int.sub ((MeasureTheory.integrable_finsetSum Finset.univ hint_k).smul _)
      have hae_B' : ∀ᵐ y ∂μ', y ∈ B' := by
        rw [show μ' = volume.restrict B' from boxMeasure_eq_volume_restrict a' b']
        exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      have hpt : ∀ y ∈ B', ‖g y‖ ≤ M 0 * (b 0 - a 0) ^ 3 / (24 * (m 0 : ℝ) ^ 2) := fun y hy ↦ by
        let x₀ : Fin (N + 1) → ℝ := Fin.cons (a 0) y
        have hupd : (fun s ↦ f (Fin.cons s y)) = (fun s ↦ f (Function.update x₀ 0 s)) := by
          ext s; simp [x₀, Fin.update_cons_zero]
        have hx₀ := fin_cons_mem_box (left_mem_Icc.mpr (hab 0)) hy
        simpa [g, tnode] using norm_integral_sub_midpointSum_le_of_contDiffOn_two (hab 0) (hm 0)
          (hupd ▸ hslice 0 x₀ hx₀) (fun t ht ↦ hupd ▸ hbound 0 x₀ hx₀ t ht)
      have hmeas_prod : ∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), (b j - a j) =
          μ'.real Set.univ := by
        rw [prod_univ_erase_zero, boxMeasure_real_univ (a := a') (b := b') (fun j ↦ hab j.succ)]
        rfl
      rw [hsub_eq]; refine (norm_integral_le_integral_norm g).trans
        ((integral_mono_ae hg_int.norm (integrable_const _) (hae_B'.mono hpt)).trans_eq ?_)
      rw [integral_const, smul_eq_mul, hmeas_prod]
    have hterm_B : ‖S - productMidpointSum f a b m‖ ≤
        ∑ j : Fin N, (∏ r ∈ Finset.univ.erase j.succ, (b r - a r)) *
          (M j.succ * (b j.succ - a j.succ) ^ 3 / (24 * (m j.succ : ℝ) ^ 2)) := by
      have hsub_sum : S - productMidpointSum f a b m =
          ((b 0 - a 0) / m 0) • ∑ k : Fin (m 0),
            ((∫ y, f (Fin.cons (tnode k) y) ∂μ') -
              productMidpointSum (fun y ↦ f (Fin.cons (tnode k) y)) a' b' m') := by
        rw [productMidpointSum_succ_cons, ← smul_sub, ← Finset.sum_sub_distrib]
      have hih_k : ∀ k : Fin (m 0),
          ‖(∫ y, f (Fin.cons (tnode k) y) ∂μ') -
            productMidpointSum (fun y ↦ f (Fin.cons (tnode k) y)) a' b' m'‖ ≤
          ∑ j : Fin N, (∏ l ∈ Finset.univ.erase j, (b' l - a' l)) *
            (M' j * (b' j - a' j) ^ 3 / (24 * (m' j : ℝ) ^ 2)) := fun k ↦ by
        have hk_cont : ContinuousOn (fun y ↦ f (Fin.cons (tnode k) y)) B' :=
          hcont.comp (Continuous.continuousOn (continuous_fin_cons.comp
            (Continuous.prodMk_right (tnode k)))) fun _ hy ↦ fin_cons_mem_box (htnode_mem k) hy
        have hupd : ∀ j : Fin N, ∀ y ∈ B',
            (fun t ↦ f (Fin.cons (tnode k) (Function.update y j t))) =
              fun t ↦ f (Function.update (Fin.cons (tnode k) y) j.succ t) :=
          fun _ _ _ ↦ by ext t; simp [Fin.cons_update]
        exact ih (fun j ↦ hab j.succ) (fun j ↦ hm j.succ) hk_cont
          (fun j y hy ↦ by
            rw [hupd j y hy]; exact hslice j.succ _ (fin_cons_mem_box (htnode_mem k) hy))
          (fun j y hy t ht ↦ by
            rw [hupd j y hy]; exact hbound j.succ _ (fin_cons_mem_box (htnode_mem k) hy) t ht)
      have hh0 : 0 ≤ (b 0 - a 0) / m 0 := div_nonneg (sub_nonneg.mpr (hab 0)) (Nat.cast_nonneg _)
      have hm0 : (m 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm 0; omega)
      rw [hsub_sum, norm_smul, Real.norm_of_nonneg hh0]
      refine ((mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hih_k k)) hh0)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hm0,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]; congr 1; exact (prod_univ_erase_succ_eq (fun r ↦ b r - a r) j).symm
    refine ((norm_add_le ((∫ x, f x ∂boxMeasure a b) - S)
      (S - productMidpointSum f a b m)).trans_eq' (by simp [sub_add_sub_cancel])).trans ?_
    exact (add_le_add hterm_A hterm_B).trans_eq (Fin.sum_univ_succ fun i : Fin (N + 1) ↦
      (∏ j ∈ Finset.univ.erase i, (b j - a j)) *
        (M i * (b i - a i) ^ 3 / (24 * (m i : ℝ) ^ 2))).symm

/-- Multivariate $C^2$ product midpoint error bound on a uniform cube $[a_0, b_0]^N$. -/
theorem norm_integral_sub_productMidpointSum_cube_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {f : (Fin N → ℝ) → E} {a₀ b₀ : ℝ} {m : Fin N → ℕ} {M : Fin N → ℝ}
    (hab : a₀ ≤ b₀) (hm : ∀ i, 1 ≤ m i)
    (hcont : ContinuousOn f (Set.pi Set.univ fun _ : Fin N ↦ Icc a₀ b₀))
    (hslice : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Icc a₀ b₀),
      ContDiffOn ℝ 2 (fun t ↦ f (Function.update x i t)) (Icc a₀ b₀))
    (hbound : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Icc a₀ b₀),
      ∀ t ∈ Ioo a₀ b₀, ‖iteratedDeriv 2 (fun s ↦ f (Function.update x i s)) t‖ ≤ M i) :
    ‖(∫ x, f x ∂boxMeasure (fun _ ↦ a₀) (fun _ ↦ b₀)) -
        productMidpointSum f (fun _ ↦ a₀) (fun _ ↦ b₀) m‖ ≤
      ∑ i : Fin N, (b₀ - a₀) ^ (N + 2) * M i / (24 * (m i : ℝ) ^ 2) := by
  refine (norm_integral_sub_productMidpointSum_le (fun _ ↦ hab) hm hcont hslice hbound).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [Finset.prod_const, hcard]
  cases N with
  | zero => exact Fin.elim0 i
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Multivariate $C^2$ product midpoint error bound on $[a_0, b_0]^N$ with uniform $m_0$ and
$M$. -/
theorem norm_integral_sub_productMidpointSum_uniform_cube_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {f : (Fin N → ℝ) → E} {a₀ b₀ M : ℝ} {m₀ : ℕ} (hab : a₀ ≤ b₀) (hm₀ : 1 ≤ m₀)
    (hcont : ContinuousOn f (Set.pi Set.univ fun _ : Fin N ↦ Icc a₀ b₀))
    (hslice : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Icc a₀ b₀),
      ContDiffOn ℝ 2 (fun t ↦ f (Function.update x i t)) (Icc a₀ b₀))
    (hbound : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Icc a₀ b₀),
      ∀ t ∈ Ioo a₀ b₀, ‖iteratedDeriv 2 (fun s ↦ f (Function.update x i s)) t‖ ≤ M) :
    ‖(∫ x, f x ∂boxMeasure (fun _ ↦ a₀) (fun _ ↦ b₀)) -
        productMidpointSum f (fun _ ↦ a₀) (fun _ ↦ b₀) (fun _ ↦ m₀)‖ ≤
      (N : ℝ) * (b₀ - a₀) ^ (N + 2) * M / (24 * (m₀ : ℝ) ^ 2) := by
  refine (norm_integral_sub_productMidpointSum_cube_le hab (fun _ ↦ hm₀) hcont hslice
    hbound).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Real-valued multivariate $C^2$ product midpoint error bound on a box $\prod_i [a_i, b_i]$. -/
theorem abs_integral_sub_productMidpointSum_le
    {N : ℕ} {f : (Fin N → ℝ) → ℝ} {a b : Fin N → ℝ} {m : Fin N → ℕ} {M : Fin N → ℝ}
    (hab : ∀ i, a i ≤ b i) (hm : ∀ i, 1 ≤ m i)
    (hcont : ContinuousOn f (Set.pi Set.univ fun i ↦ Icc (a i) (b i)))
    (hslice : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun j ↦ Icc (a j) (b j)),
      ContDiffOn ℝ 2 (fun t ↦ f (Function.update x i t)) (Icc (a i) (b i)))
    (hbound : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun j ↦ Icc (a j) (b j)),
      ∀ t ∈ Ioo (a i) (b i), |iteratedDeriv 2 (fun s ↦ f (Function.update x i s)) t| ≤ M i) :
    |(∫ x, f x ∂boxMeasure a b) - productMidpointSum f a b m| ≤
      ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, (b j - a j)) *
        (M i * (b i - a i) ^ 3 / (24 * (m i : ℝ) ^ 2)) :=
  norm_integral_sub_productMidpointSum_le hab hm hcont hslice hbound

/-- Real-valued multivariate $C^2$ product midpoint error bound on $[a_0, b_0]^N$ with uniform
$m_0$. -/
theorem abs_integral_sub_productMidpointSum_uniform_cube_le
    {N : ℕ} {f : (Fin N → ℝ) → ℝ} {a₀ b₀ M : ℝ} {m₀ : ℕ} (hab : a₀ ≤ b₀) (hm₀ : 1 ≤ m₀)
    (hcont : ContinuousOn f (Set.pi Set.univ fun _ : Fin N ↦ Icc a₀ b₀))
    (hslice : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Icc a₀ b₀),
      ContDiffOn ℝ 2 (fun t ↦ f (Function.update x i t)) (Icc a₀ b₀))
    (hbound : ∀ i : Fin N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Icc a₀ b₀),
      ∀ t ∈ Ioo a₀ b₀, |iteratedDeriv 2 (fun s ↦ f (Function.update x i s)) t| ≤ M) :
    |(∫ x, f x ∂boxMeasure (fun _ ↦ a₀) (fun _ ↦ b₀)) -
        productMidpointSum f (fun _ ↦ a₀) (fun _ ↦ b₀) (fun _ ↦ m₀)| ≤
      (N : ℝ) * (b₀ - a₀) ^ (N + 2) * M / (24 * (m₀ : ℝ) ^ 2) :=
  norm_integral_sub_productMidpointSum_uniform_cube_le hab hm₀ hcont hslice hbound

/-! ### Exactness and Sharpness Witnesses -/

/-- Exactness of `compositeMidpointSumℂ` on complex affine functions $c x + d$ for $N \ge 1$. -/
theorem compositeMidpointSumℂ_affine (c d : ℂ) (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    compositeMidpointSumℂ (fun x ↦ c * (x : ℂ) + d) a b N = ∫ x in a..b, (c * (x : ℂ) + d) := by
  have hc : (fun x : ℝ ↦ c * (x : ℂ) + d) =
      fun x : ℝ ↦ (((c.re * x + d.re : ℝ) : ℂ) + Complex.I * ((c.im * x + d.im : ℝ) : ℂ)) := by
    ext x; apply Complex.ext <;> simp
  rw [hc, compositeMidpointSumℂ_add, compositeMidpointSumℂ_smul, compositeMidpointSumℂ_ofReal,
    compositeMidpointSumℂ_ofReal, compositeMidpointSum_affine _ _ a b hN,
    compositeMidpointSum_affine _ _ a b hN, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ ((c.re * x + d.re : ℝ) : ℂ)).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.I * ((c.im * x + d.im : ℝ) : ℂ)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

/-- The real product midpoint sum of a separable product factors as the product of $1$D sums. -/
theorem productMidpointSum_prod {N : ℕ} (g : Fin N → ℝ → ℝ) (a b : Fin N → ℝ) (m : Fin N → ℕ) :
    productMidpointSum (fun x ↦ ∏ i, g i (x i)) a b m =
      ∏ i : Fin N, compositeMidpointSum (g i) (a i) (b i) (m i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [productMidpointSum_succ_cons_real, Fin.prod_univ_succ]
    have hcongr : (fun t ↦ productMidpointSum
          (fun y ↦ ∏ i : Fin (N + 1), g i ((Fin.cons t y : Fin (N + 1) → ℝ) i))
          (Fin.tail a) (Fin.tail b) (Fin.tail m)) = fun t ↦
        g 0 t * ∏ j : Fin N, compositeMidpointSum (g j.succ) (a j.succ) (b j.succ)
          (m j.succ) := funext fun t ↦ by
      have hprod : (fun y : Fin N → ℝ ↦
            ∏ i : Fin (N + 1), g i ((Fin.cons t y : Fin (N + 1) → ℝ) i)) =
          fun y ↦ (g 0 t) • ∏ j : Fin N, g j.succ (y j) := by
        ext y; rw [Fin.prod_univ_succ, smul_eq_mul]; simp
      rw [hprod, productMidpointSum_smul, ih _ (Fin.tail a) (Fin.tail b) (Fin.tail m),
        smul_eq_mul]; rfl
    rw [hcongr]; simp only [compositeMidpointSum_def, ← Finset.sum_mul]; ring

/-- The box integral of a separable product factors as the product of $1$D interval integrals. -/
theorem integral_boxMeasure_prod {N : ℕ} (g : Fin N → ℝ → ℝ) {a b : Fin N → ℝ}
    (hab : ∀ i, a i ≤ b i) :
    (∫ x, (∏ i, g i (x i)) ∂boxMeasure a b) = ∏ i : Fin N, ∫ t in (a i)..(b i), g i t := by
  have : ∀ i : Fin N, SigmaFinite (volume.restrict (Icc (a i) (b i))) := fun i ↦
    let _ := isFiniteMeasure_restrict_Icc (a i) (b i); inferInstance
  rw [boxMeasure_def, MeasureTheory.integral_fin_nat_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hab i), setIntegral_congr_set Ioc_ae_eq_Icc]

/-- **Multiaffine exactness**: exact integration of $\prod_i (c_i x_i + d_i)$ on $\prod_i
[a_i, b_i]$. -/
theorem productMidpointSum_multiaffine {N : ℕ} (c d a b : Fin N → ℝ) {m : Fin N → ℕ}
    (hab : ∀ i, a i ≤ b i) (hm : ∀ i, 1 ≤ m i) :
    productMidpointSum (fun x ↦ ∏ i, (c i * x i + d i)) a b m =
      ∫ x, (∏ i, (c i * x i + d i)) ∂boxMeasure a b := by
  rw [productMidpointSum_prod (fun i t ↦ c i * t + d i),
    integral_boxMeasure_prod (fun i t ↦ c i * t + d i) hab]
  exact Finset.prod_congr rfl fun i _ ↦ compositeMidpointSum_affine (c i) (d i) (a i) (b i) (hm i)

/-- **Affine exactness**: exact integration of $d + \sum_i c_i x_i$ on $\prod_i [a_i, b_i]$. -/
theorem productMidpointSum_affine {N : ℕ} (d : ℝ) (c a b : Fin N → ℝ) {m : Fin N → ℕ}
    (hab : ∀ i, a i ≤ b i) (hm : ∀ i, 1 ≤ m i) :
    productMidpointSum (fun x ↦ d + ∑ i, c i * x i) a b m =
      ∫ x, (d + ∑ i, c i * x i) ∂boxMeasure a b := by
  have : IsFiniteMeasure (boxMeasure a b) := isFiniteMeasure_boxMeasure a b
  have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun x : Fin N → ℝ ↦ c i * x i) (boxMeasure a b) := fun i _ ↦
    integrable_boxMeasure_of_continuousOn
      (by fun_prop : Continuous fun x : Fin N → ℝ ↦ c i * x i).continuousOn
  have hLHS : productMidpointSum (fun x ↦ d + ∑ i, c i * x i) a b m =
      productMidpointSum (fun _ ↦ d) a b m +
        ∑ i : Fin N, productMidpointSum (fun x ↦ c i * x i) a b m := by
    simp only [productMidpointSum_def, Finset.sum_add_distrib, smul_add]
    congr 1; rw [Finset.sum_comm, Finset.smul_sum]
  rw [hLHS, integral_add (integrable_const d) (MeasureTheory.integrable_finsetSum _ hsum_int),
    MeasureTheory.integral_finsetSum _ hsum_int, productMidpointSum_const d a b hm,
    integral_const, smul_eq_mul, boxMeasure_real_univ hab]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : Fin N → ℝ → ℝ := fun j t ↦ if j = i then c i * t else 1
  have hcoord : (fun x : Fin N → ℝ ↦ c i * x i) = fun x ↦ ∏ j, g j (x j) := by ext x; simp [g]
  rw [hcoord, productMidpointSum_prod g, integral_boxMeasure_prod g hab]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa [g] using compositeMidpointSum_affine (c j) 0 (a j) (b j) (hm j)
  · simp [g, hj, compositeMidpointSum_const (1 : ℝ) (a j) (b j) (hm j)]

/-- **Sharpness witness in dimension $2$**: for $f(x) = x_0^2 + x_1^2$ on $[0, 1]^2$ with
uniform panel count $m_0 \ge 1$, the error equals $1 / (6 m_0^2)$, saturating the uniform-cube
$C^2$ bound. -/
theorem integral_boxMeasure_sq_add_sq_sub_productMidpointSum {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    (∫ x : Fin 2 → ℝ, (x 0 ^ 2 + x 1 ^ 2) ∂boxMeasure (fun _ ↦ 0) (fun _ ↦ 1)) -
      productMidpointSum (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ m₀) = 1 / (6 * (m₀ : ℝ) ^ 2) := by
  have : IsFiniteMeasure (boxMeasure (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)) :=
    isFiniteMeasure_boxMeasure _ _
  have hab : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hint : ∀ k : Fin 2,
      Integrable (fun x : Fin 2 → ℝ ↦ x k ^ 2) (boxMeasure (fun _ ↦ 0) (fun _ ↦ 1)) := fun k ↦
    integrable_boxMeasure_of_continuousOn
      (by fun_prop : Continuous fun x : Fin 2 → ℝ ↦ x k ^ 2).continuousOn
  have heval : ∀ k : Fin 2,
      (∫ x : Fin 2 → ℝ, x k ^ 2 ∂boxMeasure (fun _ ↦ 0) (fun _ ↦ 1)) -
        productMidpointSum (fun x : Fin 2 → ℝ ↦ x k ^ 2)
          (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ m₀) = 1 / (12 * (m₀ : ℝ) ^ 2) := fun k ↦ by
    have hprod : (fun x : Fin 2 → ℝ ↦ x k ^ 2) =
        fun x ↦ ∏ i : Fin 2, (if i = k then x i ^ 2 else 1) := by ext x; fin_cases k <;> simp
    rw [hprod, integral_boxMeasure_prod (fun i t ↦ if i = k then t ^ 2 else 1) hab,
      productMidpointSum_prod (fun i t ↦ if i = k then t ^ 2 else 1),
      Fin.prod_univ_two, Fin.prod_univ_two]
    fin_cases k <;> (
      dsimp; rw [intervalIntegral.integral_const, compositeMidpointSum_const (1 : ℝ) 0 1 hm₀]
      norm_num; simpa using integral_sq_sub_compositeMidpointSum_sq 0 1 hm₀)
  rw [integral_add (hint 0) (hint 1), productMidpointSum_add, add_sub_add_comm, heval 0, heval 1]
  ring

end Quadrature
