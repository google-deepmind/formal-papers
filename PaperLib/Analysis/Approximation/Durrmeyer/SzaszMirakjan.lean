module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Szász–Mirakjan–Durrmeyer Integral Operators and Modified Bessel $I_0$ Kernels

Classical Szász–Mirakjan basis functions, the Szász–Mirakjan–Durrmeyer integral kernel and operator
on $[0, \infty)$ (Mazhar and Totik, 1985; Heilmann, 1988), its modified Bessel $I_0$
representation, exponential growth spaces $W_\alpha$, exact exponential Laplace action, and the
two-operator Fubini composition formula, proved under standard Lean axioms.

## Main declarations

* `Real.hasSum_besselI_zero`, `Real.summable_besselI_zero`, `Real.besselI_zero_eq_tsum`:
  power series representation $\sum_{j=0}^\infty (j!)^{-2} (z^2 / 4)^j = I_0(z)$ for the modified
  Bessel function `Real.besselI 0`.
* `MeasureTheory.szaszBasis`: Szász–Mirakjan basis function
  $s_{n,k}(x) = (n x)^k / k! \, e^{-n x}$, with partition of unity
  (`MeasureTheory.hasSum_szaszBasis`, `MeasureTheory.tsum_szaszBasis`), Gamma moment integral
  (`MeasureTheory.integral_szaszBasis_Ici`), sharpness at $n = 0$
  (`MeasureTheory.not_integrableOn_szaszBasis_zero`), product identity
  (`MeasureTheory.szaszBasis_mul_szaszBasis`), and Gram integral
  (`MeasureTheory.integral_szaszBasis_mul_Ici`).
* `MeasureTheory.szaszDurrmeyerKernel`: Szász–Mirakjan–Durrmeyer kernel
  $K_n(x, y) = n \sum_{k=0}^\infty s_{n,k}(x) s_{n,k}(y)$, with joint continuity
  (`MeasureTheory.continuous_szaszDurrmeyerKernel`), modified Bessel $I_0$ closed form
  (`MeasureTheory.szaszDurrmeyerKernel_eq_besselI`), and Markov normalization
  (`MeasureTheory.integral_szaszDurrmeyerKernel_right`).
* `MeasureTheory.HasExpGrowthOnIci`, `MeasureTheory.expGrowthSubmodule`: exponential growth spaces
  $W_\alpha$ on $[0, \infty)$ bundled as $\mathbb{R}$-submodules of $\mathbb{R} \to \mathbb{R}$.
* `MeasureTheory.szaszDurrmeyer`: Szász–Mirakjan–Durrmeyer integral operator
  $(S_n f)(x) = \int_{[0,\infty)} f(y) K_n(x, y)\,dy$, with exact exponential Laplace transform
  (`MeasureTheory.integral_exp_mul_szaszDurrmeyerKernel`), critical-threshold non-integrability
  (`MeasureTheory.not_integrableOn_exp_mul_szaszDurrmeyerKernel_zero`), continuity
  (`MeasureTheory.continuous_szaszDurrmeyer`), growth-space mapping
  $W_\alpha \to W_{\alpha n / (n - \alpha)}$
  (`MeasureTheory.szaszDurrmeyer_mem_expGrowthSubmodule`), and two-operator Fubini integral exchange
  (`MeasureTheory.szaszDurrmeyer_comp_eq_integral`).

## References

* Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa, *Kernels for composition of
  positive linear operators*, arXiv:2506.23579 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Power Series of the Order-Zero Modified Bessel Function $I_0$ -/

namespace Real

/-- Power series expansion of the order-zero modified Bessel function of the first kind:
$\sum_{j=0}^\infty (j!)^{-2} (z^2 / 4)^j = I_0(z)$ for every real $z$. -/
theorem hasSum_besselI_zero (z : ℝ) :
    HasSum (fun j : ℕ ↦ ((j.factorial : ℝ) ^ 2)⁻¹ * (z ^ 2 / 4) ^ j) (Real.besselI 0 z) := by
  have h := Real.hasSum_besselI_natCast 0 z
  simp only [Nat.cast_zero, add_zero] at h
  refine h.congr_fun fun j ↦ ?_
  rw [pow_mul]
  ring

/-- Summability of the order-zero modified Bessel series $\sum_{j=0}^\infty (j!)^{-2} (z^2 / 4)^j$
for every real $z$. -/
theorem summable_besselI_zero (z : ℝ) :
    Summable (fun j : ℕ ↦ ((j.factorial : ℝ) ^ 2)⁻¹ * (z ^ 2 / 4) ^ j) :=
  (hasSum_besselI_zero z).summable

/-- Representation of $I_0(z)$ as the infinite series
$\sum_{j=0}^\infty (j!)^{-2} (z^2 / 4)^j$ for every real $z$. -/
theorem besselI_zero_eq_tsum (z : ℝ) :
    Real.besselI 0 z = ∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * (z ^ 2 / 4) ^ j :=
  (hasSum_besselI_zero z).tsum_eq.symm

/-- Evenness of the order-zero modified Bessel function: $I_0(-z) = I_0(z)$ for every real $z$. -/
theorem besselI_zero_neg (z : ℝ) : Real.besselI 0 (-z) = Real.besselI 0 z := by
  simp only [besselI_zero_eq_tsum, neg_sq]

end Real

namespace MeasureTheory

/-! ### 2. Szász–Mirakjan Basis Functions -/

section SzaszBasis

private lemma hasSum_pow_div_factorial_exp (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  have hsum := (Real.summable_pow_div_factorial z).hasSum
  have hexp : Real.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [← hexp] at hsum

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hcont : AEStronglyMeasurable (fun a ↦ ∑' k, F k a) μ)
    (hF_int : ∀ k : ℕ, Integrable (F k) μ) (hF_sum : Summable fun k : ℕ ↦ ∫ a, ‖F k a‖ ∂μ) :
    Integrable (fun a ↦ ∑' k : ℕ, F k a) μ := by
  refine ⟨hcont, ?_⟩
  have hle : ∫⁻ a, ‖∑' k : ℕ, F k a‖ₑ ∂μ ≤ ∑' k : ℕ, ∫⁻ a, ‖F k a‖ₑ ∂μ := by
    calc ∫⁻ a, ‖∑' k : ℕ, F k a‖ₑ ∂μ
      _ ≤ ∫⁻ a, ∑' k : ℕ, ‖F k a‖ₑ ∂μ := lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' k : ℕ, ∫⁻ a, ‖F k a‖ₑ ∂μ :=
        lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm
  refine lt_of_le_of_lt hle ?_
  have hterm (k : ℕ) : ∫⁻ a, ‖F k a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F k a‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
  simp_rw [hterm]
  have hnn (k : ℕ) : 0 ≤ ∫ a, ‖F k a‖ ∂μ := integral_nonneg fun a ↦ norm_nonneg _
  let c : ℕ → ℝ≥0 := fun k ↦ ⟨∫ a, ‖F k a‖ ∂μ, hnn k⟩
  have hcoe (k : ℕ) : ENNReal.ofReal (∫ a, ‖F k a‖ ∂μ) = (c k : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hnn k)
  simp_rw [hcoe]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hF_sum)).lt_top

/-- The Szász–Mirakjan basis function $s_{n,k}(x) = \frac{(n x)^k}{k!} e^{-n x}$ for real scale
parameter $n \in \mathbb{R}$, degree index $k \in \mathbb{N}$, and point $x \in \mathbb{R}$. -/
noncomputable def szaszBasis (n : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (n * x) ^ k / (k.factorial : ℝ) * Real.exp (-(n * x))

/-- Unapplied function unfolding of `MeasureTheory.szaszBasis`. -/
theorem szaszBasis_def (n : ℝ) (k : ℕ) :
    szaszBasis n k = fun x ↦ (n * x) ^ k / (k.factorial : ℝ) * Real.exp (-(n * x)) := by rfl

@[grind =]
theorem szaszBasis_apply (n : ℝ) (k : ℕ) (x : ℝ) :
    szaszBasis n k x = (n * x) ^ k / (k.factorial : ℝ) * Real.exp (-(n * x)) := by rfl

@[simp, grind =]
theorem szaszBasis_zero_right (n : ℝ) (k : ℕ) :
    szaszBasis n k 0 = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp [szaszBasis_apply]

@[simp, grind =]
theorem szaszBasis_zero_left (k : ℕ) (x : ℝ) :
    szaszBasis 0 k x = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp [szaszBasis_apply]

@[simp, grind =]
theorem szaszBasis_zero_index (n x : ℝ) :
    szaszBasis n 0 x = Real.exp (-(n * x)) := by
  simp [szaszBasis_apply]

/-- Continuity of the Szász–Mirakjan basis function $x \mapsto s_{n,k}(x)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_szaszBasis (n : ℝ) (k : ℕ) : Continuous (szaszBasis n k) := by
  rw [szaszBasis_def]
  fun_prop

/-- Measurability of the Szász–Mirakjan basis function $x \mapsto s_{n,k}(x)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_szaszBasis (n : ℝ) (k : ℕ) : Measurable (szaszBasis n k) :=
  (continuous_szaszBasis n k).measurable

/-- Nonnegativity of `szaszBasis n k x` whenever $0 \le n x$. -/
theorem szaszBasis_nonneg_of_mul_nonneg {n x : ℝ} (hnx : 0 ≤ n * x) (k : ℕ) :
    0 ≤ szaszBasis n k x := by
  rw [szaszBasis_apply]
  positivity

/-- Nonnegativity of `szaszBasis n k x` for $0 \le n$ and $0 \le x$. -/
theorem szaszBasis_nonneg {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ szaszBasis n k x :=
  szaszBasis_nonneg_of_mul_nonneg (mul_nonneg hn hx) k

/-- Universal modulus identity $|s_{n,k}(x)| = e^{|n x| - n x} s_{|n|,k}(|x|)$ for all
$n, x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem abs_szaszBasis (n : ℝ) (k : ℕ) (x : ℝ) :
    |szaszBasis n k x| = Real.exp (|n * x| - n * x) * szaszBasis |n| k |x| := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  rw [szaszBasis_apply, szaszBasis_apply, abs_mul, abs_div, abs_pow,
    abs_of_pos hfac, abs_of_pos (Real.exp_pos _), ← abs_mul]
  calc |n * x| ^ k / (k.factorial : ℝ) * Real.exp (-(n * x))
    _ = |n * x| ^ k / (k.factorial : ℝ) *
        (Real.exp (|n * x| - n * x) * Real.exp (-|n * x|)) := by
        rw [← Real.exp_add]
        ring_nf
    _ = Real.exp (|n * x| - n * x) *
        (|n * x| ^ k / (k.factorial : ℝ) * Real.exp (-|n * x|)) := by ring

/-- Modulus identity $|s_{n,k}(x)| = e^{n(|x| - x)} s_{n,k}(|x|)$ for $0 \le n$, $k \in \mathbb{N}$,
and all $x \in \mathbb{R}$. -/
theorem abs_szaszBasis_of_nonneg {n : ℝ} (hn : 0 ≤ n) (k : ℕ) (x : ℝ) :
    |szaszBasis n k x| = Real.exp (n * (|x| - x)) * szaszBasis n k |x| := by
  rw [abs_szaszBasis, abs_mul, abs_of_nonneg hn, mul_sub]

/-- Partition of unity for the Szász–Mirakjan basis: $\sum_{k=0}^\infty s_{n,k}(x) = 1$ for all
$n, x \in \mathbb{R}$. -/
theorem hasSum_szaszBasis (n x : ℝ) : HasSum (fun k : ℕ ↦ szaszBasis n k x) 1 := by
  have h := (hasSum_pow_div_factorial_exp (n * x)).mul_right (Real.exp (-(n * x)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact h.congr_fun fun k ↦ (szaszBasis_apply n k x).symm

/-- Summability of $k \mapsto s_{n,k}(x)$ for all $n, x \in \mathbb{R}$. -/
theorem summable_szaszBasis (n x : ℝ) : Summable (fun k : ℕ ↦ szaszBasis n k x) :=
  (hasSum_szaszBasis n x).summable

/-- Summability of $k \mapsto |s_{n,k}(x)|$ for all $n, x \in \mathbb{R}$. -/
theorem summable_abs_szaszBasis (n x : ℝ) : Summable (fun k : ℕ ↦ |szaszBasis n k x|) := by
  simp_rw [abs_szaszBasis]
  exact (summable_szaszBasis |n| |x|).mul_left _

@[simp]
theorem tsum_szaszBasis (n x : ℝ) : (∑' k : ℕ, szaszBasis n k x) = 1 :=
  (hasSum_szaszBasis n x).tsum_eq

/-- Every basis element satisfies $s_{n,k}(x) \le 1$ when $0 \le n$ and $0 \le x$. -/
theorem szaszBasis_le_one {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (k : ℕ) :
    szaszBasis n k x ≤ 1 :=
  le_hasSum (hasSum_szaszBasis n x) k fun j _ ↦ szaszBasis_nonneg hn hx j

/-- Integrability of $s_{n,k}$ on $(0, \infty)$ for $0 < n$ and $k \in \mathbb{N}$. -/
theorem integrableOn_szaszBasis_Ioi {n : ℝ} (hn : 0 < n) (k : ℕ) :
    IntegrableOn (szaszBasis n k) (Set.Ioi (0 : ℝ)) volume := by
  have heq : szaszBasis n k =
      fun t : ℝ ↦ n ^ k / (k.factorial : ℝ) * (t ^ k * Real.exp (-(n * t))) := by
    ext t
    rw [szaszBasis_apply, mul_pow]
    ring
  rw [heq]
  exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hn).const_mul _

/-- Integrability of $s_{n,k}$ on $[0, \infty)$ for $0 < n$ and $k \in \mathbb{N}$. -/
theorem integrableOn_szaszBasis {n : ℝ} (hn : 0 < n) (k : ℕ) :
    IntegrableOn (szaszBasis n k) (Set.Ici (0 : ℝ)) volume :=
  (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp (integrableOn_szaszBasis_Ioi hn k)

/-- Gamma moment identity on $(0, \infty)$: $\int_{(0,\infty)} s_{n,k}(t)\,dt = 1 / n$ for $0 < n$
and every $k \in \mathbb{N}$. -/
theorem integral_szaszBasis_Ioi {n : ℝ} (hn : 0 < n) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), szaszBasis n k t = 1 / n := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have heq : ∀ t : ℝ, szaszBasis n k t =
      n ^ k / (k.factorial : ℝ) * (t ^ k * Real.exp (-(n * t))) := fun t ↦ by
    rw [szaszBasis_apply, mul_pow]
    ring
  calc ∫ t in Set.Ioi (0 : ℝ), szaszBasis n k t
    _ = ∫ t in Set.Ioi (0 : ℝ),
          n ^ k / (k.factorial : ℝ) * (t ^ k * Real.exp (-(n * t))) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heq t
    _ = n ^ k / (k.factorial : ℝ) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-(n * t)) :=
        integral_const_mul _ _
    _ = n ^ k / (k.factorial : ℝ) * ((k.factorial : ℝ) / n ^ (k + 1)) := by
        rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi k hn]
    _ = 1 / n := by
        have hn0 : n ≠ 0 := hn.ne'
        rw [pow_succ]
        field_simp

/-- Gamma moment identity on $[0, \infty)$: $\int_{[0,\infty)} s_{n,k}(t)\,dt = 1 / n$ for $0 < n$
and every $k \in \mathbb{N}$. -/
theorem integral_szaszBasis_Ici {n : ℝ} (hn : 0 < n) (k : ℕ) :
    ∫ t in Set.Ici (0 : ℝ), szaszBasis n k t = 1 / n := by
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici, integral_szaszBasis_Ioi hn k]

/-- Sharpness of the positivity hypothesis $0 < n$ in `MeasureTheory.integrableOn_szaszBasis`: at
$n = 0$, the zero-th basis function $s_{0,0} \equiv 1$ fails to be integrable on $[0, \infty)$. -/
theorem not_integrableOn_szaszBasis_zero :
    ¬ IntegrableOn (szaszBasis 0 0) (Set.Ici (0 : ℝ)) volume := by
  rw [← integrableOn_congr_set_ae Ioi_ae_eq_Ici]
  refine fun h ↦ TauCeti.MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm
    zero_lt_one (0 : ℝ) ?_ h
  exact Filter.Eventually.of_forall fun t ↦ by simp

/-- Pointwise product identity for Szász–Mirakjan basis functions when $m + n \ne 0$:
$s_{m,\mu}(t) s_{n,\nu}(t) = \frac{m^\mu n^\nu}{(m + n)^{\mu + \nu}} \binom{\mu + \nu}{\nu}
s_{m+n, \mu+\nu}(t)$. -/
theorem szaszBasis_mul_szaszBasis_of_add_ne_zero {m n : ℝ} (hmn : m + n ≠ 0) (μ ν : ℕ)
    (t : ℝ) :
    szaszBasis m μ t * szaszBasis n ν t =
      m ^ μ * n ^ ν / (m + n) ^ (μ + ν) * ((μ + ν).choose ν : ℝ) *
        szaszBasis (m + n) (μ + ν) t := by
  have hμ : (μ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr μ.factorial_ne_zero
  have hν : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ν.factorial_ne_zero
  have hμν : ((μ + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (μ + ν).factorial_ne_zero
  have hchoose : ((μ + ν).choose ν : ℝ) * (ν.factorial : ℝ) * (μ.factorial : ℝ) =
      ((μ + ν).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left ν μ)
    rw [Nat.add_sub_cancel_right] at hnat
    exact_mod_cast hnat
  simp only [szaszBasis_apply, mul_pow]
  have hexp : Real.exp (-(m * t)) * Real.exp (-(n * t)) = Real.exp (-((m + n) * t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc m ^ μ * t ^ μ / (μ.factorial : ℝ) * Real.exp (-(m * t)) *
        (n ^ ν * t ^ ν / (ν.factorial : ℝ) * Real.exp (-(n * t)))
    _ = m ^ μ * n ^ ν * (t ^ μ * t ^ ν) / ((μ.factorial : ℝ) * (ν.factorial : ℝ)) *
        (Real.exp (-(m * t)) * Real.exp (-(n * t))) := by ring
    _ = m ^ μ * n ^ ν * t ^ (μ + ν) / ((μ.factorial : ℝ) * (ν.factorial : ℝ)) *
        Real.exp (-((m + n) * t)) := by rw [← pow_add, hexp]
    _ = m ^ μ * n ^ ν / (m + n) ^ (μ + ν) * ((μ + ν).choose ν : ℝ) *
        ((m + n) ^ (μ + ν) * t ^ (μ + ν) / ((μ + ν).factorial : ℝ) *
          Real.exp (-((m + n) * t))) := by
        field_simp
        rw [← hchoose]
        ring

/-- Pointwise product identity for Szász–Mirakjan basis functions for $0 < m$ and $0 < n$. -/
theorem szaszBasis_mul_szaszBasis {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (μ ν : ℕ) (t : ℝ) :
    szaszBasis m μ t * szaszBasis n ν t =
      m ^ μ * n ^ ν / (m + n) ^ (μ + ν) * ((μ + ν).choose ν : ℝ) *
        szaszBasis (m + n) (μ + ν) t :=
  szaszBasis_mul_szaszBasis_of_add_ne_zero (add_pos hm hn).ne' μ ν t

/-- Integrability of the basis product $t \mapsto s_{m,\mu}(t) s_{n,\nu}(t)$ on $[0, \infty)$ for
$0 < m$ and $0 < n$. -/
theorem integrableOn_szaszBasis_mul {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (μ ν : ℕ) :
    IntegrableOn (fun t ↦ szaszBasis m μ t * szaszBasis n ν t) (Set.Ici (0 : ℝ)) volume := by
  simp_rw [szaszBasis_mul_szaszBasis hm hn μ ν]
  exact (integrableOn_szaszBasis (add_pos hm hn) (μ + ν)).const_mul _

/-- Exact Gram integral of two Szász–Mirakjan basis functions on $[0, \infty)$ for $0 < m$ and
$0 < n$:
$\int_{[0,\infty)} s_{m,\mu}(t) s_{n,\nu}(t)\,dt =
\frac{m^\mu n^\nu}{(m + n)^{\mu + \nu + 1}} \binom{\mu + \nu}{\nu}$. -/
theorem integral_szaszBasis_mul_Ici {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (μ ν : ℕ) :
    ∫ t in Set.Ici (0 : ℝ), szaszBasis m μ t * szaszBasis n ν t =
      m ^ μ * n ^ ν / (m + n) ^ (μ + ν + 1) * ((μ + ν).choose ν : ℝ) := by
  have hmn : m + n ≠ 0 := (add_pos hm hn).ne'
  simp_rw [szaszBasis_mul_szaszBasis hm hn μ ν]
  rw [integral_const_mul, integral_szaszBasis_Ici (add_pos hm hn) (μ + ν), pow_succ]
  field_simp

end SzaszBasis

/-! ### 3. Szász–Mirakjan–Durrmeyer Kernel and Modified Bessel $I_0$ Representation -/

section SzaszDurrmeyerKernel

/-- The Szász–Mirakjan–Durrmeyer kernel
$K_n(x, y) = n \sum_{k=0}^\infty s_{n,k}(x) s_{n,k}(y)$ for $n, x, y \in \mathbb{R}$. -/
noncomputable def szaszDurrmeyerKernel (n x y : ℝ) : ℝ :=
  n * ∑' k : ℕ, szaszBasis n k x * szaszBasis n k y

/-- Unapplied function unfolding of `MeasureTheory.szaszDurrmeyerKernel`. -/
theorem szaszDurrmeyerKernel_def (n : ℝ) :
    szaszDurrmeyerKernel n = fun x y ↦ n * ∑' k : ℕ, szaszBasis n k x * szaszBasis n k y := by
  rfl

@[grind =]
theorem szaszDurrmeyerKernel_apply (n x y : ℝ) :
    szaszDurrmeyerKernel n x y = n * ∑' k : ℕ, szaszBasis n k x * szaszBasis n k y := by rfl

/-- Universal norm summability of $k \mapsto \|s_{n,k}(x) s_{n,k}(y)\|$ for all
$n, x, y \in \mathbb{R}$. -/
theorem summable_norm_szaszBasis_mul (n x y : ℝ) :
    Summable (fun k : ℕ ↦ ‖szaszBasis n k x * szaszBasis n k y‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_abs_szaszBasis n x).mul_right (Real.exp (|n * y| - n * y)))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_szaszBasis n k y]
  have hle : szaszBasis |n| k |y| ≤ 1 :=
    szaszBasis_le_one (abs_nonneg n) (abs_nonneg y) k
  calc |szaszBasis n k x| * (Real.exp (|n * y| - n * y) * szaszBasis |n| k |y|)
    _ ≤ |szaszBasis n k x| * (Real.exp (|n * y| - n * y) * 1) := by gcongr
    _ = |szaszBasis n k x| * Real.exp (|n * y| - n * y) := by ring

/-- Universal summability of $k \mapsto s_{n,k}(x) s_{n,k}(y)$ for all $n, x, y \in \mathbb{R}$. -/
theorem summable_szaszBasis_mul (n x y : ℝ) :
    Summable (fun k : ℕ ↦ szaszBasis n k x * szaszBasis n k y) :=
  (summable_norm_szaszBasis_mul n x y).of_norm

/-- Symmetry of the Szász–Mirakjan–Durrmeyer kernel: $K_n(x, y) = K_n(y, x)$. -/
theorem szaszDurrmeyerKernel_comm (n x y : ℝ) :
    szaszDurrmeyerKernel n x y = szaszDurrmeyerKernel n y x := by
  simp only [szaszDurrmeyerKernel_apply, mul_comm (szaszBasis n _ x)]

@[simp, grind =]
theorem szaszDurrmeyerKernel_zero_left (n y : ℝ) :
    szaszDurrmeyerKernel n 0 y = n * Real.exp (-(n * y)) := by
  rw [szaszDurrmeyerKernel_apply]
  simp [tsum_ite_eq]

@[simp, grind =]
theorem szaszDurrmeyerKernel_zero_right (n x : ℝ) :
    szaszDurrmeyerKernel n x 0 = n * Real.exp (-(n * x)) := by
  rw [szaszDurrmeyerKernel_comm, szaszDurrmeyerKernel_zero_left]

@[simp, grind =]
theorem szaszDurrmeyerKernel_zero_param (x y : ℝ) :
    szaszDurrmeyerKernel 0 x y = 0 := by
  simp [szaszDurrmeyerKernel_apply]

/-- Nonnegativity of $K_n(x, y)$ for $0 \le n$, $0 \le x$, and $0 \le y$. -/
theorem szaszDurrmeyerKernel_nonneg {n x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ szaszDurrmeyerKernel n x y := by
  rw [szaszDurrmeyerKernel_apply]
  exact mul_nonneg hn (tsum_nonneg fun k ↦
    mul_nonneg (szaszBasis_nonneg hn hx k) (szaszBasis_nonneg hn hy k))

/-- Uniform basis bound $|s_{n,k}(x)| \le e^{2 n R} s_{n,k}(R)$ for $0 \le n$ and $|x| \le R$. -/
private lemma abs_szaszBasis_le_of_abs_le {n x R : ℝ} (hn : 0 ≤ n) (hx : |x| ≤ R) (k : ℕ) :
    |szaszBasis n k x| ≤ Real.exp (2 * n * R) * szaszBasis n k R := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hnx : |n * x| ≤ n * R := by
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hx hn
  have hexp : Real.exp (-(n * x)) ≤ Real.exp (2 * n * R) * Real.exp (-(n * R)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hneg : -R ≤ x := (abs_le.mp hx).1
    nlinarith
  rw [szaszBasis_apply, szaszBasis_apply, abs_mul, abs_div, abs_pow, abs_of_pos hfac,
    abs_of_pos (Real.exp_pos _)]
  calc |n * x| ^ k / (k.factorial : ℝ) * Real.exp (-(n * x))
    _ ≤ (n * R) ^ k / (k.factorial : ℝ) *
        (Real.exp (2 * n * R) * Real.exp (-(n * R))) := by
        gcongr
    _ = Real.exp (2 * n * R) * ((n * R) ^ k / (k.factorial : ℝ) * Real.exp (-(n * R))) := by ring

/-- Pointwise modulus bound $|K_n(x, y)| \le e^{n(|x| - x)} K_n(|x|, y)$ for $0 \le n$, $0 \le y$,
and every $x \in \mathbb{R}$. -/
theorem abs_szaszDurrmeyerKernel_le {n y : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y) (x : ℝ) :
    |szaszDurrmeyerKernel n x y| ≤ Real.exp (n * (|x| - x)) * szaszDurrmeyerKernel n |x| y := by
  rw [szaszDurrmeyerKernel_apply, abs_mul, abs_of_nonneg hn]
  calc n * |∑' k : ℕ, szaszBasis n k x * szaszBasis n k y|
    _ ≤ n * ∑' k : ℕ, ‖szaszBasis n k x * szaszBasis n k y‖ := by
        gcongr
        exact norm_tsum_le_tsum_norm (summable_norm_szaszBasis_mul n x y)
    _ = n * ∑' k : ℕ, Real.exp (n * (|x| - x)) * (szaszBasis n k |x| * szaszBasis n k y) := by
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_szaszBasis_of_nonneg hn k x,
          abs_of_nonneg (szaszBasis_nonneg hn hy k), mul_assoc]
    _ = Real.exp (n * (|x| - x)) * szaszDurrmeyerKernel n |x| y := by
        rw [tsum_mul_left, szaszDurrmeyerKernel_apply]
        ring

/-- Uniform compact-ball modulus bound $|K_n(x, y)| \le e^{2 n R} K_n(R, y)$ for $0 \le n$,
$0 \le y$, and $|x| \le R$. -/
theorem abs_szaszDurrmeyerKernel_le_of_abs_le {n x y R : ℝ} (hn : 0 ≤ n) (hx : |x| ≤ R)
    (hy : 0 ≤ y) :
    |szaszDurrmeyerKernel n x y| ≤ Real.exp (2 * n * R) * szaszDurrmeyerKernel n R y := by
  rw [szaszDurrmeyerKernel_apply, abs_mul, abs_of_nonneg hn]
  have hsum_rhs : Summable fun k : ℕ ↦
      Real.exp (2 * n * R) * (szaszBasis n k R * szaszBasis n k y) :=
    (summable_szaszBasis_mul n R y).mul_left _
  have htsum : (∑' k : ℕ, ‖szaszBasis n k x * szaszBasis n k y‖) ≤
      ∑' k : ℕ, Real.exp (2 * n * R) * (szaszBasis n k R * szaszBasis n k y) := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_norm_szaszBasis_mul n x y) hsum_rhs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (szaszBasis_nonneg hn hy k)]
    calc |szaszBasis n k x| * szaszBasis n k y
      _ ≤ (Real.exp (2 * n * R) * szaszBasis n k R) * szaszBasis n k y :=
          mul_le_mul_of_nonneg_right (abs_szaszBasis_le_of_abs_le hn hx k)
            (szaszBasis_nonneg hn hy k)
      _ = Real.exp (2 * n * R) * (szaszBasis n k R * szaszBasis n k y) := by ring
  calc n * |∑' k : ℕ, szaszBasis n k x * szaszBasis n k y|
    _ ≤ n * ∑' k : ℕ, ‖szaszBasis n k x * szaszBasis n k y‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_norm_szaszBasis_mul n x y)) hn
    _ ≤ n * ∑' k : ℕ, Real.exp (2 * n * R) * (szaszBasis n k R * szaszBasis n k y) :=
        mul_le_mul_of_nonneg_left htsum hn
    _ = Real.exp (2 * n * R) * szaszDurrmeyerKernel n R y := by
        rw [tsum_mul_left, szaszDurrmeyerKernel_apply]
        ring

/-- Joint continuity of $(x, y) \mapsto K_n(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_szaszDurrmeyerKernel (n : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ szaszDurrmeyerKernel n p.1 p.2 := by
  simp only [szaszDurrmeyerKernel_apply]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
  let R : ℝ := ‖p₀‖ + 1
  let S : Set (ℝ × ℝ) := Metric.closedBall 0 R
  have hmem : S ∈ 𝓝 p₀ := Metric.closedBall_mem_nhds_of_mem (by simp [R])
  have hcontS : Continuous fun q : S ↦
      ∑' k : ℕ, szaszBasis n k q.val.1 * szaszBasis n k q.val.2 := by
    refine continuous_tsum
      (fun k ↦ ((continuous_szaszBasis n k).comp (continuous_fst.comp continuous_subtypeVal)).mul
        ((continuous_szaszBasis n k).comp (continuous_snd.comp continuous_subtypeVal)))
      ((summable_szaszBasis |n| R).mul_left (Real.exp (4 * |n| * R))) fun k q ↦ ?_
    have hq : ‖q.val‖ ≤ R := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right] using q.property
    have hx : |q.val.1| ≤ R := (norm_fst_le q.val).trans hq
    have hy : |q.val.2| ≤ R := (norm_snd_le q.val).trans hq
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hbx : |szaszBasis n k q.val.1| ≤ Real.exp (2 * |n| * R) * szaszBasis |n| k R := by
      have hx' : |q.val.1| ≤ R := hx
      rw [abs_szaszBasis n k q.val.1, szaszBasis_apply, szaszBasis_apply]
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
      have h1 : |n * q.val.1| ≤ |n| * R := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hx' (abs_nonneg n)
      have h2 : -(n * q.val.1) ≤ |n| * R := (neg_le_abs _).trans h1
      have hexp' : Real.exp (|n * q.val.1| - n * q.val.1) * Real.exp (-(|n| * |q.val.1|)) ≤
          Real.exp (2 * |n| * R) * Real.exp (-(|n| * R)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← abs_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (|n * q.val.1| - n * q.val.1) *
            ((|n| * |q.val.1|) ^ k / (k.factorial : ℝ) * Real.exp (-(|n| * |q.val.1|)))
        _ = |n * q.val.1| ^ k / (k.factorial : ℝ) *
            (Real.exp (|n * q.val.1| - n * q.val.1) * Real.exp (-(|n| * |q.val.1|))) := by
            rw [abs_mul]
            ring
        _ ≤ (|n| * R) ^ k / (k.factorial : ℝ) *
            (Real.exp (2 * |n| * R) * Real.exp (-(|n| * R))) := by
            gcongr
        _ = Real.exp (2 * |n| * R) *
            ((|n| * R) ^ k / (k.factorial : ℝ) * Real.exp (-(|n| * R))) := by ring
    have hby : |szaszBasis n k q.val.2| ≤ Real.exp (2 * |n| * R) := by
      rw [abs_szaszBasis n k q.val.2]
      have h1 : |n * q.val.2| ≤ |n| * R := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hy (abs_nonneg n)
      have h2 : -(n * q.val.2) ≤ |n * q.val.2| := neg_le_abs _
      have hexp : Real.exp (|n * q.val.2| - n * q.val.2) ≤ Real.exp (2 * |n| * R) :=
        Real.exp_le_exp.mpr (by linarith)
      have hb1 : szaszBasis |n| k |q.val.2| ≤ 1 :=
        szaszBasis_le_one (abs_nonneg n) (abs_nonneg _) k
      calc Real.exp (|n * q.val.2| - n * q.val.2) * szaszBasis |n| k |q.val.2|
        _ ≤ Real.exp (2 * |n| * R) * 1 :=
            mul_le_mul hexp hb1 (szaszBasis_nonneg (abs_nonneg n) (abs_nonneg _) k)
              (Real.exp_nonneg _)
        _ = Real.exp (2 * |n| * R) := mul_one _
    have hR0 : 0 ≤ R := by positivity
    calc |szaszBasis n k q.val.1| * |szaszBasis n k q.val.2|
      _ ≤ (Real.exp (2 * |n| * R) * szaszBasis |n| k R) * Real.exp (2 * |n| * R) :=
          mul_le_mul hbx hby (abs_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) (szaszBasis_nonneg (abs_nonneg n) hR0 k))
      _ = (Real.exp (2 * |n| * R) * Real.exp (2 * |n| * R)) * szaszBasis |n| k R := by ring
      _ = Real.exp (4 * |n| * R) * szaszBasis |n| k R := by
          rw [← Real.exp_add]
          ring_nf
  exact (continuousOn_iff_continuous_domRestrict.mpr hcontS).continuousAt hmem

/-- Continuity of $y \mapsto K_n(x, y)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_szaszDurrmeyerKernel_right (n x : ℝ) :
    Continuous (szaszDurrmeyerKernel n x) :=
  (continuous_szaszDurrmeyerKernel n).comp (continuous_const.prodMk continuous_id)

/-- Continuity of $x \mapsto K_n(x, y)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_szaszDurrmeyerKernel_left (n y : ℝ) :
    Continuous (fun x ↦ szaszDurrmeyerKernel n x y) :=
  (continuous_szaszDurrmeyerKernel n).comp (continuous_id.prodMk continuous_const)

/-- Joint measurability of $(x, y) \mapsto K_n(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_szaszDurrmeyerKernel (n : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ szaszDurrmeyerKernel n p.1 p.2 :=
  (continuous_szaszDurrmeyerKernel n).measurable

/-- Closed-form representation of the Szász–Mirakjan–Durrmeyer kernel on $[0, \infty)^2$ in terms
of the order-zero modified Bessel function $I_0$:
$K_n(x, y) = n e^{-n(x + y)} I_0(2 n \sqrt{x y})$ for every $n \in \mathbb{R}$ and $0 \le x, y$. -/
theorem szaszDurrmeyerKernel_eq_besselI (n : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    szaszDurrmeyerKernel n x y =
      n * Real.exp (-(n * (x + y))) * Real.besselI 0 (2 * n * Real.sqrt (x * y)) := by
  have hxy : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  rw [szaszDurrmeyerKernel_apply, Real.besselI_zero_eq_tsum]
  have hterm (k : ℕ) :
      szaszBasis n k x * szaszBasis n k y =
        Real.exp (-(n * (x + y))) *
          (((k.factorial : ℝ) ^ 2)⁻¹ * ((2 * n * Real.sqrt (x * y)) ^ 2 / 4) ^ k) := by
    rw [szaszBasis_apply, szaszBasis_apply]
    have harg : (2 * n * Real.sqrt (x * y)) ^ 2 / 4 = (n * x) * (n * y) := by
      calc (2 * n * Real.sqrt (x * y)) ^ 2 / 4
        _ = n ^ 2 * Real.sqrt (x * y) ^ 2 := by ring
        _ = n ^ 2 * (x * y) := by rw [hxy]
        _ = (n * x) * (n * y) := by ring
    have hexp : Real.exp (-(n * x)) * Real.exp (-(n * y)) = Real.exp (-(n * (x + y))) := by
      rw [← Real.exp_add]
      ring_nf
    rw [harg]
    calc (n * x) ^ k / (k.factorial : ℝ) * Real.exp (-(n * x)) *
          ((n * y) ^ k / (k.factorial : ℝ) * Real.exp (-(n * y)))
      _ = (Real.exp (-(n * x)) * Real.exp (-(n * y))) *
          (((k.factorial : ℝ) ^ 2)⁻¹ * ((n * x) ^ k * (n * y) ^ k)) := by ring
      _ = Real.exp (-(n * (x + y))) *
          (((k.factorial : ℝ) ^ 2)⁻¹ * ((n * x * (n * y)) ^ k)) := by
          rw [hexp, ← mul_pow]
  simp_rw [hterm, tsum_mul_left]
  ring

/-- Integrability of $y \mapsto K_n(x, y)$ on $[0, \infty)$ for $0 < n$ and every
$x \in \mathbb{R}$. -/
theorem integrableOn_szaszDurrmeyerKernel_right {n : ℝ} (hn : 0 < n) (x : ℝ) :
    IntegrableOn (fun y ↦ szaszDurrmeyerKernel n x y) (Set.Ici (0 : ℝ)) volume := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k y ↦ szaszBasis n k x * szaszBasis n k y
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (integrableOn_szaszBasis hn k).const_mul (szaszBasis n k x)
  have hF_norm (k : ℕ) : ∫ y, ‖F k y‖ ∂μ = |szaszBasis n k x| * (1 / n) := by
    have heq : ∀ y ∈ Set.Ici (0 : ℝ), ‖F k y‖ = |szaszBasis n k x| * szaszBasis n k y := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszBasis_nonneg hn.le hy k)]
    rw [setIntegral_congr_fun measurableSet_Ici heq, integral_const_mul,
      integral_szaszBasis_Ici hn k]
  have hF_sum : Summable fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ := by
    simp_rw [hF_norm]
    exact (summable_abs_szaszBasis n x).mul_right (1 / n)
  have hcont : Continuous fun y : ℝ ↦ ∑' k : ℕ, F k y := by
    have heq : (fun y : ℝ ↦ ∑' k : ℕ, F k y) = fun y ↦ n⁻¹ * szaszDurrmeyerKernel n x y := by
      ext y
      rw [szaszDurrmeyerKernel_apply, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    rw [heq]
    exact continuous_const.mul (continuous_szaszDurrmeyerKernel_right n x)
  have hint := integrable_tsum_of_summable_integral_norm hcont.aestronglyMeasurable hF_int hF_sum
  simpa only [IntegrableOn, szaszDurrmeyerKernel_apply] using hint.const_mul n

/-- Integrability of $x \mapsto K_n(x, y)$ on $[0, \infty)$ for $0 < n$ and every
$y \in \mathbb{R}$. -/
theorem integrableOn_szaszDurrmeyerKernel_left {n : ℝ} (hn : 0 < n) (y : ℝ) :
    IntegrableOn (fun x ↦ szaszDurrmeyerKernel n x y) (Set.Ici (0 : ℝ)) volume := by
  simp_rw [szaszDurrmeyerKernel_comm n _ y]
  exact integrableOn_szaszDurrmeyerKernel_right hn y

/-- Markov normalization of the Szász–Mirakjan–Durrmeyer kernel in the second variable:
$\int_{[0,\infty)} K_n(x, y)\,dy = 1$ for $0 < n$ and every $x \in \mathbb{R}$. -/
theorem integral_szaszDurrmeyerKernel_right {n : ℝ} (hn : 0 < n) (x : ℝ) :
    ∫ y in Set.Ici (0 : ℝ), szaszDurrmeyerKernel n x y = 1 := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k y ↦ szaszBasis n k x * szaszBasis n k y
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (integrableOn_szaszBasis hn k).const_mul (szaszBasis n k x)
  have hF_norm (k : ℕ) : ∫ y, ‖F k y‖ ∂μ = |szaszBasis n k x| * (1 / n) := by
    have heq : ∀ y ∈ Set.Ici (0 : ℝ), ‖F k y‖ = |szaszBasis n k x| * szaszBasis n k y := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszBasis_nonneg hn.le hy k)]
    rw [setIntegral_congr_fun measurableSet_Ici heq, integral_const_mul,
      integral_szaszBasis_Ici hn k]
  have hF_sum : Summable fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ := by
    simp_rw [hF_norm]
    exact (summable_abs_szaszBasis n x).mul_right (1 / n)
  simp only [szaszDurrmeyerKernel_apply]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (k : ℕ) : ∫ y, F k y ∂μ = szaszBasis n k x * (1 / n) := by
    dsimp [F, μ]
    rw [integral_const_mul, integral_szaszBasis_Ici hn k]
  simp_rw [hterm, tsum_mul_right, tsum_szaszBasis, one_mul]
  exact mul_one_div_cancel hn.ne'

/-- Markov normalization of the Szász–Mirakjan–Durrmeyer kernel in the first variable:
$\int_{[0,\infty)} K_n(x, y)\,dx = 1$ for $0 < n$ and every $y \in \mathbb{R}$. -/
theorem integral_szaszDurrmeyerKernel_left {n : ℝ} (hn : 0 < n) (y : ℝ) :
    ∫ x in Set.Ici (0 : ℝ), szaszDurrmeyerKernel n x y = 1 := by
  simp_rw [szaszDurrmeyerKernel_comm n _ y]
  exact integral_szaszDurrmeyerKernel_right hn y

end SzaszDurrmeyerKernel

/-! ### 4. Exponential Growth Spaces $W_\alpha$ and the Operator $S_n$ -/

section SzaszDurrmeyerOperator

/-- Exponential growth condition on $[0, \infty)$: $f$ is locally integrable on $[0, \infty)$ with
respect to Lebesgue measure and satisfies $|f(t)| \le C e^{\alpha t}$ for all $t \ge 0$ and some
constant $C > 0$. -/
def HasExpGrowthOnIci (α : ℝ) (f : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn f (Set.Ici (0 : ℝ)) volume ∧
    ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (α * t)

/-- Unapplied predicate unfolding of `MeasureTheory.HasExpGrowthOnIci`. -/
theorem hasExpGrowthOnIci_def (α : ℝ) :
    HasExpGrowthOnIci α = fun f ↦
      LocallyIntegrableOn f (Set.Ici (0 : ℝ)) volume ∧
        ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (α * t) := by rfl

@[simp, grind =]
theorem hasExpGrowthOnIci_iff (α : ℝ) (f : ℝ → ℝ) :
    HasExpGrowthOnIci α f ↔
      LocallyIntegrableOn f (Set.Ici (0 : ℝ)) volume ∧
        ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (α * t) := Iff.rfl

/-- Local integrability projection from `MeasureTheory.HasExpGrowthOnIci`. -/
theorem HasExpGrowthOnIci.locallyIntegrableOn {α : ℝ} {f : ℝ → ℝ} (hf : HasExpGrowthOnIci α f) :
    LocallyIntegrableOn f (Set.Ici (0 : ℝ)) volume :=
  hf.1

/-- Exponential bound projection from `MeasureTheory.HasExpGrowthOnIci`. -/
theorem HasExpGrowthOnIci.exists_bound {α : ℝ} {f : ℝ → ℝ} (hf : HasExpGrowthOnIci α f) :
    ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (α * t) :=
  hf.2

/-- Monotonicity of exponential growth spaces: if $\alpha \le \beta$, then
`HasExpGrowthOnIci α f` implies `HasExpGrowthOnIci β f`. -/
theorem HasExpGrowthOnIci.mono {α β : ℝ} (hαβ : α ≤ β) {f : ℝ → ℝ}
    (hf : HasExpGrowthOnIci α f) : HasExpGrowthOnIci β f := by
  rcases hf with ⟨hloc, C, hC, hbound⟩
  refine ⟨hloc, C, hC, fun t ht ↦ (hbound t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαβ ht)) hC.le

/-- The zero function belongs to $W_\alpha$ for every $\alpha \in \mathbb{R}$. -/
theorem hasExpGrowthOnIci_zero (α : ℝ) : HasExpGrowthOnIci α 0 :=
  ⟨locallyIntegrableOn_const 0, 1, zero_lt_one,
    fun t _ ↦ by simp only [Pi.zero_apply, abs_zero]; positivity⟩

/-- Closure of `HasExpGrowthOnIci α` under addition. -/
theorem HasExpGrowthOnIci.add {α : ℝ} {f g : ℝ → ℝ} (hf : HasExpGrowthOnIci α f)
    (hg : HasExpGrowthOnIci α g) : HasExpGrowthOnIci α (f + g) := by
  rcases hf with ⟨hfloc, C₁, hC₁, hfB⟩
  rcases hg with ⟨hgloc, C₂, hC₂, hgB⟩
  refine ⟨hfloc.add hgloc, C₁ + C₂, add_pos hC₁ hC₂, fun t ht ↦ ?_⟩
  calc |f t + g t|
    _ ≤ |f t| + |g t| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (α * t) + C₂ * Real.exp (α * t) := add_le_add (hfB t ht) (hgB t ht)
    _ = (C₁ + C₂) * Real.exp (α * t) := by ring

/-- Closure of `HasExpGrowthOnIci α` under negation. -/
theorem HasExpGrowthOnIci.neg {α : ℝ} {f : ℝ → ℝ} (hf : HasExpGrowthOnIci α f) :
    HasExpGrowthOnIci α (-f) := by
  rcases hf with ⟨hfloc, C, hC, hfB⟩
  exact ⟨hfloc.neg, C, hC, fun t ht ↦ by simpa using hfB t ht⟩

/-- Closure of `HasExpGrowthOnIci α` under subtraction. -/
theorem HasExpGrowthOnIci.sub {α : ℝ} {f g : ℝ → ℝ} (hf : HasExpGrowthOnIci α f)
    (hg : HasExpGrowthOnIci α g) : HasExpGrowthOnIci α (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `HasExpGrowthOnIci α` under real scalar multiplication. -/
theorem HasExpGrowthOnIci.smul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : HasExpGrowthOnIci α f) :
    HasExpGrowthOnIci α (c • f) := by
  rcases hf with ⟨hfloc, C, hC, hfB⟩
  refine ⟨hfloc.smul c, (|c| + 1) * C, by positivity, fun t ht ↦ ?_⟩
  dsimp
  rw [abs_mul]
  calc |c| * |f t|
    _ ≤ (|c| + 1) * (C * Real.exp (α * t)) :=
        mul_le_mul (by linarith) (hfB t ht) (abs_nonneg _) (by positivity)
    _ = (|c| + 1) * C * Real.exp (α * t) := by ring

/-- The pure exponential $t \mapsto e^{\alpha t}$ belongs to $W_\alpha$ for every
$\alpha \in \mathbb{R}$. -/
theorem hasExpGrowthOnIci_exp (α : ℝ) : HasExpGrowthOnIci α (fun t ↦ Real.exp (α * t)) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    |>.locallyIntegrableOn measurableSet_Ici, 1, zero_lt_one, fun t _ ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul]

/-- Every constant function belongs to $W_\alpha$ when $0 \le \alpha$. -/
theorem hasExpGrowthOnIci_const {α : ℝ} (hα : 0 ≤ α) (c : ℝ) :
    HasExpGrowthOnIci α (fun _ ↦ c) := by
  refine ⟨locallyIntegrableOn_const c, |c| + 1, by positivity, fun t ht ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (α * t) := Real.one_le_exp (mul_nonneg hα ht)
  calc |c|
    _ ≤ (|c| + 1) * 1 := by linarith
    _ ≤ (|c| + 1) * Real.exp (α * t) := by gcongr

/-- The real vector space $W_\alpha$ of locally integrable functions on $[0, \infty)$ of
exponential growth rate at most $\alpha$, bundled as a `Submodule ℝ (ℝ → ℝ)`. -/
def expGrowthSubmodule (α : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | HasExpGrowthOnIci α f}
  add_mem' hf hg := hf.add hg
  zero_mem' := hasExpGrowthOnIci_zero α
  smul_mem' c _ hf := hf.smul c

/-- Carrier set unfolding of `MeasureTheory.expGrowthSubmodule`. -/
theorem expGrowthSubmodule_def (α : ℝ) :
    (expGrowthSubmodule α : Set (ℝ → ℝ)) = {f | HasExpGrowthOnIci α f} := by rfl

@[simp, grind =]
theorem mem_expGrowthSubmodule_iff {α : ℝ} {f : ℝ → ℝ} :
    f ∈ expGrowthSubmodule α ↔ HasExpGrowthOnIci α f := Iff.rfl

/-- Inclusion of exponential growth submodules: $W_\alpha \le W_\beta$ whenever
$\alpha \le \beta$. -/
theorem expGrowthSubmodule_mono {α β : ℝ} (hαβ : α ≤ β) :
    expGrowthSubmodule α ≤ expGrowthSubmodule β :=
  fun _ hf ↦ (mem_expGrowthSubmodule_iff.mp hf).mono hαβ

/-- Membership of $t \mapsto e^{\alpha t}$ in `MeasureTheory.expGrowthSubmodule α`. -/
theorem exp_mem_expGrowthSubmodule (α : ℝ) :
    (fun t ↦ Real.exp (α * t)) ∈ expGrowthSubmodule α :=
  hasExpGrowthOnIci_exp α

/-- The Szász–Mirakjan–Durrmeyer integral operator
$(S_n f)(x) = \int_{[0,\infty)} f(y) K_n(x, y)\,dy$ for $n \in \mathbb{R}$,
$f : \mathbb{R} \to \mathbb{R}$, and $x \in \mathbb{R}$. -/
noncomputable def szaszDurrmeyer (n : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ici (0 : ℝ), f y * szaszDurrmeyerKernel n x y

/-- Unapplied function unfolding of `MeasureTheory.szaszDurrmeyer`. -/
theorem szaszDurrmeyer_def (n : ℝ) (f : ℝ → ℝ) :
    szaszDurrmeyer n f = fun x ↦ ∫ y in Set.Ici (0 : ℝ), f y * szaszDurrmeyerKernel n x y := by rfl

@[grind =]
theorem szaszDurrmeyer_apply (n : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    szaszDurrmeyer n f x = ∫ y in Set.Ici (0 : ℝ), f y * szaszDurrmeyerKernel n x y := by rfl

@[simp, grind =]
theorem szaszDurrmeyer_zero (n : ℝ) (x : ℝ) :
    szaszDurrmeyer n 0 x = 0 := by
  simp [szaszDurrmeyer_apply]

@[simp]
theorem szaszDurrmeyer_const {n : ℝ} (hn : 0 < n) (c x : ℝ) :
    szaszDurrmeyer n (fun _ ↦ c) x = c := by
  rw [szaszDurrmeyer_apply, integral_const_mul, integral_szaszDurrmeyerKernel_right hn, mul_one]

private lemma exp_mul_szaszBasis {α n : ℝ} (hαn : α < n) (k : ℕ) (y : ℝ) :
    Real.exp (α * y) * szaszBasis n k y =
      (n / (n - α)) ^ k * szaszBasis (n - α) k y := by
  have hsub : n - α ≠ 0 := (sub_pos.mpr hαn).ne'
  rw [szaszBasis_apply, szaszBasis_apply]
  have hpow : (n * y) ^ k = (n / (n - α)) ^ k * ((n - α) * y) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hexp : Real.exp (α * y) * Real.exp (-(n * y)) = Real.exp (-((n - α) * y)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hpow]
  calc Real.exp (α * y) *
        ((n / (n - α)) ^ k * ((n - α) * y) ^ k / (k.factorial : ℝ) * Real.exp (-(n * y)))
    _ = (n / (n - α)) ^ k * (((n - α) * y) ^ k / (k.factorial : ℝ)) *
        (Real.exp (α * y) * Real.exp (-(n * y))) := by ring
    _ = (n / (n - α)) ^ k *
        (((n - α) * y) ^ k / (k.factorial : ℝ) * Real.exp (-((n - α) * y))) := by
        rw [hexp, mul_assoc]

private lemma summable_integral_norm_exp_szaszTerm {α n : ℝ} (hαn : α < n) (hn : 0 < n) (x : ℝ) :
    Summable fun k : ℕ ↦ ∫ y in Set.Ici (0 : ℝ),
      ‖szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y‖ := by
  have hsub : 0 < n - α := sub_pos.mpr hαn
  have hratio : 0 ≤ n / (n - α) := div_nonneg hn.le hsub.le
  have hnorm (k : ℕ) :
      (∫ y in Set.Ici (0 : ℝ),
        ‖szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y‖) =
        (|n ^ 2 * x / (n - α)| ^ k / (k.factorial : ℝ)) *
          (Real.exp (-(n * x)) * (1 / (n - α))) := by
    have heq : ∀ y ∈ Set.Ici (0 : ℝ),
        ‖szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y‖ =
          (|szaszBasis n k x| * (n / (n - α)) ^ k) * szaszBasis (n - α) k y := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hratio k),
        abs_of_nonneg (szaszBasis_nonneg hsub.le hy k)]
    rw [setIntegral_congr_fun measurableSet_Ici heq, integral_const_mul,
      integral_szaszBasis_Ici hsub k]
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    rw [szaszBasis_apply, abs_mul, abs_div, abs_pow, abs_of_pos hfac,
      abs_of_pos (Real.exp_pos _)]
    have hpow : |n * x| ^ k * (n / (n - α)) ^ k = |n ^ 2 * x / (n - α)| ^ k := by
      rw [← mul_pow]
      congr 1
      have h1 : |n * x| = n * |x| := by rw [abs_mul, abs_of_nonneg hn.le]
      have h2 : |n ^ 2 * x / (n - α)| = n ^ 2 * |x| / (n - α) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg n), abs_of_pos hsub]
      rw [h1, h2]
      ring
    calc |n * x| ^ k / (k.factorial : ℝ) * Real.exp (-(n * x)) * (n / (n - α)) ^ k *
          (1 / (n - α))
      _ = (|n * x| ^ k * (n / (n - α)) ^ k) / (k.factorial : ℝ) *
          (Real.exp (-(n * x)) * (1 / (n - α))) := by ring
      _ = (|n ^ 2 * x / (n - α)| ^ k / (k.factorial : ℝ)) *
          (Real.exp (-(n * x)) * (1 / (n - α))) := by rw [hpow]
  simp_rw [hnorm]
  exact (Real.summable_pow_div_factorial |n ^ 2 * x / (n - α)|).mul_right _

private lemma exp_mul_szaszDurrmeyerKernel_eq_tsum {α n : ℝ} (hαn : α < n) (x y : ℝ) :
    Real.exp (α * y) * szaszDurrmeyerKernel n x y =
      n * ∑' k : ℕ, szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y := by
  rw [szaszDurrmeyerKernel_apply, ← mul_assoc, mul_comm (Real.exp (α * y)), mul_assoc,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  calc Real.exp (α * y) * (szaszBasis n k x * szaszBasis n k y)
    _ = szaszBasis n k x * (Real.exp (α * y) * szaszBasis n k y) := by ring
    _ = szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y := by
        rw [exp_mul_szaszBasis hαn k y]
        ring

/-- Integrability of $y \mapsto e^{\alpha y} K_n(x, y)$ on $[0, \infty)$ for $\alpha < n$, $0 < n$,
and every $x \in \mathbb{R}$. -/
theorem integrableOn_exp_mul_szaszDurrmeyerKernel {α n : ℝ} (hαn : α < n) (hn : 0 < n) (x : ℝ) :
    IntegrableOn (fun y ↦ Real.exp (α * y) * szaszDurrmeyerKernel n x y)
      (Set.Ici (0 : ℝ)) volume := by
  have hsub : 0 < n - α := sub_pos.mpr hαn
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k y ↦
    szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (integrableOn_szaszBasis hsub k).const_mul _
  have hF_sum : Summable fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ :=
    summable_integral_norm_exp_szaszTerm hαn hn x
  have hcont : Continuous fun y : ℝ ↦ ∑' k : ℕ, F k y := by
    have heq : (fun y : ℝ ↦ ∑' k : ℕ, F k y) =
        fun y ↦ n⁻¹ * (Real.exp (α * y) * szaszDurrmeyerKernel n x y) := by
      ext y
      rw [exp_mul_szaszDurrmeyerKernel_eq_tsum hαn x y, ← mul_assoc, inv_mul_cancel₀ hn.ne',
        one_mul]
    rw [heq]
    exact continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_szaszDurrmeyerKernel_right n x))
  have hint := integrable_tsum_of_summable_integral_norm hcont.aestronglyMeasurable hF_int hF_sum
  simpa only [IntegrableOn, exp_mul_szaszDurrmeyerKernel_eq_tsum hαn x] using hint.const_mul n

/-- Exact Laplace-type exponential transform of the Szász–Mirakjan–Durrmeyer kernel: for
$\alpha < n$, $0 < n$, and every $x \in \mathbb{R}$,
$\int_{[0,\infty)} e^{\alpha y} K_n(x, y)\,dy =
\frac{n}{n - \alpha} e^{\alpha n x / (n - \alpha)}$. -/
theorem integral_exp_mul_szaszDurrmeyerKernel {α n : ℝ} (hαn : α < n) (hn : 0 < n) (x : ℝ) :
    ∫ y in Set.Ici (0 : ℝ), Real.exp (α * y) * szaszDurrmeyerKernel n x y =
      n / (n - α) * Real.exp (α * n * x / (n - α)) := by
  have hsub : 0 < n - α := sub_pos.mpr hαn
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k y ↦
    szaszBasis n k x * (n / (n - α)) ^ k * szaszBasis (n - α) k y
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (integrableOn_szaszBasis hsub k).const_mul _
  have hF_sum : Summable fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ :=
    summable_integral_norm_exp_szaszTerm hαn hn x
  simp_rw [exp_mul_szaszDurrmeyerKernel_eq_tsum hαn x]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (k : ℕ) :
      ∫ y, F k y ∂μ =
        ((n ^ 2 * x / (n - α)) ^ k / (k.factorial : ℝ)) *
          (Real.exp (-(n * x)) * (1 / (n - α))) := by
    dsimp [F, μ]
    rw [integral_const_mul, integral_szaszBasis_Ici hsub k, szaszBasis_apply]
    have hpow : (n * x) ^ k * (n / (n - α)) ^ k = (n ^ 2 * x / (n - α)) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    calc (n * x) ^ k / (k.factorial : ℝ) * Real.exp (-(n * x)) * (n / (n - α)) ^ k *
          (1 / (n - α))
      _ = ((n * x) ^ k * (n / (n - α)) ^ k) / (k.factorial : ℝ) *
          (Real.exp (-(n * x)) * (1 / (n - α))) := by ring
      _ = ((n ^ 2 * x / (n - α)) ^ k / (k.factorial : ℝ)) *
          (Real.exp (-(n * x)) * (1 / (n - α))) := by rw [hpow]
  simp_rw [hterm, tsum_mul_right, (hasSum_pow_div_factorial_exp (n ^ 2 * x / (n - α))).tsum_eq]
  have hexp :
      Real.exp (n ^ 2 * x / (n - α)) * Real.exp (-(n * x)) =
        Real.exp (α * n * x / (n - α)) := by
    rw [← Real.exp_add]
    congr 1
    have hne : n - α ≠ 0 := hsub.ne'
    field_simp
    ring
  calc n * (Real.exp (n ^ 2 * x / (n - α)) * (Real.exp (-(n * x)) * (1 / (n - α))))
    _ = n / (n - α) * (Real.exp (n ^ 2 * x / (n - α)) * Real.exp (-(n * x))) := by ring
    _ = n / (n - α) * Real.exp (α * n * x / (n - α)) := by rw [hexp]

/-- Sharpness of the threshold $\alpha < n$: whenever $0 < n \le \alpha$, the function
$y \mapsto e^{\alpha y}$ belongs to $W_\alpha$, yet $y \mapsto e^{\alpha y} K_n(0, y)$ fails to be
integrable on $[0, \infty)$. -/
theorem not_integrableOn_exp_mul_szaszDurrmeyerKernel_zero {α n : ℝ} (hn : 0 < n) (hα : n ≤ α) :
    ¬ IntegrableOn (fun y ↦ Real.exp (α * y) * szaszDurrmeyerKernel n 0 y)
      (Set.Ici (0 : ℝ)) volume := by
  rw [← integrableOn_congr_set_ae Ioi_ae_eq_Ici]
  refine fun h ↦ TauCeti.MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm hn (0 : ℝ) ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  rw [szaszDurrmeyerKernel_zero_left, Real.norm_eq_abs]
  have hexp : 1 ≤ Real.exp ((α - n) * y) :=
    Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hα) hy)
  have heq : Real.exp (α * y) * (n * Real.exp (-(n * y))) = n * Real.exp ((α - n) * y) := by
    calc Real.exp (α * y) * (n * Real.exp (-(n * y)))
      _ = n * (Real.exp (α * y) * Real.exp (-(n * y))) := by ring
      _ = n * Real.exp ((α - n) * y) := by
          rw [← Real.exp_add]
          ring_nf
  rw [heq, abs_of_pos (mul_pos hn (Real.exp_pos _))]
  calc n = n * 1 := (mul_one n).symm
    _ ≤ n * Real.exp ((α - n) * y) := by gcongr

/-- Integrability of $y \mapsto f(y) K_n(x, y)$ on $[0, \infty)$ for every $f \in W_\alpha$,
$0 < n$, $\alpha < n$, and $x \in \mathbb{R}$. -/
theorem integrableOn_mul_szaszDurrmeyerKernel {α n : ℝ} (hn : 0 < n) (hαn : α < n) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    IntegrableOn (fun y ↦ f y * szaszDurrmeyerKernel n x y) (Set.Ici (0 : ℝ)) volume := by
  rcases mem_expGrowthSubmodule_iff.mp hf with ⟨hloc, C, hC, hbound⟩
  have hmaj : IntegrableOn
      (fun y ↦ C * Real.exp (n * (|x| - x)) *
        (Real.exp (α * y) * szaszDurrmeyerKernel n |x| y))
      (Set.Ici (0 : ℝ)) volume :=
    (integrableOn_exp_mul_szaszDurrmeyerKernel hαn hn |x|).const_mul _
  refine Integrable.mono' hmaj
    (hloc.aestronglyMeasurable.mul
      (continuous_szaszDurrmeyerKernel_right n x).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  calc |f y| * |szaszDurrmeyerKernel n x y|
    _ ≤ (C * Real.exp (α * y)) *
        (Real.exp (n * (|x| - x)) * szaszDurrmeyerKernel n |x| y) :=
        mul_le_mul (hbound y hy) (abs_szaszDurrmeyerKernel_le hn.le hy x)
          (abs_nonneg _) (by positivity)
    _ = C * Real.exp (n * (|x| - x)) *
        (Real.exp (α * y) * szaszDurrmeyerKernel n |x| y) := by ring

/-- Additivity of `MeasureTheory.szaszDurrmeyer` on $W_\alpha$ for $0 < n$ and $\alpha < n$. -/
theorem szaszDurrmeyer_add {α n : ℝ} (hn : 0 < n) (hαn : α < n) {f g : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) (hg : g ∈ expGrowthSubmodule α) (x : ℝ) :
    szaszDurrmeyer n (f + g) x = szaszDurrmeyer n f x + szaszDurrmeyer n g x := by
  simp only [szaszDurrmeyer_apply, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_mul_szaszDurrmeyerKernel hn hαn hf x)
    (integrableOn_mul_szaszDurrmeyerKernel hn hαn hg x)

/-- Real homogeneity of `MeasureTheory.szaszDurrmeyer` for every $n, c, x \in \mathbb{R}$ and
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem szaszDurrmeyer_smul (n c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    szaszDurrmeyer n (c • f) x = c * szaszDurrmeyer n f x := by
  simp only [szaszDurrmeyer_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Positivity of `MeasureTheory.szaszDurrmeyer` on $[0, \infty)$: if $0 \le n$, $0 \le x$, and
$0 \le f(y)$ almost everywhere on $[0, \infty)$, then $0 \le (S_n f)(x)$. -/
theorem szaszDurrmeyer_nonneg_of_ae {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : ∀ᵐ y ∂volume.restrict (Set.Ici (0 : ℝ)), 0 ≤ f y) :
    0 ≤ szaszDurrmeyer n f x := by
  rw [szaszDurrmeyer_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf, ae_restrict_mem measurableSet_Ici] with y hfy hy
  exact mul_nonneg hfy (szaszDurrmeyerKernel_nonneg hn hx hy)

/-- Monotonicity of `MeasureTheory.szaszDurrmeyer` on $W_\alpha$ for $0 < n$, $\alpha < n$, and
$0 \le x$. -/
theorem szaszDurrmeyer_mono {α n x : ℝ} (hn : 0 < n) (hαn : α < n) (hx : 0 ≤ x) {f g : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) (hg : g ∈ expGrowthSubmodule α)
    (hfg : ∀ y ≥ 0, f y ≤ g y) :
    szaszDurrmeyer n f x ≤ szaszDurrmeyer n g x := by
  rw [szaszDurrmeyer_apply, szaszDurrmeyer_apply]
  refine integral_mono_ae (integrableOn_mul_szaszDurrmeyerKernel hn hαn hf x)
    (integrableOn_mul_szaszDurrmeyerKernel hn hαn hg x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  exact mul_le_mul_of_nonneg_right (hfg y hy) (szaszDurrmeyerKernel_nonneg hn.le hx hy)

/-- Continuity of $S_n f$ on all of $\mathbb{R}$ for $0 < n$, $\alpha < n$, and
$f \in W_\alpha$. -/
theorem continuous_szaszDurrmeyer {α n : ℝ} (hn : 0 < n) (hαn : α < n) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) : Continuous (szaszDurrmeyer n f) := by
  rcases mem_expGrowthSubmodule_iff.mp hf with ⟨hloc, C, hC, hbound⟩
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let R : ℝ := |x₀| + 1
  have hmem : Metric.closedBall (0 : ℝ) R ∈ 𝓝 x₀ :=
    Metric.closedBall_mem_nhds_of_mem (by simp [R])
  have hcontOn : ContinuousOn (szaszDurrmeyer n f) (Metric.closedBall (0 : ℝ) R) := by
    refine continuousOn_of_dominated
      (bound := fun y ↦ C * Real.exp (2 * n * R) *
        (Real.exp (α * y) * szaszDurrmeyerKernel n R y))
      (fun x _ ↦ hloc.aestronglyMeasurable.mul
        (continuous_szaszDurrmeyerKernel_right n x).aestronglyMeasurable)
      (fun x hx ↦ ?_)
      ((integrableOn_exp_mul_szaszDurrmeyerKernel hαn hn R).const_mul _)
      ?_
    · have hxR : |x| ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      calc |f y| * |szaszDurrmeyerKernel n x y|
        _ ≤ (C * Real.exp (α * y)) *
            (Real.exp (2 * n * R) * szaszDurrmeyerKernel n R y) :=
            mul_le_mul (hbound y hy) (abs_szaszDurrmeyerKernel_le_of_abs_le hn.le hxR hy)
              (abs_nonneg _) (by positivity)
        _ = C * Real.exp (2 * n * R) *
            (Real.exp (α * y) * szaszDurrmeyerKernel n R y) := by ring
    · exact Filter.Eventually.of_forall fun y ↦
        (continuous_const.mul (continuous_szaszDurrmeyerKernel_left n y)).continuousOn
  exact hcontOn.continuousAt hmem

/-- Growth-space mapping theorem for `MeasureTheory.szaszDurrmeyer`: if $0 < n$, $\alpha < n$, and
$f \in W_\alpha$, then $S_n f \in W_{\alpha n / (n - \alpha)}$. -/
theorem szaszDurrmeyer_mem_expGrowthSubmodule {α n : ℝ} (hn : 0 < n) (hαn : α < n) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) :
    szaszDurrmeyer n f ∈ expGrowthSubmodule (α * n / (n - α)) := by
  have hsub : 0 < n - α := sub_pos.mpr hαn
  have hloc : LocallyIntegrableOn (szaszDurrmeyer n f) (Set.Ici (0 : ℝ)) volume :=
    (continuous_szaszDurrmeyer hn hαn hf).continuousOn.locallyIntegrableOn measurableSet_Ici
  rcases (mem_expGrowthSubmodule_iff.mp hf).exists_bound with ⟨C, hC, hbound⟩
  refine mem_expGrowthSubmodule_iff.mpr ⟨hloc, C * (n / (n - α)), by positivity, fun x hx ↦ ?_⟩
  rw [szaszDurrmeyer_apply, ← Real.norm_eq_abs]
  calc ‖∫ y in Set.Ici (0 : ℝ), f y * szaszDurrmeyerKernel n x y‖
    _ ≤ ∫ y in Set.Ici (0 : ℝ), ‖f y * szaszDurrmeyerKernel n x y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ici (0 : ℝ), C * (Real.exp (α * y) * szaszDurrmeyerKernel n x y) := by
        refine integral_mono_ae
          (integrableOn_mul_szaszDurrmeyerKernel hn hαn hf x).norm
          ((integrableOn_exp_mul_szaszDurrmeyerKernel hαn hn x).const_mul C) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (szaszDurrmeyerKernel_nonneg hn.le hx hy), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound y hy)
          (szaszDurrmeyerKernel_nonneg hn.le hx hy)
    _ = C * (n / (n - α) * Real.exp (α * n * x / (n - α))) := by
        rw [integral_const_mul, integral_exp_mul_szaszDurrmeyerKernel hαn hn x]
    _ = C * (n / (n - α)) * Real.exp (α * n / (n - α) * x) := by
        have harg : α * n * x / (n - α) = α * n / (n - α) * x := by ring
        rw [harg, mul_assoc]

/-- Exact evaluation of $S_n(y \mapsto e^{\alpha y})(x)$ for $0 < n$ and $\alpha < n$. -/
theorem szaszDurrmeyer_exp {α n : ℝ} (hn : 0 < n) (hαn : α < n) (x : ℝ) :
    szaszDurrmeyer n (fun y ↦ Real.exp (α * y)) x =
      n / (n - α) * Real.exp (α * n * x / (n - α)) :=
  integral_exp_mul_szaszDurrmeyerKernel hαn hn x

/-- Two-operator Fubini integral exchange for Szász–Mirakjan–Durrmeyer operators: for $0 < m$,
$0 < n$, $\alpha < m n / (m + n)$, $f \in W_\alpha$, and every $x \in \mathbb{R}$,
$(S_m (S_n f))(x) = \int_{[0,\infty)} f(y) \left(\int_{[0,\infty)} K_n(t, y) K_m(x, t)\,dt\right)
dy$. -/
theorem szaszDurrmeyer_comp_eq_integral {m n α : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hα : α < m * n / (m + n)) {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    szaszDurrmeyer m (szaszDurrmeyer n f) x =
      ∫ y in Set.Ici (0 : ℝ), f y *
        ∫ t in Set.Ici (0 : ℝ), szaszDurrmeyerKernel n t y * szaszDurrmeyerKernel m x t := by
  have hmn : 0 < m + n := add_pos hm hn
  have hmn_lt_n : m * n / (m + n) < n := by
    rw [div_lt_iff₀ hmn]
    nlinarith
  have hαn : α < n := hα.trans hmn_lt_n
  have hsub : 0 < n - α := sub_pos.mpr hαn
  have hβm : α * n / (n - α) < m := by
    rw [div_lt_iff₀ hsub]
    have hmul : α * (m + n) < m * n := (lt_div_iff₀ hmn).mp hα
    linarith
  rcases mem_expGrowthSubmodule_iff.mp hf with ⟨hloc, C, hC, hbound⟩
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let g : ℝ → ℝ → ℝ := fun t y ↦ f y * (szaszDurrmeyerKernel n t y * szaszDurrmeyerKernel m x t)
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) := by
    have hf_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2) (μ.prod μ) :=
      hloc.aestronglyMeasurable.comp_snd
    have hk_cont : Continuous (fun p : ℝ × ℝ ↦
        szaszDurrmeyerKernel n p.1 p.2 * szaszDurrmeyerKernel m x p.1) :=
      (continuous_szaszDurrmeyerKernel n).mul
        ((continuous_szaszDurrmeyerKernel_right m x).comp continuous_fst)
    exact hf_snd.mul hk_cont.aestronglyMeasurable
  have hg_prod : Integrable (Function.uncurry g) (μ.prod μ) := by
    refine (integrable_prod_iff hg_meas).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only [Function.uncurry]
      have heq : (fun y ↦ g t y) =
          fun y ↦ (f y * szaszDurrmeyerKernel n t y) * szaszDurrmeyerKernel m x t := by
        ext y; dsimp [g]; ring
      rw [heq]
      exact (integrableOn_mul_szaszDurrmeyerKernel hn hαn hf t).mul_const _
    · let M : ℝ → ℝ := fun t ↦
        C * (n / (n - α)) * Real.exp (m * (|x| - x)) *
          (Real.exp (α * n / (n - α) * t) * szaszDurrmeyerKernel m |x| t)
      have hM_int : Integrable M μ :=
        (integrableOn_exp_mul_szaszDurrmeyerKernel hβm hm |x|).const_mul _
      refine Integrable.mono' hM_int hg_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      dsimp only [Function.uncurry]
      have hnonneg : 0 ≤ ∫ y, ‖g t y‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnonneg]
      have hslice_int : Integrable (fun y ↦ ‖g t y‖) μ := by
        have heq : (fun y ↦ g t y) =
            fun y ↦ (f y * szaszDurrmeyerKernel n t y) * szaszDurrmeyerKernel m x t := by
          ext y; dsimp [g]; ring
        simpa only [heq] using
          ((integrableOn_mul_szaszDurrmeyerKernel hn hαn hf t).mul_const
            (szaszDurrmeyerKernel m x t)).norm
      calc ∫ y, ‖g t y‖ ∂μ
        _ ≤ ∫ y, C * Real.exp (m * (|x| - x)) * szaszDurrmeyerKernel m |x| t *
            (Real.exp (α * y) * szaszDurrmeyerKernel n t y) ∂μ := by
            refine integral_mono_ae hslice_int
              ((integrableOn_exp_mul_szaszDurrmeyerKernel hαn hn t).const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
            dsimp [g]
            rw [abs_mul, abs_mul,
              abs_of_nonneg (szaszDurrmeyerKernel_nonneg hn.le ht hy)]
            have h1 := hbound y hy
            have h2 := abs_szaszDurrmeyerKernel_le hm.le ht x
            calc |f y| * (szaszDurrmeyerKernel n t y * |szaszDurrmeyerKernel m x t|)
              _ = (|f y| * |szaszDurrmeyerKernel m x t|) * szaszDurrmeyerKernel n t y := by ring
              _ ≤ ((C * Real.exp (α * y)) *
                    (Real.exp (m * (|x| - x)) * szaszDurrmeyerKernel m |x| t)) *
                  szaszDurrmeyerKernel n t y :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                    (szaszDurrmeyerKernel_nonneg hn.le ht hy)
              _ = C * Real.exp (m * (|x| - x)) * szaszDurrmeyerKernel m |x| t *
                  (Real.exp (α * y) * szaszDurrmeyerKernel n t y) := by ring
        _ = C * Real.exp (m * (|x| - x)) * szaszDurrmeyerKernel m |x| t *
            (n / (n - α) * Real.exp (α * n * t / (n - α))) := by
            rw [integral_const_mul, integral_exp_mul_szaszDurrmeyerKernel hαn hn t]
        _ = M t := by
            dsimp [M]
            have harg : α * n * t / (n - α) = α * n / (n - α) * t := by ring
            rw [harg]
            ring
  rw [szaszDurrmeyer_apply]
  have hlhs : ∀ t : ℝ,
      szaszDurrmeyer n f t * szaszDurrmeyerKernel m x t = ∫ y, g t y ∂μ := fun t ↦ by
    rw [szaszDurrmeyer_apply, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [g]
    ring
  simp_rw [hlhs]
  rw [integral_integral_swap hg_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp [g]
  rw [integral_const_mul]

end SzaszDurrmeyerOperator

end MeasureTheory

end
