module

public import PaperLib.Analysis.OrthogonalPolynomials.Koornwinder.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Koornwinder Orthogonality, Point-Mass `L²` Hilbert Basis, and Rescaled Delay Space

This module develops the real $L^2$ orthogonality, point-mass measure theory, augmented product
Hilbert space $\mathcal{E} = L^2([-1, 1); \mathbb{R}) \times \mathbb{R}$, and rescaled delay
Hilbert space $\mathcal{H}_\tau = L^2([-\tau, 0); \mathbb{R}) \times \mathbb{R}$ ($\tau > 0$) for
Koornwinder polynomials `Polynomial.koornwinderReal`:

1. **Squared norms and `[-1, 1]` integrals**: closed-form squared norms
   `Polynomial.koornwinderNormSq` ($\|\mathcal{K}_n\|_{\mathcal{E}}^2 =
   \frac{(n^2+1)((n+1)^2+1)}{2n+1}$), exact rational values for $0 \le n \le 5$, interval mean
   integrals $\int_{-1}^1 K_n(s)\,ds$, and the quasi-orthogonality identity
   $\frac{1}{2}\int_{-1}^1 K_n(s)K_p(s)\,ds = \delta_{n,p}\|\mathcal{K}_n\|_{\mathcal{E}}^2 - 1$
   together with a non-orthogonality sharpness witness on unweighted $L^2(-1, 1)$.
2. **Point-mass Koornwinder measure and `L²` Hilbert basis**: the measure
   $\mu = \frac{1}{2}\,dx|_{[-1,1]} + \delta_1$ (`Polynomial.koornwinderMeasure`), exact
   orthogonality under $\mu$, and the complete orthonormal basis
   `Polynomial.koornwinderMeasureHilbertBasis` of `Lp ℝ 2 koornwinderMeasure` via moment
   determinacy.
3. **Augmented product Hilbert space $\mathcal{E}$**: the `WithLp 2` product space
   `Polynomial.KoornwinderProductSpace`, augmented vectors `Polynomial.koornwinderAugmented`
   ($\mathcal{K}_n = (K_n, K_n(1))$), the isometric isomorphism
   `Polynomial.koornwinderLpEquivProduct`, and the resulting Hilbert basis
   `Polynomial.koornwinderProductHilbertBasis`.
4. **Rescaled delay polynomials and Hilbert space $\mathcal{H}_\tau$ ($\tau > 0$)**: the rescaled
   family $K_n^\tau(\theta) = K_n(1 + 2\theta/\tau)$ (`Polynomial.rescaledKoornwinder`), its
   interval integrals and derivative expansion on $[-\tau, 0]$, the delay Hilbert space
   `Polynomial.RescaledKoornwinderSpace`, the rescaling linear isometry equivalence
   `Polynomial.rescaledKoornwinderEquiv`, augmented vectors
   `Polynomial.rescaledKoornwinderAugmented`, and the Hilbert basis
   `Polynomial.rescaledKoornwinderHilbertBasis`.

## Main declarations

- Squared norms and `[-1, 1]` integrals: `Polynomial.koornwinderNormSq`,
  `Polynomial.koornwinderNormSq_pos`, `Polynomial.koornwinderNormSq_zero`,
  `Polynomial.koornwinderNormSq_one`, `Polynomial.koornwinderNormSq_two`,
  `Polynomial.koornwinderNormSq_three`, `Polynomial.koornwinderNormSq_four`,
  `Polynomial.koornwinderNormSq_five`, `Polynomial.integral_eval_koornwinderReal`,
  `Polynomial.half_integral_eval_koornwinderReal_mul`,
  `Polynomial.half_integral_eval_koornwinderReal_mul_add_eval_one`,
  `Polynomial.half_integral_eval_koornwinderReal_zero_mul_one`,
  `Polynomial.half_integral_eval_koornwinderReal_zero_mul_one_ne_zero`.
- Point-mass measure and `Lp` Hilbert basis: `Polynomial.koornwinderMeasure`,
  `Polynomial.integral_koornwinderMeasure_of_continuousOn`,
  `Polynomial.integral_koornwinderMeasure_eval_mul_eq_add`,
  `Polynomial.integral_koornwinderMeasure_eval_mul`,
  `Polynomial.koornwinderMeasureHilbertBasis`,
  `Polynomial.coeFn_koornwinderMeasureHilbertBasis`.
- Augmented product space $\mathcal{E}$: `Polynomial.koornwinderHalfIcoMeasure`,
  `Polynomial.KoornwinderProductSpace`, `Polynomial.inner_koornwinderProductSpace_eq`,
  `Polynomial.koornwinderAugmented`, `Polynomial.koornwinderAugmented_snd`,
  `Polynomial.coeFn_koornwinderAugmented_fst`, `Polynomial.inner_koornwinderAugmented`,
  `Polynomial.norm_koornwinderAugmented`, `Polynomial.norm_sq_koornwinderAugmented`,
  `Polynomial.koornwinderLpEquivProduct`, `Polynomial.koornwinderProductHilbertBasis`,
  `Polynomial.koornwinderProductHilbertBasis_apply`,
  `Polynomial.dense_span_koornwinderAugmented`.
- Rescaled delay space $\mathcal{H}_\tau$: `Polynomial.rescaledKoornwinder`,
  `Polynomial.rescaledKoornwinder_zero_right`, `Polynomial.rescaledKoornwinder_neg_self`,
  `Polynomial.integral_rescaledKoornwinder`,
  `Polynomial.inv_mul_integral_rescaledKoornwinder_mul`,
  `Polynomial.hasDerivAt_rescaledKoornwinder`, `Polynomial.deriv_rescaledKoornwinder`,
  `Polynomial.rescaledDelayIcoMeasure`, `Polynomial.RescaledKoornwinderSpace`,
  `Polynomial.inner_rescaledKoornwinderSpace_eq`, `Polynomial.rescaledKoornwinderEquiv`,
  `Polynomial.rescaledKoornwinderAugmented`,
  `Polynomial.rescaledKoornwinderAugmented_eq_equiv`,
  `Polynomial.inner_rescaledKoornwinderAugmented`,
  `Polynomial.norm_rescaledKoornwinderAugmented_eq`,
  `Polynomial.norm_rescaledKoornwinderAugmented`,
  `Polynomial.norm_sq_rescaledKoornwinderAugmented`,
  `Polynomial.rescaledKoornwinderHilbertBasis`,
  `Polynomial.rescaledKoornwinderHilbertBasis_apply`,
  `Polynomial.dense_span_rescaledKoornwinderAugmented`.

## References

* Mickaël D. Chekroun, Honghu Liu, *Galerkin-Koornwinder approximations of delay differential
  equations for physicists*, arXiv:2304.02228 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

namespace Polynomial

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Squared Norms and Interval Integrals on `[-1, 1]` -/

section NormSqAndIntegrals

/-- Squared norm $\|\mathcal{K}_n\|_{\mathcal{E}}^2 = \frac{(n^2 + 1)((n + 1)^2 + 1)}{2n + 1}$ of
the $n$-th Koornwinder polynomial under `koornwinderMeasure` (equivalently in
`KoornwinderProductSpace`). -/
noncomputable def koornwinderNormSq (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + 1) * (((n : ℝ) + 1) ^ 2 + 1) / (2 * (n : ℝ) + 1)

/-- Definitional equation for `Polynomial.koornwinderNormSq`. -/
theorem koornwinderNormSq_def (n : ℕ) :
    koornwinderNormSq n = ((n : ℝ) ^ 2 + 1) * (((n : ℝ) + 1) ^ 2 + 1) / (2 * (n : ℝ) + 1) := by
  rfl

/-- Every Koornwinder squared norm `koornwinderNormSq n` is strictly positive. -/
theorem koornwinderNormSq_pos (n : ℕ) : 0 < koornwinderNormSq n := by
  rw [koornwinderNormSq_def]; positivity

/-- Closed-form squared norm at degree `0`: `koornwinderNormSq 0 = 2`. -/
theorem koornwinderNormSq_zero : koornwinderNormSq 0 = 2 := by
  rw [koornwinderNormSq_def]; norm_num

/-- Closed-form squared norm at degree `1`: `koornwinderNormSq 1 = 10 / 3`. -/
theorem koornwinderNormSq_one : koornwinderNormSq 1 = 10 / 3 := by
  rw [koornwinderNormSq_def]; norm_num

/-- Closed-form squared norm at degree `2`: `koornwinderNormSq 2 = 10`. -/
theorem koornwinderNormSq_two : koornwinderNormSq 2 = 10 := by
  rw [koornwinderNormSq_def]; norm_num

/-- Closed-form squared norm at degree `3`: `koornwinderNormSq 3 = 170 / 7`. -/
theorem koornwinderNormSq_three : koornwinderNormSq 3 = 170 / 7 := by
  rw [koornwinderNormSq_def]; norm_num

/-- Closed-form squared norm at degree `4`: `koornwinderNormSq 4 = 442 / 9`. -/
theorem koornwinderNormSq_four : koornwinderNormSq 4 = 442 / 9 := by
  rw [koornwinderNormSq_def]; norm_num

/-- Closed-form squared norm at degree `5`: `koornwinderNormSq 5 = 962 / 11`. -/
theorem koornwinderNormSq_five : koornwinderNormSq 5 = 962 / 11 := by
  rw [koornwinderNormSq_def]; norm_num

private theorem continuous_aeval_legendre (m : ℕ) :
    Continuous fun s : ℝ ↦ aeval s (legendre m) := by
  have hfun : (fun s : ℝ ↦ aeval s (legendre m)) =
      fun s : ℝ ↦ ((legendre m).map (algebraMap ℚ ℝ)).eval s := by
    ext s; rw [eval_map_algebraMap]
  rw [hfun]
  exact ((legendre m).map (algebraMap ℚ ℝ)).continuous

private theorem sum_two_mul_add_one_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem intervalIntegral_sum_range {a b : ℝ} {f : ℕ → ℝ → ℝ} (n : ℕ)
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    (∫ s in a..b, ∑ i ∈ Finset.range n, f i s) =
        (∑ i ∈ Finset.range n, ∫ s in a..b, f i s) ∧
      IntervalIntegrable (fun s ↦ ∑ i ∈ Finset.range n, f i s) volume a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ⟨by rw [intervalIntegral.integral_add ih.2 (hf n), ih.1], ih.2.add (hf n)⟩

private theorem integral_aeval_legendre_mul_koornwinderReal (m n : ℕ) :
    ∫ s in (-1 : ℝ)..1, aeval s (legendre m) * (koornwinderReal n).eval s =
      if m < n then -2
      else if m = n then 2 * ((n : ℝ) ^ 2 + 1) / (2 * (n : ℝ) + 1)
      else 0 := by
  have hint_pair (k : ℕ) :
      IntervalIntegrable (fun s : ℝ ↦ aeval s (legendre m) * aeval s (legendre k))
        volume (-1) 1 :=
    ((continuous_aeval_legendre m).mul (continuous_aeval_legendre k)).intervalIntegrable _ _
  have hpt (s : ℝ) :
      aeval s (legendre m) * (koornwinderReal n).eval s =
        ((n : ℝ) ^ 2 + 1) * (aeval s (legendre m) * aeval s (legendre n)) -
          ∑ i ∈ Finset.range n,
            (2 * (i : ℝ) + 1) * (aeval s (legendre m) * aeval s (legendre i)) := by
    rw [eval_koornwinderReal_eq_legendre_sub_sum, mul_sub, Finset.mul_sum]
    congr 1; · ring
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]
  have hsum_int := intervalIntegral_sum_range n
    (fun i ↦ (hint_pair i).const_mul (2 * (i : ℝ) + 1))
  rw [intervalIntegral.integral_sub ((hint_pair n).const_mul _) hsum_int.2,
    intervalIntegral.integral_const_mul, integral_aeval_legendre_mul, hsum_int.1]
  have hsum :
      ∑ i ∈ Finset.range n,
          ∫ s in (-1 : ℝ)..1,
            (2 * (i : ℝ) + 1) * (aeval s (legendre m) * aeval s (legendre i)) =
        if m < n then 2 else 0 := by
    have hterm (i : ℕ) :
        (∫ s in (-1 : ℝ)..1,
          (2 * (i : ℝ) + 1) * (aeval s (legendre m) * aeval s (legendre i))) =
          if i = m then 2 else 0 := by
      rw [intervalIntegral.integral_const_mul, integral_aeval_legendre_mul]
      by_cases him : i = m
      · subst him; simp only [↓reduceIte]
        have hpos : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
      · simp [him, Ne.symm him]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  rw [hsum]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt]
  · simp only [lt_irrefl, ↓reduceIte, sub_zero]; ring
  · simp [Nat.not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]

/-- Interval integral of `(koornwinderReal n).eval` over `[-1, 1]`:
`∫_{-1}^1 K₀(s) ds = 2` and `∫_{-1}^1 Kₙ(s) ds = -2` for `n ≥ 1`. -/
theorem integral_eval_koornwinderReal (n : ℕ) :
    ∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s = if n = 0 then 2 else -2 := by
  have h := integral_aeval_legendre_mul_koornwinderReal 0 n
  simp only [legendre_zero, map_one, one_mul] at h
  rw [h]
  rcases n with _ | n
  · norm_num
  · simp

private theorem half_integral_eval_koornwinderReal_mul_of_le {p n : ℕ} (hpn : p ≤ n) :
    (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s) =
      (if n = p then koornwinderNormSq n else 0) - 1 := by
  have hint_m (m : ℕ) :
      IntervalIntegrable (fun s : ℝ ↦ aeval s (legendre m) * (koornwinderReal n).eval s)
        volume (-1) 1 :=
    ((continuous_aeval_legendre m).mul (koornwinderReal n).continuous).intervalIntegrable _ _
  have hpt (s : ℝ) :
      (koornwinderReal n).eval s * (koornwinderReal p).eval s =
        ((p : ℝ) ^ 2 + 1) * (aeval s (legendre p) * (koornwinderReal n).eval s) -
          ∑ m ∈ Finset.range p,
            (2 * (m : ℝ) + 1) * (aeval s (legendre m) * (koornwinderReal n).eval s) := by
    rw [mul_comm ((koornwinderReal n).eval s), eval_koornwinderReal_eq_legendre_sub_sum p,
      sub_mul, Finset.sum_mul]
    congr 1; · ring
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]
  have hsum_int := intervalIntegral_sum_range p
    (fun m ↦ (hint_m m).const_mul (2 * (m : ℝ) + 1))
  rw [intervalIntegral.integral_sub ((hint_m p).const_mul _) hsum_int.2,
    intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_koornwinderReal, hsum_int.1]
  have hsum :
      ∑ m ∈ Finset.range p,
          ∫ s in (-1 : ℝ)..1,
            (2 * (m : ℝ) + 1) * (aeval s (legendre m) * (koornwinderReal n).eval s) =
        -2 * (p : ℝ) ^ 2 := by
    have hterm : ∀ m ∈ Finset.range p,
        (∫ s in (-1 : ℝ)..1,
          (2 * (m : ℝ) + 1) * (aeval s (legendre m) * (koornwinderReal n).eval s)) =
          (2 * (m : ℝ) + 1) * (-2) := fun m hm ↦ by
      have hmn : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hpn
      rw [intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_koornwinderReal]
      simp only [hmn, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_two_mul_add_one_real]; ring
  rw [hsum]
  rcases eq_or_lt_of_le hpn with rfl | hlt
  · simp only [lt_irrefl, ↓reduceIte, koornwinderNormSq_def]
    have hden : (2 * (p : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  · simp only [hlt, ne_of_gt hlt, ↓reduceIte]; ring

/-- Quasi-orthogonality of Koornwinder polynomials on `[-1, 1]`:
`(1 / 2) ∫_{-1}^1 Kₙ(s) Kₚ(s) ds = δₙ,ₚ ‖𝓚ₙ‖² - 1`. -/
theorem half_integral_eval_koornwinderReal_mul (n p : ℕ) :
    (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s) =
      (if n = p then koornwinderNormSq n else 0) - 1 := by
  rcases le_total p n with hpn | hnp
  · exact half_integral_eval_koornwinderReal_mul_of_le hpn
  · have hcomm :
        (∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s) =
          ∫ s in (-1 : ℝ)..1, (koornwinderReal p).eval s * (koornwinderReal n).eval s := by
      congr 1; ext s; ring
    rw [hcomm, half_integral_eval_koornwinderReal_mul_of_le hnp]
    by_cases h : n = p
    · subst h; rfl
    · simp [h, Ne.symm h]

/-- Exact point-mass orthogonality identity on `[-1, 1]`:
`(1 / 2) ∫_{-1}^1 Kₙ(s) Kₚ(s) ds + Kₙ(1) Kₚ(1) = δₙ,ₚ ‖𝓚ₙ‖²`. -/
theorem half_integral_eval_koornwinderReal_mul_add_eval_one (n p : ℕ) :
    (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s) +
        (koornwinderReal n).eval 1 * (koornwinderReal p).eval 1 =
      if n = p then koornwinderNormSq n else 0 := by
  rw [half_integral_eval_koornwinderReal_mul, eval_one_koornwinderReal, eval_one_koornwinderReal,
    mul_one, sub_add_cancel]

/-- Sharpness witness for the point mass at `1`: without the `K₀(1) K₁(1) = 1` boundary term,
`K₀` and `K₁` have half-weighted interval inner product `-1` on `[-1, 1]`. -/
theorem half_integral_eval_koornwinderReal_zero_mul_one :
    (1 / 2 : ℝ) *
      (∫ s in (-1 : ℝ)..1, (koornwinderReal 0).eval s * (koornwinderReal 1).eval s) = -1 := by
  simpa using half_integral_eval_koornwinderReal_mul 0 1

/-- Without the Dirac point mass at `1`, `koornwinderReal 0` and `koornwinderReal 1` are not
orthogonal in unweighted $L^2(-1, 1)$. -/
theorem half_integral_eval_koornwinderReal_zero_mul_one_ne_zero :
    (1 / 2 : ℝ) *
      (∫ s in (-1 : ℝ)..1, (koornwinderReal 0).eval s * (koornwinderReal 1).eval s) ≠ 0 := by
  rw [half_integral_eval_koornwinderReal_zero_mul_one]; norm_num

end NormSqAndIntegrals

/-! ### 2. Point-Mass Koornwinder Measure and `L²` Hilbert Basis -/

section PointMassMeasure

/-- Koornwinder orthogonality measure $\mu = \frac{1}{2}\,dx|_{[-1, 1]} + \delta_1$ on `ℝ`. -/
noncomputable def koornwinderMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1) + Measure.dirac 1

/-- Definitional equation for `Polynomial.koornwinderMeasure`. -/
theorem koornwinderMeasure_def :
    koornwinderMeasure =
      ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1) + Measure.dirac 1 := by
  rfl

/-- Integration against `koornwinderMeasure` for any function continuous on `[-1, 1]`:
`∫ s, f s ∂koornwinderMeasure = (1 / 2) * (∫ s in (-1)..1, f s) + f 1`. -/
theorem integral_koornwinderMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∫ s, f s ∂koornwinderMeasure = (1 / 2 : ℝ) * (∫ s in (-1 : ℝ)..1, f s) + f 1 := by
  have hint_Icc : Integrable f (ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hf.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
  rw [koornwinderMeasure_def, integral_add_measure hint_Icc (integrable_dirac eNorm_lt_top),
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_dirac]

/-- Decomposition of the `koornwinderMeasure` integral of `Kₙ(s) Kₚ(s)` into its interval and
right-endpoint parts. -/
theorem integral_koornwinderMeasure_eval_mul_eq_add (n p : ℕ) :
    ∫ s, (koornwinderReal n).eval s * (koornwinderReal p).eval s ∂koornwinderMeasure =
      (1 / 2 : ℝ) *
          (∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s) +
        (koornwinderReal n).eval 1 * (koornwinderReal p).eval 1 :=
  integral_koornwinderMeasure_of_continuousOn
    (((koornwinderReal n).continuous.mul (koornwinderReal p).continuous).continuousOn)

/-- Orthogonality and squared norm of `koornwinderReal` under `koornwinderMeasure`:
`∫ s, Kₙ(s) Kₚ(s) ∂koornwinderMeasure = δₙ,ₚ ‖𝓚ₙ‖²`. -/
theorem integral_koornwinderMeasure_eval_mul (n p : ℕ) :
    ∫ s, (koornwinderReal n).eval s * (koornwinderReal p).eval s ∂koornwinderMeasure =
      if n = p then koornwinderNormSq n else 0 := by
  rw [integral_koornwinderMeasure_eval_mul_eq_add,
    half_integral_eval_koornwinderReal_mul_add_eval_one]

private theorem withDensity_one_koornwinderMeasure :
    (koornwinderMeasure.withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = koornwinderMeasure := by
  simp

private theorem exp_moment_koornwinderMeasure :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (koornwinderMeasure.withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) := by
  refine ⟨1, one_pos, ?_⟩
  rw [withDensity_one_koornwinderMeasure, koornwinderMeasure_def]
  have hcont : Continuous fun x : ℝ ↦ Real.exp (1 * |x|) := by fun_prop
  exact (hcont.continuousOn.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top).add_measure
    (integrable_dirac eNorm_lt_top)

private theorem memLp_bareNormalized_koornwinder :
    ∀ n, MemLp (fun x : ℝ ↦ (algebraMap ℝ ℝ)
        ((koornwinderReal n).eval x / Real.sqrt (koornwinderNormSq n))) 2
      (koornwinderMeasure.withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_koornwinderMeasure
    koornwinderReal koornwinderNormSq

private theorem integral_koornwinderMeasure_eval_mul_one (m n : ℕ) :
    (∫ s, (koornwinderReal m).eval s * (koornwinderReal n).eval s * (1 : ℝ)
        ∂koornwinderMeasure) =
      if m = n then koornwinderNormSq n else 0 := by
  simp only [mul_one, integral_koornwinderMeasure_eval_mul]
  by_cases h : m = n
  · subst h; rfl
  · simp [h]

/-- Complete orthonormal Hilbert basis of `Lp ℝ 2 koornwinderMeasure` formed by the normalized
Koornwinder polynomials $K_n / \sqrt{\|\mathcal{K}_n\|_{\mathcal{E}}^2}$. -/
noncomputable def koornwinderMeasureHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 koornwinderMeasure) :=
  TauCeti.hilbertBasisOfOrthogonalSystem
    (fun n s ↦ (koornwinderReal n).eval s) (fun _ ↦ (1 : ℝ)) koornwinderNormSq
    (Filter.Eventually.of_forall fun _ ↦ one_pos) aemeasurable_const koornwinderNormSq_pos
    integral_koornwinderMeasure_eval_mul_one memLp_bareNormalized_koornwinder
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      koornwinderReal (fun _ ↦ (1 : ℝ)) koornwinderNormSq degree_koornwinderReal
      koornwinderNormSq_pos exp_moment_koornwinderMeasure memLp_bareNormalized_koornwinder)

/-- Almost-everywhere characterization of the `n`-th basis vector of
`koornwinderMeasureHilbertBasis`. -/
theorem coeFn_koornwinderMeasureHilbertBasis (n : ℕ) :
    ⇑(koornwinderMeasureHilbertBasis n) =ᵐ[koornwinderMeasure]
      fun s ↦ (koornwinderReal n).eval s / Real.sqrt (koornwinderNormSq n) := by
  rw [koornwinderMeasureHilbertBasis]
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    (fun m s ↦ (koornwinderReal m).eval s) (fun _ ↦ (1 : ℝ)) koornwinderNormSq
    (Filter.Eventually.of_forall fun _ ↦ one_pos) aemeasurable_const koornwinderNormSq_pos
    integral_koornwinderMeasure_eval_mul_one memLp_bareNormalized_koornwinder _ n] with s hs
  simpa using hs

end PointMassMeasure

/-! ### 3. Augmented Product Hilbert Space $\mathcal{E}$ -/

section ProductSpace

/-- Half-weighted Lebesgue measure $\frac{1}{2}\,dx|_{[-1, 1)}$ on the half-open interval
`[-1, 1)`. -/
noncomputable abbrev koornwinderHalfIcoMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • volume.restrict (Set.Ico (-1 : ℝ) 1)

/-- Augmented product Hilbert space $\mathcal{E} = L^2([-1, 1); \mathbb{R}) \times \mathbb{R}$
equipped with the $\ell^2$-product inner product. -/
abbrev KoornwinderProductSpace : Type :=
  WithLp 2 (Lp ℝ 2 koornwinderHalfIcoMeasure × ℝ)

/-- Explicit inner product formula on `KoornwinderProductSpace`:
`⟪u, v⟫ = (1 / 2) ∫_{[-1, 1)} u₁(s) v₁(s) ds + u₂ v₂`. -/
theorem inner_koornwinderProductSpace_eq (u v : KoornwinderProductSpace) :
    ⟪u, v⟫_ℝ =
      (1 / 2 : ℝ) *
          (∫ s in Set.Ico (-1 : ℝ) 1, (u.ofLp.1 : ℝ → ℝ) s * (v.ofLp.1 : ℝ → ℝ) s) +
        u.ofLp.2 * v.ofLp.2 := by
  rw [WithLp.prod_inner_apply, MeasureTheory.L2.inner_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  · simp [mul_comm]

private theorem koornwinderMeasure_eq_halfIco_add_dirac :
    koornwinderMeasure = koornwinderHalfIcoMeasure + Measure.dirac 1 := by
  rw [koornwinderMeasure_def, koornwinderHalfIcoMeasure,
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm]

private theorem koornwinderHalfIcoMeasure_le :
    koornwinderHalfIcoMeasure ≤ koornwinderMeasure := by
  rw [koornwinderMeasure_eq_halfIco_add_dirac]; exact Measure.le_add_right le_rfl

private theorem dirac_one_le_koornwinderMeasure :
    Measure.dirac 1 ≤ koornwinderMeasure := by
  rw [koornwinderMeasure_eq_halfIco_add_dirac]; exact Measure.le_add_left le_rfl

private theorem apply_one_of_ae_koornwinderMeasure {p q : ℝ → ℝ}
    (h : p =ᵐ[koornwinderMeasure] q) : p 1 = q 1 := by
  have h1 : p =ᵐ[Measure.dirac 1] q := h.filter_mono (ae_mono dirac_one_le_koornwinderMeasure)
  rwa [Filter.EventuallyEq, ae_dirac_eq] at h1

private theorem memLp_eval_koornwinderReal_halfIco (n : ℕ) :
    MemLp (fun s : ℝ ↦ (koornwinderReal n).eval s) 2 koornwinderHalfIcoMeasure := by
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) koornwinderMeasure := by
    simpa [withDensity_one_koornwinderMeasure] using exp_moment_koornwinderMeasure
  exact (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) hexp (koornwinderReal n)).mono_measure
    koornwinderHalfIcoMeasure_le

/-- Augmented Koornwinder basis vector $\mathcal{K}_n = (K_n, K_n(1))$ in
`KoornwinderProductSpace`. -/
noncomputable def koornwinderAugmented (n : ℕ) : KoornwinderProductSpace :=
  WithLp.toLp 2
    ((memLp_eval_koornwinderReal_halfIco n).toLp (fun s ↦ (koornwinderReal n).eval s),
      (koornwinderReal n).eval 1)

/-- The scalar component of `koornwinderAugmented n` equals `(koornwinderReal n).eval 1`. -/
theorem koornwinderAugmented_snd_eq_eval_one (n : ℕ) :
    (koornwinderAugmented n).ofLp.2 = (koornwinderReal n).eval 1 := by
  rfl

/-- The scalar component of `koornwinderAugmented n` equals `1`. -/
@[simp, grind =]
theorem koornwinderAugmented_snd (n : ℕ) : (koornwinderAugmented n).snd = 1 :=
  (koornwinderAugmented_snd_eq_eval_one n).trans (eval_one_koornwinderReal n)

/-- The function component of `koornwinderAugmented n` agrees a.e. on `[-1, 1)` with
`s ↦ (koornwinderReal n).eval s`. -/
theorem coeFn_koornwinderAugmented_fst (n : ℕ) :
    ((koornwinderAugmented n).ofLp.1 : ℝ → ℝ) =ᵐ[koornwinderHalfIcoMeasure]
      fun s ↦ (koornwinderReal n).eval s := by
  rw [koornwinderAugmented]
  exact MemLp.coeFn_toLp (memLp_eval_koornwinderReal_halfIco n)

/-- Orthogonality and squared norm of `koornwinderAugmented` in `KoornwinderProductSpace`:
`⟪𝓚ₙ, 𝓚ₚ⟫ = δₙ,ₚ ‖𝓚ₙ‖²`. -/
theorem inner_koornwinderAugmented (n p : ℕ) :
    ⟪koornwinderAugmented n, koornwinderAugmented p⟫_ℝ =
      if n = p then koornwinderNormSq n else 0 := by
  rw [inner_koornwinderProductSpace_eq, koornwinderAugmented_snd_eq_eval_one,
    koornwinderAugmented_snd_eq_eval_one]
  have hae_half :
      (fun s ↦ (koornwinderAugmented n).ofLp.1 s * (koornwinderAugmented p).ofLp.1 s)
        =ᵐ[koornwinderHalfIcoMeasure]
          fun s ↦ (koornwinderReal n).eval s * (koornwinderReal p).eval s := by
    filter_upwards [coeFn_koornwinderAugmented_fst n, coeFn_koornwinderAugmented_fst p] with s hn hp
    rw [hn, hp]
  have hint_eq :
      (1 / 2 : ℝ) *
          (∫ s in Set.Ico (-1 : ℝ) 1,
            (koornwinderAugmented n).ofLp.1 s * (koornwinderAugmented p).ofLp.1 s) =
        (1 / 2 : ℝ) *
          (∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s) := by
    have hsmul1 :
        ∫ s, (koornwinderAugmented n).ofLp.1 s * (koornwinderAugmented p).ofLp.1 s
            ∂koornwinderHalfIcoMeasure =
          (1 / 2 : ℝ) *
            ∫ s in Set.Ico (-1 : ℝ) 1,
              (koornwinderAugmented n).ofLp.1 s * (koornwinderAugmented p).ofLp.1 s := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hsmul2 :
        ∫ s, (koornwinderReal n).eval s * (koornwinderReal p).eval s
            ∂koornwinderHalfIcoMeasure =
          (1 / 2 : ℝ) *
            ∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [← hsmul1, ← hsmul2]
    exact integral_congr_ae hae_half
  rw [hint_eq, half_integral_eval_koornwinderReal_mul_add_eval_one]

/-- Squared norm of `koornwinderAugmented n` in `KoornwinderProductSpace`. -/
theorem norm_sq_koornwinderAugmented (n : ℕ) :
    ‖koornwinderAugmented n‖ ^ 2 = koornwinderNormSq n := by
  rw [← real_inner_self_eq_norm_sq, inner_koornwinderAugmented]; simp

/-- Norm of `koornwinderAugmented n` in `KoornwinderProductSpace`:
`‖𝓚ₙ‖ = √(koornwinderNormSq n)`. -/
theorem norm_koornwinderAugmented (n : ℕ) :
    ‖koornwinderAugmented n‖ = Real.sqrt (koornwinderNormSq n) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_koornwinderAugmented]

private theorem memLp_two_add_measure {μ ν : Measure ℝ} {f : ℝ → ℝ}
    (h₁ : MemLp f 2 μ) (h₂ : MemLp f 2 ν) : MemLp f 2 (μ + ν) :=
  (memLp_two_iff_integrable_sq (h₁.aestronglyMeasurable.add_measure h₂.aestronglyMeasurable)).mpr
    (((memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mp h₁).add_measure
      ((memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).mp h₂))

private theorem piecewise_Ico_ae_halfIco (g : ℝ → ℝ) (a : ℝ) :
    Set.piecewise (Set.Ico (-1 : ℝ) 1) g (fun _ ↦ a) =ᵐ[koornwinderHalfIcoMeasure] g := by
  have hnull : koornwinderHalfIcoMeasure (Set.Ico (-1 : ℝ) 1)ᶜ = 0 := by
    simp [koornwinderHalfIcoMeasure, Measure.restrict_apply measurableSet_Ico.compl]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun _ hs ↦ ?_) hnull
  exact fun hmem ↦ hs (Set.piecewise_eq_of_mem _ _ _ hmem)

private theorem memLp_piecewise_koornwinderMeasure (u : KoornwinderProductSpace) :
    MemLp (Set.piecewise (Set.Ico (-1 : ℝ) 1) (u.ofLp.1 : ℝ → ℝ) (fun _ ↦ u.ofLp.2)) 2
      koornwinderMeasure := by
  rw [koornwinderMeasure_eq_halfIco_add_dirac]
  have h1 := (Lp.memLp u.ofLp.1).ae_eq (piecewise_Ico_ae_halfIco _ u.ofLp.2).symm
  have h2_ae :
      Set.piecewise (Set.Ico (-1 : ℝ) 1) (u.ofLp.1 : ℝ → ℝ) (fun _ ↦ u.ofLp.2)
        =ᵐ[Measure.dirac 1] fun _ ↦ u.ofLp.2 := by
    rw [Filter.EventuallyEq, ae_dirac_eq]
    exact Set.piecewise_eq_of_notMem _ _ _ (by simp)
  exact memLp_two_add_measure h1 ((memLp_const u.ofLp.2).ae_eq h2_ae.symm)

private noncomputable def koornwinderLpToProductFun (f : Lp ℝ 2 koornwinderMeasure) :
    KoornwinderProductSpace :=
  WithLp.toLp 2 (((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le).toLp f, (f : ℝ → ℝ) 1)

private noncomputable def koornwinderProductToLpFun (u : KoornwinderProductSpace) :
    Lp ℝ 2 koornwinderMeasure :=
  (memLp_piecewise_koornwinderMeasure u).toLp
    (Set.piecewise (Set.Ico (-1 : ℝ) 1) (u.ofLp.1 : ℝ → ℝ) (fun _ ↦ u.ofLp.2))

private theorem koornwinderLpToProductFun_add (f g : Lp ℝ 2 koornwinderMeasure) :
    koornwinderLpToProductFun (f + g) =
      koornwinderLpToProductFun f + koornwinderLpToProductFun g := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
        ((Lp.memLp (f + g)).mono_measure koornwinderHalfIcoMeasure_le),
      Lp.coeFn_add (((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le).toLp f)
        (((Lp.memLp g).mono_measure koornwinderHalfIcoMeasure_le).toLp g),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_measure koornwinderHalfIcoMeasure_le),
      (Lp.coeFn_add f g).filter_mono (ae_mono koornwinderHalfIcoMeasure_le)]
      with s hfg hadd hf hg hfg_raw
    simp only [koornwinderLpToProductFun, WithLp.ofLp_add, Prod.fst_add]
    rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_raw, Pi.add_apply]
  · simp only [koornwinderLpToProductFun, WithLp.ofLp_add, Prod.snd_add]
    exact apply_one_of_ae_koornwinderMeasure (Lp.coeFn_add f g)

private theorem koornwinderLpToProductFun_smul (c : ℝ) (f : Lp ℝ 2 koornwinderMeasure) :
    koornwinderLpToProductFun (c • f) = c • koornwinderLpToProductFun f := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
        ((Lp.memLp (c • f)).mono_measure koornwinderHalfIcoMeasure_le),
      Lp.coeFn_smul c (((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le).toLp f),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le),
      (Lp.coeFn_smul c f).filter_mono (ae_mono koornwinderHalfIcoMeasure_le)]
      with s hcf hsmul hf hcf_raw
    simp only [koornwinderLpToProductFun, WithLp.ofLp_smul, Prod.smul_fst]
    rw [hcf, hsmul, Pi.smul_apply, hf, hcf_raw, Pi.smul_apply]
  · simp only [koornwinderLpToProductFun, WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul]
    exact apply_one_of_ae_koornwinderMeasure (Lp.coeFn_smul c f)

private theorem koornwinderLpToProductFun_left_inv (f : Lp ℝ 2 koornwinderMeasure) :
    koornwinderProductToLpFun (koornwinderLpToProductFun f) = f := by
  set u := koornwinderLpToProductFun f
  set fn : ℝ → ℝ := ⇑f
  rw [Lp.ext_iff]
  refine (MemLp.coeFn_toLp (memLp_piecewise_koornwinderMeasure u)).trans ?_
  suffices h : Set.piecewise (Set.Ico (-1 : ℝ) 1) (u.ofLp.1 : ℝ → ℝ) (fun _ ↦ u.ofLp.2)
      =ᵐ[koornwinderMeasure] fn from h
  rw [koornwinderMeasure_eq_halfIco_add_dirac, Filter.EventuallyEq, ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [piecewise_Ico_ae_halfIco (u.ofLp.1 : ℝ → ℝ) u.ofLp.2,
      MemLp.coeFn_toLp ((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le)] with s hp hf
    exact hp.trans hf
  · rw [ae_dirac_eq]
    exact Set.piecewise_eq_of_notMem _ _ _ (by simp)

private theorem koornwinderLpToProductFun_right_inv (u : KoornwinderProductSpace) :
    koornwinderLpToProductFun (koornwinderProductToLpFun u) = u := by
  set inv_u := koornwinderProductToLpFun u
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp
        ((Lp.memLp inv_u).mono_measure koornwinderHalfIcoMeasure_le),
      (MemLp.coeFn_toLp (memLp_piecewise_koornwinderMeasure u)).filter_mono
        (ae_mono koornwinderHalfIcoMeasure_le),
      piecewise_Ico_ae_halfIco (u.ofLp.1 : ℝ → ℝ) u.ofLp.2] with s h1 h2 h3
    exact h1.trans (h2.trans h3)
  · exact (apply_one_of_ae_koornwinderMeasure
      (MemLp.coeFn_toLp (memLp_piecewise_koornwinderMeasure u))).trans
      (Set.piecewise_eq_of_notMem _ _ _ (by simp))

private theorem koornwinderLpToProductFun_norm (f : Lp ℝ 2 koornwinderMeasure) :
    ‖koornwinderLpToProductFun f‖ = ‖f‖ := by
  set fn : ℝ → ℝ := ⇑f
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp only [koornwinderLpToProductFun, Real.norm_eq_abs, sq_abs]
  have hsq_f : Integrable (fun s : ℝ ↦ (fn s) ^ 2) koornwinderMeasure :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [koornwinderMeasure_eq_halfIco_add_dirac] at hsq_f
  have hprod_int : Integrable (fun s : ℝ ↦ ⟪fn s, fn s⟫_ℝ) koornwinderHalfIcoMeasure := by
    simpa [RCLike.inner_apply, sq] using hsq_f.left_of_add_measure
  have hint_split :
      (∫ s, ⟪fn s, fn s⟫_ℝ ∂koornwinderMeasure) =
        (∫ s, ⟪fn s, fn s⟫_ℝ ∂koornwinderHalfIcoMeasure) + ⟪fn 1, fn 1⟫_ℝ := by
    rw [koornwinderMeasure_eq_halfIco_add_dirac,
      integral_add_measure hprod_int (integrable_dirac eNorm_lt_top), integral_dirac]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq f,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  change (∫ s, ⟪(((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le).toLp f : ℝ → ℝ) s,
        (((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le).toLp f : ℝ → ℝ) s⟫_ℝ
      ∂koornwinderHalfIcoMeasure) + fn 1 ^ 2 =
    ∫ s, ⟪fn s, fn s⟫_ℝ ∂koornwinderMeasure
  rw [hint_split]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp
      ((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le)] with s hs
    rw [hs]
  · simp [sq]

/-- Isometric isomorphism `Lp ℝ 2 koornwinderMeasure ≃ₗᵢ[ℝ] KoornwinderProductSpace` splitting an
element of $L^2(\mu)$ into its restriction to $[-1, 1)$ and its point-mass value at $1$. -/
noncomputable def koornwinderLpEquivProduct :
    Lp ℝ 2 koornwinderMeasure ≃ₗᵢ[ℝ] KoornwinderProductSpace where
  toFun := koornwinderLpToProductFun
  invFun := koornwinderProductToLpFun
  map_add' := koornwinderLpToProductFun_add
  map_smul' c f := by simpa using koornwinderLpToProductFun_smul c f
  left_inv := koornwinderLpToProductFun_left_inv
  right_inv := koornwinderLpToProductFun_right_inv
  norm_map' := koornwinderLpToProductFun_norm

/-- The function coordinate of `koornwinderLpEquivProduct f` agrees a.e. on `[-1, 1)` with `f`. -/
theorem coeFn_koornwinderLpEquivProduct_fst (f : Lp ℝ 2 koornwinderMeasure) :
    ((koornwinderLpEquivProduct f).ofLp.1 : ℝ → ℝ) =ᵐ[koornwinderHalfIcoMeasure] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure koornwinderHalfIcoMeasure_le)

/-- The scalar coordinate of `koornwinderLpEquivProduct f` is `(f : ℝ → ℝ) 1`. -/
@[simp]
theorem koornwinderLpEquivProduct_snd (f : Lp ℝ 2 koornwinderMeasure) :
    (koornwinderLpEquivProduct f).snd = (f : ℝ → ℝ) 1 := by
  rfl

/-- Almost-everywhere piecewise representation of `koornwinderLpEquivProduct.symm u` under
`koornwinderMeasure`. -/
theorem coeFn_koornwinderLpEquivProduct_symm (u : KoornwinderProductSpace) :
    (koornwinderLpEquivProduct.symm u : ℝ → ℝ) =ᵐ[koornwinderMeasure]
      Set.piecewise (Set.Ico (-1 : ℝ) 1) (u.ofLp.1 : ℝ → ℝ) (fun _ ↦ u.ofLp.2) :=
  MemLp.coeFn_toLp (memLp_piecewise_koornwinderMeasure u)

/-- Complete orthonormal Hilbert basis of `KoornwinderProductSpace` obtained by pushing
`koornwinderMeasureHilbertBasis` across `koornwinderLpEquivProduct`. -/
noncomputable def koornwinderProductHilbertBasis :
    HilbertBasis ℕ ℝ KoornwinderProductSpace :=
  koornwinderMeasureHilbertBasis.mapₗᵢ koornwinderLpEquivProduct

/-- Definitional equation for `Polynomial.koornwinderProductHilbertBasis`. -/
theorem koornwinderProductHilbertBasis_def :
    koornwinderProductHilbertBasis =
      koornwinderMeasureHilbertBasis.mapₗᵢ koornwinderLpEquivProduct := by
  rfl

/-- Explicit formula for the `n`-th vector of `koornwinderProductHilbertBasis`:
`eₙ = (√(koornwinderNormSq n))⁻¹ • koornwinderAugmented n`. -/
theorem koornwinderProductHilbertBasis_apply (n : ℕ) :
    koornwinderProductHilbertBasis n =
      (Real.sqrt (koornwinderNormSq n))⁻¹ • koornwinderAugmented n := by
  rw [koornwinderProductHilbertBasis_def, HilbertBasis.mapₗᵢ_apply]
  have hae := coeFn_koornwinderMeasureHilbertBasis n
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [Lp.ext_iff]
    filter_upwards [coeFn_koornwinderLpEquivProduct_fst (koornwinderMeasureHilbertBasis n),
      hae.filter_mono (ae_mono koornwinderHalfIcoMeasure_le),
      Lp.coeFn_smul (Real.sqrt (koornwinderNormSq n))⁻¹ (koornwinderAugmented n).ofLp.1,
      coeFn_koornwinderAugmented_fst n] with s h1 h2 h3 h4
    simp only [WithLp.ofLp_smul, Prod.smul_fst]
    rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, div_eq_inv_mul]
  · simp only [WithLp.ofLp_snd, koornwinderLpEquivProduct_snd, WithLp.ofLp_smul, Prod.smul_snd,
      koornwinderAugmented_snd, smul_eq_mul, mul_one]
    rw [apply_one_of_ae_koornwinderMeasure hae, eval_one_koornwinderReal, one_div]

/-- The linear span of `koornwinderAugmented` is dense in `KoornwinderProductSpace`. -/
theorem dense_span_koornwinderAugmented :
    (Submodule.span ℝ (Set.range koornwinderAugmented)).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← koornwinderProductHilbertBasis.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨n, rfl⟩
  rw [koornwinderProductHilbertBasis_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end ProductSpace

/-! ### 4. Rescaled Koornwinder Polynomials and Delay Space $\mathcal{H}_\tau$ -/

section RescaledDelaySpace

/-- Rescaled Koornwinder polynomial $K_n^\tau(\theta) = K_n(1 + 2\theta / \tau)$ adapted to the
delay history interval $[-\tau, 0]$. -/
noncomputable def rescaledKoornwinder (τ : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (koornwinderReal n).eval (1 + 2 * θ / τ)

/-- Definitional equation for `Polynomial.rescaledKoornwinder`. -/
theorem rescaledKoornwinder_def (τ : ℝ) (n : ℕ) (θ : ℝ) :
    rescaledKoornwinder τ n θ = (koornwinderReal n).eval (1 + 2 * θ / τ) := by
  rfl

/-- Right-endpoint normalization of the rescaled Koornwinder polynomial at `θ = 0`:
`Kₙ^τ(0) = 1`. -/
@[simp, grind =]
theorem rescaledKoornwinder_zero_right (τ : ℝ) (n : ℕ) :
    rescaledKoornwinder τ n 0 = 1 := by
  rw [rescaledKoornwinder_def, mul_zero, zero_div, add_zero, eval_one_koornwinderReal]

/-- Left-endpoint value of `rescaledKoornwinder τ n` at `θ = -τ` for `τ ≠ 0`:
`Kₙ^τ(-τ) = Kₙ(-1)`. -/
theorem rescaledKoornwinder_neg_self {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) :
    rescaledKoornwinder τ n (-τ) = (koornwinderReal n).eval (-1) := by
  rw [rescaledKoornwinder_def]; congr 1; field_simp [hτ]; ring

private theorem integral_comp_rescale {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) :
    ∫ θ in (-τ)..0, g (1 + 2 * θ / τ) = (τ / 2) * ∫ s in (-1 : ℝ)..1, g s := by
  have hfun : (fun θ : ℝ ↦ g (1 + 2 * θ / τ)) = fun θ : ℝ ↦ g ((2 / τ) * θ + 1) := by
    ext θ; congr 1; ring
  rw [hfun, intervalIntegral.integral_comp_mul_add g (div_ne_zero two_ne_zero hτ.ne') 1]
  have ha : (2 / τ) * (-τ) + 1 = (-1 : ℝ) := by field_simp [hτ.ne']; ring
  have hb : (2 / τ) * (0 : ℝ) + 1 = (1 : ℝ) := by ring
  rw [ha, hb, inv_div, smul_eq_mul]

/-- Interval integral of `rescaledKoornwinder τ n` over `[-τ, 0]` for `0 < τ`:
`∫_{-τ}^0 K₀^τ(θ) dθ = τ` and `∫_{-τ}^0 Kₙ^τ(θ) dθ = -τ` for `n ≥ 1`. -/
theorem integral_rescaledKoornwinder {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ∫ θ in (-τ)..0, rescaledKoornwinder τ n θ = if n = 0 then τ else -τ := by
  simp_rw [rescaledKoornwinder_def]
  rw [integral_comp_rescale hτ (fun s ↦ (koornwinderReal n).eval s), integral_eval_koornwinderReal]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- Quasi-orthogonality of `rescaledKoornwinder` on `[-τ, 0]` for `0 < τ`:
`(1 / τ) ∫_{-τ}^0 Kₙ^τ(θ) Kₚ^τ(θ) dθ = δₙ,ₚ ‖𝓚ₙ‖² - 1`. -/
theorem inv_mul_integral_rescaledKoornwinder_mul {τ : ℝ} (hτ : 0 < τ) (n p : ℕ) :
    (1 / τ) * (∫ θ in (-τ)..0, rescaledKoornwinder τ n θ * rescaledKoornwinder τ p θ) =
      (if n = p then koornwinderNormSq n else 0) - 1 := by
  have hprod :
      (∫ θ in (-τ)..0, rescaledKoornwinder τ n θ * rescaledKoornwinder τ p θ) =
        (τ / 2) *
          ∫ s in (-1 : ℝ)..1, (koornwinderReal n).eval s * (koornwinderReal p).eval s :=
    integral_comp_rescale hτ fun s ↦ (koornwinderReal n).eval s * (koornwinderReal p).eval s
  rw [hprod, ← mul_assoc, show (1 / τ) * (τ / 2) = (1 / 2 : ℝ) by field_simp [hτ.ne'],
    half_integral_eval_koornwinderReal_mul]

/-- Pointwise `HasDerivAt` expansion of `rescaledKoornwinder τ n` for `0 < τ`:
`(d/dθ) Kₙ^τ(θ) = (2 / τ) ∑_{k=0}^{n-1} aₙ,ₖ Kₖ^τ(θ)`. -/
theorem hasDerivAt_rescaledKoornwinder {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (rescaledKoornwinder τ n)
      ((2 / τ) * ∑ k : Fin n, koornwinderDerivCoeff n k * rescaledKoornwinder τ (k : ℕ) θ) θ := by
  have haff_eq : ((fun t : ℝ ↦ (koornwinderReal n).eval t) ∘ fun t : ℝ ↦ (τ + 2 * t) / τ) =
      rescaledKoornwinder τ n := by
    ext t; simp only [Function.comp_apply, rescaledKoornwinder_def]
    rw [add_div, div_self hτ.ne']
  have hpt : (τ + 2 * θ) / τ = 1 + 2 * θ / τ := by rw [add_div, div_self hτ.ne']
  have hinner : HasDerivAt (fun t : ℝ ↦ (τ + 2 * t) / τ) (2 / τ) θ := by
    simpa using (((hasDerivAt_id θ).const_mul 2).const_add τ).div_const τ
  have hcomp := HasDerivAt.comp θ (hasDerivAt_eval_koornwinderReal n ((τ + 2 * θ) / τ)) hinner
  rw [haff_eq, hpt] at hcomp
  convert hcomp using 1
  simp_rw [rescaledKoornwinder_def]; ring

/-- Pointwise `deriv` expansion of `rescaledKoornwinder τ n` for `0 < τ`. -/
theorem deriv_rescaledKoornwinder {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (θ : ℝ) :
    deriv (rescaledKoornwinder τ n) θ =
      (2 / τ) * ∑ k : Fin n, koornwinderDerivCoeff n k * rescaledKoornwinder τ (k : ℕ) θ :=
  (hasDerivAt_rescaledKoornwinder hτ n θ).deriv

/-- Normalized Lebesgue measure $\frac{1}{\tau}\,d\theta|_{[-\tau, 0)}$ on the delay interval
`[-τ, 0)`. -/
noncomputable abbrev rescaledDelayIcoMeasure (τ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / τ) • volume.restrict (Set.Ico (-τ) 0)

/-- Augmented delay Hilbert space
$\mathcal{H}_\tau = L^2([-\tau, 0); \mathbb{R}) \times \mathbb{R}$ equipped with the
$\frac{1}{\tau}$-weighted inner product on $[-\tau, 0)$ plus the right-endpoint product. -/
abbrev RescaledKoornwinderSpace (τ : ℝ) : Type :=
  WithLp 2 (Lp ℝ 2 (rescaledDelayIcoMeasure τ) × ℝ)

/-- Explicit inner product formula on `RescaledKoornwinderSpace τ` for `0 < τ`:
`⟪u, v⟫ = (1 / τ) ∫_{[-τ, 0)} u₁(θ) v₁(θ) dθ + u₂ v₂`. -/
theorem inner_rescaledKoornwinderSpace_eq {τ : ℝ} (hτ : 0 < τ)
    (u v : RescaledKoornwinderSpace τ) :
    ⟪u, v⟫_ℝ =
      (1 / τ) *
          (∫ θ in Set.Ico (-τ) 0, (u.ofLp.1 : ℝ → ℝ) θ * (v.ofLp.1 : ℝ → ℝ) θ) +
        u.ofLp.2 * v.ofLp.2 := by
  rw [WithLp.prod_inner_apply, MeasureTheory.L2.inner_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  · simp [mul_comm]

private theorem measurePreserving_delayToUnit {τ : ℝ} (hτ : 0 < τ) :
    MeasurePreserving (fun θ : ℝ ↦ 1 + 2 * θ / τ)
      (rescaledDelayIcoMeasure τ) koornwinderHalfIcoMeasure := by
  set φ : ℝ → ℝ := fun θ ↦ 1 + 2 * θ / τ
  have hφ_meas : Measurable φ := by fun_prop
  refine ⟨hφ_meas, ?_⟩
  have hcomp : φ = (· + (1 : ℝ)) ∘ ((2 / τ) * ·) := by ext θ; simp [φ]; ring
  have hvol : volume.map φ = ENNReal.ofReal (τ / 2) • (volume : Measure ℝ) := by
    rw [hcomp, ← Measure.map_map (measurable_add_const 1) (measurable_const_mul (2 / τ)),
      Real.map_volume_mul_left (div_ne_zero two_ne_zero hτ.ne'), inv_div,
      abs_of_pos (half_pos hτ), Measure.map_smul _ (measurable_add_const 1).aemeasurable,
      map_add_right_eq_self]
  have hpre : φ ⁻¹' Set.Ico (-1 : ℝ) 1 = Set.Ico (-τ) 0 := by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ico, φ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    · have := (le_div_iff₀ hτ).mp (by linarith : -2 ≤ 2 * θ / τ); linarith
    · have := (div_lt_iff₀ hτ).mp (by linarith : 2 * θ / τ < 0); linarith
    · have : -2 ≤ 2 * θ / τ := (le_div_iff₀ hτ).mpr (by linarith); linarith
    · have : 2 * θ / τ < 0 := (div_lt_iff₀ hτ).mpr (by linarith); linarith
  rw [rescaledDelayIcoMeasure, Measure.map_smul _ hφ_meas.aemeasurable, ← hpre,
    ← Measure.restrict_map hφ_meas measurableSet_Ico, hvol, Measure.restrict_smul, smul_smul,
    ← ENNReal.ofReal_mul (by positivity),
    show (1 / τ) * (τ / 2) = (1 / 2 : ℝ) by field_simp [hτ.ne']]

private theorem measurePreserving_unitToDelay {τ : ℝ} (hτ : 0 < τ) :
    MeasurePreserving (fun s : ℝ ↦ (τ / 2) * (s - 1))
      koornwinderHalfIcoMeasure (rescaledDelayIcoMeasure τ) := by
  set ψ : ℝ → ℝ := fun s ↦ (τ / 2) * (s - 1)
  have hψ_meas : Measurable ψ := by fun_prop
  refine ⟨hψ_meas, ?_⟩
  have hcomp : ψ = (· + -(τ / 2)) ∘ ((τ / 2) * ·) := by ext s; simp [ψ]; ring
  have hvol : volume.map ψ = ENNReal.ofReal (2 / τ) • (volume : Measure ℝ) := by
    rw [hcomp, ← Measure.map_map (measurable_add_const _) (measurable_const_mul (τ / 2)),
      Real.map_volume_mul_left (ne_of_gt (half_pos hτ)), inv_div,
      abs_of_pos (div_pos zero_lt_two hτ),
      Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self]
  have hpre : ψ ⁻¹' Set.Ico (-τ) 0 = Set.Ico (-1 : ℝ) 1 := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ico, ψ]
    have hhalf : 0 < τ / 2 := half_pos hτ
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  rw [koornwinderHalfIcoMeasure, Measure.map_smul _ hψ_meas.aemeasurable, ← hpre,
    ← Measure.restrict_map hψ_meas measurableSet_Ico, hvol, Measure.restrict_smul, smul_smul,
    ← ENNReal.ofReal_mul (by positivity),
    show (1 / 2) * (2 / τ) = (1 / τ : ℝ) by field_simp [hτ.ne']]

private theorem compMeasurePreserving_left_inv {τ : ℝ} (hτ : 0 < τ)
    (g : Lp ℝ 2 koornwinderHalfIcoMeasure) :
    Lp.compMeasurePreserving (fun s : ℝ ↦ (τ / 2) * (s - 1)) (measurePreserving_unitToDelay hτ)
      (Lp.compMeasurePreserving (fun θ : ℝ ↦ 1 + 2 * θ / τ)
        (measurePreserving_delayToUnit hτ) g) = g := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun θ : ℝ ↦ 1 + 2 * θ / τ)
        (measurePreserving_delayToUnit hτ) g) (measurePreserving_unitToDelay hτ),
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_delayToUnit hτ)).comp_tendsto
      (measurePreserving_unitToDelay hτ).quasiMeasurePreserving.tendsto_ae] with s h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]; congr 1; field_simp [hτ.ne']; ring

private theorem compMeasurePreserving_right_inv {τ : ℝ} (hτ : 0 < τ)
    (g : Lp ℝ 2 (rescaledDelayIcoMeasure τ)) :
    Lp.compMeasurePreserving (fun θ : ℝ ↦ 1 + 2 * θ / τ) (measurePreserving_delayToUnit hτ)
      (Lp.compMeasurePreserving (fun s : ℝ ↦ (τ / 2) * (s - 1))
        (measurePreserving_unitToDelay hτ) g) = g := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun s : ℝ ↦ (τ / 2) * (s - 1))
        (measurePreserving_unitToDelay hτ) g) (measurePreserving_delayToUnit hτ),
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_unitToDelay hτ)).comp_tendsto
      (measurePreserving_delayToUnit hτ).quasiMeasurePreserving.tendsto_ae] with θ h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]; congr 1; field_simp [hτ.ne']; ring

private noncomputable def rescaledLpEquiv {τ : ℝ} (hτ : 0 < τ) :
    Lp ℝ 2 koornwinderHalfIcoMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 (rescaledDelayIcoMeasure τ) :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℝ (fun θ : ℝ ↦ 1 + 2 * θ / τ) (measurePreserving_delayToUnit hτ))
    (Lp.compMeasurePreservingₗ ℝ (fun s : ℝ ↦ (τ / 2) * (s - 1)) (measurePreserving_unitToDelay hτ))
    (LinearMap.ext (compMeasurePreserving_right_inv hτ))
    (LinearMap.ext (compMeasurePreserving_left_inv hτ))

/-- Rescaling linear isometry equivalence between `KoornwinderProductSpace` and
`RescaledKoornwinderSpace τ` for `0 < τ`, pulling back functions along
$\theta \mapsto 1 + 2\theta / \tau$ on $[-\tau, 0)$ and preserving the right-endpoint value. -/
noncomputable def rescaledKoornwinderEquiv {τ : ℝ} (hτ : 0 < τ) :
    KoornwinderProductSpace ≃ₗᵢ[ℝ] RescaledKoornwinderSpace τ :=
  LinearIsometryEquiv.withLpProdCongr 2 (rescaledLpEquiv hτ) (LinearIsometryEquiv.refl ℝ ℝ)

/-- `rescaledKoornwinderEquiv hτ` preserves the scalar right-endpoint coordinate. -/
@[simp]
theorem rescaledKoornwinderEquiv_snd {τ : ℝ} (hτ : 0 < τ) (u : KoornwinderProductSpace) :
    (rescaledKoornwinderEquiv hτ u).snd = u.snd := by
  rw [← WithLp.ofLp_snd, rescaledKoornwinderEquiv,
    LinearIsometryEquiv.withLpProdCongr_apply, WithLp.ofLp_toLp]
  rfl

/-- `(rescaledKoornwinderEquiv hτ).symm` preserves the scalar right-endpoint coordinate. -/
@[simp]
theorem rescaledKoornwinderEquiv_symm_snd {τ : ℝ} (hτ : 0 < τ) (v : RescaledKoornwinderSpace τ) :
    ((rescaledKoornwinderEquiv hτ).symm v).snd = v.snd := by
  rw [← WithLp.ofLp_snd, rescaledKoornwinderEquiv,
    LinearIsometryEquiv.withLpProdCongr_symm_apply, WithLp.ofLp_toLp]
  rfl

/-- Almost-everywhere action of `rescaledKoornwinderEquiv hτ` on the function coordinate. -/
theorem coeFn_rescaledKoornwinderEquiv_fst {τ : ℝ} (hτ : 0 < τ) (u : KoornwinderProductSpace) :
    ((rescaledKoornwinderEquiv hτ u).ofLp.1 : ℝ → ℝ) =ᵐ[rescaledDelayIcoMeasure τ]
      fun θ ↦ (u.ofLp.1 : ℝ → ℝ) (1 + 2 * θ / τ) := by
  change (Lp.compMeasurePreserving (fun θ ↦ 1 + 2 * θ / τ)
      (measurePreserving_delayToUnit hτ) u.ofLp.1 : ℝ → ℝ) =ᵐ[rescaledDelayIcoMeasure τ]
    fun θ ↦ (u.ofLp.1 : ℝ → ℝ) (1 + 2 * θ / τ)
  exact Lp.coeFn_compMeasurePreserving u.ofLp.1 (measurePreserving_delayToUnit hτ)

private theorem memLp_rescaledKoornwinder {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    MemLp (rescaledKoornwinder τ n) 2 (rescaledDelayIcoMeasure τ) :=
  (memLp_eval_koornwinderReal_halfIco n).comp_measurePreserving (measurePreserving_delayToUnit hτ)

/-- Augmented rescaled Koornwinder basis vector $\mathcal{K}_n^\tau = (K_n^\tau, K_n^\tau(0))$ in
`RescaledKoornwinderSpace τ` for `0 < τ`. -/
noncomputable def rescaledKoornwinderAugmented {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    RescaledKoornwinderSpace τ :=
  WithLp.toLp 2 ((memLp_rescaledKoornwinder hτ n).toLp (rescaledKoornwinder τ n),
    rescaledKoornwinder τ n 0)

/-- The scalar component of `rescaledKoornwinderAugmented hτ n` equals `1`. -/
@[simp, grind =]
theorem rescaledKoornwinderAugmented_snd {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (rescaledKoornwinderAugmented hτ n).snd = 1 := by
  rw [rescaledKoornwinderAugmented]; exact rescaledKoornwinder_zero_right τ n

/-- The function component of `rescaledKoornwinderAugmented hτ n` agrees a.e. on `[-τ, 0)` with
`rescaledKoornwinder τ n`. -/
theorem coeFn_rescaledKoornwinderAugmented_fst {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ((rescaledKoornwinderAugmented hτ n).ofLp.1 : ℝ → ℝ) =ᵐ[rescaledDelayIcoMeasure τ]
      rescaledKoornwinder τ n :=
  MemLp.coeFn_toLp (memLp_rescaledKoornwinder hτ n)

/-- `rescaledKoornwinderAugmented hτ n` is the image of `koornwinderAugmented n` under
`rescaledKoornwinderEquiv hτ`. -/
theorem rescaledKoornwinderAugmented_eq_equiv {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    rescaledKoornwinderAugmented hτ n = rescaledKoornwinderEquiv hτ (koornwinderAugmented n) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [Lp.ext_iff]
    filter_upwards [coeFn_rescaledKoornwinderAugmented_fst hτ n,
      coeFn_rescaledKoornwinderEquiv_fst hτ (koornwinderAugmented n),
      (coeFn_koornwinderAugmented_fst n).comp_tendsto
        (measurePreserving_delayToUnit hτ).quasiMeasurePreserving.tendsto_ae] with θ h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3, rescaledKoornwinder_def]
  · simp only [WithLp.ofLp_snd, rescaledKoornwinderAugmented_snd, rescaledKoornwinderEquiv_snd,
      koornwinderAugmented_snd]

/-- Orthogonality and squared norm of `rescaledKoornwinderAugmented hτ` in
`RescaledKoornwinderSpace τ`: `⟪𝓚ₙ^τ, 𝓚ₚ^τ⟫ = δₙ,ₚ ‖𝓚ₙ‖²`. -/
theorem inner_rescaledKoornwinderAugmented {τ : ℝ} (hτ : 0 < τ) (n p : ℕ) :
    ⟪rescaledKoornwinderAugmented hτ n, rescaledKoornwinderAugmented hτ p⟫_ℝ =
      if n = p then koornwinderNormSq n else 0 := by
  rw [rescaledKoornwinderAugmented_eq_equiv, rescaledKoornwinderAugmented_eq_equiv,
    (rescaledKoornwinderEquiv hτ).inner_map_map, inner_koornwinderAugmented]

/-- Isometric equality of norms `‖𝓚ₙ^τ‖ = ‖𝓚ₙ‖` for `0 < τ`. -/
theorem norm_rescaledKoornwinderAugmented_eq {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ‖rescaledKoornwinderAugmented hτ n‖ = ‖koornwinderAugmented n‖ := by
  rw [rescaledKoornwinderAugmented_eq_equiv, (rescaledKoornwinderEquiv hτ).norm_map]

/-- Norm of `rescaledKoornwinderAugmented hτ n` in `RescaledKoornwinderSpace τ`:
`‖𝓚ₙ^τ‖ = √(koornwinderNormSq n)`. -/
theorem norm_rescaledKoornwinderAugmented {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ‖rescaledKoornwinderAugmented hτ n‖ = Real.sqrt (koornwinderNormSq n) := by
  rw [norm_rescaledKoornwinderAugmented_eq, norm_koornwinderAugmented]

/-- Squared norm of `rescaledKoornwinderAugmented hτ n` in `RescaledKoornwinderSpace τ`. -/
theorem norm_sq_rescaledKoornwinderAugmented {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ‖rescaledKoornwinderAugmented hτ n‖ ^ 2 = koornwinderNormSq n := by
  rw [norm_rescaledKoornwinderAugmented_eq, norm_sq_koornwinderAugmented]

/-- Complete orthonormal Hilbert basis of `RescaledKoornwinderSpace τ` (`0 < τ`), obtained by
mapping `koornwinderProductHilbertBasis` across `rescaledKoornwinderEquiv hτ`. -/
noncomputable def rescaledKoornwinderHilbertBasis {τ : ℝ} (hτ : 0 < τ) :
    HilbertBasis ℕ ℝ (RescaledKoornwinderSpace τ) :=
  koornwinderProductHilbertBasis.mapₗᵢ (rescaledKoornwinderEquiv hτ)

/-- Definitional equation for `Polynomial.rescaledKoornwinderHilbertBasis`. -/
theorem rescaledKoornwinderHilbertBasis_def {τ : ℝ} (hτ : 0 < τ) :
    rescaledKoornwinderHilbertBasis hτ =
      koornwinderProductHilbertBasis.mapₗᵢ (rescaledKoornwinderEquiv hτ) := by
  rfl

/-- Explicit formula for the `n`-th vector of `rescaledKoornwinderHilbertBasis hτ`:
`eₙ^τ = (√(koornwinderNormSq n))⁻¹ • rescaledKoornwinderAugmented hτ n`. -/
theorem rescaledKoornwinderHilbertBasis_apply {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    rescaledKoornwinderHilbertBasis hτ n =
      (Real.sqrt (koornwinderNormSq n))⁻¹ • rescaledKoornwinderAugmented hτ n := by
  rw [rescaledKoornwinderHilbertBasis_def, HilbertBasis.mapₗᵢ_apply,
    koornwinderProductHilbertBasis_apply, map_smul, ← rescaledKoornwinderAugmented_eq_equiv]

/-- The linear span of `rescaledKoornwinderAugmented hτ` is dense in
`RescaledKoornwinderSpace τ`. -/
theorem dense_span_rescaledKoornwinderAugmented {τ : ℝ} (hτ : 0 < τ) :
    (Submodule.span ℝ (Set.range (rescaledKoornwinderAugmented hτ))).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← (rescaledKoornwinderHilbertBasis hτ).dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨n, rfl⟩
  rw [rescaledKoornwinderHilbertBasis_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end RescaledDelaySpace

end Polynomial
