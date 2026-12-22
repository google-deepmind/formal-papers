module

public import PaperLib.NumericalAnalysis.Interpolation.BarycentricChebyshev.LebesgueDecayRates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
import PaperLib.NumericalAnalysis.Approximation.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Clenshaw--Curtis Quadrature: Explicit Weights, Imhof Positivity, and Aliasing Error Theory

This module develops Clenshaw--Curtis quadrature on $[-1, 1]$ on top of `LebesgueDecayRates`:
1. Exact Chebyshev polynomial moments $\int_{-1}^1 T_{2k}(x)\,dx = \frac{2}{1 - 4k^2}$ and
   $\int_{-1}^1 T_{2k+1}(x)\,dx = 0$.
2. Explicit cosine-sum weights `ccWeight n j` obtained by integrating the degree-$n$
   Chebyshev--Lobatto interpolant over $[-1, 1]$, together with `ccQuad n f`, polynomial
   exactness for all $\deg p \le n$, weight symmetry $w_j = w_{n-j}$, and total weight
   $\sum_{j=0}^n w_j = 2$.
3. **Imhof's strict positivity theorem**: $0 < w_j^{(n)}$ for every $n \ge 1$ and
   $j \in \mathrm{Fin}(n+1)$, proved via the explicit sine-series representation of the
   trigonometric kernel and elementary sine inequalities, yielding P\'olya stability
   $\sum_{j=0}^n |w_j^{(n)}| = 2$ and convergence $Q_n^{\mathrm{CC}}(f) \to \int_{-1}^1 f(x)\,dx$
   for every continuous function $f \in C([-1, 1], \mathbb{R})$.
4. Sharp Chebyshev-tail aliasing error bound
   $\left|\int_{-1}^1 f(x)\,dx - Q_n^{\mathrm{CC}}(f)\right| \le 4 \sum_{k > n} |a_k(f)|$,
   with algebraic ($O(n^{-\nu})$) and geometric ($O(\rho^{-n})$) decay corollaries.

## Main declarations

- `NumericalAnalysis.ClenshawCurtis.integral_chebyshevT_even` and
  `NumericalAnalysis.ClenshawCurtis.integral_chebyshevT_odd`: exact moments of $T_k$ on $[-1, 1]$.
- `NumericalAnalysis.ClenshawCurtis.ccWeight`: explicit cosine-sum Clenshaw--Curtis weights.
- `NumericalAnalysis.ClenshawCurtis.ccQuad`: Clenshaw--Curtis quadrature functional.
- `NumericalAnalysis.ClenshawCurtis.ccQuad_eq_integral_lagrangeInterpolate`: identity between
  `ccQuad` and the integral of the Chebyshev--Lobatto interpolant.
- `NumericalAnalysis.ClenshawCurtis.ccQuad_exact_of_natDegree_le`: polynomial exactness for
  $\deg p \le n$.
- `NumericalAnalysis.ClenshawCurtis.ccWeight_rev` and
  `NumericalAnalysis.ClenshawCurtis.sum_ccWeight`: weight symmetry and total mass $2$.
- `NumericalAnalysis.ClenshawCurtis.ccWeight_pos`: Imhof's strict positivity theorem.
- `NumericalAnalysis.ClenshawCurtis.tendsto_ccQuad_of_continuousOn`: P\'olya convergence for
  every continuous function on $[-1, 1]$.
- `NumericalAnalysis.ClenshawCurtis.ccQuad_error_le_chebyshevTail`: Chebyshev-tail aliasing
  error bound.
- `NumericalAnalysis.ClenshawCurtis.ccQuad_error_algebraic` and
  `NumericalAnalysis.ClenshawCurtis.ccQuad_error_geometric`: algebraic and geometric quadrature
  convergence rates.

## References

* Patrice Koehl, Stephan Tillmann, *An Edge-Based Formulation for the Exact Computation of
  High-Order Zernike Moments of 2D Shapes and Images*, arXiv:2607.11158 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.ClenshawCurtis

open scoped BigOperators
open Polynomial Polynomial.Chebyshev
open NumericalAnalysis.BarycentricChebyshev

/-! ### Exact Chebyshev polynomial moments on $[-1, 1]$ -/

section ChebyshevMoments

/-- Exact even Chebyshev moment on $[-1, 1]$: for every $k \in \mathbb{N}$,
$\int_{-1}^1 T_{2k}(x)\,dx = \frac{2}{1 - 4k^2}$. -/
theorem integral_chebyshevT_even (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (2 * k : ℕ)).eval x = 2 / (1 - 4 * (k : ℝ) ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [mul_zero, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, div_one]
    exact Polynomial.Chebyshev.integral_eval_T_zero
  · have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have h := Polynomial.Chebyshev.integral_eval_T_even h1
    have hcast : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
    rw [hcast, h]
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr h1
    have hden1 : 4 * (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hden2 : 1 - 4 * (k : ℝ) ^ 2 ≠ 0 := by nlinarith
    field_simp [hden1, hden2]
    ring

/-- Exact odd Chebyshev moment on $[-1, 1]$: for every $k \in \mathbb{N}$,
$\int_{-1}^1 T_{2k+1}(x)\,dx = 0$. -/
theorem integral_chebyshevT_odd (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ (2 * k + 1 : ℕ)).eval x = 0 := by
  have hcast : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; rfl
  rw [hcast]
  exact Polynomial.Chebyshev.integral_eval_T_odd k

/-- Unified moment formula for $\int_{-1}^1 T_m(x)\,dx$: equals $\frac{2}{1 - m^2}$ for even
$m$ and $0$ for odd $m$. -/
theorem integral_chebyshevT (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ m).eval x =
      if Even m then 2 / (1 - (m : ℝ) ^ 2) else 0 := by
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hm
    have h2k : k + k = 2 * k := by omega
    rw [h2k, integral_chebyshevT_even k]
    push_cast
    congr 1; ring
  · simp only [hm, ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hm
    exact integral_chebyshevT_odd k

end ChebyshevMoments

/-! ### Explicit Clenshaw--Curtis weights, exactness, and symmetry -/

section WeightsAndExactness

/-- The $(n + 1)$-point Clenshaw--Curtis quadrature weight at node $x_j = \cos(j\pi / n)$:
for $n = 0$, $w_0^{(0)} = 2$; for $n \ge 1$,
\[
  w_j^{(n)} = \frac{4 \delta_j^{(n)}}{n} \sum_{m=0}^{\lfloor n/2 \rfloor}
    \frac{\delta_{2m}^{(n)}}{1 - 4 m^2} \cos\!\left(\frac{2 m j \pi}{n}\right).
\] -/
noncomputable def ccWeight (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  if n = 0 then 2
  else (2 * chebyshevEndpointWeight n j / (n : ℝ)) *
    ∑ m ∈ Finset.range (n / 2 + 1),
      chebyshevEndpointWeight n ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
        (2 / (1 - 4 * (m : ℝ) ^ 2)) *
        Real.cos (2 * (m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))

/-- Definitional unfolding of `ccWeight`. -/
theorem ccWeight_def (n : ℕ) (j : Fin (n + 1)) :
    ccWeight n j =
      if n = 0 then 2
      else (2 * chebyshevEndpointWeight n j / (n : ℝ)) *
        ∑ m ∈ Finset.range (n / 2 + 1),
          chebyshevEndpointWeight n ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (2 / (1 - 4 * (m : ℝ) ^ 2)) *
            Real.cos (2 * (m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) := by
  rfl

/-- For $n \ge 1$, `ccWeight` equals the full sum over $k \in \mathrm{Fin}(n+1)$ against the
exact moments $\int_{-1}^1 T_k(x)\,dx$. -/
theorem ccWeight_eq_sum_moments {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    ccWeight n j =
      (2 * chebyshevEndpointWeight n j / (n : ℝ)) *
        ∑ k : Fin (n + 1), chebyshevEndpointWeight n k *
          (∫ x in (-1 : ℝ)..1, (T ℝ k).eval x) *
          (T ℝ k).eval (chebyshevNodeSecond n j) := by
  have hn0 : n ≠ 0 := by omega
  simp only [ccWeight_def, hn0, ↓reduceIte]
  congr 1
  symm
  let term : ℕ → ℝ := fun k ↦
    if h : k < n + 1 then
      chebyshevEndpointWeight n ⟨k, h⟩ * (∫ x in (-1 : ℝ)..1, (T ℝ k).eval x) *
        (T ℝ k).eval (chebyshevNodeSecond n j)
    else 0
  have huniv :
      (∑ k : Fin (n + 1), chebyshevEndpointWeight n k *
          (∫ x in (-1 : ℝ)..1, (T ℝ k).eval x) *
          (T ℝ k).eval (chebyshevNodeSecond n j)) =
        ∑ k ∈ Finset.range (n + 1), term k := by
    rw [← Fin.sum_univ_eq_sum_range term (n + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]
    simp [k.isLt]
  rw [huniv]
  have heven_filter :
      ∑ k ∈ Finset.range (n + 1), term k =
        ∑ k ∈ (Finset.range (n + 1)).filter Even, term k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    simp only [Finset.mem_filter, hk, true_and] at hnot
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    dsimp only [term]
    simp only [hklt, ↓reduceDIte, integral_chebyshevT k, hnot, ↓reduceIte, mul_zero, zero_mul]
  rw [heven_filter]
  refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter] at hk₁ hk₂
    obtain ⟨m₁, rfl⟩ := hk₁.2
    obtain ⟨m₂, rfl⟩ := hk₂.2
    omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    refine ⟨2 * m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨m, by omega⟩⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨m, rfl⟩ := hk.2
    have h2m : m + m = 2 * m := by omega
    have hlt : m + m < n + 1 := by omega
    have hmin : min (2 * m) n = 2 * m := by omega
    dsimp only [term]
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨m + m, hlt⟩ : Fin (n + 1)) =
        ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
      ext; simp [hmin]; omega
    have hdiv' : ((m + m) / 2 : ℕ) = m := by omega
    rw [hfin, hdiv', h2m, integral_chebyshevT_even m, chebyshevNodeSecond_def, T_real_cos]
    congr 1
    congr 1
    push_cast
    ring

/-- The $(n + 1)$-point Clenshaw--Curtis quadrature rule
$Q_n^{\mathrm{CC}}(f) = \sum_{j=0}^n w_j^{(n)} f(x_j)$ on $[-1, 1]$. -/
noncomputable def ccQuad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), ccWeight n j * f (chebyshevNodeSecond n j)

/-- Definitional unfolding of `ccQuad`. -/
theorem ccQuad_def (n : ℕ) (f : ℝ → ℝ) :
    ccQuad n f = ∑ j : Fin (n + 1), ccWeight n j * f (chebyshevNodeSecond n j) := by
  rfl

/-- Linearity of `ccQuad` (addition). -/
theorem ccQuad_add (n : ℕ) (f g : ℝ → ℝ) :
    ccQuad n (fun x ↦ f x + g x) = ccQuad n f + ccQuad n g := by
  simp only [ccQuad_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `ccQuad` (subtraction). -/
theorem ccQuad_sub (n : ℕ) (f g : ℝ → ℝ) :
    ccQuad n (fun x ↦ f x - g x) = ccQuad n f - ccQuad n g := by
  simp only [ccQuad_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `ccQuad` (scalar multiplication). -/
theorem ccQuad_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    ccQuad n (fun x ↦ c * f x) = c * ccQuad n f := by
  simp only [ccQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Interpolatory characterization of Clenshaw--Curtis quadrature**: for every $n \in \mathbb{N}$
and $f : \mathbb{R} \to \mathbb{R}$, $Q_n^{\mathrm{CC}}(f)$ equals the integral over $[-1, 1]$ of
the degree-$n$ Lagrange interpolant of $f$ at the Chebyshev second-kind nodes. -/
theorem ccQuad_eq_integral_lagrangeInterpolate (n : ℕ) (f : ℝ → ℝ) :
    ccQuad n f =
      ∫ x in (-1 : ℝ)..1,
        (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
          (fun j ↦ f (chebyshevNodeSecond n j))).eval x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ccQuad_def, ccWeight_def]
    norm_num
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [lagrangeInterpolate_chebyshevSecond_eq_sum hn f]
    have hint_sum :
        ∫ x in (-1 : ℝ)..1,
            (∑ k : Fin (n + 1), Polynomial.C (discreteChebyshevCoeff n f k) * T ℝ k).eval x =
          ∑ k : Fin (n + 1), discreteChebyshevCoeff n f k *
            ∫ x in (-1 : ℝ)..1, (T ℝ k).eval x := by
      have heval : ∀ x : ℝ,
          (∑ k : Fin (n + 1), Polynomial.C (discreteChebyshevCoeff n f k) * T ℝ k).eval x =
            ∑ k : Fin (n + 1), discreteChebyshevCoeff n f k * (T ℝ k).eval x := by
        intro x
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      simp_rw [heval]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
      · intro k _
        exact (continuous_const.mul (T ℝ k).continuous).intervalIntegrable _ _
    rw [hint_sum, ccQuad_def]
    simp_rw [ccWeight_eq_sum_moments hn, discreteChebyshevCoeff_def]
    calc ∑ j : Fin (n + 1),
            ((2 * chebyshevEndpointWeight n j / (n : ℝ)) *
              ∑ k : Fin (n + 1), chebyshevEndpointWeight n k *
                (∫ x in (-1 : ℝ)..1, (T ℝ k).eval x) *
                (T ℝ k).eval (chebyshevNodeSecond n j)) *
            f (chebyshevNodeSecond n j)
        = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            (2 * chebyshevEndpointWeight n k / (n : ℝ)) *
              (chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
                (T ℝ k).eval (chebyshevNodeSecond n j)) *
              (∫ x in (-1 : ℝ)..1, (T ℝ k).eval x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
            (2 * chebyshevEndpointWeight n k / (n : ℝ)) *
              (chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
                (T ℝ k).eval (chebyshevNodeSecond n j)) *
              (∫ x in (-1 : ℝ)..1, (T ℝ k).eval x) := Finset.sum_comm
      _ = ∑ k : Fin (n + 1),
            ((2 * chebyshevEndpointWeight n k / (n : ℝ)) *
              ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
                (T ℝ k).eval (chebyshevNodeSecond n j)) *
            ∫ x in (-1 : ℝ)..1, (T ℝ k).eval x := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]

/-- **Polynomial exactness of Clenshaw--Curtis quadrature**: for every $n \in \mathbb{N}$ and
every polynomial $p \in \mathbb{R}[X]$ with $\mathrm{natDegree}(p) \le n$,
$Q_n^{\mathrm{CC}}(p) = \int_{-1}^1 p(x)\,dx$. -/
theorem ccQuad_exact_of_natDegree_le (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ccQuad n (fun x ↦ p.eval x) = ∫ x in (-1 : ℝ)..1, p.eval x := by
  rw [ccQuad_eq_integral_lagrangeInterpolate]
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have heq : Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
      (fun j ↦ p.eval (chebyshevNodeSecond n j)) = p :=
    (Lagrange.eq_interpolate (injective_chebyshevNodeSecond n).injOn hdeg).symm
  rw [heq]

/-- **Symmetry of Clenshaw--Curtis weights**: $w_{n - j}^{(n)} = w_j^{(n)}$ for all
$j \in \mathrm{Fin}(n+1)$. -/
theorem ccWeight_rev (n : ℕ) (j : Fin (n + 1)) :
    ccWeight n j.rev = ccWeight n j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ccWeight_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    simp only [ccWeight_def, hn0, ↓reduceIte, chebyshevEndpointWeight_rev]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hrev : (j.rev : ℕ) = n - (j : ℕ) := by simp [Fin.val_rev]
    rw [hrev, Nat.cast_sub hjle]
    have harg : 2 * (m : ℝ) * ((n : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ) =
        -(2 * (m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) + (m : ℕ) * (2 * Real.pi) := by
      field_simp [hn_ne]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- **Total weight of Clenshaw--Curtis quadrature**: $\sum_{j=0}^n w_j^{(n)} = 2$ for every
$n \in \mathbb{N}$. -/
theorem sum_ccWeight (n : ℕ) : ∑ j : Fin (n + 1), ccWeight n j = 2 := by
  have h := ccQuad_exact_of_natDegree_le n (p := 1) (by simp)
  simp only [ccQuad_def, Polynomial.eval_one, mul_one] at h
  rw [h]
  norm_num

end WeightsAndExactness

/-! ### Imhof's strict positivity theorem and P\'olya convergence -/

section ImhofPositivity

/-- The odd-harmonic sine sum $g_M(\theta) = \sum_{k=0}^{M-1} \frac{\sin((2k+1)\theta)}{2k+1}$. -/
private noncomputable def imhofSineSum (M : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, Real.sin ((2 * (k : ℝ) + 1) * θ) / (2 * (k : ℝ) + 1)

/-- The derivative $\phi_M(\theta) = \sum_{k=0}^{M-1} \cos((2k+1)\theta)$ of `imhofSineSum`. -/
private noncomputable def imhofCosSum (M : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, Real.cos ((2 * (k : ℝ) + 1) * θ)

private lemma hasDerivAt_imhofSineSum (M : ℕ) (θ : ℝ) :
    HasDerivAt (imhofSineSum M) (imhofCosSum M θ) θ := by
  unfold imhofSineSum imhofCosSum
  have h := HasDerivAt.fun_sum (u := Finset.range M)
    (A := fun k θ ↦ Real.sin ((2 * (k : ℝ) + 1) * θ) / (2 * (k : ℝ) + 1))
    (A' := fun k ↦ Real.cos ((2 * (k : ℝ) + 1) * θ)) (x := θ) fun k _ ↦ by
    have hden : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t ↦ (2 * (k : ℝ) + 1) * t) (2 * (k : ℝ) + 1) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * (k : ℝ) + 1)
    have h2 : HasDerivAt (fun t ↦ Real.sin ((2 * (k : ℝ) + 1) * t))
        (Real.cos ((2 * (k : ℝ) + 1) * θ) * (2 * (k : ℝ) + 1)) θ :=
      (Real.hasDerivAt_sin _).comp θ h1
    exact (h2.div_const (2 * (k : ℝ) + 1)).congr_deriv (by field_simp [hden])
  exact h

private lemma continuous_imhofCosSum (M : ℕ) : Continuous (imhofCosSum M) := by
  unfold imhofCosSum
  fun_prop

private lemma imhofSineSum_zero (M : ℕ) : imhofSineSum M 0 = 0 := by
  simp [imhofSineSum]

private lemma imhofSineSum_sub (M : ℕ) (a b : ℝ) :
    imhofSineSum M b - imhofSineSum M a = ∫ t in a..b, imhofCosSum M t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_imhofSineSum M t)
    ((continuous_imhofCosSum M).intervalIntegrable a b)).symm

private lemma two_sin_mul_imhofCosSum (M : ℕ) (θ : ℝ) :
    2 * Real.sin θ * imhofCosSum M θ = Real.sin (2 * (M : ℝ) * θ) := by
  induction M with
  | zero => simp [imhofCosSum]
  | succ M ih =>
    unfold imhofCosSum at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    have htrig : 2 * Real.sin θ * Real.cos ((2 * (M : ℝ) + 1) * θ) =
        Real.sin (2 * ((M + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (M : ℝ) * θ) := by
      push_cast
      rw [show 2 * ((M : ℝ) + 1) * θ = (2 * (M : ℝ) + 1) * θ + θ by ring,
        show 2 * (M : ℝ) * θ = (2 * (M : ℝ) + 1) * θ - θ by ring,
        Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- Imhof's summation-by-parts identity: for every $M \in \mathbb{N}$ and $\theta \in \mathbb{R}$,
$1 + \sum_{m=1}^M \frac{2 \cos(2m\theta)}{1 - 4m^2}
  = 2 \sin\theta \cdot \mathrm{imhofSineSum}_M(\theta) + \frac{\cos(2M\theta)}{2M + 1}$. -/
private lemma imhof_partial_sum_identity (M : ℕ) (θ : ℝ) :
    1 + ∑ m ∈ Finset.Icc 1 M, (2 / (1 - 4 * (m : ℝ) ^ 2)) * Real.cos (2 * (m : ℝ) * θ) =
      2 * Real.sin θ * imhofSineSum M θ + Real.cos (2 * (M : ℝ) * θ) / (2 * (M : ℝ) + 1) := by
  induction M with
  | zero => simp [imhofSineSum]
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, ← add_assoc, add_comm (1 : ℝ), add_assoc, add_comm _ (1 : ℝ),
      ih]
    unfold imhofSineSum
    rw [Finset.sum_range_succ, mul_add]
    have h2M1 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
    have h2M3 : 2 * ((M + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hden : 1 - 4 * ((M + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
      push_cast
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have htrig : 2 * Real.sin θ * Real.sin ((2 * (M : ℝ) + 1) * θ) =
        Real.cos (2 * (M : ℝ) * θ) - Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) := by
      push_cast
      rw [show 2 * (M : ℝ) * θ = (2 * (M : ℝ) + 1) * θ - θ by ring,
        show 2 * ((M : ℝ) + 1) * θ = (2 * (M : ℝ) + 1) * θ + θ by ring,
        Real.cos_sub, Real.cos_add]
      ring
    have hstep :
        2 * Real.sin θ * (Real.sin ((2 * (M : ℝ) + 1) * θ) / (2 * (M : ℝ) + 1)) +
          Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) / (2 * ((M + 1 : ℕ) : ℝ) + 1) -
          Real.cos (2 * (M : ℝ) * θ) / (2 * (M : ℝ) + 1) =
        (2 / (1 - 4 * ((M + 1 : ℕ) : ℝ) ^ 2)) * Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) := by
      have hmul : 2 * Real.sin θ * (Real.sin ((2 * (M : ℝ) + 1) * θ) / (2 * (M : ℝ) + 1)) =
          (Real.cos (2 * (M : ℝ) * θ) - Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ)) /
            (2 * (M : ℝ) + 1) := by
        rw [← mul_div_assoc, htrig]
      rw [hmul]
      have h1 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * ((M + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have h3 : 1 - 4 * ((M + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
        push_cast
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith
      have halg :
          (Real.cos (2 * (M : ℝ) * θ) - Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ)) /
              (2 * (M : ℝ) + 1) +
            Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) / (2 * ((M + 1 : ℕ) : ℝ) + 1) -
            Real.cos (2 * (M : ℝ) * θ) / (2 * (M : ℝ) + 1) =
          2 * Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) / (1 - 4 * ((M + 1 : ℕ) : ℝ) ^ 2) := by
        have hcomb :
            (Real.cos (2 * (M : ℝ) * θ) - Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ)) /
                (2 * (M : ℝ) + 1) +
              Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) / (2 * ((M + 1 : ℕ) : ℝ) + 1) -
              Real.cos (2 * (M : ℝ) * θ) / (2 * (M : ℝ) + 1) =
            Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) *
              (1 / (2 * ((M + 1 : ℕ) : ℝ) + 1) - 1 / (2 * (M : ℝ) + 1)) := by ring
        rw [hcomb]
        have hfrac : 1 / (2 * ((M + 1 : ℕ) : ℝ) + 1) - 1 / (2 * (M : ℝ) + 1) =
            2 / (1 - 4 * ((M + 1 : ℕ) : ℝ) ^ 2) := by
          rw [div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) h3]
          push_cast; ring
        rw [hfrac]; ring
      rw [halg]; ring
    have hstep' :
        2 * Real.sin θ * (Real.sin ((2 * (M : ℝ) + 1) * θ) / (2 * (M : ℝ) + 1)) +
          Real.cos (2 * ((M : ℝ) + 1) * θ) / (1 + 2 * ((M : ℝ) + 1)) -
          Real.cos (2 * (M : ℝ) * θ) / (2 * (M : ℝ) + 1) =
        (2 / (1 - 4 * ((M : ℝ) + 1) ^ 2)) * Real.cos (2 * ((M : ℝ) + 1) * θ) := by
      push_cast at hstep
      convert hstep using 2; ring
    push_cast
    linarith

/-- Sign of $\sin(2Mt)$ on the $r$-th half-period $[r\pi/(2M), (r+1)\pi/(2M)]$:
$(-1)^r \sin(2Mt) \ge 0$. -/
private lemma negOnePow_mul_sin_nonneg {M r : ℕ} (_hM : 1 ≤ M) {t : ℝ}
    (ha : (r : ℝ) * Real.pi / (2 * (M : ℝ)) ≤ t)
    (hb : t ≤ ((r + 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))) :
    0 ≤ (-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t) := by
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have h1 : (r : ℝ) * Real.pi ≤ 2 * (M : ℝ) * t := by
    have := (div_le_iff₀ hMpos).mp ha; linarith
  have h2 : 2 * (M : ℝ) * t ≤ ((r : ℝ) + 1) * Real.pi := by
    have := (le_div_iff₀ hMpos).mp hb; push_cast at this; linarith
  have hshift : Real.sin (2 * (M : ℝ) * t) =
      (-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t - (r : ℝ) * Real.pi) := by
    have harg : 2 * (M : ℝ) * t = (2 * (M : ℝ) * t - (r : ℝ) * Real.pi) + (r : ℕ) * Real.pi := by
      ring
    conv_lhs => rw [harg]
    rw [Real.sin_add_nat_mul_pi]
  rw [hshift, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- Monotonicity of consecutive half-period integrals $I_r \ge I_{r+1}$ on $[0, \pi/2]$. -/
private lemma imhof_halfPeriod_antitone {M r : ℕ} (hM : 1 ≤ M) (hr : r + 2 ≤ M) :
    ∫ t in (((r + 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ)))..
        (((r + 2 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))),
      (-1 : ℝ) ^ (r + 1) * imhofCosSum M t ≤
    ∫ t in ((r : ℝ) * Real.pi / (2 * (M : ℝ)))..
        (((r + 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))),
      (-1 : ℝ) ^ r * imhofCosSum M t := by
  set a : ℝ := (r : ℝ) * Real.pi / (2 * (M : ℝ))
  set b : ℝ := ((r + 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
  set c : ℝ := ((r + 2 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
  set h : ℝ := Real.pi / (2 * (M : ℝ))
  have hab : a ≤ b := by
    dsimp only [a, b]; gcongr; exact_mod_cast Nat.le_succ r
  have hb_eq : b = a + h := by dsimp only [a, b, h]; push_cast; ring
  have hc_eq : c = b + h := by dsimp only [b, c, h]; push_cast; ring
  have hshift :
      ∫ t in b..c, (-1 : ℝ) ^ (r + 1) * imhofCosSum M t =
        ∫ t in a..b, (-1 : ℝ) ^ (r + 1) * imhofCosSum M (t + h) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t ↦ (-1 : ℝ) ^ (r + 1) * imhofCosSum M t) h (a := a) (b := b)
    rw [← hb_eq, ← hc_eq] at hcomp
    exact hcomp.symm
  rw [hshift]
  have hle_Ioo : ∀ t ∈ Set.Ioo a b,
      (-1 : ℝ) ^ (r + 1) * imhofCosSum M (t + h) ≤ (-1 : ℝ) ^ r * imhofCosSum M t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt (by dsimp only [a]; positivity) ht.1
    have hth_le : t + h ≤ Real.pi / 2 := by
      have hcle : c ≤ Real.pi / 2 := by
        dsimp only [c]
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hrM : ((r + 2 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hr
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.pi_pos]
      linarith [ht.2, hc_eq]
    have hsin1 : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos, hth_le, show 0 < h by positivity])
    have hsin2 : 0 < Real.sin (t + h) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [show 0 < h by positivity])
        (by linarith [Real.pi_pos])
    have hsin_le : Real.sin t ≤ Real.sin (t + h) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hth_le (by linarith [show 0 < h by positivity])
    have hmul_pos : 0 < 2 * Real.sin t * Real.sin (t + h) := by positivity
    have hL : 2 * Real.sin t * Real.sin (t + h) *
        ((-1 : ℝ) ^ (r + 1) * imhofCosSum M (t + h)) =
        Real.sin t * ((-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t)) := by
      have hstep := two_sin_mul_imhofCosSum M (t + h)
      have harg : 2 * (M : ℝ) * (t + h) = 2 * (M : ℝ) * t + Real.pi := by
        dsimp only [h]
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hM0]
      rw [harg, Real.sin_add_pi] at hstep
      calc 2 * Real.sin t * Real.sin (t + h) *
              ((-1 : ℝ) ^ (r + 1) * imhofCosSum M (t + h))
          = Real.sin t * (-1 : ℝ) ^ (r + 1) * (2 * Real.sin (t + h) * imhofCosSum M (t + h)) := by
              ring
        _ = Real.sin t * (-1 : ℝ) ^ (r + 1) * (-Real.sin (2 * (M : ℝ) * t)) := by rw [hstep]
        _ = Real.sin t * ((-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t)) := by
              rw [pow_succ]; ring
    have hR : 2 * Real.sin t * Real.sin (t + h) * ((-1 : ℝ) ^ r * imhofCosSum M t) =
        Real.sin (t + h) * ((-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t)) := by
      have hstep := two_sin_mul_imhofCosSum M t
      calc 2 * Real.sin t * Real.sin (t + h) * ((-1 : ℝ) ^ r * imhofCosSum M t)
          = Real.sin (t + h) * (-1 : ℝ) ^ r * (2 * Real.sin t * imhofCosSum M t) := by ring
        _ = Real.sin (t + h) * ((-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t)) := by
              rw [hstep]; ring
    have hnn : 0 ≤ (-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t) :=
      negOnePow_mul_sin_nonneg hM ht.1.le ht.2.le
    refine le_of_mul_le_mul_left ?_ hmul_pos
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hsin_le hnn
  have hle_Icc : ∀ t ∈ Set.Icc a b,
      (-1 : ℝ) ^ (r + 1) * imhofCosSum M (t + h) ≤ (-1 : ℝ) ^ r * imhofCosSum M t := by
    have hab_lt : a < b := by
      dsimp only [a, b]; gcongr; exact_mod_cast Nat.lt_succ_self r
    have hclosed : IsClosed {t : ℝ | (-1 : ℝ) ^ (r + 1) * imhofCosSum M (t + h) ≤
        (-1 : ℝ) ^ r * imhofCosSum M t} :=
      isClosed_le
        (continuous_const.mul
          ((continuous_imhofCosSum M).comp (continuous_id.add continuous_const)))
        (continuous_const.mul (continuous_imhofCosSum M))
    have hsub : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab_lt.ne]
    intro t ht
    exact hclosed.closure_subset_iff.mpr hle_Ioo (hsub ht)
  exact intervalIntegral.integral_mono_on hab
    ((continuous_const.mul ((continuous_imhofCosSum M).comp
      (continuous_id.add continuous_const))).intervalIntegrable a b)
    ((continuous_const.mul (continuous_imhofCosSum M)).intervalIntegrable a b)
    hle_Icc

/-- Nonnegativity of `imhofSineSum M` at every even half-period endpoint $2p \cdot \pi / (2M)$
with $2p \le M$. -/
private lemma imhofSineSum_even_halfPeriod_nonneg {M p : ℕ} (hM : 1 ≤ M) (hp : 2 * p ≤ M) :
    0 ≤ imhofSineSum M ((2 * p : ℕ) * Real.pi / (2 * (M : ℝ))) := by
  induction p with
  | zero => simp [imhofSineSum_zero]
  | succ p ih =>
    have hprev := ih (by omega)
    set t0 : ℝ := ((2 * p : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
    set t1 : ℝ := ((2 * p + 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
    set t2 : ℝ := ((2 * (p + 1) : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
    have hdiff : imhofSineSum M t2 - imhofSineSum M t0 =
        (∫ t in t0..t1, (-1 : ℝ) ^ (2 * p) * imhofCosSum M t) -
          (∫ t in t1..t2, (-1 : ℝ) ^ (2 * p + 1) * imhofCosSum M t) := by
      have h1 : imhofSineSum M t2 - imhofSineSum M t0 =
          (imhofSineSum M t1 - imhofSineSum M t0) + (imhofSineSum M t2 - imhofSineSum M t1) := by
        ring
      rw [h1, imhofSineSum_sub M t0 t1, imhofSineSum_sub M t1 t2]
      have heven : (-1 : ℝ) ^ (2 * p) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * p + 1) = -1 := by rw [pow_succ, heven]; norm_num
      simp only [heven, hodd, one_mul, neg_one_mul, intervalIntegral.integral_neg]
      ring
    have hmono := imhof_halfPeriod_antitone (M := M) (r := 2 * p) hM (by omega)
    have hcast2 : (2 * p + 2 : ℕ) = 2 * (p + 1) := by omega
    rw [hcast2] at hmono
    linarith

/-- Lower bound on a positive half-period segment $[a, b] \subseteq [0, \pi/2]$ where
$\sin(2Mt) \ge 0$: $2 \sin b \cdot (g_M(b) - g_M(a)) \ge (\cos(2Ma) - \cos(2Mb)) / (2M)$. -/
private lemma two_sin_mul_imhofSineSum_sub_ge {M : ℕ} (_hM : 1 ≤ M) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb_pi : b ≤ Real.pi / 2)
    (hsin_nn : ∀ t ∈ Set.Icc a b, 0 ≤ Real.sin (2 * (M : ℝ) * t)) :
    (Real.cos (2 * (M : ℝ) * a) - Real.cos (2 * (M : ℝ) * b)) / (2 * (M : ℝ)) ≤
      2 * Real.sin b * (imhofSineSum M b - imhofSineSum M a) := by
  rw [imhofSineSum_sub M a b, ← intervalIntegral.integral_const_mul]
  have hint_sin :
      ∫ t in a..b, Real.sin (2 * (M : ℝ) * t) =
        (Real.cos (2 * (M : ℝ) * a) - Real.cos (2 * (M : ℝ) * b)) / (2 * (M : ℝ)) := by
    have hM0 : 2 * (M : ℝ) ≠ 0 := by positivity
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x ↦ -Real.cos (2 * (M : ℝ) * x) / (2 * (M : ℝ)))
          (Real.sin (2 * (M : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x ↦ 2 * (M : ℝ) * x) (2 * (M : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (M : ℝ))
      have h2 := ((Real.hasDerivAt_cos _).comp t h1).neg.div_const (2 * (M : ℝ))
      have hderiv : -(-Real.sin (2 * (M : ℝ) * t) * (2 * (M : ℝ))) / (2 * (M : ℝ)) =
          Real.sin (2 * (M : ℝ) * t) := by
        field_simp [hM0]
      exact hderiv ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
    ring
  rw [← hint_sin]
  refine intervalIntegral.integral_mono_on hab
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
    ((continuous_const.mul (continuous_imhofCosSum M)).intervalIntegrable a b) ?_
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, Real.sin_zero]
    have hcos_nn : 0 ≤ imhofCosSum M 0 := by
      simp [imhofCosSum]
    exact mul_nonneg (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos]))) hcos_nn
  · have htpos : 0 < t := lt_of_le_of_ne (le_trans ha0 ht.1) (Ne.symm ht0)
    have hsin_t_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi htpos (by linarith [ht.2, hb_pi, Real.pi_pos])
    have hsin_le : Real.sin t ≤ Real.sin b :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb_pi ht.2
    have hphi_nn : 0 ≤ imhofCosSum M t := by
      have h1 := two_sin_mul_imhofCosSum M t
      have h2 := hsin_nn t ht
      nlinarith
    calc Real.sin (2 * (M : ℝ) * t)
        = 2 * Real.sin t * imhofCosSum M t := (two_sin_mul_imhofCosSum M t).symm
      _ ≤ 2 * Real.sin b * imhofCosSum M t := by nlinarith

/-- **Imhof's strict positivity theorem** (Imhof, 1963): every Clenshaw--Curtis quadrature
weight is strictly positive: $0 < w_j^{(n)}$ for all $n \in \mathbb{N}$ and
$j \in \mathrm{Fin}(n+1)$. -/
theorem ccWeight_pos (n : ℕ) (j : Fin (n + 1)) : 0 < ccWeight n j := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ccWeight_def]
  rcases eq_or_ne n 1 with rfl | hn1
  · fin_cases j <;> simp [ccWeight_def, chebyshevEndpointWeight_def]
  have hn2 : 2 ≤ n := by omega
  -- By weight symmetry w_{n-j} = w_j, reduce to j ≤ n / 2.
  suffices hhalf : ∀ i : Fin (n + 1), (i : ℕ) ≤ n / 2 → 0 < ccWeight n i by
    by_cases hj : (j : ℕ) ≤ n / 2
    · exact hhalf j hj
    · rw [← ccWeight_rev]
      have hjlt : (j : ℕ) < n + 1 := j.isLt
      have hrev_val : (j.rev : ℕ) = n + 1 - ((j : ℕ) + 1) := Fin.val_rev j
      have hdiv_mod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have hmod_le : n % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by omega))
      have hrev_le : (j.rev : ℕ) ≤ n / 2 := by omega
      exact hhalf j.rev hrev_le
  intro i hi
  set M : ℕ := n / 2
  have hM : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [ccWeight_def, hn0, ↓reduceIte]
  refine mul_pos (by have := chebyshevEndpointWeight_pos n i; positivity) ?_
  set θ : ℝ := (i : ℝ) * Real.pi / (n : ℝ)
  -- Split into even n = 2M and odd n = 2M + 1.
  by_cases heven : Even n
  · have hn_eq : n = 2 * M := by
      obtain ⟨k, rfl⟩ := heven
      omega
    -- Express the sum via imhof_partial_sum_identity.
    have hsum_eq :
        ∑ m ∈ Finset.range (M + 1),
            chebyshevEndpointWeight n ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
              (2 / (1 - 4 * (m : ℝ) ^ 2)) *
              Real.cos (2 * (m : ℝ) * (i : ℝ) * Real.pi / (n : ℝ)) =
          2 * Real.sin θ * imhofSineSum M θ +
            Real.cos (2 * (M : ℝ) * θ) * (2 * (M : ℝ) / (4 * (M : ℝ) ^ 2 - 1)) := by
      have harg : ∀ m : ℕ, 2 * (m : ℝ) * (i : ℝ) * Real.pi / (n : ℝ) = 2 * (m : ℝ) * θ := by
        intro m; dsimp only [θ]; ring
      simp_rw [harg]
      have hrange : Finset.range (M + 1) = insert 0 (insert M (Finset.Ioo 0 M)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h0_nin : (0 : ℕ) ∉ insert M (Finset.Ioo 0 M) := by
        simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
      have hM_nin : M ∉ Finset.Ioo 0 M := by simp
      rw [hrange, Finset.sum_insert h0_nin, Finset.sum_insert hM_nin]
      have hterm0 :
          chebyshevEndpointWeight n ⟨min (2 * 0) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (2 / (1 - 4 * ((0 : ℕ) : ℝ) ^ 2)) * Real.cos (2 * ((0 : ℕ) : ℝ) * θ) = 1 := by
        simp [chebyshevEndpointWeight_def]
      have htermM :
          chebyshevEndpointWeight n ⟨min (2 * M) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (2 / (1 - 4 * (M : ℝ) ^ 2)) * Real.cos (2 * (M : ℝ) * θ) =
            (1 / (1 - 4 * (M : ℝ) ^ 2)) * Real.cos (2 * (M : ℝ) * θ) := by
        have hminM : min (2 * M) n = n := by omega
        have hew : chebyshevEndpointWeight n
            ⟨min (2 * M) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = 1 / 2 := by
          simp [chebyshevEndpointWeight_def, hminM]
        rw [hew]; ring
      have hmid :
          ∑ m ∈ Finset.Ioo 0 M,
              chebyshevEndpointWeight n
                ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
                (2 / (1 - 4 * (m : ℝ) ^ 2)) *
                Real.cos (2 * (m : ℝ) * θ) =
            ∑ m ∈ Finset.Icc 1 M, (2 / (1 - 4 * (m : ℝ) ^ 2)) * Real.cos (2 * (m : ℝ) * θ) -
              (2 / (1 - 4 * (M : ℝ) ^ 2)) * Real.cos (2 * (M : ℝ) * θ) := by
        have hIcc : Finset.Icc 1 M = insert M (Finset.Ioo 0 M) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
        rw [hIcc, Finset.sum_insert hM_nin, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [Finset.mem_Ioo] at hm
        have hminm : min (2 * m) n = 2 * m := by omega
        have hm0 : m ≠ 0 := by omega
        have h2mn : 2 * m ≠ n := by omega
        have hew : chebyshevEndpointWeight n
            ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = 1 := by
          simp [chebyshevEndpointWeight_def, hminm, hm0, h2mn]
        rw [hew, one_mul]
      rw [hterm0, htermM, hmid]
      have hid := imhof_partial_sum_identity M θ
      have h1 : 1 - 4 * (M : ℝ) ^ 2 ≠ 0 := by nlinarith
      have h2 : 4 * (M : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have h3 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
      have halg : 1 / (2 * (M : ℝ) + 1) - 1 / (1 - 4 * (M : ℝ) ^ 2) =
          2 * (M : ℝ) / (4 * (M : ℝ) ^ 2 - 1) := by
        rw [div_sub_div _ _ h3 h1, div_eq_div_iff (mul_ne_zero h3 h1) h2]
        ring
      linear_combination hid + Real.cos (2 * (M : ℝ) * θ) * halg
    rw [hsum_eq]
    have hθ_eq : θ = (i : ℝ) * Real.pi / (2 * (M : ℝ)) := by
      dsimp only [θ]
      have hn_cast : (n : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hn_eq
      rw [hn_cast]
    have hcos_val : Real.cos (2 * (M : ℝ) * θ) = (-1 : ℝ) ^ (i : ℕ) := by
      rw [hθ_eq]
      have hM0 : 2 * (M : ℝ) ≠ 0 := by positivity
      have harg : 2 * (M : ℝ) * ((i : ℝ) * Real.pi / (2 * (M : ℝ))) = (i : ℕ) * Real.pi := by
        field_simp [hM0]
      rw [harg, Real.cos_nat_mul_pi]
    rw [hcos_val]
    have h4M : (0 : ℝ) < 4 * (M : ℝ) ^ 2 - 1 := by nlinarith
    by_cases hi_even : Even (i : ℕ)
    · obtain ⟨p, hp⟩ := hi_even
      have h2p : (i : ℕ) = 2 * p := by omega
      have hsign : (-1 : ℝ) ^ (i : ℕ) = 1 := by rw [h2p, pow_mul]; norm_num
      have hsin_nn : 0 ≤ Real.sin θ := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · dsimp only [θ]; positivity
        · dsimp only [θ]
          have : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
      have hg_nn : 0 ≤ imhofSineSum M θ := by
        rw [hθ_eq, h2p]
        exact imhofSineSum_even_halfPeriod_nonneg hM (by omega)
      rw [hsign, one_mul]
      have hterm2 : 0 < 2 * (M : ℝ) / (4 * (M : ℝ) ^ 2 - 1) := div_pos (by positivity) h4M
      nlinarith
    · obtain ⟨p, hp⟩ := Nat.not_even_iff_odd.mp hi_even
      have hsign : (-1 : ℝ) ^ (i : ℕ) = -1 := by rw [hp, pow_succ, pow_mul]; norm_num
      set t0 : ℝ := ((2 * p : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
      have ht0_le : t0 ≤ θ := by
        rw [hθ_eq]; dsimp only [t0]; gcongr; exact_mod_cast (by omega : 2 * p ≤ (i : ℕ))
      have hθ_le_pi2 : θ ≤ Real.pi / 2 := by
        rw [hθ_eq]
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have : ((i : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hi
        nlinarith [Real.pi_pos]
      have hg0_nn : 0 ≤ imhofSineSum M t0 := imhofSineSum_even_halfPeriod_nonneg hM (by omega)
      have hsin_pos : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp only [θ]; positivity)
          (by linarith [hθ_le_pi2, Real.pi_pos])
      have hseg : (Real.cos (2 * (M : ℝ) * t0) - Real.cos (2 * (M : ℝ) * θ)) / (2 * (M : ℝ)) ≤
          2 * Real.sin θ * (imhofSineSum M θ - imhofSineSum M t0) := by
        refine two_sin_mul_imhofSineSum_sub_ge hM (by dsimp only [t0]; positivity) ht0_le
          hθ_le_pi2 fun t ht ↦ ?_
        have h1 := negOnePow_mul_sin_nonneg (r := 2 * p) hM ht.1 (by
          refine ht.2.trans_eq ?_
          rw [hθ_eq, hp])
        have hev : (-1 : ℝ) ^ (2 * p) = 1 := by rw [pow_mul]; norm_num
        rw [hev, one_mul] at h1
        exact h1
      have hcos0 : Real.cos (2 * (M : ℝ) * t0) = 1 := by
        dsimp only [t0]
        have hM0 : 2 * (M : ℝ) ≠ 0 := by positivity
        have harg : 2 * (M : ℝ) * (((2 * p : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))) =
            (p : ℕ) * (2 * Real.pi) := by
          push_cast; field_simp [hM0]
        rw [harg, Real.cos_nat_mul_two_pi]
      rw [hcos0, hcos_val, hsign] at hseg
      have hlow : (1 : ℝ) / (M : ℝ) ≤ 2 * Real.sin θ * imhofSineSum M θ := by
        have hmul_nn : 0 ≤ 2 * Real.sin θ * imhofSineSum M t0 := by positivity
        have hsimp : ((1 : ℝ) - -1) / (2 * (M : ℝ)) = 1 / (M : ℝ) := by
          field_simp [hMpos.ne']; ring
        linarith
      rw [hsign]
      have hgap : 2 * (M : ℝ) / (4 * (M : ℝ) ^ 2 - 1) < 1 / (M : ℝ) := by
        rw [div_lt_div_iff₀ h4M hMpos]
        nlinarith
      linarith
  · -- Odd case: n = 2M + 1.
    have hn_eq : n = 2 * M + 1 := by
      have hmod : n % 2 = 1 := Nat.not_even_iff.mp heven
      have hdiv_mod : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      omega
    have hsum_eq :
        ∑ m ∈ Finset.range (M + 1),
            chebyshevEndpointWeight n ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
              (2 / (1 - 4 * (m : ℝ) ^ 2)) *
              Real.cos (2 * (m : ℝ) * (i : ℝ) * Real.pi / (n : ℝ)) =
          2 * Real.sin θ * imhofSineSum M θ +
            Real.cos (2 * (M : ℝ) * θ) / (2 * (M : ℝ) + 1) := by
      have harg : ∀ m : ℕ, 2 * (m : ℝ) * (i : ℝ) * Real.pi / (n : ℝ) = 2 * (m : ℝ) * θ := by
        intro m; dsimp only [θ]; ring
      simp_rw [harg]
      rw [← imhof_partial_sum_identity M θ]
      have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0_nin : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
      rw [hrange, Finset.sum_insert h0_nin]
      have hterm0 :
          chebyshevEndpointWeight n ⟨min (2 * 0) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (2 / (1 - 4 * ((0 : ℕ) : ℝ) ^ 2)) * Real.cos (2 * ((0 : ℕ) : ℝ) * θ) = 1 := by
        simp [chebyshevEndpointWeight_def]
      rw [hterm0]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Icc] at hm
      have hminm : min (2 * m) n = 2 * m := by omega
      have hm0 : m ≠ 0 := by omega
      have h2mn : 2 * m ≠ n := by omega
      have hew : chebyshevEndpointWeight n
          ⟨min (2 * m) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = 1 := by
        simp [chebyshevEndpointWeight_def, hminm, hm0, h2mn]
      rw [hew, one_mul]
    rw [hsum_eq]
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      dsimp only [θ]
      rw [div_lt_div_iff₀ hn_pos two_pos]
      have : ((i : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hi
      have hn_cast : (n : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hn_eq
      nlinarith [Real.pi_pos]
    have hcos_θ_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show 0 ≤ θ by dsimp only [θ]; positivity],
        hθ_lt_pi2⟩
    have hcos_val : Real.cos (2 * (M : ℝ) * θ) = (-1 : ℝ) ^ (i : ℕ) * Real.cos θ := by
      have harg : 2 * (M : ℝ) * θ = (i : ℕ) * Real.pi - θ := by
        dsimp only [θ]
        have hn_cast : (n : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hn_eq
        field_simp [hn_pos.ne']
        nlinarith
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
    rw [hcos_val]
    by_cases hi_even : Even (i : ℕ)
    · obtain ⟨p, hp⟩ := hi_even
      have h2p : (i : ℕ) = 2 * p := by omega
      have hsign : (-1 : ℝ) ^ (i : ℕ) = 1 := by rw [h2p, pow_mul]; norm_num
      rw [hsign, one_mul]
      rcases eq_or_ne p 0 with rfl | hp0
      · have hθ0 : θ = 0 := by dsimp only [θ]; rw [h2p]; simp
        rw [hθ0, Real.sin_zero, Real.cos_zero]
        norm_num
        positivity
      · -- 2p >= 2, and t1 = (2p-1)π/(2M) < θ < t2 = (2p)π/(2M).
        set t2 : ℝ := ((2 * p : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
        set t1 : ℝ := ((2 * p - 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
        have ht1_lt : t1 ≤ θ := by
          dsimp only [t1, θ]
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          have hn_cast : (n : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hn_eq
          have h2p_cast : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
            have : 1 ≤ 2 * p := by omega
            rw [Nat.cast_sub this]; push_cast; ring
          have hpM : (2 * (p : ℝ)) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * p ≤ M)
          rw [h2p, h2p_cast, hn_cast]
          push_cast
          nlinarith [Real.pi_pos]
        have hθ_lt : θ ≤ t2 := by
          dsimp only [t2, θ]
          rw [div_le_div_iff₀ hn_pos (by positivity)]
          have hn_cast : (n : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hn_eq
          rw [h2p, hn_cast]; push_cast; nlinarith [Real.pi_pos]
        have htail_nonpos : imhofSineSum M t2 - imhofSineSum M θ ≤ 0 := by
          rw [imhofSineSum_sub M θ t2]
          have hint_le : ∫ t in θ..t2, imhofCosSum M t ≤ ∫ _t in θ..t2, (0 : ℝ) := by
            refine intervalIntegral.integral_mono_on hθ_lt
              ((continuous_imhofCosSum M).intervalIntegrable θ t2)
              (continuous_const.intervalIntegrable θ t2) fun t ht ↦ ?_
            have h1 := negOnePow_mul_sin_nonneg (r := 2 * p - 1) hM (ht1_lt.trans ht.1) (by
              refine ht.2.trans_eq ?_
              dsimp only [t2]
              congr 2
              have h2p1 : 2 * p = 2 * p - 1 + 1 := by omega
              exact_mod_cast h2p1)
            have hodd : (-1 : ℝ) ^ (2 * p - 1) = -1 := by
              have hsub : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
              rw [hsub, pow_succ, pow_mul]; norm_num
            rw [hodd, neg_one_mul] at h1
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
            have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp only [θ]; rw [h2p]; positivity) ht.1
            have ht_le : t ≤ Real.pi / 2 := by
              refine ht.2.trans ?_
              dsimp only [t2]
              rw [div_le_div_iff₀ (by positivity) two_pos]
              have : ((2 * p : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
              nlinarith [Real.pi_pos]
            have hsin_t : 0 < Real.sin t :=
              Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
            have hrel := two_sin_mul_imhofCosSum M t
            nlinarith
          simpa using hint_le
        have hg2_nn : 0 ≤ imhofSineSum M t2 := imhofSineSum_even_halfPeriod_nonneg hM (by omega)
        have hg_nn : 0 ≤ imhofSineSum M θ := by linarith
        have hsin_nn : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp only [θ]; positivity)
            (by linarith [hθ_lt_pi2, Real.pi_pos])
        have hterm2 : 0 < Real.cos θ / (2 * (M : ℝ) + 1) := div_pos hcos_θ_pos (by positivity)
        nlinarith
    · obtain ⟨p, hp⟩ := Nat.not_even_iff_odd.mp hi_even
      have hsign : (-1 : ℝ) ^ (i : ℕ) = -1 := by rw [hp, pow_succ, pow_mul]; norm_num
      set t0 : ℝ := ((2 * p : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
      set t1 : ℝ := ((2 * p + 1 : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))
      have ht0_le : t0 ≤ θ := by
        dsimp only [t0, θ]
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have hn_cast : (n : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hn_eq
        have hpM : (2 * (p : ℝ)) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * p ≤ M)
        rw [hp, hn_cast]; push_cast; nlinarith [Real.pi_pos]
      have hθ_le_t1 : θ ≤ t1 := by
        dsimp only [t1, θ]
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        have hn_cast : (n : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hn_eq
        rw [hp, hn_cast]; push_cast; nlinarith [Real.pi_pos]
      have hg0_nn : 0 ≤ imhofSineSum M t0 := imhofSineSum_even_halfPeriod_nonneg hM (by omega)
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp only [θ]; positivity)
          (by linarith [hθ_lt_pi2, Real.pi_pos])
      have hseg : (Real.cos (2 * (M : ℝ) * t0) - Real.cos (2 * (M : ℝ) * θ)) / (2 * (M : ℝ)) ≤
          2 * Real.sin θ * (imhofSineSum M θ - imhofSineSum M t0) := by
        refine two_sin_mul_imhofSineSum_sub_ge hM (by dsimp only [t0]; positivity) ht0_le
          hθ_lt_pi2.le fun t ht ↦ ?_
        have h1 := negOnePow_mul_sin_nonneg (r := 2 * p) hM ht.1 (ht.2.trans hθ_le_t1)
        have hev : (-1 : ℝ) ^ (2 * p) = 1 := by rw [pow_mul]; norm_num
        rw [hev, one_mul] at h1
        exact h1
      have hcos0 : Real.cos (2 * (M : ℝ) * t0) = 1 := by
        dsimp only [t0]
        have hM0 : 2 * (M : ℝ) ≠ 0 := by positivity
        have harg : 2 * (M : ℝ) * (((2 * p : ℕ) : ℝ) * Real.pi / (2 * (M : ℝ))) =
            (p : ℕ) * (2 * Real.pi) := by
          push_cast; field_simp [hM0]
        rw [harg, Real.cos_nat_mul_two_pi]
      rw [hcos0, hcos_val, hsign, neg_one_mul] at hseg
      have hlow : (1 + Real.cos θ) / (2 * (M : ℝ)) ≤ 2 * Real.sin θ * imhofSineSum M θ := by
        have hmul_nn : 0 ≤ 2 * Real.sin θ * imhofSineSum M t0 := by positivity
        have hsub : 1 - -Real.cos θ = 1 + Real.cos θ := by ring
        rw [hsub] at hseg
        linarith
      rw [hsign, neg_one_mul]
      have hgap : Real.cos θ / (2 * (M : ℝ) + 1) < (1 + Real.cos θ) / (2 * (M : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hneg_div : -Real.cos θ / (2 * (M : ℝ) + 1) = -(Real.cos θ / (2 * (M : ℝ) + 1)) := by ring
      rw [hneg_div]
      linarith

/-- P\'olya stability of Clenshaw--Curtis quadrature: $\sum_{j=0}^n |w_j^{(n)}| = 2$. -/
theorem sum_abs_ccWeight (n : ℕ) : ∑ j : Fin (n + 1), |ccWeight n j| = 2 := by
  have heq : ∑ j : Fin (n + 1), |ccWeight n j| = ∑ j : Fin (n + 1), ccWeight n j :=
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (ccWeight_pos n j)
  rw [heq, sum_ccWeight]

/-- **P\'olya convergence theorem for Clenshaw--Curtis quadrature**: for every function $f$
continuous on $[-1, 1]$, $Q_n^{\mathrm{CC}}(f) \to \int_{-1}^1 f(x)\,dx$ as $n \to \infty$. -/
theorem tendsto_ccQuad_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    Filter.Tendsto (fun n ↦ ccQuad n f) Filter.atTop
      (nhds (∫ x in (-1 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let fC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 fC (ε / 4) (by linarith)
  refine ⟨p.natDegree, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hp_bound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - p.eval x| < ε / 4 := by
    intro x hx
    have hpt := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - fC)
      ⟨x, hx⟩
    rw [Real.norm_eq_abs, sub_apply, abs_sub_comm] at hpt
    exact lt_of_le_of_lt hpt hp
  have hexact := ccQuad_exact_of_natDegree_le n hn
  have hquad_diff : |ccQuad n f - ccQuad n (fun x ↦ p.eval x)| ≤ ε / 2 := by
    rw [← ccQuad_sub, ccQuad_def]
    calc |∑ j : Fin (n + 1), ccWeight n j * (f (chebyshevNodeSecond n j) -
            p.eval (chebyshevNodeSecond n j))|
        ≤ ∑ j : Fin (n + 1), |ccWeight n j * (f (chebyshevNodeSecond n j) -
            p.eval (chebyshevNodeSecond n j))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (n + 1), |ccWeight n j| * |f (chebyshevNodeSecond n j) -
            p.eval (chebyshevNodeSecond n j)| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin (n + 1), |ccWeight n j| * (ε / 4) := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hp_bound _ (chebyshevNodeSecond_mem_Icc n j)).le
                (abs_nonneg _)
      _ = (∑ j : Fin (n + 1), |ccWeight n j|) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ = ε / 2 := by rw [sum_abs_ccWeight]; ring
  have hint_diff : |(∫ x in (-1 : ℝ)..1, p.eval x) - ∫ x in (-1 : ℝ)..1, f x| ≤ ε / 2 := by
    have hf_int : IntervalIntegrable f MeasureTheory.volume (-1) 1 :=
      hf.intervalIntegrable_of_Icc (by norm_num)
    have hp_int : IntervalIntegrable (fun x ↦ p.eval x) MeasureTheory.volume (-1) 1 :=
      p.continuous.intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_sub hp_int hf_int]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := ε / 4) (f := fun x ↦ p.eval x - f x) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp_bound x ⟨hx.1.le, hx.2⟩).le
    rw [Real.norm_eq_abs] at hnorm
    linarith [hnorm, show |(1 : ℝ) - (-1)| = 2 by norm_num]
  have htri : |ccQuad n f - ∫ x in (-1 : ℝ)..1, f x| ≤
      |ccQuad n f - ccQuad n (fun x ↦ p.eval x)| +
        |(∫ x in (-1 : ℝ)..1, p.eval x) - ∫ x in (-1 : ℝ)..1, f x| := by
    rw [hexact]
    simpa [sub_add_sub_cancel] using
      abs_add_le (ccQuad n f - ∫ x in (-1 : ℝ)..1, p.eval x)
        ((∫ x in (-1 : ℝ)..1, p.eval x) - ∫ x in (-1 : ℝ)..1, f x)
  have hstrict : |ccQuad n f - ccQuad n (fun x ↦ p.eval x)| < ε / 2 := by
    rw [← ccQuad_sub, ccQuad_def]
    calc |∑ j : Fin (n + 1), ccWeight n j * (f (chebyshevNodeSecond n j) -
            p.eval (chebyshevNodeSecond n j))|
        ≤ ∑ j : Fin (n + 1), |ccWeight n j| * |f (chebyshevNodeSecond n j) -
            p.eval (chebyshevNodeSecond n j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ < ∑ j : Fin (n + 1), |ccWeight n j| * (ε / 4) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
          exact mul_lt_mul_of_pos_left (hp_bound _ (chebyshevNodeSecond_mem_Icc n j))
            (abs_pos.mpr (ccWeight_pos n j).ne')
      _ = ε / 2 := by rw [← Finset.sum_mul, sum_abs_ccWeight]; ring
  linarith

end ImhofPositivity

/-! ### Chebyshev-tail aliasing error bound and convergence rates -/

section ErrorBounds

/-- **Chebyshev-tail aliasing error bound for Clenshaw--Curtis quadrature**: if $f$ is continuous
on $[-1, 1]$ with absolutely summable Chebyshev coefficients, then for every $n \ge 1$,
\[
  \left|\int_{-1}^1 f(x)\,dx - Q_n^{\mathrm{CC}}(f)\right|
  \le 4 \sum_{k=0}^\infty |a_{k + n + 1}(f)|.
\] -/
theorem ccQuad_error_le_chebyshevTail {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun k : ℕ ↦ |chebyshevCoeff f k|))
    {n : ℕ} (hn : 1 ≤ n) :
    |(∫ x in (-1 : ℝ)..1, f x) - ccQuad n f| ≤
      4 * ∑' k : ℕ, |chebyshevCoeff f (k + (n + 1))| := by
  have hsum_cos : Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f k|) := by
    have hshift : Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f (k + 1)|) := by
      refine ((summable_nat_add_iff 1).mpr hsum).congr fun k ↦ ?_
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp [chebyshevCoeff_def, Polynomial.Chebyshev.chebyshevCosCoeff_def]
    exact (summable_nat_add_iff 1).mp hshift
  let fC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hsup := Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le_tsum_chebyshevCosCoeff
    hf hsum_cos hn
  have hnodes : chebyshevNodeSecond n = Polynomial.Chebyshev.clenshawCurtisNode n := by
    funext j
    rw [chebyshevNodeSecond_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  have hcc_eq : ccQuad n f = Polynomial.Chebyshev.clenshawCurtisQuadrature n fC := by
    rw [ccQuad_eq_integral_lagrangeInterpolate,
      Polynomial.Chebyshev.clenshawCurtisQuadrature_def,
      Polynomial.Chebyshev.clenshawCurtisProjector_def, Lagrange.nodalProjector_def]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx]
    simp only [fC, ContinuousMap.coe_mk, hnodes]
  rw [hcc_eq, Polynomial.Chebyshev.clenshawCurtisQuadrature_def]
  have hf_int : IntervalIntegrable f MeasureTheory.volume (-1) 1 :=
    hf.intervalIntegrable_of_Icc (by norm_num)
  have hproj_int : IntervalIntegrable
      (fun x ↦ Polynomial.Chebyshev.clenshawCurtisProjector n fC
        (Set.projIcc (-1) 1 (by norm_num) x)) MeasureTheory.volume (-1) 1 :=
    ((Polynomial.Chebyshev.clenshawCurtisProjector n fC).continuous.comp
      continuous_projIcc).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hf_int hproj_int]
  have hbound :
      |∫ x in (-1 : ℝ)..1,
          (f x - Polynomial.Chebyshev.clenshawCurtisProjector n fC
            (Set.projIcc (-1) 1 (by norm_num) x))| ≤
        2 * ‖fC - Polynomial.Chebyshev.clenshawCurtisProjector n fC‖ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := ‖fC - Polynomial.Chebyshev.clenshawCurtisProjector n fC‖)
      (f := fun x ↦ f x - Polynomial.Chebyshev.clenshawCurtisProjector n fC
        (Set.projIcc (-1) 1 (by norm_num) x)) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        have hprojx : Set.projIcc (-1) 1 (by norm_num) x = ⟨x, hxIcc⟩ :=
          Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hxIcc
        rw [hprojx]
        exact ContinuousMap.norm_coe_le_norm
          (fC - Polynomial.Chebyshev.clenshawCurtisProjector n fC) ⟨x, hxIcc⟩
    rw [Real.norm_eq_abs] at hnorm
    have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [h2] at hnorm
    linarith
  have htsum_eq :
      ∑' k : ℕ, |Polynomial.Chebyshev.chebyshevCosCoeff f (k + (n + 1))| =
        ∑' k : ℕ, |chebyshevCoeff f (k + (n + 1))| := by
    congr 1; funext k
    simp [chebyshevCoeff_def, Polynomial.Chebyshev.chebyshevCosCoeff_def]
  rw [htsum_eq] at hsup
  linarith [hbound, mul_le_mul_of_nonneg_left hsup two_pos.le]

/-- **Algebraic convergence rate of Clenshaw--Curtis quadrature**: for every $\nu \ge 1$, there
exists $C > 0$ such that for every $f \in C^{\nu-1}([-1, 1])$ whose $\nu$-th derivative exists
on $[-1, 1]$ with total variation at most $V$, and every $n > \nu$,
$\left|\int_{-1}^1 f(x)\,dx - Q_n^{\mathrm{CC}}(f)\right| \le C V / n^\nu$. -/
theorem ccQuad_error_algebraic {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (V : ℝ), 0 ≤ V →
      (hf : ContDiffOn ℝ (ν - 1) f (Set.Icc (-1) 1)) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (iteratedDerivWithin (ν - 1) f (Set.Icc (-1) 1))
          (iteratedDerivWithin ν f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x) →
      eVariationOn (iteratedDerivWithin ν f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) ≤
        ENNReal.ofReal V →
      ∀ n : ℕ, ν < n →
        |(∫ x in (-1 : ℝ)..1, f x) - ccQuad n f| ≤ C * V / (n : ℝ) ^ ν := by
  obtain ⟨C, hCpos, hrate⟩ := chebyshevInterp_algebraic_rate hν
  refine ⟨2 * C, by positivity, fun f V hV hf hderiv hvar n hνn ↦ ?_⟩
  let fC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hinterp := hrate f V hV hf hderiv hvar n hνn
  rw [ccQuad_eq_integral_lagrangeInterpolate]
  have hf_int : IntervalIntegrable f MeasureTheory.volume (-1) 1 :=
    hf.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hp_int : IntervalIntegrable (fun x ↦
      (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
        (fun j ↦ f (chebyshevNodeSecond n j))).eval x) MeasureTheory.volume (-1) 1 :=
    (Lagrange.interpolate _ _ _).continuous.intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hf_int hp_int]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := ‖fC - lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n) fC‖)
    (f := fun x ↦ f x - (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
      (fun j ↦ f (chebyshevNodeSecond n j))).eval x) fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hpt := ContinuousMap.norm_coe_le_norm
        (fC - lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n) fC)
        ⟨x, hx.1.le, hx.2⟩
      simpa [fC, lagrangeInterpC_apply, Polynomial.toContinuousMapOn_apply] using hpt
  rw [Real.norm_eq_abs] at hnorm
  have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [h2] at hnorm
  calc |∫ x in (-1 : ℝ)..1,
          (f x - (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
            (fun j ↦ f (chebyshevNodeSecond n j))).eval x)|
      ≤ ‖fC - lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n) fC‖ * 2 :=
        hnorm
    _ ≤ (C * V / (n : ℝ) ^ ν) * 2 := mul_le_mul_of_nonneg_right hinterp two_pos.le
    _ = 2 * C * V / (n : ℝ) ^ ν := by ring

/-- **Geometric convergence rate of Clenshaw--Curtis quadrature**: if $f$ is continuous on
$[-1, 1]$ and $|a_k(f)| \le M \rho^{-k}$ for all $k \ge 1$ ($M \ge 0$, $\rho > 1$), then for
every $n \ge 1$,
\[
  \left|\int_{-1}^1 f(x)\,dx - Q_n^{\mathrm{CC}}(f)\right|
  \le \frac{4 M}{\rho - 1} \rho^{-n}.
\] -/
theorem ccQuad_error_geometric {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 1 < ρ)
    (hdecay : ∀ k : ℕ, 1 ≤ k → |chebyshevCoeff f k| ≤ M * ρ ^ (-(k : ℤ)))
    {n : ℕ} (hn : 1 ≤ n) :
    |(∫ x in (-1 : ℝ)..1, f x) - ccQuad n f| ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  let fC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hinterp := chebyshevInterp_geometric_rate hf hM hρ hdecay hn
  rw [ccQuad_eq_integral_lagrangeInterpolate]
  have hf_int : IntervalIntegrable f MeasureTheory.volume (-1) 1 :=
    hf.intervalIntegrable_of_Icc (by norm_num)
  have hp_int : IntervalIntegrable (fun x ↦
      (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
        (fun j ↦ f (chebyshevNodeSecond n j))).eval x) MeasureTheory.volume (-1) 1 :=
    (Lagrange.interpolate _ _ _).continuous.intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hf_int hp_int]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := ‖fC - lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n) fC‖)
    (f := fun x ↦ f x - (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
      (fun j ↦ f (chebyshevNodeSecond n j))).eval x) fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hpt := ContinuousMap.norm_coe_le_norm
        (fC - lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n) fC)
        ⟨x, hx.1.le, hx.2⟩
      simpa [fC, lagrangeInterpC_apply, Polynomial.toContinuousMapOn_apply] using hpt
  rw [Real.norm_eq_abs] at hnorm
  have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [h2] at hnorm
  calc |∫ x in (-1 : ℝ)..1,
          (f x - (Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
            (fun j ↦ f (chebyshevNodeSecond n j))).eval x)|
      ≤ ‖fC - lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n) fC‖ * 2 :=
        hnorm
    _ ≤ (2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)) * 2 := mul_le_mul_of_nonneg_right hinterp two_pos.le
    _ = 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by ring

end ErrorBounds

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

/-- Concrete witness ($n = 2$, Simpson's rule): the 3-point Clenshaw--Curtis weights on
$\{1, 0, -1\}$ are $(1/3, 4/3, 1/3)$ and integrate $x^2$ exactly to $2/3$. -/
theorem ccWeight_two_simpson_witness :
    ccWeight 2 0 = (1 / 3 : ℝ) ∧
      ccWeight 2 1 = (4 / 3 : ℝ) ∧
      ccWeight 2 2 = (1 / 3 : ℝ) ∧
      ccQuad 2 (fun x ↦ x ^ 2) = (2 / 3 : ℝ) := by
  have hw0 : ccWeight 2 0 = (1 / 3 : ℝ) := by
    simp [ccWeight_def, chebyshevEndpointWeight_def, Finset.sum_range_succ]
    norm_num
  have hw1 : ccWeight 2 1 = (4 / 3 : ℝ) := by
    simp [ccWeight_def, chebyshevEndpointWeight_def, Finset.sum_range_succ]
    norm_num
  have hw2 : ccWeight 2 2 = (1 / 3 : ℝ) := by
    have hrev : (2 : Fin 3) = (0 : Fin 3).rev := by decide
    rw [hrev, ccWeight_rev 2 0]
    exact hw0
  refine ⟨hw0, hw1, hw2, ?_⟩
  rw [ccQuad_def, Fin.sum_univ_three]
  have hx0 : chebyshevNodeSecond 2 0 = 1 := chebyshevNodeSecond_zero 2
  have hx1 : chebyshevNodeSecond 2 1 = 0 := by
    rw [chebyshevNodeSecond_def]
    have harg : ((1 : Fin 3) : ℝ) * Real.pi / (2 : ℕ) = Real.pi / 2 := by norm_num
    rw [harg, Real.cos_pi_div_two]
  have hx2 : chebyshevNodeSecond 2 2 = -1 := chebyshevNodeSecond_last (n := 2) (by omega)
  rw [hx0, hx1, hx2, hw0, hw1, hw2]
  norm_num

end Witnesses

end NumericalAnalysis.ClenshawCurtis

end
