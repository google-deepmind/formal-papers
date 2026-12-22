module

public import PaperLib.NumericalAnalysis.Interpolation.BarycentricChebyshev.BarycentricFormulaWeights
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Polynomial

import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.FoxParker
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue
import PaperLib.NumericalAnalysis.Approximation.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Lebesgue Constants, Discrete Cosine Aliasing, and Chebyshev Decay Rates

This module builds the approximation-theoretic core of Chebyshev polynomial interpolation on
$[-1, 1]$ on top of `BarycentricFormulaWeights`:
1. The Lebesgue function $\lambda_n(x) = \sum_{j=0}^n |\ell_j(x)|$, Lebesgue constant
   $\Lambda_n = \sup_{x \in [-1, 1]} \lambda_n(x)$, and Lebesgue's near-best-approximation lemma
   $\|f - p_n\|_\infty \le (1 + \Lambda_n) \inf_{\deg q \le n} \|f - q\|_\infty$.
2. Rivlin's sharp logarithmic Lebesgue constant bound
   $\Lambda_n \le \frac{2}{\pi} \log(n + 1) + 1$ for Chebyshev first-kind nodes (together with
   the matching lower bound $\frac{2}{\pi} \log(n + 1) \le \Lambda_n$).
3. Discrete cosine orthogonality on the Chebyshev--Lobatto grid $x_j = \cos(j\pi / n)$ and the
   exact Chebyshev-series aliasing formula for discrete Chebyshev coefficients
   $a_k^{(n)} = a_k + \sum_{m \ge 1} (a_{k + 2mn} + a_{2mn - k})$ (for $1 \le k < n$, with
   corresponding endpoint formulas for $k = 0$ and $k = n$).
4. Chebyshev coefficient decay $O(k^{-\nu-1})$ for functions whose $\nu$-th derivative has
   bounded variation, Trefethen's algebraic convergence rate $O(n^{-\nu})$ for Chebyshev--Lobatto
   interpolation, and geometric convergence $O(\rho^{-n})$ for exponentially decaying Chebyshev
   coefficients.

## Main declarations

- `NumericalAnalysis.BarycentricChebyshev.lebesgueFunction` and
  `NumericalAnalysis.BarycentricChebyshev.lebesgueConstant`: Lebesgue function and constant on
  $[-1, 1]$.
- `NumericalAnalysis.BarycentricChebyshev.interp_supError_le_one_add_lebesgue_mul_bestApprox`:
  Lebesgue's near-best-approximation lemma.
- `NumericalAnalysis.BarycentricChebyshev.lebesgueConstant_chebyshev_log_bound`: sharp
  logarithmic bound $\Lambda_n \le \frac{2}{\pi} \log(n + 1) + 1$ for Chebyshev first-kind nodes.
- `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff` and
  `NumericalAnalysis.BarycentricChebyshev.discreteChebyshevCoeff`: exact and discrete
  Chebyshev--Lobatto expansion coefficients.
- `NumericalAnalysis.BarycentricChebyshev.discreteCosine_orthogonality`: discrete trapezoidal
  cosine orthogonality on $\{j\pi / n : 0 \le j \le n\}$.
- `NumericalAnalysis.BarycentricChebyshev.discreteChebyshevCoeff_aliasing_interior`,
  `NumericalAnalysis.BarycentricChebyshev.discreteChebyshevCoeff_aliasing_zero`, and
  `NumericalAnalysis.BarycentricChebyshev.discreteChebyshevCoeff_aliasing_last`: exact
  Chebyshev-series aliasing identities.
- `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff_decay_of_contDiff`: $O(k^{-\nu-1})$
  Chebyshev coefficient decay for $C^{\nu-1}$ functions with bounded-variation $\nu$-th
  derivative.
- `NumericalAnalysis.BarycentricChebyshev.chebyshevInterp_algebraic_rate` and
  `NumericalAnalysis.BarycentricChebyshev.chebyshevInterp_geometric_rate`: algebraic and
  geometric interpolation convergence rates on $[-1, 1]$.

## References

* Patrice Koehl, Stephan Tillmann, *An Edge-Based Formulation for the Exact Computation of
  High-Order Zernike Moments of 2D Shapes and Images*, arXiv:2607.11158 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.BarycentricChebyshev

open scoped BigOperators
open Polynomial Polynomial.Chebyshev

/-! ### Lebesgue function, Lebesgue constant, and near-best approximation -/

section LebesgueTheory

/-- The Lebesgue function $\lambda_n(x; t) = \sum_{j=0}^n |\ell_j(t)|$ for a node family
$x : \mathrm{Fin}(n+1) \to \mathbb{R}$. -/
noncomputable def lebesgueFunction {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t|

/-- Definitional unfolding of `lebesgueFunction`. -/
theorem lebesgueFunction_def {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    lebesgueFunction x t = ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t| := by
  rfl

/-- `lebesgueFunction` is everywhere nonnegative. -/
theorem lebesgueFunction_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    0 ≤ lebesgueFunction x t :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For pairwise distinct nodes, $\lambda_n(x; t) \ge 1$ everywhere (by partition of unity). -/
theorem one_le_lebesgueFunction {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (t : ℝ) :
    1 ≤ lebesgueFunction x t := by
  have hsum : ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ x j).eval t = 1 := by
    have h1 := congr_arg (Polynomial.evalRingHom t)
      (Lagrange.sum_basis hx.injOn Finset.univ_nonempty)
    rw [map_sum, map_one] at h1
    simpa [Polynomial.coe_evalRingHom] using h1
  calc (1 : ℝ)
      = |∑ j : Fin (n + 1), (Lagrange.basis Finset.univ x j).eval t| := by rw [hsum, abs_one]
    _ ≤ ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueFunction x t := rfl

/-- At each node $x_k$ of an injective node family, $\lambda_n(x; x_k) = 1$. -/
@[simp]
theorem lebesgueFunction_node {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (k : Fin (n + 1)) :
    lebesgueFunction x (x k) = 1 := by
  rw [lebesgueFunction_def,
    Finset.sum_eq_single k
      (fun j _ hjk ↦ by
        rw [Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k), abs_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Lagrange.eval_basis_self hx.injOn (Finset.mem_univ k), abs_one]

/-- `lebesgueFunction` is continuous on $\mathbb{R}$. -/
theorem continuous_lebesgueFunction {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Continuous (lebesgueFunction x) := by
  unfold lebesgueFunction
  fun_prop

/-- The Lebesgue constant $\Lambda_n(x) = \sup_{t \in [-1, 1]} \lambda_n(x; t)$ on $[-1, 1]$. -/
noncomputable def lebesgueConstant {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `lebesgueConstant`. -/
theorem lebesgueConstant_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lebesgueConstant x = sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1) := by
  rfl

private lemma lebesgueConstant_eq_lagrange {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lebesgueConstant x = Lagrange.lebesgueConstant (-1) 1 x := by
  rw [lebesgueConstant_def, Lagrange.lebesgueConstant_def]
  have hbdd : BddAbove (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image (continuous_lebesgueFunction x)).bddAbove
  have hne : (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1).Nonempty :=
    ⟨lebesgueFunction x 0, 0, by norm_num, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle := ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 x) ⟨t, ht⟩
    rw [Real.norm_eq_abs, Lagrange.lebesgueFunction_apply,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle
    exact hle
  · refine (ContinuousMap.norm_le _ (le_trans (lebesgueFunction_nonneg x 0)
      (le_csSup hbdd ⟨0, by norm_num, rfl⟩))).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, Lagrange.lebesgueFunction_apply,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact le_csSup hbdd ⟨t.val, t.property, rfl⟩

/-- `lebesgueConstant` is nonnegative. -/
theorem lebesgueConstant_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) :
    0 ≤ lebesgueConstant x := by
  rw [lebesgueConstant_eq_lagrange]
  exact Lagrange.lebesgueConstant_nonneg (-1) 1 x

/-- For pairwise distinct nodes in $[-1, 1]$, $\Lambda_n(x) \ge 1$. -/
theorem one_le_lebesgueConstant {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx_mem : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) (hx : Function.Injective x) :
    1 ≤ lebesgueConstant x := by
  rw [lebesgueConstant_eq_lagrange]
  exact Lagrange.one_le_lebesgueConstant hx_mem hx

/-- Pointwise bound: for every $t \in [-1, 1]$, $\lambda_n(x; t) \le \Lambda_n(x)$. -/
theorem lebesgueFunction_le_lebesgueConstant {n : ℕ} (x : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction x t ≤ lebesgueConstant x := by
  rw [lebesgueConstant_def]
  exact le_csSup (isCompact_Icc.image (continuous_lebesgueFunction x)).bddAbove ⟨t, ht, rfl⟩

/-- The Lagrange interpolant of $f \in C([-1, 1], \mathbb{R})$ at nodes $x$ in $[-1, 1]$,
viewed as an element of $C([-1, 1], \mathbb{R})$. -/
noncomputable def lagrangeInterpC {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx_mem : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  (Lagrange.interpolate Finset.univ x fun j ↦ f ⟨x j, hx_mem j⟩).toContinuousMapOn
    (Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `lagrangeInterpC`. -/
theorem lagrangeInterpC_def {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx_mem : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    lagrangeInterpC x hx_mem f =
      (Lagrange.interpolate Finset.univ x fun j ↦ f ⟨x j, hx_mem j⟩).toContinuousMapOn
        (Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- Evaluation of `lagrangeInterpC` at $t \in [-1, 1]$. -/
@[simp]
theorem lagrangeInterpC_apply {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx_mem : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (t : Set.Icc (-1 : ℝ) 1) :
    lagrangeInterpC x hx_mem f t =
      (Lagrange.interpolate Finset.univ x fun j ↦ f ⟨x j, hx_mem j⟩).eval t.val := by
  rfl

/-- Best uniform polynomial approximation error
$E_n(f) = \inf_{\deg q \le n} \|f - q\|_{C([-1, 1])}$ on $[-1, 1]$. -/
noncomputable def bestPolyApproxError (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ q : ℝ[X], q.natDegree ≤ n ∧
    r = ‖f - q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖}

/-- Definitional unfolding of `bestPolyApproxError`. -/
theorem bestPolyApproxError_def (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    bestPolyApproxError n f =
      sInf {r : ℝ | ∃ q : ℝ[X], q.natDegree ≤ n ∧
        r = ‖f - q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖} := by
  rfl

private lemma bestPolyApproxError_eq_bestUniformError (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    bestPolyApproxError n f = Polynomial.bestUniformError (-1) 1 n f := by
  rw [bestPolyApproxError_def, Polynomial.bestUniformError_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, Polynomial.mem_degreeLE]
  constructor
  · rintro ⟨q, hdeg, rfl⟩
    exact ⟨q, Polynomial.degree_le_of_natDegree_le hdeg, rfl⟩
  · rintro ⟨q, hdeg, rfl⟩
    exact ⟨q, Polynomial.natDegree_le_of_degree_le hdeg, rfl⟩

/-- **Lebesgue's near-best-approximation lemma**: for pairwise distinct nodes $x_0, \dots, x_n$
in $[-1, 1]$ and any $f \in C([-1, 1], \mathbb{R})$,
$\|f - p_n\|_{C([-1, 1])} \le (1 + \Lambda_n(x)) \inf_{\deg q \le n} \|f - q\|_{C([-1, 1])}$. -/
theorem interp_supError_le_one_add_lebesgue_mul_bestApprox {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx_mem : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) (hx : Function.Injective x)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖f - lagrangeInterpC x hx_mem f‖ ≤
      (1 + lebesgueConstant x) * bestPolyApproxError n f := by
  have hproj : lagrangeInterpC x hx_mem f = Lagrange.nodalProjector (-1) 1 x hx_mem f := by
    rw [lagrangeInterpC_def, Lagrange.nodalProjector_def]
  rw [hproj, lebesgueConstant_eq_lagrange, bestPolyApproxError_eq_bestUniformError]
  exact Lagrange.norm_sub_nodalProjector_le hx_mem hx f

/-- **Rivlin's sharp logarithmic Lebesgue constant bound** for Chebyshev nodes of the first kind:
$\Lambda_n \le \frac{2}{\pi} \log(n + 1) + 1$ for every $n \in \mathbb{N}$. -/
theorem lebesgueConstant_chebyshev_log_bound (n : ℕ) :
    lebesgueConstant (chebyshevNodeFirst n) ≤ (2 / Real.pi) * Real.log (n + 1 : ℝ) + 1 := by
  rw [lebesgueConstant_eq_lagrange]
  have hnodes : chebyshevNodeFirst n = Polynomial.Chebyshev.chebyshevZeroNode n := by
    funext j
    rw [chebyshevNodeFirst_def, Polynomial.Chebyshev.chebyshevZeroNode_def]
  rw [hnodes]
  exact Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_le n

/-- Matching logarithmic lower bound for Chebyshev nodes of the first kind:
$\frac{2}{\pi} \log(n + 1) \le \Lambda_n$ for every $n \in \mathbb{N}$. -/
theorem lebesgueConstant_chebyshev_log_lower (n : ℕ) :
    (2 / Real.pi) * Real.log (n + 1 : ℝ) ≤ lebesgueConstant (chebyshevNodeFirst n) := by
  rw [lebesgueConstant_eq_lagrange]
  have hnodes : chebyshevNodeFirst n = Polynomial.Chebyshev.chebyshevZeroNode n := by
    funext j
    rw [chebyshevNodeFirst_def, Polynomial.Chebyshev.chebyshevZeroNode_def]
  rw [hnodes]
  exact Polynomial.Chebyshev.log_le_lebesgueConstant_chebyshevZeroNode n

end LebesgueTheory

/-! ### Discrete cosine orthogonality and exact Chebyshev-series aliasing -/

section DiscreteOrthogonalityAndAliasing

private lemma sum_endpointWeight_cos_int {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
        Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) =
      if (2 * (n : ℤ)) ∣ m then (n : ℝ) else 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : ∀ f : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f j =
        (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f (Fin.last n) +
          ∑ j ∈ (Finset.Ioo 0 n).attach,
            f ⟨j.val, by have := Finset.mem_Ioo.mp j.property; omega⟩ := by
    intro f
    have hsum_dite :
        ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f j =
          ∑ j : Fin (n + 1),
            if h : (j : ℕ) < n + 1 then chebyshevEndpointWeight n ⟨j, h⟩ * f ⟨j, h⟩ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hsum_dite, Fin.sum_univ_eq_sum_range (fun j ↦
      if h : j < n + 1 then chebyshevEndpointWeight n ⟨j, h⟩ * f ⟨j, h⟩ else 0)]
    have hrange : Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h0_not : (0 : ℕ) ∉ insert n (Finset.Ioo 0 n) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hn_not : n ∉ Finset.Ioo 0 n := by simp
    rw [hrange, Finset.sum_insert h0_not, Finset.sum_insert hn_not]
    have h0 : (if h : 0 < n + 1 then chebyshevEndpointWeight n ⟨0, h⟩ * f ⟨0, h⟩ else 0) =
        (1 / 2 : ℝ) * f 0 := by
      simp [chebyshevEndpointWeight_def]
    have hlast : (if h : n < n + 1 then chebyshevEndpointWeight n ⟨n, h⟩ * f ⟨n, h⟩ else 0) =
        (1 / 2 : ℝ) * f (Fin.last n) := by
      simp [chebyshevEndpointWeight_def, Fin.last]
    have hmid : ∑ j ∈ Finset.Ioo 0 n,
        (if h : j < n + 1 then chebyshevEndpointWeight n ⟨j, h⟩ * f ⟨j, h⟩ else 0) =
        ∑ j ∈ (Finset.Ioo 0 n).attach,
          f ⟨j.val, by have := Finset.mem_Ioo.mp j.property; omega⟩ := by
      rw [← Finset.sum_attach (Finset.Ioo 0 n)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := Finset.mem_Ioo.mp j.property
      have hlt : j.val < n + 1 := by omega
      have hne0 : j.val ≠ 0 := by omega
      have hnen : j.val ≠ n := by omega
      simp [hlt, chebyshevEndpointWeight_def, hne0, hnen]
    rw [h0, hlast, hmid]; ring
  by_cases hdvd : (2 * (n : ℤ)) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hcos_one : ∀ j : Fin (n + 1),
        Real.cos (((2 * (n : ℤ) * q : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) = 1 := by
      intro j
      have harg : ((2 * (n : ℤ) * q : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) =
          (((q * (j : ℕ) : ℤ) : ℝ) * (2 * Real.pi)) := by
        push_cast; field_simp [hn_ne]
      rw [harg, Real.cos_int_mul_two_pi]
    have hsum1 : ∑ j : Fin (n + 1), chebyshevEndpointWeight n j = (n : ℝ) := by
      have h := hsplit (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h
      rw [h]
      have hcard : (Finset.Ioo 0 n).attach.card = n - 1 := by simp
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hn]; ring
    calc ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
            Real.cos (((2 * (n : ℤ) * q : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))
        = ∑ j : Fin (n + 1), chebyshevEndpointWeight n j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hcos_one j, mul_one]
      _ = (n : ℝ) := hsum1
  · simp only [hdvd, ↓reduceIte]
    let z : ℂ := Complex.exp (Complex.I * Complex.ofReal ((m : ℝ) * Real.pi / (n : ℝ)))
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨k, hk⟩ := hz1
      have him : (m : ℝ) * Real.pi / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have h := congr_arg Complex.im hk
        simp at h
        linarith
      have hm_eq : (m : ℝ) = ((2 * (n : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hn_ne] at him
        nlinarith
      have hm_int : m = 2 * (n : ℤ) * k := by exact_mod_cast hm_eq
      exact hdvd ⟨k, hm_int⟩
    have hz_pow : z ^ (2 * n) = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : ((2 * n : ℕ) : ℂ) * (Complex.I * Complex.ofReal ((m : ℝ) * Real.pi / (n : ℝ))) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hnC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom : ∑ k ∈ Finset.range (2 * n), z ^ k = 0 := by
      have hmul : (z - 1) * ∑ k ∈ Finset.range (2 * n), z ^ k = z ^ (2 * n) - 1 := by
        simpa [mul_comm] using geom_sum_mul z (2 * n)
      rw [hz_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz_ne)
    have hre_geom : ∑ k ∈ Finset.range (2 * n),
        Real.cos ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) = 0 := by
      have h0 := congr_arg Complex.re hgeom
      simp only [Complex.zero_re, Complex.re_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_natCast_mul]
      have harg : (k : ℂ) * (Complex.I * Complex.ofReal ((m : ℝ) * Real.pi / (n : ℝ))) =
          Complex.ofReal ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    have hdouble : ∑ k ∈ Finset.range (2 * n),
        Real.cos ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
        2 * ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
          Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) := by
      rw [hsplit (fun j ↦ Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)))]
      have hsplit2 : Finset.range (2 * n) =
          insert 0 (insert n (Finset.Ioo 0 n ∪ Finset.Ioo n (2 * n))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
        omega
      have h0_nin : (0 : ℕ) ∉ insert n (Finset.Ioo 0 n ∪ Finset.Ioo n (2 * n)) := by
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]; omega
      have hn_nin : n ∉ (Finset.Ioo 0 n ∪ Finset.Ioo n (2 * n)) := by
        simp only [Finset.mem_union, Finset.mem_Ioo]; omega
      have hdisj : Disjoint (Finset.Ioo 0 n) (Finset.Ioo n (2 * n)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ioo] at h1 h2; omega
      rw [hsplit2, Finset.sum_insert h0_nin, Finset.sum_insert hn_nin, Finset.sum_union hdisj]
      have hsym : ∑ k ∈ Finset.Ioo n (2 * n),
          Real.cos ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
          ∑ j ∈ Finset.Ioo 0 n, Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ 2 * n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ioo] at hk₁ hk₂; omega
        · intro j hj
          simp only [Finset.mem_Ioo] at hj
          exact ⟨2 * n - j, by simp only [Finset.mem_Ioo]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_Ioo] at hk
          have hkle : k ≤ 2 * n := by omega
          rw [Nat.cast_sub hkle]
          have harg : (m : ℝ) * (((2 * n : ℕ) : ℝ) - (k : ℝ)) * Real.pi / (n : ℝ) =
              -((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) + (m : ℤ) * (2 * Real.pi) := by
            push_cast; field_simp [hn_ne]; ring
          rw [← Real.cos_neg ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)),
            ← Real.cos_add_int_mul_two_pi _ m, harg]
      have hattach :
          ∑ j ∈ (Finset.Ioo 0 n).attach, Real.cos ((m : ℝ) * (j.val : ℝ) * Real.pi / (n : ℝ)) =
          ∑ j ∈ Finset.Ioo 0 n, Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) :=
        Finset.sum_attach (Finset.Ioo 0 n) fun j ↦ Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))
      rw [hsym, hattach]; simp only [Fin.val_zero, Fin.val_last]; ring
    linarith

/-- **Discrete cosine orthogonality on the Chebyshev--Lobatto grid**: for $n \ge 1$ and
$0 \le k, l \le n$,
$\sum_{j=0}^n \delta_j^{(n)} T_k(x_j) T_l(x_j) = 0$ when $k \ne l$, $n$ when $k = l \in \{0, n\}$,
and $n / 2$ when $k = l$ with $0 < k < n$. -/
theorem discreteCosine_orthogonality {n : ℕ} (hn : 1 ≤ n) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
        ((T ℝ k).eval (chebyshevNodeSecond n j) * (T ℝ l).eval (chebyshevNodeSecond n j)) =
      if k = l then (if k = 0 ∨ k = n then (n : ℝ) else (n : ℝ) / 2) else 0 := by
  have hprod : ∀ j : Fin (n + 1),
      (T ℝ k).eval (chebyshevNodeSecond n j) * (T ℝ l).eval (chebyshevNodeSecond n j) =
        (Real.cos ((((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) +
         Real.cos ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))) / 2 := by
    intro j
    rw [chebyshevNodeSecond_def, T_real_cos, T_real_cos]
    have h := Real.two_mul_cos_mul_cos ((k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)))
      ((l : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)))
    have hsum_arg :
        (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) + (l : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        (((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    have hsub_arg :
        (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) - (l : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    rw [hsum_arg, hsub_arg] at h
    push_cast at h ⊢
    linarith
  have hsum :
      ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
          ((T ℝ k).eval (chebyshevNodeSecond n j) * (T ℝ l).eval (chebyshevNodeSecond n j)) =
        ((∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
            Real.cos ((((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))) +
          (∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
            Real.cos ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hprod j]; ring
  rw [hsum, sum_endpointWeight_cos_int hn ((k : ℤ) + (l : ℤ)),
    sum_endpointWeight_cos_int hn ((k : ℤ) - (l : ℤ))]
  have hsub_dvd : (2 * (n : ℤ)) ∣ ((k : ℤ) - (l : ℤ)) ↔ k = l := by
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    · rintro rfl; exact ⟨0, by ring⟩
  have hadd_dvd : (2 * (n : ℤ)) ∣ ((k : ℤ) + (l : ℤ)) ↔ (k = 0 ∧ l = 0) ∨ (k = n ∧ l = n) := by
    constructor
    · rintro ⟨q, hq⟩
      have h0 : 0 ≤ q := by nlinarith
      have h1 : q ≤ 1 := by nlinarith
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
      · left; omega
      · right; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
  by_cases hkl : k = l
  · subst hkl
    have hsd : (2 * (n : ℤ)) ∣ ((k : ℤ) - (k : ℤ)) := hsub_dvd.mpr rfl
    by_cases hkn : k = 0 ∨ k = n
    · have had : (2 * (n : ℤ)) ∣ ((k : ℤ) + (k : ℤ)) :=
        hadd_dvd.mpr (by rcases hkn with rfl | rfl <;> simp)
      simp only [↓reduceIte, hsd, hkn, had]; ring
    · have hnad : ¬ (2 * (n : ℤ)) ∣ ((k : ℤ) + (k : ℤ)) := fun h ↦ by
        rcases hadd_dvd.mp h with ⟨h0, _⟩ | ⟨hn', _⟩
        · exact hkn (Or.inl h0)
        · exact hkn (Or.inr hn')
      simp only [↓reduceIte, hsd, hkn, hnad]; ring
  · have hnsd : ¬ (2 * (n : ℤ)) ∣ ((k : ℤ) - (l : ℤ)) := fun h ↦ hkl (hsub_dvd.mp h)
    have hnad : ¬ (2 * (n : ℤ)) ∣ ((k : ℤ) + (l : ℤ)) := fun h ↦ by
      rcases hadd_dvd.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hkl rfl
    simp only [hkl, hnsd, hnad, ↓reduceIte]; ring

/-- Continuous Chebyshev expansion coefficient
$a_k(f) = \frac{2}{\pi} \int_0^\pi f(\cos\theta) \cos(k\theta)\,d\theta$ for $k \ge 1$ and
$a_0(f) = \frac{1}{\pi} \int_0^\pi f(\cos\theta)\,d\theta$, so that
$f(x) = \sum_{k=0}^\infty a_k(f) T_k(x)$ whenever the series converges absolutely. -/
noncomputable def chebyshevCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ)
  else (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((k : ℝ) * θ)

/-- Definitional unfolding of `chebyshevCoeff`. -/
theorem chebyshevCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    chebyshevCoeff f k =
      if k = 0 then (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ)
      else (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((k : ℝ) * θ) := by
  rfl

private lemma chebyshevCoeff_eq_cosCoeff (f : ℝ → ℝ) (k : ℕ) :
    chebyshevCoeff f k =
      if k = 0 then Polynomial.Chebyshev.chebyshevCosCoeff f 0 / 2
      else Polynomial.Chebyshev.chebyshevCosCoeff f k := by
  rw [chebyshevCoeff_def]
  split_ifs with hk
  · subst hk
    rw [Polynomial.Chebyshev.chebyshevCosCoeff_def]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]; ring
  · rw [Polynomial.Chebyshev.chebyshevCosCoeff_def]

/-- Discrete Chebyshev--Lobatto expansion coefficient
$a_k^{(n)}(f) = \frac{2 \delta_k^{(n)}}{n} \sum_{j=0}^n \delta_j^{(n)} f(x_j) T_k(x_j)$ for
$k \in \mathrm{Fin}(n+1)$ (with $n \ge 1$), so that the degree-$n$ Chebyshev--Lobatto interpolant
is $\sum_{k=0}^n a_k^{(n)}(f) T_k(x)$. -/
noncomputable def discreteChebyshevCoeff (n : ℕ) (f : ℝ → ℝ) (k : Fin (n + 1)) : ℝ :=
  (2 * chebyshevEndpointWeight n k / (n : ℝ)) *
    ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
      (T ℝ k).eval (chebyshevNodeSecond n j)

/-- Definitional unfolding of `discreteChebyshevCoeff`. -/
theorem discreteChebyshevCoeff_def (n : ℕ) (f : ℝ → ℝ) (k : Fin (n + 1)) :
    discreteChebyshevCoeff n f k =
      (2 * chebyshevEndpointWeight n k / (n : ℝ)) *
        ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
          (T ℝ k).eval (chebyshevNodeSecond n j) := by
  rfl

/-- Linearity of `discreteChebyshevCoeff` in $f$ (addition). -/
theorem discreteChebyshevCoeff_add (n : ℕ) (f g : ℝ → ℝ) (k : Fin (n + 1)) :
    discreteChebyshevCoeff n (fun x ↦ f x + g x) k =
      discreteChebyshevCoeff n f k + discreteChebyshevCoeff n g k := by
  simp only [discreteChebyshevCoeff_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linearity of `discreteChebyshevCoeff` in $f$ (scalar multiplication). -/
theorem discreteChebyshevCoeff_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (k : Fin (n + 1)) :
    discreteChebyshevCoeff n (fun x ↦ c * f x) k = c * discreteChebyshevCoeff n f k := by
  simp only [discreteChebyshevCoeff_def]
  rw [show (∑ j : Fin (n + 1), chebyshevEndpointWeight n j * (c * f (chebyshevNodeSecond n j)) *
        (T ℝ k).eval (chebyshevNodeSecond n j)) =
      c * ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
        (T ℝ k).eval (chebyshevNodeSecond n j) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

/-- Exact discrete Chebyshev--Lobatto expansion of the Lagrange interpolant on
`chebyshevNodeSecond n`: for $n \ge 1$,
$\mathrm{Lagrange.interpolate}(x^{(2)}, f) = \sum_{k=0}^n a_k^{(n)}(f) T_k$. -/
theorem lagrangeInterpolate_chebyshevSecond_eq_sum {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    Lagrange.interpolate Finset.univ (chebyshevNodeSecond n)
        (fun j ↦ f (chebyshevNodeSecond n j)) =
      ∑ k : Fin (n + 1), Polynomial.C (discreteChebyshevCoeff n f k) * T ℝ k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (Lagrange.eq_interpolate_of_eval_eq (fun j ↦ f (chebyshevNodeSecond n j))
    (injective_chebyshevNodeSecond n).injOn ?_ ?_).symm
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k _
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    refine lt_of_le_of_lt (WithBot.coe_le_coe.mpr (Polynomial.natDegree_C_mul_le _ _)) ?_
    have hdegT : (T ℝ k).natDegree = (k : ℕ) := by
      have h := Polynomial.Chebyshev.degree_T (R := ℝ) (n := (k : ℤ))
      rw [Int.natAbs_natCast] at h
      exact Polynomial.natDegree_eq_of_degree_eq_some h
    rw [hdegT, Finset.card_fin]
    exact WithBot.coe_lt_coe.mpr k.isLt
  · intro i _
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hswap :
        ∑ k : Fin (n + 1),
            (Polynomial.C (discreteChebyshevCoeff n f k) * T ℝ k).eval (chebyshevNodeSecond n i) =
          ∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
            ((2 / (n : ℝ)) * ∑ k : Fin (n + 1), chebyshevEndpointWeight n k *
              ((T ℝ k).eval (chebyshevNodeSecond n j) *
                (T ℝ k).eval (chebyshevNodeSecond n i))) := by
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, discreteChebyshevCoeff_def]
      calc ∑ k : Fin (n + 1),
              (2 * chebyshevEndpointWeight n k / (n : ℝ)) *
                (∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
                  (T ℝ k).eval (chebyshevNodeSecond n j)) *
                (T ℝ k).eval (chebyshevNodeSecond n i)
          = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
              chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
                ((2 / (n : ℝ)) * (chebyshevEndpointWeight n k *
                  ((T ℝ k).eval (chebyshevNodeSecond n j) *
                    (T ℝ k).eval (chebyshevNodeSecond n i)))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
                ((2 / (n : ℝ)) * (chebyshevEndpointWeight n k *
                  ((T ℝ k).eval (chebyshevNodeSecond n j) *
                    (T ℝ k).eval (chebyshevNodeSecond n i)))) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hswap]
    have horth_idx : ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1), chebyshevEndpointWeight n k *
            ((T ℝ k).eval (chebyshevNodeSecond n j) * (T ℝ k).eval (chebyshevNodeSecond n i)) =
          if j = i then (if (j : ℕ) = 0 ∨ (j : ℕ) = n then (n : ℝ) else (n : ℝ) / 2) else 0 := by
      intro j
      have hcomm : ∀ k : Fin (n + 1),
          (T ℝ k).eval (chebyshevNodeSecond n j) = (T ℝ j).eval (chebyshevNodeSecond n k) := by
        intro k; rw [chebyshevNodeSecond_def, chebyshevNodeSecond_def, T_real_cos, T_real_cos]
        congr 1; push_cast; ring
      have hcomm_i : ∀ k : Fin (n + 1),
          (T ℝ k).eval (chebyshevNodeSecond n i) = (T ℝ i).eval (chebyshevNodeSecond n k) := by
        intro k; rw [chebyshevNodeSecond_def, chebyshevNodeSecond_def, T_real_cos, T_real_cos]
        congr 1; push_cast; ring
      simp_rw [hcomm, hcomm_i]
      rw [discreteCosine_orthogonality hn (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp i.isLt)]
      by_cases hji : j = i
      · subst hji; simp
      · have hval : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
        simp [hji, hval]
    simp_rw [horth_idx]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, chebyshevEndpointWeight_def]
      split_ifs <;> field_simp [hn0]
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Action of `discreteChebyshevCoeff` on a single Chebyshev polynomial $T_r$:
$a_k^{(n)}(T_r) = \delta_k^{(n)}
  \bigl(\mathbf{1}_{2n \mid (r + k)} + \mathbf{1}_{2n \mid (r - k)}\bigr)$. -/
theorem discreteChebyshevCoeff_T {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (k : Fin (n + 1)) :
    discreteChebyshevCoeff n (fun x ↦ (T ℝ r).eval x) k =
      chebyshevEndpointWeight n k *
        ((if (2 * (n : ℤ)) ∣ ((r : ℤ) + (k : ℤ)) then (1 : ℝ) else 0) +
         (if (2 * (n : ℤ)) ∣ ((r : ℤ) - (k : ℤ)) then (1 : ℝ) else 0)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteChebyshevCoeff_def]
  have hprod : ∀ j : Fin (n + 1),
      (T ℝ r).eval (chebyshevNodeSecond n j) * (T ℝ k).eval (chebyshevNodeSecond n j) =
        (Real.cos ((((r : ℤ) + (k : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)) +
         Real.cos ((((r : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))) / 2 := by
    intro j
    rw [chebyshevNodeSecond_def, T_real_cos, T_real_cos]
    have h := Real.two_mul_cos_mul_cos ((r : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)))
      ((k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)))
    have hsum_arg :
        (r : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) + (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        (((r : ℤ) + (k : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    have hsub_arg :
        (r : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) - (k : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) =
        (((r : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    rw [hsum_arg, hsub_arg] at h
    push_cast at h ⊢
    linarith
  have hsum :
      ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
          (T ℝ r).eval (chebyshevNodeSecond n j) * (T ℝ k).eval (chebyshevNodeSecond n j) =
        ((∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
            Real.cos ((((r : ℤ) + (k : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ))) +
          (∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
            Real.cos ((((r : ℤ) - (k : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ)))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, hprod j]; ring
  rw [hsum, sum_endpointWeight_cos_int hn ((r : ℤ) + (k : ℤ)),
    sum_endpointWeight_cos_int hn ((r : ℤ) - (k : ℤ))]
  split_ifs <;> field_simp [hn0] <;> ring

/-- Shared helper: `HasSum` for the discrete Chebyshev coefficient expansion
$\sum_{r=0}^\infty a_r(f) a_k^{(n)}(T_r) = a_k^{(n)}(f)$. -/
private lemma hasSum_discreteChebyshevCoeff_T {n : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun r : ℕ ↦ |chebyshevCoeff f r|)) (k : Fin (n + 1)) :
    HasSum (fun r : ℕ ↦ chebyshevCoeff f r * discreteChebyshevCoeff n (fun x ↦ (T ℝ r).eval x) k)
      (discreteChebyshevCoeff n f k) := by
  have hsum_cos : Summable (fun r : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f r|) := by
    have hshift : Summable (fun r : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f (r + 1)|) :=
      ((summable_nat_add_iff 1).mpr hsum).congr fun r ↦ by
        rw [chebyshevCoeff_eq_cosCoeff]; simp
    exact (summable_nat_add_iff 1).mp hshift
  have hpoint : ∀ j : Fin (n + 1),
      HasSum (fun r : ℕ ↦ chebyshevCoeff f r * (T ℝ r).eval (chebyshevNodeSecond n j))
        (f (chebyshevNodeSecond n j)) := fun j ↦
    (Polynomial.Chebyshev.hasSum_chebyshevCosCoeff_eval hf hsum_cos
      (chebyshevNodeSecond_mem_Icc n j)).congr_fun fun r ↦ by rw [chebyshevCoeff_eq_cosCoeff]
  rw [discreteChebyshevCoeff_def]
  have hfin : HasSum
      (fun r : ℕ ↦ ∑ j : Fin (n + 1),
        chebyshevEndpointWeight n j *
          (chebyshevCoeff f r * (T ℝ r).eval (chebyshevNodeSecond n j)) *
          (T ℝ k).eval (chebyshevNodeSecond n j))
      (∑ j : Fin (n + 1), chebyshevEndpointWeight n j * f (chebyshevNodeSecond n j) *
        (T ℝ k).eval (chebyshevNodeSecond n j)) :=
    hasSum_sum fun j _ ↦ ((hpoint j).mul_left (chebyshevEndpointWeight n j)).mul_right _
  refine (hfin.mul_left (2 * chebyshevEndpointWeight n k / (n : ℝ))).congr_fun fun r ↦ ?_
  rw [discreteChebyshevCoeff_def]
  have hinner :
      ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
          (chebyshevCoeff f r * (T ℝ r).eval (chebyshevNodeSecond n j)) *
          (T ℝ k).eval (chebyshevNodeSecond n j) =
        chebyshevCoeff f r *
          ∑ j : Fin (n + 1), chebyshevEndpointWeight n j *
            (T ℝ r).eval (chebyshevNodeSecond n j) *
            (T ℝ k).eval (chebyshevNodeSecond n j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner]; ring

/-- Shared helper: lifting a summable series along an injective map `g : ℕ → ℕ` to an indicator
series on `ℕ`. -/
private lemma hasSum_indicator_range {a : ℕ → ℝ} {g : ℕ → ℕ}
    (hg : Function.Injective g) (hs : Summable (fun m : ℕ ↦ a (g m))) :
    HasSum (fun r : ℕ ↦ by classical exact if ∃ m : ℕ, r = g m then a r else 0)
      (∑' m : ℕ, a (g m)) := by
  classical
  have hsupp : Function.support
      (fun r : ℕ ↦ if ∃ m : ℕ, r = g m then a r else 0) ⊆ Set.range g := by
    intro r hr
    rw [Function.mem_support] at hr
    by_contra hnot
    have hnex : ¬ ∃ m : ℕ, r = g m := fun ⟨m, hm⟩ ↦ hnot ⟨m, hm.symm⟩
    simp only [hnex, ↓reduceIte, ne_eq, not_true_eq_false] at hr
  refine (hasSum_subtype_iff_of_support_subset hsupp).mp ?_
  refine ((Equiv.ofInjective g hg).hasSum_iff
    (f := fun y : Set.range g ↦ if ∃ m : ℕ, (y : ℕ) = g m then a y else 0)).mp ?_
  refine hs.hasSum.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply]
  have hex : ∃ m' : ℕ, ((Equiv.ofInjective g hg m : Set.range g) : ℕ) = g m' := ⟨m, rfl⟩
  simp only [hex, ↓reduceIte]
  rfl

private lemma two_mul_dvd_nat_sub_iff {n r k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (2 * (n : ℤ)) ∣ ((r : ℤ) - (k : ℤ)) ↔ r = k ∨ ∃ m : ℕ, r = k + 2 * (m + 1) * n := by
  constructor
  · rintro ⟨q, hq⟩
    have hq0 : 0 ≤ q := by nlinarith
    rcases eq_or_lt_of_le hq0 with rfl | hqpos
    · left; omega
    · right
      refine ⟨(q - 1).toNat, ?_⟩
      have hq1 : ((q - 1).toNat : ℤ) + 1 = q := by omega
      zify; nlinarith
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨0, by ring⟩
    · exact ⟨(m + 1 : ℕ), by push_cast; ring⟩

/-- **Exact Chebyshev-series aliasing** for interior indices $1 \le k < n$: if $f$ is continuous
on $[-1, 1]$ with absolutely summable Chebyshev coefficients, then
$a_k^{(n)}(f) = a_k(f) + \sum_{m=1}^\infty \bigl(a_{k + 2mn}(f) + a_{2mn - k}(f)\bigr)$. -/
theorem discreteChebyshevCoeff_aliasing_interior {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun r : ℕ ↦ |chebyshevCoeff f r|))
    {k : Fin (n + 1)} (hk0 : 0 < (k : ℕ)) (hkn : (k : ℕ) < n) :
    HasSum (fun m : ℕ ↦ chebyshevCoeff f ((k : ℕ) + 2 * (m + 1) * n) +
        chebyshevCoeff f (2 * (m + 1) * n - (k : ℕ)))
      (discreteChebyshevCoeff n f k - chebyshevCoeff f k) := by
  classical
  have hdisc_sum := hasSum_discreteChebyshevCoeff_T hf hsum k
  have hew_k : chebyshevEndpointWeight n k = 1 := by
    have hcond : ¬ ((k : ℕ) = 0 ∨ (k : ℕ) = n) := by omega
    simp only [chebyshevEndpointWeight_def, hcond, ↓reduceIte]
  have hterm : ∀ r : ℕ,
      chebyshevCoeff f r * discreteChebyshevCoeff n (fun x ↦ (T ℝ r).eval x) k =
        (if r = (k : ℕ) then chebyshevCoeff f k else 0) +
        (if ∃ m : ℕ, r = (k : ℕ) + 2 * (m + 1) * n then chebyshevCoeff f r else 0) +
        (if ∃ m : ℕ, r = 2 * (m + 1) * n - (k : ℕ) then chebyshevCoeff f r else 0) := by
    intro r
    rw [discreteChebyshevCoeff_T hn r k, hew_k, one_mul]
    have hdvd_sub := two_mul_dvd_nat_sub_iff (r := r) hn hkn.le
    have hdvd_add : (2 * (n : ℤ)) ∣ ((r : ℤ) + (k : ℤ)) ↔
        ∃ m : ℕ, r = 2 * (m + 1) * n - (k : ℕ) := by
      constructor
      · rintro ⟨q, hq⟩
        have hqpos : 1 ≤ q := by nlinarith
        refine ⟨(q - 1).toNat, ?_⟩
        have hq1 : ((q - 1).toNat : ℤ) + 1 = q := by omega
        have hle : (k : ℕ) ≤ 2 * ((q - 1).toNat + 1) * n := by nlinarith
        zify [hle]; nlinarith
      · rintro ⟨m, rfl⟩
        have hle : (k : ℕ) ≤ 2 * (m + 1) * n := by nlinarith
        refine ⟨(m + 1 : ℕ), ?_⟩
        zify [hle]; ring
    by_cases h1 : r = (k : ℕ)
    · have h2 : ¬ ∃ m : ℕ, r = (k : ℕ) + 2 * (m + 1) * n := by rintro ⟨m, hm⟩; subst h1; nlinarith
      have h3 : ¬ ∃ m : ℕ, r = 2 * (m + 1) * n - (k : ℕ) := by
        rintro ⟨m, hm⟩; subst h1
        have hle : (k : ℕ) ≤ 2 * (m + 1) * n := by nlinarith
        zify [hle] at hm; nlinarith
      have hnadd : ¬ (2 * (n : ℤ)) ∣ ((r : ℤ) + (k : ℤ)) := fun h ↦ h3 (hdvd_add.mp h)
      have hsub : (2 * (n : ℤ)) ∣ ((r : ℤ) - (k : ℤ)) := hdvd_sub.mpr (Or.inl h1)
      simp only [hnadd, hsub, h2, h3, ↓reduceIte]
      simp only [h1, ↓reduceIte]; ring
    · by_cases h2 : ∃ m : ℕ, r = (k : ℕ) + 2 * (m + 1) * n
      · have h3 : ¬ ∃ m : ℕ, r = 2 * (m + 1) * n - (k : ℕ) := by
          obtain ⟨m₁, rfl⟩ := h2
          rintro ⟨m₂, hm₂⟩
          have hle : (k : ℕ) ≤ 2 * (m₂ + 1) * n := by nlinarith
          have hz : ((k : ℤ) + 2 * ((m₁ : ℤ) + 1) * (n : ℤ)) =
              2 * ((m₂ : ℤ) + 1) * (n : ℤ) - (k : ℤ) := by
            zify [hle] at hm₂; linarith
          have h2k : 2 * (k : ℤ) = 2 * ((m₂ : ℤ) - (m₁ : ℤ)) * (n : ℤ) := by linarith
          have hdiff_pos : 1 ≤ (m₂ : ℤ) - (m₁ : ℤ) := by nlinarith
          nlinarith
        have hnadd : ¬ (2 * (n : ℤ)) ∣ ((r : ℤ) + (k : ℤ)) := fun h ↦ h3 (hdvd_add.mp h)
        have hsub : (2 * (n : ℤ)) ∣ ((r : ℤ) - (k : ℤ)) := hdvd_sub.mpr (Or.inr h2)
        simp only [hnadd, hsub, h1, h2, h3, ↓reduceIte]; ring
      · have hnsub : ¬ (2 * (n : ℤ)) ∣ ((r : ℤ) - (k : ℤ)) := fun h ↦ by
          rcases hdvd_sub.mp h with h' | h'
          · exact h1 h'
          · exact h2 h'
        by_cases h3 : ∃ m : ℕ, r = 2 * (m + 1) * n - (k : ℕ)
        · have hadd : (2 * (n : ℤ)) ∣ ((r : ℤ) + (k : ℤ)) := hdvd_add.mpr h3
          simp only [hadd, hnsub, h1, h2, h3, ↓reduceIte]; ring
        · have hnadd : ¬ (2 * (n : ℤ)) ∣ ((r : ℤ) + (k : ℤ)) := fun h ↦ h3 (hdvd_add.mp h)
          simp only [hnadd, hnsub, h1, h2, h3, ↓reduceIte]; ring
  have hinj_add : Function.Injective (fun m : ℕ ↦ (k : ℕ) + 2 * (m + 1) * n) := by
    intro m₁ m₂ hm
    have hmul : 2 * (m₁ + 1) * n = 2 * (m₂ + 1) * n := Nat.add_left_cancel hm
    nlinarith
  have hinj_sub : Function.Injective (fun m : ℕ ↦ 2 * (m + 1) * n - (k : ℕ)) := by
    intro m₁ m₂ hm
    have hle1 : (k : ℕ) ≤ 2 * (m₁ + 1) * n := by nlinarith
    have hle2 : (k : ℕ) ≤ 2 * (m₂ + 1) * n := by nlinarith
    have hz : (2 * ((m₁ : ℤ) + 1) * (n : ℤ) - (k : ℤ)) =
        2 * ((m₂ : ℤ) + 1) * (n : ℤ) - (k : ℤ) := by
      zify [hle1, hle2] at hm; exact hm
    have : (m₁ : ℤ) = (m₂ : ℤ) := by nlinarith
    exact Int.ofNat.inj this
  have hs_add : Summable (fun m : ℕ ↦ chebyshevCoeff f ((k : ℕ) + 2 * (m + 1) * n)) :=
    (hsum.comp_injective hinj_add).of_abs
  have hs_sub : Summable (fun m : ℕ ↦ chebyshevCoeff f (2 * (m + 1) * n - (k : ℕ))) :=
    (hsum.comp_injective hinj_sub).of_abs
  have h1 : HasSum (fun r : ℕ ↦ if r = (k : ℕ) then chebyshevCoeff f k else 0)
      (chebyshevCoeff f k) := hasSum_ite_eq (k : ℕ) (chebyshevCoeff f k)
  have h2 := hasSum_indicator_range hinj_add hs_add
  have h3 := hasSum_indicator_range hinj_sub hs_sub
  have hsame : discreteChebyshevCoeff n f k =
      chebyshevCoeff f k +
        (∑' m : ℕ, chebyshevCoeff f ((k : ℕ) + 2 * (m + 1) * n)) +
        (∑' m : ℕ, chebyshevCoeff f (2 * (m + 1) * n - (k : ℕ))) :=
    hdisc_sum.unique (((h1.add h2).add h3).congr_fun fun r ↦ hterm r)
  have heq_sub :
      (∑' m : ℕ, chebyshevCoeff f ((k : ℕ) + 2 * (m + 1) * n)) +
        (∑' m : ℕ, chebyshevCoeff f (2 * (m + 1) * n - (k : ℕ))) =
      discreteChebyshevCoeff n f k - chebyshevCoeff f k := by linarith
  rw [← heq_sub]
  exact hs_add.hasSum.add hs_sub.hasSum

/-- **Exact Chebyshev-series aliasing at $k = 0$**:
$a_0^{(n)}(f) = a_0(f) + \sum_{m=1}^\infty a_{2mn}(f)$. -/
theorem discreteChebyshevCoeff_aliasing_zero {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun r : ℕ ↦ |chebyshevCoeff f r|)) :
    HasSum (fun m : ℕ ↦ chebyshevCoeff f (2 * (m + 1) * n))
      (discreteChebyshevCoeff n f 0 - chebyshevCoeff f 0) := by
  classical
  have hdisc_sum := hasSum_discreteChebyshevCoeff_T (n := n) hf hsum 0
  have hew0 : chebyshevEndpointWeight n 0 = 1 / 2 := by simp [chebyshevEndpointWeight_def]
  have hterm : ∀ r : ℕ,
      chebyshevCoeff f r * discreteChebyshevCoeff n (fun x ↦ (T ℝ r).eval x) 0 =
        (if r = 0 then chebyshevCoeff f 0 else 0) +
        (if ∃ m : ℕ, r = 2 * (m + 1) * n then chebyshevCoeff f r else 0) := by
    intro r
    rw [discreteChebyshevCoeff_T hn r 0, hew0]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, sub_zero]
    have hdvd : (2 * (n : ℤ)) ∣ (r : ℤ) ↔ r = 0 ∨ ∃ m : ℕ, r = 2 * (m + 1) * n := by
      simpa using two_mul_dvd_nat_sub_iff (r := r) (k := 0) hn (Nat.zero_le n)
    by_cases h0 : r = 0
    · have hnex : ¬ ∃ m : ℕ, r = 2 * (m + 1) * n := by rintro ⟨m, hm⟩; subst h0; nlinarith
      have hd : (2 * (n : ℤ)) ∣ (r : ℤ) := hdvd.mpr (Or.inl h0)
      simp only [hd, hnex, ↓reduceIte]
      simp only [h0, ↓reduceIte]; ring
    · by_cases hm : ∃ m : ℕ, r = 2 * (m + 1) * n
      · have hd : (2 * (n : ℤ)) ∣ (r : ℤ) := hdvd.mpr (Or.inr hm)
        simp only [hd, h0, hm, ↓reduceIte]; ring
      · have hnd : ¬ (2 * (n : ℤ)) ∣ (r : ℤ) := fun h ↦ by
          rcases hdvd.mp h with h' | h'
          · exact h0 h'
          · exact hm h'
        simp only [hnd, h0, hm, ↓reduceIte]; ring
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * (m + 1) * n) := by
    intro m₁ m₂ hm; nlinarith
  have hs : Summable (fun m : ℕ ↦ chebyshevCoeff f (2 * (m + 1) * n)) :=
    (hsum.comp_injective hinj).of_abs
  have h1 : HasSum (fun r : ℕ ↦ if r = 0 then chebyshevCoeff f 0 else 0) (chebyshevCoeff f 0) :=
    hasSum_ite_eq 0 (chebyshevCoeff f 0)
  have h2 := hasSum_indicator_range hinj hs
  have hsame : discreteChebyshevCoeff n f 0 =
      chebyshevCoeff f 0 + ∑' m : ℕ, chebyshevCoeff f (2 * (m + 1) * n) :=
    hdisc_sum.unique ((h1.add h2).congr_fun fun r ↦ hterm r)
  have hdiff : ∑' m : ℕ, chebyshevCoeff f (2 * (m + 1) * n) =
      discreteChebyshevCoeff n f 0 - chebyshevCoeff f 0 := by linarith
  rw [← hdiff]
  exact hs.hasSum

/-- **Exact Chebyshev-series aliasing at $k = n$**:
$a_n^{(n)}(f) = a_n(f) + \sum_{m=1}^\infty a_{(2m + 1) n}(f)$. -/
theorem discreteChebyshevCoeff_aliasing_last {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun r : ℕ ↦ |chebyshevCoeff f r|)) :
    HasSum (fun m : ℕ ↦ chebyshevCoeff f ((2 * (m + 1) + 1) * n))
      (discreteChebyshevCoeff n f (Fin.last n) - chebyshevCoeff f n) := by
  classical
  have hdisc_sum := hasSum_discreteChebyshevCoeff_T hf hsum (Fin.last n)
  have hewn : chebyshevEndpointWeight n (Fin.last n) = 1 / 2 := by
    simp [chebyshevEndpointWeight_def]
  have hterm : ∀ r : ℕ,
      chebyshevCoeff f r * discreteChebyshevCoeff n (fun x ↦ (T ℝ r).eval x) (Fin.last n) =
        (if r = n then chebyshevCoeff f n else 0) +
        (if ∃ m : ℕ, r = (2 * (m + 1) + 1) * n then chebyshevCoeff f r else 0) := by
    intro r
    rw [discreteChebyshevCoeff_T hn r (Fin.last n), hewn]
    simp only [Fin.val_last]
    have heqv : (2 * (n : ℤ)) ∣ ((r : ℤ) + (n : ℤ)) ↔ (2 * (n : ℤ)) ∣ ((r : ℤ) - (n : ℤ)) := by
      constructor <;> rintro ⟨q, hq⟩
      · exact ⟨q - 1, by linarith⟩
      · exact ⟨q + 1, by linarith⟩
    have hdvd : (2 * (n : ℤ)) ∣ ((r : ℤ) - (n : ℤ)) ↔
        r = n ∨ ∃ m : ℕ, r = (2 * (m + 1) + 1) * n := by
      simpa only [show ∀ m : ℕ, n + 2 * (m + 1) * n = (2 * (m + 1) + 1) * n from
        fun m ↦ by ring] using two_mul_dvd_nat_sub_iff (r := r) (k := n) hn le_rfl
    by_cases hrn : r = n
    · have hnex : ¬ ∃ m : ℕ, r = (2 * (m + 1) + 1) * n := by rintro ⟨m, hm⟩; subst hrn; nlinarith
      have hsub : (2 * (n : ℤ)) ∣ ((r : ℤ) - (n : ℤ)) := hdvd.mpr (Or.inl hrn)
      have hadd : (2 * (n : ℤ)) ∣ ((r : ℤ) + (n : ℤ)) := heqv.mpr hsub
      simp only [hadd, hsub, hnex, ↓reduceIte]
      simp only [hrn, ↓reduceIte]; ring
    · by_cases hm : ∃ m : ℕ, r = (2 * (m + 1) + 1) * n
      · have hsub : (2 * (n : ℤ)) ∣ ((r : ℤ) - (n : ℤ)) := hdvd.mpr (Or.inr hm)
        have hadd : (2 * (n : ℤ)) ∣ ((r : ℤ) + (n : ℤ)) := heqv.mpr hsub
        simp only [hadd, hsub, hrn, hm, ↓reduceIte]; ring
      · have hnsub : ¬ (2 * (n : ℤ)) ∣ ((r : ℤ) - (n : ℤ)) := fun h ↦ by
          rcases hdvd.mp h with h' | h'
          · exact hrn h'
          · exact hm h'
        have hnadd : ¬ (2 * (n : ℤ)) ∣ ((r : ℤ) + (n : ℤ)) := fun h ↦ hnsub (heqv.mp h)
        simp only [hnadd, hnsub, hrn, hm, ↓reduceIte]; ring
  have hinj : Function.Injective (fun m : ℕ ↦ (2 * (m + 1) + 1) * n) := by
    intro m₁ m₂ hm; nlinarith
  have hs : Summable (fun m : ℕ ↦ chebyshevCoeff f ((2 * (m + 1) + 1) * n)) :=
    (hsum.comp_injective hinj).of_abs
  have h1 : HasSum (fun r : ℕ ↦ if r = n then chebyshevCoeff f n else 0) (chebyshevCoeff f n) :=
    hasSum_ite_eq n (chebyshevCoeff f n)
  have h2 := hasSum_indicator_range hinj hs
  have hsame : discreteChebyshevCoeff n f (Fin.last n) =
      chebyshevCoeff f n + ∑' m : ℕ, chebyshevCoeff f ((2 * (m + 1) + 1) * n) :=
    hdisc_sum.unique ((h1.add h2).congr_fun fun r ↦ hterm r)
  have hdiff : ∑' m : ℕ, chebyshevCoeff f ((2 * (m + 1) + 1) * n) =
      discreteChebyshevCoeff n f (Fin.last n) - chebyshevCoeff f n := by linarith
  rw [← hdiff]
  exact hs.hasSum

end DiscreteOrthogonalityAndAliasing

/-! ### Chebyshev coefficient decay and algebraic/geometric convergence rates -/

section DecayAndRates

private def fallingProdLocal (k r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, ((k - i : ℕ) : ℝ)

private lemma fallingProdLocal_pos {k r : ℕ} (hr : r ≤ k) : 0 < fallingProdLocal k r :=
  Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (by rw [Finset.mem_range] at hi; omega)

private lemma fallingProdLocal_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℕ) :
    fallingProdLocal k₁ r ≤ fallingProdLocal k₂ r := by
  unfold fallingProdLocal
  gcongr

private lemma fallingProdLocal_succ_left (k r : ℕ) :
    fallingProdLocal k (r + 1) = (k : ℝ) * fallingProdLocal (k - 1) r := by
  simp only [fallingProdLocal, Finset.prod_range_succ', Nat.sub_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.sub_sub, add_comm 1 i]

/-- **Chebyshev coefficient decay for smooth functions with bounded-variation $\nu$-th derivative**
(Trefethen, Theorem 7.1): for every $\nu \ge 1$, every $V \ge 0$, every $f \in C^{\nu-1}([-1, 1])$
whose $(\nu-1)$-th within-interval derivative has everywhere within-interval derivative $f^{(\nu)}$
on $[-1, 1]$ with $\mathrm{Var}_{[-1, 1]}(f^{(\nu)}) \le V$, and every $k > \nu$,
$|a_k(f)| \le \frac{2 V}{\pi (k - \nu)^{\nu + 1}}$. -/
theorem chebyshevCoeff_decay_of_contDiff {ν : ℕ} (hν : 1 ≤ ν) {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hf : ContDiffOn ℝ (ν - 1) f (Set.Icc (-1) 1))
    (hderiv_top : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (iteratedDerivWithin (ν - 1) f (Set.Icc (-1) 1))
        (iteratedDerivWithin ν f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x)
    (hvar : eVariationOn (iteratedDerivWithin ν f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) ≤
      ENNReal.ofReal V)
    {k : ℕ} (hk : ν < k) :
    |chebyshevCoeff f k| ≤ 2 * V / (Real.pi * ((k - ν : ℕ) : ℝ) ^ (ν + 1)) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set gν : ℝ → ℝ := fun θ ↦ iteratedDerivWithin ν f (Set.Icc (-1) 1) (Real.cos θ)
  have hgν_var : eVariationOn gν (Set.Icc 0 Real.pi) ≤ ENNReal.ofReal V :=
    (eVariationOn.comp_le_of_antitoneOn (iteratedDerivWithin ν f (Set.Icc (-1) 1))
      (s := Set.Icc (-1) 1) (t := Set.Icc 0 Real.pi) Real.cos Real.strictAntiOn_cos.antitoneOn
      (fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)).trans hvar
  have hgν_bv : BoundedVariationOn gν (Set.Icc 0 Real.pi) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgν_var
  have hgν_toReal : (eVariationOn gν (Set.Icc 0 Real.pi)).toReal ≤ V :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgν_var).trans_eq (ENNReal.toReal_ofReal hV)
  have hcoeff_bd : ∀ r ≤ ν, ∀ m : ℕ, r < m →
      |Polynomial.Chebyshev.chebyshevCosCoeff
          (iteratedDerivWithin (ν - r) f (Set.Icc (-1) 1)) m| ≤
        2 * V / (Real.pi * fallingProdLocal m (r + 1)) := by
    intro r hrν
    induction r with
    | zero =>
      intro m hm
      have hm1 : 1 ≤ m := hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      rw [Nat.sub_zero, Polynomial.Chebyshev.chebyshevCosCoeff_def, abs_mul,
        abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      have hosc := Polynomial.Chebyshev.abs_integral_mul_cos_le_of_boundedVariationOn
        (a := 0) (b := Real.pi) (ω := (m : ℝ)) Real.pi_pos.le hm_pos hgν_bv
      rw [mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, mul_zero, mul_zero, sub_self, abs_zero,
        zero_add, mul_zero, zero_add, one_mul] at hosc
      rw [show fallingProdLocal m 1 = (m : ℝ) by simp [fallingProdLocal]]
      calc (2 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, gν θ * Real.cos ((m : ℝ) * θ)|
          ≤ (2 / Real.pi) * ((eVariationOn gν (Set.Icc 0 Real.pi)).toReal / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hosc (by positivity)
        _ ≤ (2 / Real.pi) * (V / (m : ℝ)) := by gcongr
        _ = 2 * V / (Real.pi * (m : ℝ)) := by ring
    | succ r ihr =>
      intro m hm
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hstep_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasDerivWithinAt (iteratedDerivWithin (ν - (r + 1)) f (Set.Icc (-1) 1))
            (iteratedDerivWithin (ν - r) f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · simpa using hderiv_top
        · intro x hx
          have hdiff : DifferentiableOn ℝ
              (iteratedDerivWithin (ν - (r + 1)) f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
            hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (by omega)) hu
          rw [show ν - r = ν - (r + 1) + 1 by omega, iteratedDerivWithin_succ]
          exact (hdiff x hx).hasDerivWithinAt
      have hstep_int : IntervalIntegrable
          (fun θ ↦ iteratedDerivWithin (ν - r) f (Set.Icc (-1) 1) (Real.cos θ))
          MeasureTheory.volume 0 Real.pi := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · rw [Nat.sub_zero]
          exact hgν_bv.intervalIntegrable (by rw [Set.uIcc_of_le Real.pi_pos.le])
        · exact ((hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (by omega)) hu
            ).comp_continuous Real.continuous_cos
              fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).intervalIntegrable _ _
      rw [Polynomial.Chebyshev.chebyshevCosCoeff_eq_sub_of_hasDerivWithinAt
          hstep_deriv hstep_int hm1, abs_div,
        abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      have hb1 := ihr (Nat.le_of_succ_le hrν) (m - 1) (by omega)
      have hb2 := ihr (Nat.le_of_succ_le hrν) (m + 1) (by omega)
      have hfp_lo : 0 < fallingProdLocal (m - 1) (r + 1) := fallingProdLocal_pos (by omega)
      have hfp_mono : fallingProdLocal (m - 1) (r + 1) ≤ fallingProdLocal (m + 1) (r + 1) :=
        fallingProdLocal_mono_left (by omega) (r + 1)
      have hb2' := hb2.trans (by gcongr : _ ≤ 2 * V / (Real.pi * fallingProdLocal (m - 1) (r + 1)))
      have htri : |Polynomial.Chebyshev.chebyshevCosCoeff
            (iteratedDerivWithin (ν - r) f (Set.Icc (-1) 1)) (m - 1) -
          Polynomial.Chebyshev.chebyshevCosCoeff
            (iteratedDerivWithin (ν - r) f (Set.Icc (-1) 1)) (m + 1)| ≤
          4 * V / (Real.pi * fallingProdLocal (m - 1) (r + 1)) :=
        (abs_sub _ _).trans ((add_le_add hb1 hb2').trans_eq (by ring))
      exact (div_le_div_of_nonneg_right htri (by positivity)).trans_eq (by
        rw [fallingProdLocal_succ_left m (r + 1)]
        field_simp [Real.pi_ne_zero, hm_pos.ne', hfp_lo.ne']; ring)
  have hfp_bd : |chebyshevCoeff f k| ≤ 2 * V / (Real.pi * fallingProdLocal k (ν + 1)) := by
    have hk0 : k ≠ 0 := by omega
    rw [chebyshevCoeff_eq_cosCoeff]
    simp only [hk0, ↓reduceIte]
    simpa only [Nat.sub_self, iteratedDerivWithin_zero] using hcoeff_bd ν le_rfl k hk
  have hpow_le_fp : ((k - ν : ℕ) : ℝ) ^ (ν + 1) ≤ fallingProdLocal k (ν + 1) := by
    rw [fallingProdLocal]
    calc ((k - ν : ℕ) : ℝ) ^ (ν + 1)
        = ∏ _i ∈ Finset.range (ν + 1), ((k - ν : ℕ) : ℝ) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range (ν + 1), ((k - i : ℕ) : ℝ) := by
            gcongr with i hi
            rw [Finset.mem_range] at hi
            omega
  have hpow_pos : (0 : ℝ) < ((k - ν : ℕ) : ℝ) ^ (ν + 1) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  exact hfp_bd.trans (by gcongr)

/-- **Trefethen's algebraic convergence rate** for Chebyshev--Lobatto interpolation of
$C^{\nu-1}$ functions whose $\nu$-th derivative has bounded variation on $[-1, 1]$:
$\|f - p_n\|_{C([-1, 1])} \le C(\nu) V / n^\nu$ for all $n > \nu$. -/
theorem chebyshevInterp_algebraic_rate {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (V : ℝ), 0 ≤ V →
      (hf : ContDiffOn ℝ (ν - 1) f (Set.Icc (-1) 1)) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (iteratedDerivWithin (ν - 1) f (Set.Icc (-1) 1))
          (iteratedDerivWithin ν f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x) →
      eVariationOn (iteratedDerivWithin ν f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) ≤
        ENNReal.ofReal V →
      ∀ n : ℕ, ν < n →
        ‖(⟨fun x ↦ f x.val,
            hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
          lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n)
            ⟨fun x ↦ f x.val,
              hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
          C * V / (n : ℝ) ^ ν := by
  obtain ⟨C, hCpos, hbound⟩ :=
    Polynomial.Chebyshev.exists_norm_sub_clenshawCurtisProjector_le_of_boundedVariation hν
  refine ⟨C, hCpos, fun f V hV hf hderiv hvar n hνn ↦ ?_⟩
  have hnodes : chebyshevNodeSecond n = Polynomial.Chebyshev.clenshawCurtisNode n := by
    funext j
    rw [chebyshevNodeSecond_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  have hproj :
      lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n)
        ⟨fun x ↦ f x.val,
          hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ =
      Polynomial.Chebyshev.clenshawCurtisProjector n
        ⟨fun x ↦ f x.val,
          hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ := by
    rw [lagrangeInterpC_def, Polynomial.Chebyshev.clenshawCurtisProjector_def,
      Lagrange.nodalProjector_def]
    simp only [hnodes]
  rw [hproj]
  exact hbound f V hV hf hderiv hvar n hνn

/-- **Geometric convergence rate** for Chebyshev--Lobatto interpolation of functions with
exponentially decaying Chebyshev coefficients $|a_k(f)| \le M \rho^{-k}$ ($\rho > 1$):
for every $n \ge 1$,
$\|f - p_n\|_{C([-1, 1])} \le \frac{2 M}{\rho - 1} \rho^{-n}$. -/
theorem chebyshevInterp_geometric_rate {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) {M ρ : ℝ} (_hM : 0 ≤ M) (hρ : 1 < ρ)
    (hdecay : ∀ k : ℕ, 1 ≤ k → |chebyshevCoeff f k| ≤ M * ρ ^ (-(k : ℤ)))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) -
      lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n)
        ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
      2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hρ_pos : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom_sum : Summable (fun k : ℕ ↦ M * (ρ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left M
  have hsum_cos : Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f k|) := by
    have hshift : Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f (k + 1)|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff 1).mpr hgeom_sum)
      have h1 := hdecay (k + 1) (by omega)
      rw [chebyshevCoeff_eq_cosCoeff] at h1
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h1
      refine h1.trans_eq ?_
      rw [zpow_neg, zpow_natCast, inv_pow]
    exact (summable_nat_add_iff 1).mp hshift
  have hnodes : chebyshevNodeSecond n = Polynomial.Chebyshev.clenshawCurtisNode n := by
    funext j
    rw [chebyshevNodeSecond_def, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  have hproj :
      lagrangeInterpC (chebyshevNodeSecond n) (chebyshevNodeSecond_mem_Icc n)
        ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ =
      Polynomial.Chebyshev.clenshawCurtisProjector n
        ⟨fun x ↦ f x.val, hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ := by
    rw [lagrangeInterpC_def, Polynomial.Chebyshev.clenshawCurtisProjector_def,
      Lagrange.nodalProjector_def]
    simp only [hnodes]
  rw [hproj]
  have htail := Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le_tsum_chebyshevCosCoeff
    hf hsum_cos hn
  have htsum_le :
      ∑' k : ℕ, |Polynomial.Chebyshev.chebyshevCosCoeff f (k + (n + 1))| ≤
        M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
    have hgeom_tail : Summable (fun k : ℕ ↦ (M * (ρ⁻¹) ^ (n + 1)) * (ρ⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
    have hle : ∑' k : ℕ, |Polynomial.Chebyshev.chebyshevCosCoeff f (k + (n + 1))| ≤
        ∑' k : ℕ, (M * (ρ⁻¹) ^ (n + 1)) * (ρ⁻¹) ^ k := by
      refine ((summable_nat_add_iff (n + 1)).mpr hsum_cos).tsum_le_tsum (fun k ↦ ?_) hgeom_tail
      have h1 := hdecay (k + (n + 1)) (by omega)
      rw [chebyshevCoeff_eq_cosCoeff] at h1
      have hne0 : k + (n + 1) ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at h1
      refine h1.trans_eq ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow, pow_add]; ring
    refine hle.trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt,
      zpow_neg, zpow_natCast, ← inv_pow, pow_succ]
    have hρm1 : ρ - 1 ≠ 0 := by linarith
    field_simp [hρ_pos.ne', hρm1]
  exact htail.trans ((mul_le_mul_of_nonneg_left htsum_le two_pos.le).trans_eq (by ring))

end DecayAndRates

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

/-- Concrete witness: the Lebesgue constant of the 1-point Chebyshev node $\{0\}$ equals $1$,
satisfying both the logarithmic lower and upper bounds tightly. -/
theorem lebesgueConstant_chebyshev_zero_witness :
    lebesgueConstant (chebyshevNodeFirst 0) = 1 := by
  rw [lebesgueConstant_eq_lagrange]
  have hnodes : chebyshevNodeFirst 0 = Polynomial.Chebyshev.chebyshevZeroNode 0 := by
    funext j
    rw [chebyshevNodeFirst_def, Polynomial.Chebyshev.chebyshevZeroNode_def]
  rw [hnodes]
  exact Polynomial.Chebyshev.lebesgueConstant_chebyshevZeroNode_zero

/-- Concrete witness ($n = 2$): discrete Chebyshev aliasing sends $T_3$ to $T_1$ with coefficient
$a_1^{(2)}(T_3) = 1$ (since $3 = 2 \cdot 2 - 1$), while $a_0^{(2)}(T_3) = 0$ and
$a_2^{(2)}(T_3) = 0$. -/
theorem discreteChebyshevCoeff_T_three_two_witness :
    discreteChebyshevCoeff 2 (fun x ↦ (T ℝ 3).eval x) 0 = 0 ∧
      discreteChebyshevCoeff 2 (fun x ↦ (T ℝ 3).eval x) 1 = 1 ∧
      discreteChebyshevCoeff 2 (fun x ↦ (T ℝ 3).eval x) 2 = 0 := by
  have hT3 : (fun x : ℝ ↦ (T ℝ (3 : ℤ)).eval x) = fun x ↦ (T ℝ ((3 : ℕ) : ℤ)).eval x := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hT3, discreteChebyshevCoeff_T (n := 2) (by omega) 3 0, chebyshevEndpointWeight_def]
    norm_num
  · rw [hT3, discreteChebyshevCoeff_T (n := 2) (by omega) 3 1, chebyshevEndpointWeight_def]
    norm_num
  · rw [hT3, discreteChebyshevCoeff_T (n := 2) (by omega) 3 2, chebyshevEndpointWeight_def]
    norm_num

end Witnesses

end NumericalAnalysis.BarycentricChebyshev

end
