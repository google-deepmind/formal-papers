/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Topology.Algebra.Polynomial
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

/-!
# Generalized Gauss–Laguerre Quadrature

Constructs the `n`-point generalized Gauss–Laguerre quadrature rule on `(0, ∞)` with weight
`w_α(x) = x ^ α * exp (-x)` (`-1 < α`) and its rate-rescaled counterpart `x ^ α * exp (-λ * x)`
(`0 < λ`) on the ordered zeros `Polynomial.genLaguerreZero α n` of the generalized Laguerre
polynomial `Polynomial.genLaguerre ℝ α n`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.gaussLaguerreWeight`: unit-rate `n`-point generalized Gauss–Laguerre
  quadrature weights at the ordered zeros `Polynomial.genLaguerreZero α n`.
* `PaperLib.Polynomial.genLaguerreRateZero`, `PaperLib.Polynomial.gaussLaguerreRateWeight`:
  rate-`λ` generalized Gauss–Laguerre quadrature nodes and weights.

## Main results

* `PaperLib.Polynomial.integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight`,
  `PaperLib.Polynomial.integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight_of_natDegree_lt`:
  degree-`(2n - 1)` polynomial exactness of unit-rate generalized Gauss–Laguerre quadrature.
* `PaperLib.Polynomial.gaussLaguerreWeight_eq_integral_basis_sq`,
  `PaperLib.Polynomial.gaussLaguerreWeight_pos`,
  `PaperLib.Polynomial.sum_gaussLaguerreWeight`,
  `PaperLib.Polynomial.gaussLaguerreWeight_one_zero`: Lagrange-squared representation, strict
  positivity, and total mass `Γ(α + 1)` of unit-rate quadrature weights.
* `PaperLib.Polynomial.genLaguerreRateZero_pos`,
  `PaperLib.Polynomial.strictMono_genLaguerreRateZero`,
  `PaperLib.Polynomial.gaussLaguerreRateWeight_pos`,
  `PaperLib.Polynomial.sum_gaussLaguerreRateWeight`,
  `PaperLib.Polynomial.integral_rpow_mul_exp_neg_mul_poly_eq_sum_gaussLaguerre`: strict
  positivity, monotonicity, total mass `Γ(α + 1) / λ ^ (α + 1)`, and polynomial exactness of
  rate-`λ` generalized Gauss–Laguerre quadrature.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, doi:10.1093/oso/9780198506720.001.0001.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
* C. L. Frenzen and R. Wong, *Uniform asymptotic expansions of Laguerre polynomials*, SIAM J.
  Math. Anal. 19 (1988), 1232–1248, doi:10.1137/0519087.
* J. S. Dehesa, R. J. Yáñez, A. I. Aptekarev, and V. Buyarov, *Strong asymptotics of Laguerre
  polynomials and information entropies of two-dimensional harmonic oscillator and one-dimensional
  Coulomb potentials*, J. Math. Phys. 39 (1998), 3050–3060, doi:10.1063/1.532238.
* Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, George Em Karniadakis, *Tackling the Curse of
  Dimensionality in Fractional and Tempered Fractional PDEs with Physics-Informed Neural
  Networks*, arXiv:2406.11708 (2024) (source licensed under CC BY 4.0).

## Tags

Gauss–Laguerre quadrature, generalized Laguerre polynomials, numerical integration,
orthogonal polynomials
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace PaperLib.Polynomial

section LaguerreWeightAndQuadrature

private def laguerreWeight (α x : ℝ) : ℝ :=
  x ^ α * Real.exp (-x)

private lemma laguerreWeight_def (α x : ℝ) :
    laguerreWeight α x = x ^ α * Real.exp (-x) :=
  rfl

private lemma laguerreWeight_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < laguerreWeight α x :=
  mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos (-x))

private lemma integrableOn_laguerreWeight_mul_poly {α : ℝ} (hα : -1 < α) (p : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ laguerreWeight α x * p.eval x) (Set.Ioi 0) := by
  refine (integrableOn_poly_mul_laguerreWeight hα p).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [laguerreWeight_def]
  ring

private lemma integral_laguerreWeight_mul_pos_of_nonneg {α : ℝ} {f : ℝ → ℝ}
    (hint : IntegrableOn (fun x : ℝ ↦ laguerreWeight α x * f x) (Set.Ioi 0))
    (hfcont : Continuous f) (hfnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    (hfpos : ∃ c ∈ Set.Ioi (0 : ℝ), 0 < f c) :
    0 < ∫ x in Set.Ioi (0 : ℝ), laguerreWeight α x * f x := by
  let g : ℝ → ℝ := fun x ↦ laguerreWeight α x * f x
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx ↦ mul_nonneg (laguerreWeight_pos α hx).le (hfnonneg x hx)
  rcases hfpos with ⟨c, hc, hfc⟩
  have hlag_cont : ContinuousOn (laguerreWeight α) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hgcont : ContinuousOn g (Set.Ioi (0 : ℝ)) := hlag_cont.mul hfcont.continuousOn
  let U : Set ℝ := Set.Ioi (0 : ℝ) ∩ g ⁻¹' Set.Ioi 0
  have hUopen : IsOpen U := hgcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hUne : U.Nonempty := ⟨c, hc, mul_pos (laguerreWeight_pos α hc) hfc⟩
  have hUsub : U ⊆ Function.support g ∩ Set.Ioi (0 : ℝ) := fun x hx ↦
    ⟨Function.mem_support.mpr (ne_of_gt hx.2), hx.1⟩
  have hsupp_pos : 0 < volume (Function.support g ∩ Set.Ioi (0 : ℝ)) :=
    (hUopen.measure_pos volume hUne).trans_le (measure_mono hUsub)
  exact (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).2 hsupp_pos

/-- The `j`-th generalized Gauss–Laguerre quadrature weight on `n` nodes, defined as the
`(x ^ α * Real.exp (-x))`-weighted integral over `(0, ∞)` of the `j`-th Lagrange basis polynomial
at the ordered zeros `genLaguerreZero α n`. -/
@[expose] def gaussLaguerreWeight (α : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (x ^ α * Real.exp (-x)) * (Lagrange.basis Finset.univ (genLaguerreZero α n) j).eval x

/-- Definitional expansion of `PaperLib.Polynomial.gaussLaguerreWeight`. -/
theorem gaussLaguerreWeight_def (α : ℝ) (n : ℕ) (j : Fin n) :
    gaussLaguerreWeight α n j =
      ∫ x in Set.Ioi (0 : ℝ),
        (x ^ α * Real.exp (-x)) * (Lagrange.basis Finset.univ (genLaguerreZero α n) j).eval x :=
  rfl

/-- **Generalized Gauss–Laguerre quadrature exactness**: for `-1 < α` and any real polynomial `p`
of degree `< 2 * n`, the weighted integral of `p` against `x ^ α * Real.exp (-x)` on `(0, ∞)`
equals the `n`-point Gauss–Laguerre quadrature sum on `genLaguerreZero α n`. -/
theorem integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight {α : ℝ} (hα : -1 < α)
    (n : ℕ) {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in Set.Ioi (0 : ℝ), (x ^ α * Real.exp (-x)) * p.eval x =
      ∑ j : Fin n, gaussLaguerreWeight α n j * p.eval (genLaguerreZero α n j) := by
  -- Step 1: Divide `p` by `P = genLaguerre ℝ α n` and show the `P * q` integral vanishes.
  let P := genLaguerre ℝ α n
  have hPne : P ≠ 0 := genLaguerre_ne_zero ℝ α n
  have hPdeg : P.degree = (n : ℕ) := degree_genLaguerre ℝ α n
  let q := p / P
  let r := p % P
  have hp_div : P * q + r = p := EuclideanDomain.div_add_mod p P
  have hr_deg : r.degree < (n : ℕ) := by
    simpa [hPdeg] using degree_mod_lt p hPne
  have hPq_int : ∫ x in Set.Ioi (0 : ℝ), laguerreWeight α x * (P * q).eval x = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq_deg : q.natDegree < n := by
        have hPq_eq : P * q = p - r := eq_sub_of_add_eq hp_div
        have hr2n : r.degree < (2 * n : ℕ) :=
          lt_of_lt_of_le hr_deg (by exact_mod_cast (by omega : n ≤ 2 * n))
        have hPq_lt : (P * q).degree < (2 * n : ℕ) := by
          rw [hPq_eq]
          exact (degree_sub_le p r).trans_lt (max_lt hp hr2n)
        rw [degree_mul, hPdeg, degree_eq_natDegree hq0] at hPq_lt
        have hnat : n + q.natDegree < 2 * n := by exact_mod_cast hPq_lt
        omega
      have hcongr : (fun x ↦ laguerreWeight α x * (P * q).eval x) =
          fun x ↦ q.eval x * P.eval x * (x ^ α * Real.exp (-x)) := by
        ext x; simp only [laguerreWeight_def, eval_mul]; ring
      rw [hcongr]
      exact integral_poly_mul_genLaguerre_eq_zero hα hq_deg
  -- Step 2: Express the remainder `r` by Lagrange interpolation on `genLaguerreZero α n`.
  have hinj : Set.InjOn (genLaguerreZero α n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_genLaguerreZero hα n).injective.injOn
  have hr_interp : r = ∑ j : Fin n,
      C (p.eval (genLaguerreZero α n j)) * Lagrange.basis Finset.univ (genLaguerreZero α n) j := by
    have hr_card : r.degree < #(Finset.univ : Finset (Fin n)) := by simpa using hr_deg
    rw [Lagrange.eq_interpolate_of_eval_eq (fun j ↦ p.eval (genLaguerreZero α n j)) hinj hr_card]
    · rfl
    · intro j _
      have hev := congrArg (eval (genLaguerreZero α n j)) hp_div
      simp only [eval_add, eval_mul, P, eval_genLaguerreZero hα n j, zero_mul, zero_add] at hev
      exact hev
  -- Step 3: Split the integral `p = P * q + r` and integrate termwise over the Lagrange basis.
  have hsplit : (fun x ↦ (x ^ α * Real.exp (-x)) * p.eval x) =
      fun x ↦ laguerreWeight α x * (P * q).eval x + laguerreWeight α x * r.eval x := by
    ext x; rw [← hp_div, eval_add, mul_add]; rfl
  have hintPq : IntegrableOn (fun x ↦ laguerreWeight α x * (P * q).eval x) (Set.Ioi 0) :=
    integrableOn_laguerreWeight_mul_poly hα (P * q)
  have hintr : IntegrableOn (fun x ↦ laguerreWeight α x * r.eval x) (Set.Ioi 0) :=
    integrableOn_laguerreWeight_mul_poly hα r
  rw [hsplit, integral_add hintPq hintr, hPq_int, zero_add]
  have hr_fun : (fun x ↦ laguerreWeight α x * r.eval x) =
      fun x ↦ ∑ j : Fin n, p.eval (genLaguerreZero α n j) *
        (laguerreWeight α x * (Lagrange.basis Finset.univ (genLaguerreZero α n) j).eval x) := by
    ext x
    rw [hr_interp, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C]; ring
  rw [hr_fun, integral_finsetSum]
  · refine sum_congr rfl fun j _ ↦ ?_
    simp only [laguerreWeight_def]
    rw [integral_const_mul, ← gaussLaguerreWeight_def, mul_comm]
  · intro j _
    exact (integrableOn_laguerreWeight_mul_poly hα
      (Lagrange.basis Finset.univ (genLaguerreZero α n) j)).const_mul _

/-- Convenience corollary of `integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight` phrased via
`Polynomial.natDegree`. -/
theorem integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight_of_natDegree_lt {α : ℝ}
    (hα : -1 < α) {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ x in Set.Ioi (0 : ℝ), (x ^ α * Real.exp (-x)) * p.eval x =
      ∑ j : Fin n, gaussLaguerreWeight α n j * p.eval (genLaguerreZero α n j) :=
  integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight hα n
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))

/-- Every generalized Gauss–Laguerre quadrature weight equals the `(x ^ α * Real.exp (-x))`-weighted
`L²` norm squared of the corresponding Lagrange basis polynomial on `genLaguerreZero α n`. -/
theorem gaussLaguerreWeight_eq_integral_basis_sq {α : ℝ} (hα : -1 < α) (n : ℕ) (j : Fin n) :
    gaussLaguerreWeight α n j =
      ∫ x in Set.Ioi (0 : ℝ),
        (x ^ α * Real.exp (-x)) *
          (Lagrange.basis Finset.univ (genLaguerreZero α n) j).eval x ^ 2 := by
  let L := Lagrange.basis Finset.univ (genLaguerreZero α n) j
  have hinj : Set.InjOn (genLaguerreZero α n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_genLaguerreZero hα n).injective.injOn
  have hLdeg : L.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (mem_univ j)
  have hdeg : (L ^ 2).degree < (2 * n : ℕ) := by
    have hn : 0 < n := Fin.pos j
    rw [sq, degree_mul, hLdeg]
    exact_mod_cast (by omega : (n - 1) + (n - 1) < 2 * n)
  have hquad := integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight hα n hdeg
  have heval : (fun x ↦ (x ^ α * Real.exp (-x)) * (L ^ 2).eval x) =
      fun x ↦ laguerreWeight α x * L.eval x ^ 2 := by
    ext x; simp [eval_pow, laguerreWeight_def]
  rw [heval] at hquad
  simp only [← laguerreWeight_def]
  rw [hquad, Finset.sum_eq_single j]
  · simp [L, eval_pow, Lagrange.eval_basis_self hinj (mem_univ j)]
  · intro i _ hij
    rw [eval_pow, Lagrange.eval_basis_of_ne hij.symm (mem_univ i), zero_pow two_ne_zero, mul_zero]
  · intro hj; exact absurd (mem_univ j) hj

/-- Strict positivity of every generalized Gauss–Laguerre quadrature weight for `-1 < α`. -/
theorem gaussLaguerreWeight_pos {α : ℝ} (hα : -1 < α) (n : ℕ) (j : Fin n) :
    0 < gaussLaguerreWeight α n j := by
  rw [gaussLaguerreWeight_eq_integral_basis_sq hα n j]
  let L := Lagrange.basis Finset.univ (genLaguerreZero α n) j
  have hinj : Set.InjOn (genLaguerreZero α n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_genLaguerreZero hα n).injective.injOn
  have hint : IntegrableOn (fun x : ℝ ↦ laguerreWeight α x * L.eval x ^ 2) (Set.Ioi 0) :=
    (integrableOn_laguerreWeight_mul_poly hα (L ^ 2)).congr_fun
      (fun x _ ↦ by simp [eval_pow]) measurableSet_Ioi
  refine integral_laguerreWeight_mul_pos_of_nonneg hint (L.continuous.pow 2)
    (fun x _ ↦ sq_nonneg _) ⟨genLaguerreZero α n j, genLaguerreZero_pos hα n j, ?_⟩
  rw [Lagrange.eval_basis_self hinj (mem_univ j)]
  norm_num

/-- Total mass of the generalized Gauss–Laguerre quadrature weights for `1 ≤ n` and `-1 < α`:
`∑ j, gaussLaguerreWeight α n j = Real.Gamma (α + 1)`. -/
theorem sum_gaussLaguerreWeight {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussLaguerreWeight α n j = Real.Gamma (α + 1) := by
  have hdeg : (1 : ℝ[X]).degree < (2 * n : ℕ) := by
    rw [degree_one]
    exact_mod_cast (by omega : 0 < 2 * n)
  have hquad := integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight hα n hdeg
  simp only [eval_one, mul_one] at hquad
  rw [← hquad]
  have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (r := 1) (by linarith) one_pos
  rw [div_one, Real.one_rpow, one_mul] at hΓ
  rw [← hΓ]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [one_mul, add_sub_cancel_right]

/-- Single-node generalized Gauss–Laguerre weight
`gaussLaguerreWeight α 1 0 = Real.Gamma (α + 1)`. -/
theorem gaussLaguerreWeight_one_zero {α : ℝ} (hα : -1 < α) :
    gaussLaguerreWeight α 1 0 = Real.Gamma (α + 1) := by
  simpa only [Fin.sum_univ_one] using sum_gaussLaguerreWeight hα le_rfl

/-! ### Rate-Rescaled Generalized Gauss–Laguerre Quadrature -/

/-- Rate-`λ` generalized Gauss–Laguerre quadrature node `genLaguerreZero α n j / λ`. -/
@[expose] def genLaguerreRateZero (α lam : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  genLaguerreZero α n j / lam

/-- Definitional expansion of `PaperLib.Polynomial.genLaguerreRateZero`. -/
theorem genLaguerreRateZero_def (α lam : ℝ) (n : ℕ) (j : Fin n) :
    genLaguerreRateZero α lam n j = genLaguerreZero α n j / lam :=
  rfl

/-- Rate-`λ` generalized Gauss–Laguerre quadrature weight
`λ ^ (-(α + 1)) * gaussLaguerreWeight α n j`. -/
@[expose] def gaussLaguerreRateWeight (α lam : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  lam ^ (-(α + 1)) * gaussLaguerreWeight α n j

/-- Definitional expansion of `PaperLib.Polynomial.gaussLaguerreRateWeight`. -/
theorem gaussLaguerreRateWeight_def (α lam : ℝ) (n : ℕ) (j : Fin n) :
    gaussLaguerreRateWeight α lam n j = lam ^ (-(α + 1)) * gaussLaguerreWeight α n j :=
  rfl

/-- At unit rate `λ = 1`, `genLaguerreRateZero α 1 n j` reduces to `genLaguerreZero α n j`. -/
@[simp]
theorem genLaguerreRateZero_one (α : ℝ) (n : ℕ) (j : Fin n) :
    genLaguerreRateZero α 1 n j = genLaguerreZero α n j := by
  simp [genLaguerreRateZero_def]

/-- At unit rate `λ = 1`, `gaussLaguerreRateWeight α 1 n j` reduces to
`gaussLaguerreWeight α n j`. -/
@[simp]
theorem gaussLaguerreRateWeight_one (α : ℝ) (n : ℕ) (j : Fin n) :
    gaussLaguerreRateWeight α 1 n j = gaussLaguerreWeight α n j := by
  simp [gaussLaguerreRateWeight_def]

/-- Strict positivity of every rate-`λ` Gauss–Laguerre node for `-1 < α` and `0 < λ`. -/
theorem genLaguerreRateZero_pos {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (n : ℕ) (j : Fin n) :
    0 < genLaguerreRateZero α lam n j :=
  div_pos (genLaguerreZero_pos hα n j) hlam

/-- Strict monotonicity of the rate-`λ` Gauss–Laguerre nodes for `-1 < α` and `0 < λ`. -/
theorem strictMono_genLaguerreRateZero {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (n : ℕ) :
    StrictMono (genLaguerreRateZero α lam n) := fun _ _ hij ↦
  div_lt_div_of_pos_right (strictMono_genLaguerreZero hα n hij) hlam

/-- Strict positivity of every rate-`λ` Gauss–Laguerre weight for `-1 < α` and `0 < λ`. -/
theorem gaussLaguerreRateWeight_pos {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (n : ℕ) (j : Fin n) :
    0 < gaussLaguerreRateWeight α lam n j :=
  mul_pos (Real.rpow_pos_of_pos hlam _) (gaussLaguerreWeight_pos hα n j)

/-- Total mass of the rate-`λ` generalized Gauss–Laguerre weights for `1 ≤ n`, `-1 < α`, and
`0 < λ`: `∑ j, gaussLaguerreRateWeight α lam n j = Real.Gamma (α + 1) / lam ^ (α + 1)`. -/
theorem sum_gaussLaguerreRateWeight {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, gaussLaguerreRateWeight α lam n j = Real.Gamma (α + 1) / lam ^ (α + 1) := by
  simp_rw [gaussLaguerreRateWeight_def, ← Finset.mul_sum]
  rw [sum_gaussLaguerreWeight hα hn, Real.rpow_neg hlam.le, inv_mul_eq_div]

/-- **Rate-rescaled generalized Gauss–Laguerre quadrature exactness**: for `-1 < α`, `0 < λ`, and
any polynomial `p : ℝ[X]` of degree `< 2 * n`,
`∫ x in Set.Ioi 0, x ^ α * Real.exp (-λ * x) * p.eval x` equals the `n`-point quadrature sum
`∑ j : Fin n, gaussLaguerreRateWeight α lam n j * p.eval (genLaguerreRateZero α lam n j)`. -/
theorem integral_rpow_mul_exp_neg_mul_poly_eq_sum_gaussLaguerre {α lam : ℝ}
    (hα : -1 < α) (hlam : 0 < lam) (n : ℕ) {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-lam * x) * p.eval x =
      ∑ j : Fin n, gaussLaguerreRateWeight α lam n j * p.eval (genLaguerreRateZero α lam n j) := by
  -- Step 1: Bound the degree of the rescaled polynomial `Q(X) = p(lam⁻¹ * X)`.
  let L : ℝ[X] := C lam⁻¹ * X
  let Q : ℝ[X] := p.comp L
  have hQ_deg : Q.degree < (2 * n : ℕ) := by
    by_cases hp0 : p = 0
    · simpa [Q, hp0] using hp
    · rw [degree_eq_natDegree hp0] at hp
      have hp_lt : p.natDegree < 2 * n := by exact_mod_cast hp
      refine degree_le_natDegree.trans_lt ?_
      have hL_deg : L.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
      rw [natDegree_comp]
      have hle : p.natDegree * L.natDegree ≤ p.natDegree :=
        (Nat.mul_le_mul_left _ hL_deg).trans_eq (Nat.mul_one _)
      exact_mod_cast hle.trans_lt hp_lt
  -- Step 2: Change variables `x = lam⁻¹ * u` on `(0, ∞)` and apply the unit-rate quadrature rule.
  have hcov : ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-lam * x) * p.eval x =
      lam ^ (-(α + 1)) * ∫ u in Set.Ioi (0 : ℝ), (u ^ α * Real.exp (-u)) * Q.eval u := by
    have himg : (fun u : ℝ ↦ lam⁻¹ * u) '' Set.Ioi 0 = Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ mul_pos (inv_pos.mpr hlam) hu,
        fun hx ↦ ⟨lam * x, mul_pos hlam hx, inv_mul_cancel_left₀ hlam.ne' x⟩⟩
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun u : ℝ ↦ lam⁻¹ * u) lam⁻¹ (Set.Ioi 0) u :=
      fun u _ ↦ (((hasDerivAt_id u).const_mul lam⁻¹).congr_deriv (mul_one _)).hasDerivWithinAt
    have hinj : Set.InjOn (fun u : ℝ ↦ lam⁻¹ * u) (Set.Ioi (0 : ℝ)) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hlam.ne') h
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      abs_of_pos (inv_pos.mpr hlam), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    simp only [smul_eq_mul, Q, L, eval_comp, eval_mul, eval_C, eval_X]
    rw [Real.mul_rpow (inv_nonneg.mpr hlam.le) hu.le, Real.inv_rpow hlam.le,
      show -lam * (lam⁻¹ * u) = -u by field_simp [hlam.ne'],
      Real.rpow_neg hlam.le, Real.rpow_add hlam, Real.rpow_one, mul_inv]
    ring
  rw [hcov, integral_laguerreWeight_mul_eq_sum_gaussLaguerreWeight hα n hQ_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQnode : Q.eval (genLaguerreZero α n j) = p.eval (genLaguerreRateZero α lam n j) := by
    simp only [Q, L, eval_comp, eval_mul, eval_C, eval_X, genLaguerreRateZero_def]
    congr 1; ring
  rw [hQnode, gaussLaguerreRateWeight_def, mul_assoc]

end LaguerreWeightAndQuadrature

end PaperLib.Polynomial
