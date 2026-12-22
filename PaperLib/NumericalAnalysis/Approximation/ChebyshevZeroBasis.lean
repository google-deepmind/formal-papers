module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev-Zero Lagrange Basis Expansion, Odd-Factor Nesting, and Bivariate Tensor Interpolation

This module develops reusable algebraic and trigonometric infrastructure for nodal polynomial
interpolation at first-kind Chebyshev zeros and tensor-product grids:

1. **Chebyshev-series and trigonometric expansion of fundamental Lagrange polynomials**: closed-form
   representation of the $(n + 1)$ fundamental Lagrange polynomials at `chebyshevZeroNode n` in
   the Chebyshev basis $\{T_r\}_{r=0}^n$ and exact cosine-sum formulas on $[-1, 1]$ and at
   arbitrary first-kind Chebyshev nodes `chebyshevZeroNode N k`.
2. **Odd-factor nesting of Chebyshev zero grids**: order-preserving index embeddings and exact node
   identities showing that the $(N + 1)$-point first-kind Chebyshev zero grid embeds into the
   $(s(N + 1))$-point first-kind Chebyshev zero grid whenever $s = 2l + 1$ is odd.
3. **Bivariate tensor-product Lagrange interpolation and matrix factorization**: multivariate
   interpolants `Lagrange.tensorInterpolate2D` over any field $F$, nodal Kronecker recovery,
   constant reproduction, evaluation matrices `Lagrange.evalMatrix`, and the two-sided matrix
   factorization $M_{\mathrm{grid}} = E_x^{\mathsf{T}} A E_y$.
4. **Failure of even-factor nesting**: a counterexample showing that even scale factors $s = 2$
   ($N = 0, n = 1$) fail to nest first-kind Chebyshev zero nodes.

## Main declarations

* `Polynomial.Chebyshev.chebyshevZeroLagrangePoly`,
  `Polynomial.Chebyshev.chebyshevZeroLagrangePoly_def`,
  `Polynomial.Chebyshev.degree_chebyshevZeroLagrangePoly_lt`,
  `Polynomial.Chebyshev.eval_chebyshevZeroLagrangePoly_cos`: explicit Chebyshev expansion of the
  $j$-th fundamental Lagrange polynomial at `chebyshevZeroNode n`, its degree bound $< n + 1$, and
  its cosine evaluation formula.
* `Polynomial.Chebyshev.chebyshevZeroLagrangeBasis_eq_chebyshevZeroLagrangePoly`,
  `Polynomial.Chebyshev.eval_chebyshevZeroLagrangeBasis_cos`,
  `Polynomial.Chebyshev.eval_chebyshevZeroLagrangeBasis_chebyshevZeroNode`: identification of
  `Lagrange.basis Finset.univ (chebyshevZeroNode n) j` with `chebyshevZeroLagrangePoly n j` and
  exact trigonometric evaluation formulas at $\cos t$ and `chebyshevZeroNode N k`.
* `Polynomial.Chebyshev.chebyshevZeroOddEmbed`,
  `Polynomial.Chebyshev.chebyshevZeroOddEmbed_def`,
  `Polynomial.Chebyshev.chebyshevZeroOddEmbed_val`,
  `Polynomial.Chebyshev.injective_chebyshevZeroOddEmbed`,
  `Polynomial.Chebyshev.chebyshevZeroNode_odd_mul`,
  `Polynomial.Chebyshev.chebyshevZeroNode_odd_eq`,
  `Polynomial.Chebyshev.injective_chebyshevZeroOddIndex`: injective odd-factor index embedding
  and exact nesting identities for first-kind Chebyshev zero nodes.
* `Lagrange.tensorInterpolate2D`, `Lagrange.tensorInterpolate2D_def`,
  `Lagrange.eval_tensorInterpolate2D`, `Lagrange.eval_tensorInterpolate2D_node`,
  `Lagrange.tensorInterpolate2D_const`: bivariate tensor-product Lagrange interpolant over a
  field $F$, pointwise evaluation formula, nodal interpolation identity, and constant reproduction.
* `Lagrange.evalMatrix`, `Lagrange.evalMatrix_def`, `Lagrange.evalMatrix_apply`,
  `Lagrange.evalMatrix_self`, `Lagrange.tensorInterpolate2D_grid_eq_transpose_mul`: univariate
  Lagrange evaluation matrix and two-sided matrix factorization of tensor-product grid values.
* `Polynomial.Chebyshev.not_chebyshevZeroNode_even_mul`: counterexample showing that the even
  scale factor $s = 2$ fails to nest first-kind Chebyshev zero nodes.

## References

* Donatella Occorsio, Giuliana Ramella, Woula Themistoclakis, *Lagrange-Chebyshev Interpolation
  for image resizing*, arXiv:2109.03779 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Matrix

namespace Polynomial.Chebyshev

/-! ### Chebyshev expansion of fundamental Lagrange polynomials at first-kind Chebyshev zeros -/

/-- Explicit degree-$n$ Chebyshev polynomial expansion of the $j$-th fundamental Lagrange basis
polynomial associated with the $(n + 1)$ first-kind Chebyshev zero nodes `chebyshevZeroNode n`:
$$P_{n,j}(x) = \frac{2}{n + 1}\left(\frac{1}{2} T_0(x) +
\sum_{r=1}^n \cos\!\left(\frac{(2j + 1)r\pi}{2(n + 1)}\right) T_r(x)\right).$$ -/
noncomputable def chebyshevZeroLagrangePoly (n : ℕ) (j : Fin (n + 1)) : ℝ[X] :=
  (2 / ((n : ℝ) + 1)) •
    ((1 / 2 : ℝ) • T ℝ 0 +
      ∑ r ∈ Finset.Icc 1 n,
        Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) •
          T ℝ r)

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevZeroLagrangePoly`. -/
theorem chebyshevZeroLagrangePoly_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevZeroLagrangePoly n j =
      (2 / ((n : ℝ) + 1)) •
        ((1 / 2 : ℝ) • T ℝ 0 +
          ∑ r ∈ Finset.Icc 1 n,
            Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) •
              T ℝ r) := by
  rfl

/-- Every Chebyshev-expanded Lagrange polynomial `chebyshevZeroLagrangePoly n j` has degree
strictly less than $n + 1$. -/
theorem degree_chebyshevZeroLagrangePoly_lt (n : ℕ) (j : Fin (n + 1)) :
    (chebyshevZeroLagrangePoly n j).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [chebyshevZeroLagrangePoly_def]
  refine (Polynomial.degree_smul_le _ _).trans_lt ?_
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (Polynomial.degree_smul_le _ _).trans_lt ?_
    exact (degree_T_le (R := ℝ) 0).trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos n))
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ))]
    intro r hr
    refine (Polynomial.degree_smul_le _ _).trans_lt ?_
    exact (degree_T_le (R := ℝ) r).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2))

/-- Trigonometric cosine evaluation formula for `Polynomial.Chebyshev.chebyshevZeroLagrangePoly`. -/
@[simp, grind =]
theorem eval_chebyshevZeroLagrangePoly_cos (n : ℕ) (j : Fin (n + 1)) (t : ℝ) :
    (chebyshevZeroLagrangePoly n j).eval (Real.cos t) =
      (2 / ((n : ℝ) + 1)) *
        (1 / 2 +
          ∑ r ∈ Finset.Icc 1 n,
            Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) *
              Real.cos ((r : ℝ) * t)) := by
  rw [chebyshevZeroLagrangePoly_def]
  simp only [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_finsetSum, smul_eq_mul]
  have hT0 : (T ℝ 0).eval (Real.cos t) = 1 := by simp
  rw [hT0, mul_one]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [T_real_cos, Int.cast_natCast]

private lemma sin_half_mul_dirichlet_cos_sum (n : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * θ)) =
      Real.sin (((n : ℝ) + 1 / 2) * θ) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    rw [hempty]
    simp
    ring_nf
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hstep :
        Real.sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * θ) - Real.sin (((n : ℝ) + 1 / 2) * θ) =
          2 * Real.sin (θ / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
      rw [Real.sin_sub_sin]
      have hsub : (((n + 1 : ℕ) + 1 / 2 : ℝ) * θ - ((n : ℝ) + 1 / 2) * θ) / 2 = θ / 2 := by
        push_cast
        ring
      have hadd : (((n + 1 : ℕ) + 1 / 2 : ℝ) * θ + ((n : ℝ) + 1 / 2) * θ) / 2 =
          ((n + 1 : ℕ) : ℝ) * θ := by
        push_cast
        ring
      rw [hsub, hadd]
    calc
      Real.sin (θ / 2) *
          (1 + 2 * ((∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * θ)) +
            Real.cos (((n + 1 : ℕ) : ℝ) * θ)))
        = Real.sin (θ / 2) * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * θ)) +
            2 * Real.sin (θ / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by ring
      _ = Real.sin (((n : ℝ) + 1 / 2) * θ) +
            (Real.sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * θ) - Real.sin (((n : ℝ) + 1 / 2) * θ)) := by
          rw [ih, hstep]
      _ = Real.sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * θ) := by ring

private lemma dirichlet_cos_sum_int_mul_pi_div (n : ℕ) (m : ℤ) (hm0 : m ≠ 0)
    (hm_abs : m.natAbs ≤ 2 * n + 1) :
    1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * ((m : ℝ) * Real.pi / ((n : ℝ) + 1))) =
      -((m.negOnePow : ℤ) : ℝ) := by
  let θ : ℝ := (m : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hu_eq : θ / 2 = (m : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) := by
    dsimp [θ]
    field_simp [hn1_ne]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    rw [hu_eq]
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hm_pos' : 1 ≤ -m := by omega
      have hm_le' : -m ≤ 2 * n + 1 := by omega
      have h1R : (1 : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast hm_pos'
      have hleR : ((-m : ℤ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hm_le'
      have hu'_pos : 0 < ((-m : ℤ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
      have hu'_lt : ((-m : ℤ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) < Real.pi := by
        rw [div_lt_iff₀ hden_pos]
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (((-m : ℤ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) :=
        Real.sin_pos_of_pos_of_lt_pi hu'_pos hu'_lt
      have hneg_arg : (m : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) =
          -(((-m : ℤ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) := by
        push_cast
        ring
      rw [hneg_arg, Real.sin_neg]
      linarith
    · exact absurd rfl hm0
    · have hm_pos' : 1 ≤ m := by omega
      have hm_le' : m ≤ 2 * n + 1 := by omega
      have h1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos'
      have hleR : (m : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hm_le'
      have hu_pos : 0 < (m : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
      have hu_lt : (m : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) < Real.pi := by
        rw [div_lt_iff₀ hden_pos]
        nlinarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt).ne'
  apply mul_left_cancel₀ hsin_ne
  change Real.sin (θ / 2) * (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * θ)) =
    Real.sin (θ / 2) * (-((m.negOnePow : ℤ) : ℝ))
  rw [sin_half_mul_dirichlet_cos_sum n θ]
  have hang : ((n : ℝ) + 1 / 2) * θ = (m : ℝ) * Real.pi - θ / 2 := by
    dsimp [θ]
    field_simp [hn1_ne]
    ring
  rw [hang, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub, Real.cos_int_mul_pi,
    Int.cast_negOnePow]
  ring

/-- **Chebyshev-series identity for first-kind Chebyshev Lagrange basis polynomials**: for every
$n \in \mathbb{N}$ and $j \in \mathrm{Fin}(n + 1)$, the fundamental Lagrange polynomial
`Lagrange.basis Finset.univ (chebyshevZeroNode n) j` equals `chebyshevZeroLagrangePoly n j`. -/
theorem chebyshevZeroLagrangeBasis_eq_chebyshevZeroLagrangePoly (n : ℕ) (j : Fin (n + 1)) :
    Lagrange.basis Finset.univ (chebyshevZeroNode n) j = chebyshevZeroLagrangePoly n j := by
  have hdegL :
      (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).degree <
        ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Lagrange.degree_basis (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hdegR :
      (chebyshevZeroLagrangePoly n j).degree <
        ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_chebyshevZeroLagrangePoly_lt n j
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (injective_chebyshevZeroNode n).injOn hdegL hdegR fun k _ ↦ ?_
  rw [chebyshevZeroNode_def n k, eval_chebyshevZeroLagrangePoly_cos]
  let θj : ℝ := ((2 * (j : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))
  let θk : ℝ := ((2 * (k : ℝ) + 1) * Real.pi) / (2 * ((n : ℝ) + 1))
  have hden_ne : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hprod :
      ∑ r ∈ Finset.Icc 1 n,
          Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) *
            Real.cos ((r : ℝ) * (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))) =
        (∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj - θk))) / 2 +
          (∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj + θk))) / 2 := by
    rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have ha1 : ((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1)) =
        (r : ℝ) * θj := by
      dsimp [θj]
      ring
    have ha2 : (r : ℝ) * (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))) =
        (r : ℝ) * θk := by
      dsimp [θk]
    rw [ha1, ha2, show (r : ℝ) * (θj - θk) = (r : ℝ) * θj - (r : ℝ) * θk by ring,
      show (r : ℝ) * (θj + θk) = (r : ℝ) * θj + (r : ℝ) * θk by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hrewrite :
      (2 / ((n : ℝ) + 1)) *
          (1 / 2 +
            ∑ r ∈ Finset.Icc 1 n,
              Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) *
                Real.cos ((r : ℝ) * (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ))))) =
        (1 / (2 * ((n : ℝ) + 1))) *
          ((1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj - θk))) +
            (1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj + θk)))) := by
    rw [hprod]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrewrite]
  let mp : ℤ := (j : ℤ) + (k : ℤ) + 1
  have hθp : θj + θk = (mp : ℝ) * Real.pi / ((n : ℝ) + 1) := by
    dsimp [θj, θk, mp]
    push_cast
    field_simp [hden_ne, hn1_ne]
    ring
  have hmp0 : mp ≠ 0 := by omega
  have hmp_abs : mp.natAbs ≤ 2 * n + 1 := by omega
  have hsump :
      1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj + θk)) =
        -((mp.negOnePow : ℤ) : ℝ) := by
    rw [hθp]
    exact dirichlet_cos_sum_int_mul_pi_div n mp hmp0 hmp_abs
  rcases eq_or_ne j k with rfl | hjk
  · have hbasis_self :
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval
          (Real.cos (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))) = 1 := by
      rw [← chebyshevZeroNode_def n j]
      exact Lagrange.eval_basis_self (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j)
    have hθm : θj - θj = 0 := sub_self θj
    have hsumm :
        1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj - θj)) = 1 + 2 * (n : ℝ) := by
      rw [hθm]
      simp
    have hmp_odd : Odd mp := ⟨(j : ℤ), by dsimp [mp]; ring⟩
    have hmp_neg : -((mp.negOnePow : ℤ) : ℝ) = 1 := by
      rw [Int.negOnePow_odd mp hmp_odd]
      norm_num
    rw [hbasis_self, hsumm, hsump, hmp_neg]
    field_simp [hn1_ne]
    ring
  · have hbasis_ne :
        (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval
          (Real.cos (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n + 1 : ℝ)))) = 0 := by
      rw [← chebyshevZeroNode_def n k]
      exact Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)
    let mm : ℤ := (j : ℤ) - (k : ℤ)
    have hθm : θj - θk = (mm : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      dsimp [θj, θk, mm]
      push_cast
      field_simp [hden_ne, hn1_ne]
      ring
    have hmm0 : mm ≠ 0 := by
      have hval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      omega
    have hmm_abs : mm.natAbs ≤ 2 * n + 1 := by omega
    have hsumm :
        1 + 2 * ∑ r ∈ Finset.Icc 1 n, Real.cos ((r : ℝ) * (θj - θk)) =
          -((mm.negOnePow : ℤ) : ℝ) := by
      rw [hθm]
      exact dirichlet_cos_sum_int_mul_pi_div n mm hmm0 hmm_abs
    have hmp_split : mp = mm + (2 * (k : ℤ) + 1) := by
      dsimp [mp, mm]
      ring
    have hpow_cancel : -((mm.negOnePow : ℤ) : ℝ) + -((mp.negOnePow : ℤ) : ℝ) = 0 := by
      rw [hmp_split, Int.negOnePow_add, Int.negOnePow_odd (2 * (k : ℤ) + 1) ⟨(k : ℤ), rfl⟩]
      simp
    rw [hbasis_ne, hsumm, hsump, hpow_cancel, mul_zero]

/-- Trigonometric cosine evaluation formula for the fundamental Lagrange polynomial
`Lagrange.basis Finset.univ (chebyshevZeroNode n) j` at $\cos t$. -/
theorem eval_chebyshevZeroLagrangeBasis_cos (n : ℕ) (j : Fin (n + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (Real.cos t) =
      (2 / ((n : ℝ) + 1)) *
        (1 / 2 +
          ∑ r ∈ Finset.Icc 1 n,
            Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) *
              Real.cos ((r : ℝ) * t)) := by
  rw [chebyshevZeroLagrangeBasis_eq_chebyshevZeroLagrangePoly, eval_chebyshevZeroLagrangePoly_cos]

/-- Closed-form trigonometric evaluation of the $j$-th fundamental Lagrange polynomial at the
$n$-th first-kind Chebyshev zero grid evaluated at any node `chebyshevZeroNode N k` of an
arbitrary first-kind Chebyshev zero grid. -/
theorem eval_chebyshevZeroLagrangeBasis_chebyshevZeroNode (n N : ℕ) (j : Fin (n + 1))
    (k : Fin (N + 1)) :
    (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval (chebyshevZeroNode N k) =
      (2 / ((n : ℝ) + 1)) *
        (1 / 2 +
          ∑ r ∈ Finset.Icc 1 n,
            Real.cos (((2 * (j : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((n : ℝ) + 1))) *
              Real.cos (((2 * (k : ℝ) + 1) * (r : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)))) := by
  rw [chebyshevZeroNode_def, eval_chebyshevZeroLagrangeBasis_cos]
  refine congrArg (fun S ↦ (2 / ((n : ℝ) + 1)) * (1 / 2 + S)) ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  ring_nf

/-! ### Odd-factor nesting of first-kind Chebyshev zero grids -/

/-- Order-preserving index map $k \mapsto (2l + 1)k + l$ embedding `Fin (N + 1)` into
`Fin ((2 * l + 1) * (N + 1))`. -/
def chebyshevZeroOddEmbed (N l : ℕ) (k : Fin (N + 1)) : Fin ((2 * l + 1) * (N + 1)) :=
  ⟨(2 * l + 1) * k.val + l, by nlinarith [k.isLt]⟩

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevZeroOddEmbed`. -/
theorem chebyshevZeroOddEmbed_def (N l : ℕ) (k : Fin (N + 1)) :
    chebyshevZeroOddEmbed N l k = ⟨(2 * l + 1) * k.val + l, by nlinarith [k.isLt]⟩ := by
  rfl

/-- Natural-number index value of `Polynomial.Chebyshev.chebyshevZeroOddEmbed N l k`. -/
@[simp, grind =]
theorem chebyshevZeroOddEmbed_val (N l : ℕ) (k : Fin (N + 1)) :
    (chebyshevZeroOddEmbed N l k).val = (2 * l + 1) * k.val + l := by
  rfl

/-- Injectivity of the odd-factor Chebyshev index embedding
`Polynomial.Chebyshev.chebyshevZeroOddEmbed N l`. -/
theorem injective_chebyshevZeroOddEmbed (N l : ℕ) :
    Function.Injective (chebyshevZeroOddEmbed N l) := by
  intro k₁ k₂ hk
  have hval : (2 * l + 1) * k₁.val + l = (2 * l + 1) * k₂.val + l := by
    simpa only [chebyshevZeroOddEmbed_val] using congr_arg Fin.val hk
  exact Fin.ext (Nat.mul_left_cancel (Nat.succ_pos (2 * l)) (Nat.add_right_cancel hval))

/-- **Odd-factor nesting of first-kind Chebyshev zero nodes**: for every $N, l \in \mathbb{N}$
and $k \in \mathrm{Fin}(N + 1)$, the coarse node `chebyshevZeroNode N k` coincides with the
fine node `chebyshevZeroNode ((2 * l + 1) * (N + 1) - 1)` at index
`chebyshevZeroOddEmbed N l k`. -/
theorem chebyshevZeroNode_odd_mul (N l : ℕ) (k : Fin (N + 1)) :
    chebyshevZeroNode N k =
      chebyshevZeroNode ((2 * l + 1) * (N + 1) - 1)
        (Fin.cast
          (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos (2 * l)) (Nat.succ_pos N))).symm
          (chebyshevZeroOddEmbed N l k)) := by
  rw [chebyshevZeroNode_def, chebyshevZeroNode_def]
  congr 1
  have hsub : ((2 * l + 1) * (N + 1) - 1 + 1 : ℕ) = (2 * l + 1) * (N + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos (2 * l)) (Nat.succ_pos N))
  have hsubR : (((2 * l + 1) * (N + 1) - 1 : ℕ) : ℝ) + 1 =
      (2 * (l : ℝ) + 1) * ((N : ℝ) + 1) := by
    exact_mod_cast hsub
  have hval :
      ((Fin.cast hsub.symm (chebyshevZeroOddEmbed N l k) :
        Fin ((2 * l + 1) * (N + 1) - 1 + 1)) : ℕ) = (2 * l + 1) * k.val + l :=
    rfl
  rw [hval]
  push_cast
  rw [hsubR]
  have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h2l1, hN1]
  ring

/-- **General odd-scale nesting identity for first-kind Chebyshev zero nodes**: whenever $s$ is
odd and $n + 1 = s(N + 1)$, the coarse node `chebyshevZeroNode N k` equals
`chebyshevZeroNode n ⟨s * k.1 + s / 2, _⟩`. -/
theorem chebyshevZeroNode_odd_eq {N n s : ℕ} (hs : Odd s) (hn : n + 1 = s * (N + 1))
    (k : Fin (N + 1)) :
    chebyshevZeroNode N k =
      chebyshevZeroNode n
        ⟨s * k.val + s / 2, by
          obtain ⟨l, rfl⟩ := hs
          rw [hn]
          have hdiv : (2 * l + 1) / 2 = l := by omega
          rw [hdiv]
          nlinarith [k.isLt]⟩ := by
  obtain ⟨l, rfl⟩ := hs
  obtain rfl : n = (2 * l + 1) * (N + 1) - 1 := by omega
  rw [chebyshevZeroNode_odd_mul N l k]
  congr 1
  apply Fin.ext
  change (2 * l + 1) * k.val + l = (2 * l + 1) * k.val + (2 * l + 1) / 2
  omega

/-- Injectivity of the odd-scale embedding $k \mapsto \langle s k + s / 2, \dots \rangle$ from
`Fin (N + 1)` into `Fin (n + 1)` whenever $s$ is odd and $n + 1 = s(N + 1)$. -/
theorem injective_chebyshevZeroOddIndex {N n s : ℕ} (hs : Odd s) (hn : n + 1 = s * (N + 1)) :
    Function.Injective
      (fun k : Fin (N + 1) ↦
        (⟨s * k.val + s / 2, by
          obtain ⟨l, rfl⟩ := hs
          rw [hn]
          have hdiv : (2 * l + 1) / 2 = l := by omega
          rw [hdiv]
          nlinarith [k.isLt]⟩ : Fin (n + 1))) := by
  obtain ⟨l, rfl⟩ := hs
  intro k₁ k₂ hk
  have hval : (2 * l + 1) * k₁.val + (2 * l + 1) / 2 =
      (2 * l + 1) * k₂.val + (2 * l + 1) / 2 :=
    congr_arg Fin.val hk
  exact Fin.ext (Nat.mul_left_cancel (Nat.succ_pos (2 * l)) (Nat.add_right_cancel hval))

end Polynomial.Chebyshev

namespace Lagrange

/-! ### Bivariate tensor-product Lagrange interpolation and evaluation matrix factorization -/

/-- Bivariate tensor-product Lagrange interpolant over a field $F$ associated with nodal vectors
`x : Fin (n + 1) → F`, `y : Fin (m + 1) → F`, and nodal value matrix
`A : Matrix (Fin (n + 1)) (Fin (m + 1)) F`:
$$P(X_0, X_1) = \sum_{i=0}^n \sum_{j=0}^m A_{ij}\,\ell_i^x(X_0)\,\ell_j^y(X_1).$$ -/
noncomputable def tensorInterpolate2D {F : Type*} [Field F] {n m : ℕ}
    (x : Fin (n + 1) → F) (y : Fin (m + 1) → F)
    (A : Matrix (Fin (n + 1)) (Fin (m + 1)) F) : MvPolynomial (Fin 2) F :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    MvPolynomial.C (A i j) *
      ((Lagrange.basis Finset.univ x i).aeval (MvPolynomial.X 0) *
        (Lagrange.basis Finset.univ y j).aeval (MvPolynomial.X 1))

/-- Definitional formula for `Lagrange.tensorInterpolate2D`. -/
theorem tensorInterpolate2D_def {F : Type*} [Field F] {n m : ℕ}
    (x : Fin (n + 1) → F) (y : Fin (m + 1) → F)
    (A : Matrix (Fin (n + 1)) (Fin (m + 1)) F) :
    tensorInterpolate2D x y A =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        MvPolynomial.C (A i j) *
          ((Lagrange.basis Finset.univ x i).aeval (MvPolynomial.X 0) *
            (Lagrange.basis Finset.univ y j).aeval (MvPolynomial.X 1)) := by
  rfl

private lemma eval_mvPolynomial_aeval_X {F : Type*} [CommSemiring F] {σ : Type*}
    (p : F[X]) (v : σ → F) (k : σ) :
    MvPolynomial.eval v (p.aeval (MvPolynomial.X k)) = p.eval (v k) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval v).comp (algebraMap F (MvPolynomial σ F)) = RingHom.id F := by
    ext a
    simp
  rw [hcomp, MvPolynomial.eval_X]
  rfl

/-- Pointwise evaluation formula for `Lagrange.tensorInterpolate2D` at $(ξ, η) \in F^2$. -/
@[simp, grind =]
theorem eval_tensorInterpolate2D {F : Type*} [Field F] {n m : ℕ}
    (x : Fin (n + 1) → F) (y : Fin (m + 1) → F)
    (A : Matrix (Fin (n + 1)) (Fin (m + 1)) F) (ξ η : F) :
    MvPolynomial.eval ![ξ, η] (tensorInterpolate2D x y A) =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        A i j * (Lagrange.basis Finset.univ x i).eval ξ *
          (Lagrange.basis Finset.univ y j).eval η := by
  rw [tensorInterpolate2D_def]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_mvPolynomial_aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

/-- **Nodal interpolation property for `Lagrange.tensorInterpolate2D`**: when both nodal vectors
`x` and `y` are injective, `tensorInterpolate2D x y A` evaluates to `A i j` at `(x i, y j)`. -/
theorem eval_tensorInterpolate2D_node {F : Type*} [Field F] {n m : ℕ}
    {x : Fin (n + 1) → F} {y : Fin (m + 1) → F}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (A : Matrix (Fin (n + 1)) (Fin (m + 1)) F)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    MvPolynomial.eval ![x i, y j] (tensorInterpolate2D x y A) = A i j := by
  rw [eval_tensorInterpolate2D]
  have hx_kron : ∀ i' : Fin (n + 1),
      (Lagrange.basis Finset.univ x i').eval (x i) = if i' = i then 1 else 0 := fun i' ↦ by
    rcases eq_or_ne i' i with rfl | hi'
    · simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ _)]
    · simp [hi', Lagrange.eval_basis_of_ne hi' (Finset.mem_univ _)]
  have hy_kron : ∀ j' : Fin (m + 1),
      (Lagrange.basis Finset.univ y j').eval (y j) = if j' = j then 1 else 0 := fun j' ↦ by
    rcases eq_or_ne j' j with rfl | hj'
    · simp [Lagrange.eval_basis_self hy.injOn (Finset.mem_univ _)]
    · simp [hj', Lagrange.eval_basis_of_ne hj' (Finset.mem_univ _)]
  simp [hx_kron, hy_kron]

/-- Constant reproduction for `Lagrange.tensorInterpolate2D`: when `x` and `y` are injective,
interpolating the constant matrix with entries $c$ yields the constant polynomial $C(c)$. -/
theorem tensorInterpolate2D_const {F : Type*} [Field F] {n m : ℕ}
    {x : Fin (n + 1) → F} {y : Fin (m + 1) → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (c : F) :
    tensorInterpolate2D x y (Matrix.of fun _ _ ↦ c) = MvPolynomial.C c := by
  rw [tensorInterpolate2D_def]
  have hx_sum :
      ∑ i : Fin (n + 1),
          (Lagrange.basis Finset.univ x i).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) =
        1 := by
    rw [← map_sum, Lagrange.sum_basis hx.injOn Finset.univ_nonempty, map_one]
  have hy_sum :
      ∑ j : Fin (m + 1),
          (Lagrange.basis Finset.univ y j).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) =
        1 := by
    rw [← map_sum, Lagrange.sum_basis hy.injOn Finset.univ_nonempty, map_one]
  have hinner : ∀ (c₀ : F) (p : MvPolynomial (Fin 2) F),
      ∑ j : Fin (m + 1),
          MvPolynomial.C c₀ * (p * (Lagrange.basis Finset.univ y j).aeval (MvPolynomial.X 1)) =
        MvPolynomial.C c₀ * p := fun c₀ p ↦ by
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, hy_sum, mul_one]
  simp_rw [Matrix.of_apply, hinner]
  rw [← Finset.mul_sum, hx_sum, mul_one]

/-- Univariate Lagrange evaluation matrix $E(x, u) \in F^{(n+1) \times (N+1)}$ with entries
$E(x, u)_{ik} = \ell_i^x(u_k)$. -/
noncomputable def evalMatrix {F : Type*} [Field F] {n N : ℕ}
    (x : Fin (n + 1) → F) (u : Fin (N + 1) → F) :
    Matrix (Fin (n + 1)) (Fin (N + 1)) F :=
  Matrix.of fun i k ↦ (Lagrange.basis Finset.univ x i).eval (u k)

/-- Definitional entry formula for `Lagrange.evalMatrix`. -/
theorem evalMatrix_def {F : Type*} [Field F] {n N : ℕ}
    (x : Fin (n + 1) → F) (u : Fin (N + 1) → F) :
    evalMatrix x u = Matrix.of fun i k ↦ (Lagrange.basis Finset.univ x i).eval (u k) := by
  rfl

/-- Entrywise evaluation of `Lagrange.evalMatrix`. -/
@[simp, grind =]
theorem evalMatrix_apply {F : Type*} [Field F] {n N : ℕ}
    (x : Fin (n + 1) → F) (u : Fin (N + 1) → F) (i : Fin (n + 1)) (k : Fin (N + 1)) :
    evalMatrix x u i k = (Lagrange.basis Finset.univ x i).eval (u k) := by
  rfl

/-- Evaluating `Lagrange.evalMatrix` at the interpolation nodes themselves yields the identity
matrix whenever `x` is injective. -/
theorem evalMatrix_self {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) :
    evalMatrix x x = 1 := by
  ext i k
  rcases eq_or_ne i k with rfl | hik
  · simp [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ _)]
  · simp [hik, Lagrange.eval_basis_of_ne hik (Finset.mem_univ _)]

/-- **Two-sided matrix factorization for bivariate tensor-product Lagrange grid evaluation**:
evaluating `tensorInterpolate2D x y A` on the Cartesian product grid `(u k, v h)` produces the
matrix product `(evalMatrix x u)ᵀ * A * evalMatrix y v`. -/
theorem tensorInterpolate2D_grid_eq_transpose_mul {F : Type*} [Field F] {n m N M : ℕ}
    (x : Fin (n + 1) → F) (y : Fin (m + 1) → F)
    (u : Fin (N + 1) → F) (v : Fin (M + 1) → F)
    (A : Matrix (Fin (n + 1)) (Fin (m + 1)) F) :
    (Matrix.of fun k h ↦ MvPolynomial.eval ![u k, v h] (tensorInterpolate2D x y A)) =
      (evalMatrix x u)ᵀ * A * evalMatrix y v := by
  ext k h
  simp only [Matrix.of_apply, eval_tensorInterpolate2D, Matrix.mul_apply, Matrix.transpose_apply,
    evalMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Lagrange

namespace Polynomial.Chebyshev

/-! ### Failure of even-factor nesting -/

/-- Counterexample showing that oddness is necessary in `chebyshevZeroNode_odd_eq`: for the even
scale factor $s = 2$ ($N = 0, n = 1$), the single node `chebyshevZeroNode 0 0 = 0` does not belong
to the two-node grid `chebyshevZeroNode 1`. -/
theorem not_chebyshevZeroNode_even_mul :
    ∀ j : Fin 2, chebyshevZeroNode 0 0 ≠ chebyshevZeroNode 1 j := by
  have h0 : chebyshevZeroNode 0 0 = 0 := by
    rw [chebyshevZeroNode_def]
    have hang : ((2 * ((0 : Fin 1) : ℝ) + 1) * Real.pi) / (2 * ((0 : ℕ) + 1 : ℝ)) =
        Real.pi / 2 := by
      norm_num
    rw [hang, Real.cos_pi_div_two]
  intro j
  rw [h0, chebyshevZeroNode_def]
  fin_cases j
  · have hcos :
        Real.cos (((2 * ((⟨0, by decide⟩ : Fin 2) : ℕ) + 1 : ℝ) * Real.pi) /
          (2 * ((1 : ℕ) + 1 : ℝ))) = Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      congr 1
      simp
      ring
    dsimp
    rw [hcos]
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · have hcos :
        Real.cos (((2 * ((⟨1, by decide⟩ : Fin 2) : ℕ) + 1 : ℝ) * Real.pi) /
          (2 * ((1 : ℕ) + 1 : ℝ))) = -(Real.sqrt 2 / 2) := by
      rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]
      congr 1
      simp
      ring
    dsimp
    rw [hcos]
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith

end Polynomial.Chebyshev

end
