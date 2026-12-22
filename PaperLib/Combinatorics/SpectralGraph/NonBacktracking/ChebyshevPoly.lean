module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Data.ENat.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Vieta–Lucas and Parameterized Serre–Chebyshev Polynomials

This module develops additional properties of Mathlib's `Polynomial.Chebyshev.S` ($X_r \in R[X]$,
the Vieta–Fibonacci polynomials), the Serre-normalized Vieta–Lucas polynomials $Y_r \in R[X]$
(normalized with $Y_0 = 1$, differing at $r = 0$ from `Polynomial.Chebyshev.C R 0 = 2`), and the
parameterized Serre–Chebyshev polynomials $X_{r,q} \in K[X]$ ($q \in \mathbb{N}^\infty$, with
$q^{-1} = 0$ at $q = 0, \infty$) governing non-backtracking walk operators and spherical functions
on regular graphs and trees:
1. Degree, monicity, parity, and values at $0$ for `Polynomial.Chebyshev.S`, `vietaLucas`, and
   `serreChebyshev`; recurrences, specializations $X_{r,1} = Y_r$ and $X_{r,\infty} = S_r$,
   scalar-extension invariance, the basis `PaperLib.Polynomial.serreChebyshevBasis`, and expansion
   `PaperLib.Polynomial.eq_sum_serreChebyshev`.
2. Inversion $S_r = \sum_{k=0}^{\lfloor r/2 \rfloor} q^{-k} X_{r-2k,q}$, Joukowsky Laurent
   identities, formal derivative $Y'_{r+1} = (r + 1) S_r$, `Polynomial.Chebyshev.T`/`U` bridges,
   trigonometric evaluations, and $\|X_{r,q}(t + t^{-1})\| \le (r + 1) \|t\|^r$ ($q \neq 0$,
   $\|t\| \ge 1$).
3. Rational generating function $(1 - q^{-1} t^2) / (1 - (z + z^{-1}) t + t^2)$, compact uniform
   convergence, and real specializations on $[-R - R^{-1}, R + R^{-1}]$ and $[-2, 2]$.
4. Ballot binomial differences `PaperLib.Polynomial.ballotChooseDiff` and monomial expansions of
   $X^n$.

## Main declarations

* `PaperLib.Polynomial.degree_chebyshevS_natCast`, `PaperLib.Polynomial.monic_chebyshevS_natCast`,
  `PaperLib.Polynomial.vietaLucas`, `PaperLib.Polynomial.serreParamInv`,
  `PaperLib.Polynomial.serreChebyshev`, `PaperLib.Polynomial.serreChebyshev_add_three`,
  `PaperLib.Polynomial.serreChebyshevBasis`, `PaperLib.Polynomial.eq_sum_serreChebyshev`.
* `PaperLib.Polynomial.chebyshevS_eq_sum_serreChebyshev`,
  `PaperLib.Polynomial.eval_chebyshevS_add_inv_sum`,
  `PaperLib.Polynomial.mul_eval_chebyshevS_add_inv`,
  `PaperLib.Polynomial.eval_chebyshevS_add_inv`,
  `PaperLib.Polynomial.eval_vietaLucas_add_inv`,
  `PaperLib.Polynomial.eval_vietaLucas_zero_one_add_inv_ne`,
  `PaperLib.Polynomial.derivative_vietaLucas`,
  `PaperLib.Polynomial.eval_chebyshevS_eq_eval_chebyshevU`,
  `PaperLib.Polynomial.eval_vietaLucas_eq_two_mul_eval_chebyshevT`,
  `PaperLib.Polynomial.eval_vietaLucas_two_mul_cos`,
  `PaperLib.Polynomial.norm_eval_serreChebyshev_add_inv_le`.
* `PaperLib.Polynomial.one_sub_add_inv_mul_add_sq`,
  `PaperLib.Polynomial.one_sub_add_inv_mul_add_sq_ne_zero`,
  `PaperLib.Polynomial.hasSum_eval_serreChebyshev_add_inv_mul_pow`,
  `PaperLib.Polynomial.summable_norm_eval_serreChebyshev_add_inv_mul_pow`,
  `PaperLib.Polynomial.tendstoUniformlyOn_eval_serreChebyshev_add_inv_mul_pow`,
  `PaperLib.Polynomial.hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv`,
  `PaperLib.Polynomial.hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_two`.
* `PaperLib.Polynomial.ballotChooseDiff`, `PaperLib.Polynomial.ballotChooseDiff_nonneg`,
  `PaperLib.Polynomial.X_pow_eq_sum_vietaLucas`, `PaperLib.Polynomial.X_pow_eq_sum_chebyshevS`,
  `PaperLib.Polynomial.X_pow_eq_sum_serreChebyshev`.

## References

* Yulin Gong, Wenbo Li, Shiping Liu, *Discrete trace formulas and holomorphic functional
  calculus for the adjacency matrix of regular graphs*, arXiv:2406.17505 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Definitions, recurrences, degree, basis, parity, and values at `0` -/

section CommRing

variable (R : Type*) [CommRing R]

private lemma chebyshevS_natCast_add_two (r : ℕ) :
    Chebyshev.S R ((r + 2 : ℕ) : ℤ) =
      X * Chebyshev.S R ((r + 1 : ℕ) : ℤ) - Chebyshev.S R (r : ℕ) := by
  push_cast; exact Chebyshev.S_add_two R r

/-- The Vieta–Lucas polynomial $Y_r \in R[X]$ ($r \in \mathbb{N}$) with Serre normalization
$Y_0 = 1$, $Y_1 = X$, and $Y_{r+2} = S_{r+2} - S_r$. -/
noncomputable def vietaLucas : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | r + 2 => Chebyshev.S R (r + 2 : ℕ) - Chebyshev.S R (r : ℕ)

/-- Explicit case-split formula for `PaperLib.Polynomial.vietaLucas`. -/
theorem vietaLucas_def (r : ℕ) :
    vietaLucas R r =
      match r with
      | 0 => 1
      | 1 => X
      | m + 2 => Chebyshev.S R (m + 2 : ℕ) - Chebyshev.S R (m : ℕ) := by
  cases r with | zero => rfl | succ n => cases n <;> rfl

/-- Zeroth Vieta–Lucas polynomial $Y_0 = 1$. -/
@[simp, grind =] theorem vietaLucas_zero : vietaLucas R 0 = 1 := by rfl

/-- First Vieta–Lucas polynomial $Y_1 = X$. -/
@[simp, grind =] theorem vietaLucas_one : vietaLucas R 1 = X := by rfl

/-- Defining relation $Y_{r+2} = S_{r+2} - S_r$ for `PaperLib.Polynomial.vietaLucas`. -/
@[simp, grind =]
theorem vietaLucas_add_two (r : ℕ) :
    vietaLucas R (r + 2) = Chebyshev.S R (r + 2 : ℕ) - Chebyshev.S R (r : ℕ) := by rfl

/-- Explicit formula $Y_2 = X^2 - 2$ for the second Vieta–Lucas polynomial. -/
@[grind =]
theorem vietaLucas_two : vietaLucas R 2 = X ^ 2 - 2 := by
  change Chebyshev.S R 2 - Chebyshev.S R 0 = X ^ 2 - 2
  rw [Chebyshev.S_two, Chebyshev.S_zero]
  ring

/-- For $r \ge 1$, `PaperLib.Polynomial.vietaLucas` agrees with `Polynomial.Chebyshev.C`. -/
theorem vietaLucas_eq_chebyshevC_of_pos {r : ℕ} (hr : 1 ≤ r) :
    vietaLucas R r = Chebyshev.C R r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  cases m with
  | zero => simp
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, vietaLucas_add_two]
    have h1 := Chebyshev.C_eq_S_sub_X_mul_S R ((k : ℤ) + 2)
    rw [show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at h1
    have h2 := Chebyshev.S_add_two R k
    push_cast
    linear_combination -h1 - h2

/-- Three-term recurrence $Y_{r+2} = X Y_{r+1} - Y_r$ for `PaperLib.Polynomial.vietaLucas`
when $r \ge 1$. -/
theorem vietaLucas_add_two_of_pos {r : ℕ} (hr : 1 ≤ r) :
    vietaLucas R (r + 2) = X * vietaLucas R (r + 1) - vietaLucas R r := by
  rw [vietaLucas_eq_chebyshevC_of_pos R (by omega), vietaLucas_eq_chebyshevC_of_pos R (by omega),
    vietaLucas_eq_chebyshevC_of_pos R hr]
  push_cast
  exact Chebyshev.C_add_two R r

/-- Exact degree $\deg S_r = r$ over any nontrivial commutative ring. -/
@[simp, grind =]
theorem degree_chebyshevS_natCast [Nontrivial R] (r : ℕ) :
    (Chebyshev.S R (r : ℕ)).degree = r := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    have hdegX : (X * Chebyshev.S R ((m + 1 : ℕ) : ℤ)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
      rw [mul_comm, degree_mul_X, ih1]; norm_cast
    rw [chebyshevS_natCast_add_two, degree_sub_eq_left_of_degree_lt]
    · exact hdegX
    · rw [ih0, hdegX]; exact Nat.cast_lt.mpr (by omega)

/-- Natural degree $\mathrm{natDegree}\, S_r = r$ over any nontrivial commutative ring. -/
@[simp, grind =] theorem natDegree_chebyshevS_natCast [Nontrivial R] (r : ℕ) :
    (Chebyshev.S R (r : ℕ)).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_chebyshevS_natCast R r)

/-- Every natural-indexed polynomial `Polynomial.Chebyshev.S R r` is monic. -/
theorem monic_chebyshevS_natCast (r : ℕ) : (Chebyshev.S R (r : ℕ)).Monic := by
  nontriviality R
  induction r using Nat.twoStepInduction with
  | zero => simp [monic_one]
  | one => simp [monic_X]
  | more m _ ih1 =>
    rw [chebyshevS_natCast_add_two]
    refine (monic_X.mul ih1).sub_of_left ?_
    rw [mul_comm, degree_mul_X, degree_chebyshevS_natCast, degree_chebyshevS_natCast]
    exact_mod_cast (by omega : m < m + 1 + 1)

/-- Exact degree $\deg Y_r = r$ over any nontrivial commutative ring. -/
@[simp, grind =] theorem degree_vietaLucas [Nontrivial R] (r : ℕ) :
    (vietaLucas R r).degree = r := by
  cases r with
  | zero => exact degree_one
  | succ n =>
    cases n with
    | zero => exact degree_X
    | succ m =>
      rw [vietaLucas_add_two, degree_sub_eq_left_of_degree_lt]
      · exact degree_chebyshevS_natCast R (m + 2)
      · rw [degree_chebyshevS_natCast, degree_chebyshevS_natCast]
        exact Nat.cast_lt.mpr (by omega)

/-- Natural degree $\mathrm{natDegree}\, Y_r = r$ over any nontrivial commutative ring. -/
@[simp, grind =] theorem natDegree_vietaLucas [Nontrivial R] (r : ℕ) :
    (vietaLucas R r).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_vietaLucas R r)

/-- Every Vieta–Lucas polynomial $Y_r$ is monic. -/
theorem monic_vietaLucas (r : ℕ) : (vietaLucas R r).Monic := by
  nontriviality R
  cases r with
  | zero => exact monic_one
  | succ n =>
    cases n with
    | zero => exact monic_X
    | succ m =>
      rw [vietaLucas_add_two]
      refine (monic_chebyshevS_natCast R (m + 2)).sub_of_left ?_
      rw [degree_chebyshevS_natCast, degree_chebyshevS_natCast]
      exact Nat.cast_lt.mpr (by omega)

/-- Parity of `Polynomial.Chebyshev.S` at natural indices under $x \mapsto -x$. -/
@[simp, grind =] theorem eval_neg_chebyshevS_natCast (r : ℕ) (x : R) :
    (Chebyshev.S R (r : ℕ)).eval (-x) = (-1) ^ r * (Chebyshev.S R (r : ℕ)).eval x := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [chebyshevS_natCast_add_two, eval_sub, eval_mul, eval_X, eval_sub, eval_mul, eval_X,
      ih0, ih1]
    simp only [pow_add, pow_one, pow_two]; ring

/-- Parity of `PaperLib.Polynomial.vietaLucas` under $x \mapsto -x$. -/
@[simp, grind =] theorem eval_neg_vietaLucas (r : ℕ) (x : R) :
    (vietaLucas R r).eval (-x) = (-1) ^ r * (vietaLucas R r).eval x := by
  cases r with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      rw [vietaLucas_add_two, eval_sub, eval_sub, eval_neg_chebyshevS_natCast,
        eval_neg_chebyshevS_natCast]
      simp only [pow_add, pow_two]; ring

/-- Even-index evaluation $S_{2k}(0) = (-1)^k$. -/
@[simp, grind =] theorem eval_zero_chebyshevS_two_mul (k : ℕ) :
    (Chebyshev.S R (2 * (k : ℤ))).eval 0 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * ((m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
      eval_sub, eval_mul, eval_X, zero_mul, zero_sub, ih, pow_succ]
    ring

/-- Odd-index evaluation $S_{2k+1}(0) = 0$. -/
@[simp, grind =] theorem eval_zero_chebyshevS_two_mul_add_one (k : ℕ) :
    (Chebyshev.S R (2 * (k : ℤ) + 1)).eval 0 = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * ((m + 1 : ℕ) : ℤ) + 1 = (2 * (m : ℤ) + 1) + 2 by push_cast; ring,
      Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, zero_mul, ih, sub_self]

/-- Evaluation of `Polynomial.Chebyshev.S` at $0$ for arbitrary $r \in \mathbb{N}$. -/
theorem eval_zero_chebyshevS_natCast (r : ℕ) :
    (Chebyshev.S R (r : ℕ)).eval 0 = if Even r then (-1) ^ (r / 2) else 0 := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · simp [show (2 * k) / 2 = k by omega]
  · simp

/-- Evaluation $Y_0(0) = 1$. -/
theorem eval_zero_vietaLucas_zero : (vietaLucas R 0).eval 0 = 1 := by simp

/-- Positive even-index evaluation $Y_{2k+2}(0) = 2 (-1)^{k+1}$. -/
theorem eval_zero_vietaLucas_two_mul_add_two (k : ℕ) :
    (vietaLucas R (2 * k + 2)).eval 0 = 2 * (-1) ^ (k + 1) := by
  rw [vietaLucas_add_two, eval_sub,
    show ((2 * k + 2 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring,
    eval_zero_chebyshevS_two_mul, eval_zero_chebyshevS_two_mul, pow_succ]
  ring

/-- Odd-index evaluation $Y_{2k+1}(0) = 0$. -/
@[simp, grind =] theorem eval_zero_vietaLucas_two_mul_add_one (k : ℕ) :
    (vietaLucas R (2 * k + 1)).eval 0 = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, vietaLucas_add_two, eval_sub,
      show (((2 * m + 1) + 2 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by push_cast; ring,
      eval_zero_chebyshevS_two_mul_add_one, eval_zero_chebyshevS_two_mul_add_one, sub_self]

/-- Evaluation of `PaperLib.Polynomial.vietaLucas` at $0$ for arbitrary $r \in \mathbb{N}$. -/
theorem eval_zero_vietaLucas (r : ℕ) :
    (vietaLucas R r).eval 0 =
      if r = 0 then 1 else if Even r then 2 * (-1) ^ (r / 2) else 0 := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp
    | succ m =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, eval_zero_vietaLucas_two_mul_add_two,
        show (2 * m + 2) / 2 = m + 1 by omega]
      have hev : Even (2 * m + 2) := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega]; exact even_two_mul _
      simp [hev]
  · simp

end CommRing

section RingMap

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ring homomorphism invariance of `PaperLib.Polynomial.vietaLucas`. -/
@[simp, grind =] theorem map_vietaLucas (f : R →+* S) (r : ℕ) :
    (vietaLucas R r).map f = vietaLucas S r := by
  cases r with | zero => simp | succ n => cases n <;> simp

/-- `aeval` invariance of `PaperLib.Polynomial.vietaLucas`. -/
@[simp, grind =] theorem aeval_vietaLucas [Algebra R S] (x : S) (r : ℕ) :
    aeval x (vietaLucas R r) = (vietaLucas S r).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_vietaLucas]

/-- `algebraMap` evaluation compatibility of `PaperLib.Polynomial.vietaLucas`. -/
@[simp, grind =] theorem algebraMap_eval_vietaLucas [Algebra R S] (x : R) (r : ℕ) :
    algebraMap R S ((vietaLucas R r).eval x) = (vietaLucas S r).eval (algebraMap R S x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_vietaLucas]

/-- Real-to-complex cast compatibility for evaluating `PaperLib.Polynomial.vietaLucas`. -/
@[simp, norm_cast, grind =] theorem ofReal_eval_vietaLucas (x : ℝ) (r : ℕ) :
    (((vietaLucas ℝ r).eval x : ℝ) : ℂ) = (vietaLucas ℂ r).eval (x : ℂ) :=
  algebraMap_eval_vietaLucas (R := ℝ) (S := ℂ) x r

end RingMap

section SerreParamInv

/-- Reciprocal tree-branching parameter $q^{-1} \in K$ for $q \in \mathbb{N}^\infty$, sending
$\top \mapsto 0$ and $(n : \mathbb{N}) \mapsto (n : K)^{-1}$. -/
def serreParamInv (K : Type*) [DivisionRing K] (q : ℕ∞) : K :=
  ENat.recTopCoe 0 (fun n : ℕ ↦ (n : K)⁻¹) q

/-- Explicit `ENat.recTopCoe` formula for `PaperLib.Polynomial.serreParamInv`. -/
theorem serreParamInv_def (K : Type*) [DivisionRing K] (q : ℕ∞) :
    serreParamInv K q = ENat.recTopCoe 0 (fun n : ℕ ↦ (n : K)⁻¹) q := by rfl

/-- At $q = \top$, `PaperLib.Polynomial.serreParamInv` vanishes ($1 / \infty = 0$). -/
@[simp, grind =] theorem serreParamInv_top (K : Type*) [DivisionRing K] :
    serreParamInv K ⊤ = 0 := by rfl

/-- At a finite natural number $n$, `PaperLib.Polynomial.serreParamInv` evaluates to
$(n : K)^{-1}$. -/
@[simp, grind =] theorem serreParamInv_natCast (K : Type*) [DivisionRing K] (n : ℕ) :
    serreParamInv K (n : ℕ) = (n : K)⁻¹ := by rfl

/-- At $q = 0$, the totalized `PaperLib.Polynomial.serreParamInv` evaluates to $0$. -/
@[simp, grind =] theorem serreParamInv_zero (K : Type*) [DivisionRing K] :
    serreParamInv K 0 = 0 := by rw [← Nat.cast_zero, serreParamInv_natCast, Nat.cast_zero, inv_zero]

/-- At $q = 1$, `PaperLib.Polynomial.serreParamInv` evaluates to $1$. -/
@[simp, grind =] theorem serreParamInv_one (K : Type*) [DivisionRing K] :
    serreParamInv K 1 = 1 := by rw [← Nat.cast_one, serreParamInv_natCast, Nat.cast_one, inv_one]

/-- Numeral evaluation of `PaperLib.Polynomial.serreParamInv` for $n \ge 2$. -/
@[simp] theorem serreParamInv_ofNat (K : Type*) [DivisionRing K] (n : ℕ) [n.AtLeastTwo] :
    serreParamInv K ofNat(n) = (OfNat.ofNat n : K)⁻¹ := by
  rw [ENat.ofNat_eq_natCast_ofNat, serreParamInv_natCast, Nat.cast_ofNat]

/-- Division-ring homomorphism invariance of `PaperLib.Polynomial.serreParamInv`. -/
@[simp, grind =] theorem map_serreParamInv {K L : Type*} [DivisionRing K] [DivisionRing L]
    (f : K →+* L) (q : ℕ∞) : f (serreParamInv K q) = serreParamInv L q := by
  induction q using ENat.recTopCoe <;> simp

end SerreParamInv

section SerreChebyshev

variable (K : Type*) [Field K]

/-- The parameterized Serre–Chebyshev polynomial $X_{r,q} \in K[X]$ ($q \in \mathbb{N}^\infty$,
$r \in \mathbb{N}$), defined by $X_{0,q} = 1$, $X_{1,q} = X$, and
$X_{r+2,q} = S_{r+2} - q^{-1} S_r$. -/
noncomputable def serreChebyshev (q : ℕ∞) : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | r + 2 => Chebyshev.S K (r + 2 : ℕ) - C (serreParamInv K q) * Chebyshev.S K (r : ℕ)

/-- Explicit case-split formula for `PaperLib.Polynomial.serreChebyshev`. -/
theorem serreChebyshev_def (q : ℕ∞) (r : ℕ) :
    serreChebyshev K q r =
      match r with
      | 0 => 1
      | 1 => X
      | m + 2 => Chebyshev.S K (m + 2 : ℕ) - C (serreParamInv K q) * Chebyshev.S K (m : ℕ) := by
  cases r with | zero => rfl | succ n => cases n <;> rfl

/-- Zeroth Serre–Chebyshev polynomial $X_{0,q} = 1$. -/
@[simp, grind =] theorem serreChebyshev_zero (q : ℕ∞) : serreChebyshev K q 0 = 1 := by rfl

/-- First Serre–Chebyshev polynomial $X_{1,q} = X$. -/
@[simp, grind =] theorem serreChebyshev_one (q : ℕ∞) : serreChebyshev K q 1 = X := by rfl

/-- Defining relation $X_{r+2,q} = S_{r+2} - q^{-1} S_r$ for
`PaperLib.Polynomial.serreChebyshev`. -/
@[simp, grind =] theorem serreChebyshev_add_two (q : ℕ∞) (r : ℕ) :
    serreChebyshev K q (r + 2) =
      Chebyshev.S K (r + 2 : ℕ) - C (serreParamInv K q) * Chebyshev.S K (r : ℕ) := by rfl

/-- Explicit formula $X_{2,q} = X^2 - (1 + q^{-1})$ for the second Serre–Chebyshev polynomial. -/
@[grind =] theorem serreChebyshev_two (q : ℕ∞) :
    serreChebyshev K q 2 = X ^ 2 - C (1 + serreParamInv K q) := by
  change Chebyshev.S K 2 - C (serreParamInv K q) * Chebyshev.S K 0 =
    X ^ 2 - C (1 + serreParamInv K q)
  rw [Chebyshev.S_two, Chebyshev.S_zero, map_add, map_one]; ring

/-- At $q = 1$, `PaperLib.Polynomial.serreChebyshev` specializes to
`PaperLib.Polynomial.vietaLucas`. -/
@[simp, grind =] theorem serreChebyshev_one_left (r : ℕ) :
    serreChebyshev K 1 r = vietaLucas K r := by
  cases r with | zero => simp | succ n => cases n <;> simp

/-- At $q = \top$, `PaperLib.Polynomial.serreChebyshev` specializes to
`Polynomial.Chebyshev.S`. -/
@[simp, grind =] theorem serreChebyshev_top_left (r : ℕ) :
    serreChebyshev K ⊤ r = Chebyshev.S K (r : ℕ) := by
  cases r with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m => rw [serreChebyshev_add_two, serreParamInv_top, map_zero, zero_mul, sub_zero]

/-- Three-term recurrence $X_{r+3,q} = X X_{r+2,q} - X_{r+1,q}$ for
`PaperLib.Polynomial.serreChebyshev`. -/
theorem serreChebyshev_add_three (q : ℕ∞) (r : ℕ) :
    serreChebyshev K q (r + 3) =
      X * serreChebyshev K q (r + 2) - serreChebyshev K q (r + 1) := by
  cases r with
  | zero =>
    rw [show 0 + 3 = 1 + 2 from rfl, show 0 + 2 = 0 + 2 from rfl, show 0 + 1 = 1 from rfl,
      serreChebyshev_add_two, serreChebyshev_add_two, serreChebyshev_one,
      chebyshevS_natCast_add_two]
    norm_cast
    rw [Chebyshev.S_one, Chebyshev.S_zero]
    ring
  | succ m =>
    rw [show m + 1 + 3 = (m + 2) + 2 by omega, show m + 1 + 2 = (m + 1) + 2 by omega,
      show m + 1 + 1 = m + 2 by omega, serreChebyshev_add_two, serreChebyshev_add_two,
      serreChebyshev_add_two, chebyshevS_natCast_add_two K (m + 2),
      chebyshevS_natCast_add_two K m]
    ring

/-- Three-term recurrence $X_{r+2,q} = X X_{r+1,q} - X_{r,q}$ for $r \ge 1$. -/
theorem serreChebyshev_add_two_of_pos (q : ℕ∞) {r : ℕ} (hr : 1 ≤ r) :
    serreChebyshev K q (r + 2) = X * serreChebyshev K q (r + 1) - serreChebyshev K q r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa [Nat.add_assoc] using serreChebyshev_add_three K q m

private lemma degree_C_mul_chebyshevS_lt (q : ℕ∞) (m : ℕ) :
    (C (serreParamInv K q) * Chebyshev.S K (m : ℕ)).degree <
      (Chebyshev.S K ((m + 2 : ℕ) : ℤ)).degree := by
  refine lt_of_le_of_lt (degree_mul_le (C (serreParamInv K q)) (Chebyshev.S K (m : ℕ))) ?_
  refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
  rw [zero_add, degree_chebyshevS_natCast, degree_chebyshevS_natCast]
  exact Nat.cast_lt.mpr (by omega)

/-- Every Serre–Chebyshev polynomial $X_{r,q}$ is monic. -/
theorem monic_serreChebyshev (q : ℕ∞) (r : ℕ) : (serreChebyshev K q r).Monic := by
  cases r with
  | zero => exact monic_one
  | succ n =>
    cases n with
    | zero => exact monic_X
    | succ m =>
      rw [serreChebyshev_add_two]
      exact (monic_chebyshevS_natCast K (m + 2)).sub_of_left (degree_C_mul_chebyshevS_lt K q m)

/-- Exact degree $\deg X_{r,q} = r$. -/
@[simp, grind =] theorem degree_serreChebyshev (q : ℕ∞) (r : ℕ) :
    (serreChebyshev K q r).degree = r := by
  cases r with
  | zero => exact degree_one
  | succ n =>
    cases n with
    | zero => exact degree_X
    | succ m =>
      rw [serreChebyshev_add_two, degree_sub_eq_left_of_degree_lt
        (degree_C_mul_chebyshevS_lt K q m), degree_chebyshevS_natCast]

/-- Natural degree $\mathrm{natDegree}\, X_{r,q} = r$. -/
@[simp, grind =] theorem natDegree_serreChebyshev (q : ℕ∞) (r : ℕ) :
    (serreChebyshev K q r).natDegree = r :=
  natDegree_eq_of_degree_eq_some (degree_serreChebyshev K q r)

/-- `PaperLib.Polynomial.serreChebyshev K q` bundled as a degree-graded
`Polynomial.Sequence K`. -/
noncomputable def serreChebyshevSequence (q : ℕ∞) : _root_.Polynomial.Sequence K :=
  ⟨serreChebyshev K q, degree_serreChebyshev K q⟩

/-- Evaluation of `PaperLib.Polynomial.serreChebyshevSequence` at index $r$. -/
@[simp, grind =] theorem serreChebyshevSequence_apply (q : ℕ∞) (r : ℕ) :
    serreChebyshevSequence K q r = serreChebyshev K q r := by rfl

/-- The Serre–Chebyshev polynomials $\{X_{r,q}\}_{r \in \mathbb{N}}$ form a $K$-linear basis of
$K[X]$. -/
noncomputable def serreChebyshevBasis (q : ℕ∞) : Module.Basis ℕ K K[X] :=
  (serreChebyshevSequence K q).basis fun r ↦
    (monic_serreChebyshev K q r).leadingCoeff.symm ▸ isUnit_one

/-- The $r$-th element of `PaperLib.Polynomial.serreChebyshevBasis` is
`PaperLib.Polynomial.serreChebyshev K q r`. -/
@[simp, grind =] theorem serreChebyshevBasis_apply (q : ℕ∞) (r : ℕ) :
    serreChebyshevBasis K q r = serreChebyshev K q r :=
  _root_.Polynomial.Sequence.basis_eq_self _ _ r

/-- Every polynomial $P \in K[X]$ is a linear combination of
$\{X_{r,q}\}_{0 \le r \le \deg P}$. -/
theorem exists_eq_sum_serreChebyshev (q : ℕ∞) (P : K[X]) :
    ∃ c : ℕ → K, P = ∑ r ∈ Finset.range (P.natDegree + 1), C (c r) * serreChebyshev K q r := by
  generalize hn : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hP : P = 0
    · exact ⟨0, by simp [hP]⟩
    · let a : K := P.leadingCoeff
      let Q : K[X] := P - C a * serreChebyshev K q n
      by_cases hQ : Q = 0
      · refine ⟨fun r ↦ if r = n then a else 0, ?_⟩
        rw [sub_eq_zero.mp hQ, Finset.sum_range_succ, Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_range] at hx; simp [hx.ne]]
        simp
      · have hdeg_head : (C a * serreChebyshev K q n).degree = P.degree := by
          rw [degree_C_mul (leadingCoeff_ne_zero.mpr hP), degree_serreChebyshev,
            degree_eq_natDegree hP, hn]
        have hlc_head : (C a * serreChebyshev K q n).leadingCoeff = P.leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, (monic_serreChebyshev K q n).leadingCoeff, mul_one]
        have hQ_lt : Q.natDegree < n := by
          rw [← hn, natDegree_lt_iff_degree_lt hQ, ← degree_eq_natDegree hP]
          exact P.degree_sub_lt_left hdeg_head.symm hP hlc_head.symm
        obtain ⟨d, hd⟩ := ih Q.natDegree hQ_lt Q rfl
        refine ⟨fun r ↦ if r = n then a else if r ≤ Q.natDegree then d r else 0, ?_⟩
        have hsum_Q : (∑ r ∈ Finset.range n,
            C (if r = n then a else if r ≤ Q.natDegree then d r else 0) *
              serreChebyshev K q r) = Q := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : Q.natDegree + 1 ≤ n))]
          · conv_rhs => rw [hd]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_range] at hr
            simp [show r ≠ n by omega, show r ≤ Q.natDegree by omega]
          · intro r hrn hrnot
            rw [Finset.mem_range] at hrn hrnot
            simp [show r ≠ n by omega, show ¬ r ≤ Q.natDegree by omega]
        rw [Finset.sum_range_succ, hsum_Q]; simp [Q]

/-- Canonical expansion of every polynomial $P \in K[X]$ as a linear combination of
$\{X_{r,q}\}_{0 \le r \le \deg P}$ along `PaperLib.Polynomial.serreChebyshevBasis`. -/
theorem eq_sum_serreChebyshev (q : ℕ∞) (P : K[X]) :
    P = ∑ r ∈ Finset.range (P.natDegree + 1),
      C ((serreChebyshevBasis K q).repr P r) * serreChebyshev K q r := by
  obtain ⟨c, hc⟩ := exists_eq_sum_serreChebyshev K q P
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hP_smul : P = ∑ i ∈ Finset.range (P.natDegree + 1), c i • serreChebyshevBasis K q i := by
    conv_lhs => rw [hc]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [serreChebyshevBasis_apply, smul_eq_C_mul]
  have hrepr : (serreChebyshevBasis K q).repr P r = c r := by
    rw [← Module.Basis.coord_apply, hP_smul, map_sum]
    simp only [LinearMap.map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single r (fun i _ hir ↦ by simp [hir.symm]) (fun hnot ↦ absurd hr hnot)]; simp
  rw [hrepr]

/-- Parity of `PaperLib.Polynomial.serreChebyshev` under $x \mapsto -x$. -/
@[simp, grind =] theorem eval_neg_serreChebyshev (q : ℕ∞) (r : ℕ) (x : K) :
    (serreChebyshev K q r).eval (-x) = (-1) ^ r * (serreChebyshev K q r).eval x := by
  cases r with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      rw [serreChebyshev_add_two, eval_sub, eval_mul, eval_C, eval_sub, eval_mul, eval_C,
        eval_neg_chebyshevS_natCast, eval_neg_chebyshevS_natCast]
      simp only [pow_add, pow_two]; ring

/-- Evaluation $X_{0,q}(0) = 1$. -/
theorem eval_zero_serreChebyshev_zero (q : ℕ∞) :
    (serreChebyshev K q 0).eval 0 = 1 := by simp

/-- Positive even-index evaluation $X_{2k+2,q}(0) = (-1)^{k+1} (1 + q^{-1})$. -/
theorem eval_zero_serreChebyshev_two_mul_add_two (q : ℕ∞) (k : ℕ) :
    (serreChebyshev K q (2 * k + 2)).eval 0 = (-1) ^ (k + 1) * (1 + serreParamInv K q) := by
  rw [serreChebyshev_add_two, eval_sub, eval_mul, eval_C,
    show ((2 * k + 2 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring,
    eval_zero_chebyshevS_two_mul, eval_zero_chebyshevS_two_mul, pow_succ]
  ring

/-- Odd-index evaluation $X_{2k+1,q}(0) = 0$. -/
@[simp, grind =] theorem eval_zero_serreChebyshev_two_mul_add_one (q : ℕ∞) (k : ℕ) :
    (serreChebyshev K q (2 * k + 1)).eval 0 = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, serreChebyshev_add_two, eval_sub,
      eval_mul, eval_C,
      show (((2 * m + 1) + 2 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by push_cast; ring,
      eval_zero_chebyshevS_two_mul_add_one, eval_zero_chebyshevS_two_mul_add_one, mul_zero,
      sub_self]

/-- Evaluation of `PaperLib.Polynomial.serreChebyshev` at $0$ for arbitrary $r \in \mathbb{N}$. -/
theorem eval_zero_serreChebyshev (q : ℕ∞) (r : ℕ) :
    (serreChebyshev K q r).eval 0 =
      if r = 0 then 1
      else if Even r then (-1) ^ (r / 2) * (1 + serreParamInv K q) else 0 := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp
    | succ m =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, eval_zero_serreChebyshev_two_mul_add_two,
        show (2 * m + 2) / 2 = m + 1 by omega]
      have hev : Even (2 * m + 2) := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega]; exact even_two_mul _
      simp [hev]
  · simp

end SerreChebyshev

section FieldMap

variable {K L : Type*} [Field K] [Field L]

/-- Field homomorphism invariance of `PaperLib.Polynomial.serreChebyshev`. -/
@[simp, grind =] theorem map_serreChebyshev (f : K →+* L) (q : ℕ∞) (r : ℕ) :
    (serreChebyshev K q r).map f = serreChebyshev L q r := by
  cases r with | zero => simp | succ n => cases n <;> simp

/-- `aeval` invariance of `PaperLib.Polynomial.serreChebyshev`. -/
@[simp, grind =] theorem aeval_serreChebyshev [Algebra K L] (q : ℕ∞) (r : ℕ) (x : L) :
    aeval x (serreChebyshev K q r) = (serreChebyshev L q r).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_serreChebyshev]

/-- `algebraMap` evaluation compatibility of `PaperLib.Polynomial.serreChebyshev`. -/
@[simp, grind =] theorem algebraMap_eval_serreChebyshev [Algebra K L] (q : ℕ∞) (r : ℕ) (x : K) :
    algebraMap K L ((serreChebyshev K q r).eval x) =
      (serreChebyshev L q r).eval (algebraMap K L x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_serreChebyshev]

/-- Scalar-extension compatibility of `PaperLib.Polynomial.serreChebyshev` from $\mathbb{R}[X]$ to
$\mathbb{C}[X]$. -/
theorem map_algebraMap_serreChebyshev_real (q : ℕ∞) (r : ℕ) :
    (serreChebyshev ℝ q r).map (algebraMap ℝ ℂ) = serreChebyshev ℂ q r :=
  map_serreChebyshev (algebraMap ℝ ℂ) q r

/-- Real-to-complex cast compatibility for evaluating `PaperLib.Polynomial.serreChebyshev`. -/
@[simp, norm_cast, grind =] theorem ofReal_eval_serreChebyshev (q : ℕ∞) (r : ℕ) (x : ℝ) :
    (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) = (serreChebyshev ℂ q r).eval (x : ℂ) :=
  algebraMap_eval_serreChebyshev (K := ℝ) (L := ℂ) q r x

end FieldMap

/-! ### 2. Inversion, Joukowsky Laurent identities, derivatives, Chebyshev bridges, and bounds -/

section Identities

/-- Finite inversion formula $S_r = \sum_{k=0}^{\lfloor r/2 \rfloor} q^{-k} X_{r-2k,q}$ expressing
`Polynomial.Chebyshev.S` in terms of `PaperLib.Polynomial.serreChebyshev`. -/
theorem chebyshevS_eq_sum_serreChebyshev (K : Type*) [Field K] (q : ℕ∞) (r : ℕ) :
    Chebyshev.S K (r : ℕ) =
      ∑ k ∈ Finset.range (r / 2 + 1),
        C (serreParamInv K q ^ k) * serreChebyshev K q (r - 2 * k) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 _ =>
    rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, map_one, one_mul, Nat.mul_zero, Nat.sub_zero]
    have hsum :
        (∑ k ∈ Finset.range (m / 2 + 1),
          C (serreParamInv K q ^ (k + 1)) * serreChebyshev K q (m + 2 - 2 * (k + 1))) =
        C (serreParamInv K q) * ∑ k ∈ Finset.range (m / 2 + 1),
          C (serreParamInv K q ^ k) * serreChebyshev K q (m - 2 * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', map_mul, mul_assoc, show m + 2 - 2 * (k + 1) = m - 2 * k by omega]
    rw [hsum, ← ih0, serreChebyshev_add_two]; ring

/-- Symmetric Laurent sum formula $S_r(z + z^{-1}) = \sum_{i=0}^r z^{r-i} (z^{-1})^i$ for any
nonzero $z$ in a field $K$. -/
theorem eval_chebyshevS_add_inv_sum {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (r : ℕ) :
    (Chebyshev.S K (r : ℕ)).eval (z + z⁻¹) =
      ∑ i ∈ Finset.range (r + 1), z ^ (r - i) * (z⁻¹) ^ i := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.cast_one, Chebyshev.S_one, eval_X, Finset.sum_range_succ, Finset.sum_range_one]; simp
  | more m ih0 ih1 =>
    rw [chebyshevS_natCast_add_two, eval_sub, eval_mul, eval_X, ih0, ih1, add_mul, Finset.mul_sum,
      Finset.mul_sum]
    have hleft :
        (∑ i ∈ Finset.range (m + 2), z * (z ^ (m + 1 - i) * (z⁻¹) ^ i)) =
          ∑ i ∈ Finset.range (m + 2), z ^ (m + 2 - i) * (z⁻¹) ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← mul_assoc, ← pow_succ', show m + 1 - i + 1 = m + 2 - i by omega]
    have hright :
        (∑ i ∈ Finset.range (m + 2), z⁻¹ * (z ^ (m + 1 - i) * (z⁻¹) ^ i)) =
          (∑ i ∈ Finset.range (m + 1), z ^ (m - i) * (z⁻¹) ^ i) + (z⁻¹) ^ (m + 2) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
        linear_combination z ^ (m - i) * (z⁻¹) ^ i * inv_mul_cancel₀ hz
      · rw [Nat.sub_self, pow_zero, one_mul]; ring
    rw [hleft, hright, Finset.sum_range_succ _ (m + 2), Nat.sub_self, pow_zero, one_mul]; ring

/-- Difference-of-powers identity $(z - z^{-1}) S_r(z + z^{-1}) = z^{r+1} - (z^{-1})^{r+1}$ for any
nonzero $z$ in a field $K$. -/
theorem mul_eval_chebyshevS_add_inv {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (r : ℕ) :
    (z - z⁻¹) * (Chebyshev.S K (r : ℕ)).eval (z + z⁻¹) = z ^ (r + 1) - (z⁻¹) ^ (r + 1) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Nat.cast_one, Chebyshev.S_one, eval_X]; ring
  | more m ih0 ih1 =>
    rw [chebyshevS_natCast_add_two, eval_sub, eval_mul, eval_X]
    have hstep :
        (z - z⁻¹) * ((z + z⁻¹) * (Chebyshev.S K ((m + 1 : ℕ) : ℤ)).eval (z + z⁻¹) -
          (Chebyshev.S K (m : ℕ)).eval (z + z⁻¹)) =
        (z + z⁻¹) * ((z - z⁻¹) * (Chebyshev.S K ((m + 1 : ℕ) : ℤ)).eval (z + z⁻¹)) -
          (z - z⁻¹) * (Chebyshev.S K (m : ℕ)).eval (z + z⁻¹) := by ring
    rw [hstep, ih1, ih0, show m + 2 + 1 = (m + 1) + 2 by omega, pow_add z (m + 1) 2,
      pow_add z⁻¹ (m + 1) 2, pow_succ z m, pow_succ z⁻¹ m]
    linear_combination (z ^ (m + 1) - (z⁻¹) ^ (m + 1)) * mul_inv_cancel₀ hz

/-- Divided Joukowsky Laurent formula
$S_r(z + z^{-1}) = (z^{r+1} - (z^{-1})^{r+1}) / (z - z^{-1})$ for $z \neq 0$ and
$z - z^{-1} \neq 0$. -/
theorem eval_chebyshevS_add_inv {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    (hzz : z - z⁻¹ ≠ 0) (r : ℕ) :
    (Chebyshev.S K (r : ℕ)).eval (z + z⁻¹) = (z ^ (r + 1) - (z⁻¹) ^ (r + 1)) / (z - z⁻¹) :=
  eq_div_of_mul_eq hzz (by rw [mul_comm, mul_eval_chebyshevS_add_inv hz])

private lemma eval_chebyshevS_add_two_add_inv {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    (m : ℕ) :
    (Chebyshev.S K ((m + 2 : ℕ) : ℤ)).eval (z + z⁻¹) =
      z ^ (m + 2) + (Chebyshev.S K (m : ℕ)).eval (z + z⁻¹) + (z⁻¹) ^ (m + 2) := by
  rw [eval_chebyshevS_add_inv_sum hz (m + 2), eval_chebyshevS_add_inv_sum hz m,
    Finset.sum_range_succ', Finset.sum_range_succ _ (m + 1)]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul]
  have hmid :
      (∑ i ∈ Finset.range (m + 1), z ^ (m + 2 - (i + 1)) * (z⁻¹) ^ (i + 1)) =
        ∑ i ∈ Finset.range (m + 1), z ^ (m - i) * (z⁻¹) ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show m + 2 - (i + 1) = (m - i) + 1 by omega, pow_succ z (m - i), pow_succ z⁻¹ i]
    linear_combination z ^ (m - i) * (z⁻¹) ^ i * mul_inv_cancel₀ hz
  rw [hmid]; ring

/-- Joukowsky Laurent identity $Y_r(z + z^{-1}) = z^r + (z^{-1})^r$ for
`PaperLib.Polynomial.vietaLucas`
when $r \ge 1$ and $z \neq 0$. -/
theorem eval_vietaLucas_add_inv {K : Type*} [Field K] {z : K} {r : ℕ} (hr : 1 ≤ r) (hz : z ≠ 0) :
    (vietaLucas K r).eval (z + z⁻¹) = z ^ r + (z⁻¹) ^ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  cases m with
  | zero => simp
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, vietaLucas_add_two, eval_sub,
      eval_chebyshevS_add_two_add_inv hz k]
    ring

/-- Sharpness of the hypothesis $1 \le r$ in `PaperLib.Polynomial.eval_vietaLucas_add_inv`:
at $r = 0$ and
$z = 1$, $Y_0(1 + 1^{-1}) = 1 \neq 2 = 1^0 + (1^{-1})^0$. -/
theorem eval_vietaLucas_zero_one_add_inv_ne :
    (vietaLucas ℂ 0).eval ((1 : ℂ) + (1 : ℂ)⁻¹) ≠ (1 : ℂ) ^ 0 + ((1 : ℂ)⁻¹) ^ 0 := by norm_num

/-- Formal derivative of $Y_0 = 1$ vanishes. -/
theorem derivative_vietaLucas_zero (R : Type*) [CommRing R] :
    derivative (vietaLucas R 0) = 0 := by simp

/-- Formal derivative identity $Y'_{r+1} = (r + 1) S_r$ over any commutative ring $R$. -/
@[simp, grind =] theorem derivative_vietaLucas_add_one (R : Type*) [CommRing R] (r : ℕ) :
    derivative (vietaLucas R (r + 1)) = C ((r + 1 : ℕ) : R) * Chebyshev.S R (r : ℕ) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show 1 + 1 = 2 from rfl, vietaLucas_two, Nat.cast_one, Chebyshev.S_one, derivative_sub,
      derivative_X_pow, derivative_ofNat]; simp
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = m + 3 by omega, vietaLucas_add_two_of_pos R (r := m + 1) (by omega),
      derivative_sub, derivative_mul, derivative_X, one_mul, ih1, ih0, vietaLucas_add_two R m]
    have hrec := chebyshevS_natCast_add_two R m
    simp only [C_eq_natCast]
    push_cast at hrec ⊢
    linear_combination ((m : R[X]) + 2) * (-hrec)

/-- Formal derivative formula for `PaperLib.Polynomial.vietaLucas` at every index
$r \in \mathbb{N}$. -/
theorem derivative_vietaLucas (R : Type*) [CommRing R] (r : ℕ) :
    derivative (vietaLucas R r) =
      if r = 0 then 0 else C (r : R) * Chebyshev.S R ((r - 1 : ℕ) : ℤ) := by
  cases r <;> simp

/-- Polynomial composition identity $Y_r(2 X) = 2 T_r(X)$ for $r \ge 1$, relating
`PaperLib.Polynomial.vietaLucas` to `Polynomial.Chebyshev.T`. -/
theorem vietaLucas_comp_two_mul_X (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    (vietaLucas R r).comp (2 * X) = 2 * Chebyshev.T R r := by
  rw [vietaLucas_eq_chebyshevC_of_pos R hr, Chebyshev.C_comp_two_mul_X]

/-- Over a characteristic-zero field $K$, $S_n(x) = U_n(x / 2)$ for all $n \in \mathbb{Z}$. -/
theorem eval_chebyshevS_eq_eval_chebyshevU {K : Type*} [Field K] [CharZero K]
    (n : ℤ) (x : K) :
    (Chebyshev.S K n).eval x = (Chebyshev.U K n).eval (x / 2) := by
  simpa [eval_comp, mul_div_cancel₀ x (two_ne_zero : (2 : K) ≠ 0)] using
    congr_arg (eval (x / 2)) (Chebyshev.S_comp_two_mul_X K n)

/-- Over a characteristic-zero field $K$, $Y_r(x) = 2 T_r(x / 2)$ for all $r \ge 1$. -/
theorem eval_vietaLucas_eq_two_mul_eval_chebyshevT {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) (x : K) :
    (vietaLucas K r).eval x = 2 * (Chebyshev.T K r).eval (x / 2) := by
  simpa [eval_comp, mul_div_cancel₀ x (two_ne_zero : (2 : K) ≠ 0)] using
    congr_arg (eval (x / 2)) (vietaLucas_comp_two_mul_X K hr)

/-- Real trigonometric identity $Y_r(2 \cos \theta) = 2 \cos(r \theta)$ for $r \ge 1$. -/
theorem eval_vietaLucas_two_mul_cos {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    (vietaLucas ℝ r).eval (2 * Real.cos θ) = 2 * Real.cos (r * θ) := by
  rw [vietaLucas_eq_chebyshevC_of_pos ℝ hr]; simp

/-- Exterior Joukowsky bound $\|S_r(t + t^{-1})\| \le (r + 1) \|t\|^r$ on $\mathbb{C}$ for
$\|t\| \ge 1$. -/
theorem norm_eval_chebyshevS_add_inv_le {t : ℂ} (ht : 1 ≤ ‖t‖) (r : ℕ) :
    ‖(Chebyshev.S ℂ (r : ℕ)).eval (t + t⁻¹)‖ ≤ (r + 1 : ℝ) * ‖t‖ ^ r := by
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have ht_pos : 0 < ‖t‖ := zero_lt_one.trans_le ht
  have hinv_le : ‖t‖⁻¹ ≤ ‖t‖ := (inv_le_one_of_one_le₀ ht).trans ht
  rw [eval_chebyshevS_add_inv_sum ht0]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i ∈ Finset.range (r + 1), ‖t ^ (r - i) * (t⁻¹) ^ i‖)
      ≤ ∑ _i ∈ Finset.range (r + 1), ‖t‖ ^ r := Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow, norm_pow, norm_inv]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) hinv_le i) (pow_nonneg ht_pos.le _)).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel (by omega)])
    _ = (r + 1 : ℝ) * ‖t‖ ^ r := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma norm_one_sub_serreParamInv_le_one {q : ℕ∞} (hq : q ≠ 0) :
    ‖(1 : ℂ) - serreParamInv ℂ q‖ ≤ 1 := by
  induction q using ENat.recTopCoe with
  | top => simp
  | coe n =>
    have hn0 : n ≠ 0 := fun h ↦ hq (by simp [h])
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    have hcast : ((1 : ℂ) - serreParamInv ℂ (n : ℕ)) = (((1 : ℝ) - (n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

/-- Exterior Joukowsky growth bound $\|X_{r,q}(t + t^{-1})\| \le (r + 1) \|t\|^r$ on $\mathbb{C}$
for $q \neq 0$ and $\|t\| \ge 1$. -/
theorem norm_eval_serreChebyshev_add_inv_le {q : ℕ∞} (hq : q ≠ 0) (r : ℕ) {t : ℂ}
    (ht : 1 ≤ ‖t‖) :
    ‖(serreChebyshev ℂ q r).eval (t + t⁻¹)‖ ≤ (r + 1 : ℝ) * ‖t‖ ^ r := by
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have ht_pos : 0 < ‖t‖ := zero_lt_one.trans_le ht
  cases r with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      rw [serreChebyshev_one, eval_X, Nat.cast_one, pow_one]
      have hinv : ‖t‖⁻¹ ≤ ‖t‖ := (inv_le_one_of_one_le₀ ht).trans ht
      have htri := norm_add_le t t⁻¹
      rw [norm_inv] at htri
      linarith
    | succ m =>
      rw [show m + 1 + 1 = m + 2 from rfl]
      have hdecomp : (serreChebyshev ℂ q (m + 2)).eval (t + t⁻¹) = t ^ (m + 2) + (t⁻¹) ^ (m + 2) +
            (1 - serreParamInv ℂ q) * (Chebyshev.S ℂ (m : ℕ)).eval (t + t⁻¹) := by
        rw [serreChebyshev_add_two, eval_sub, eval_mul, eval_C,
          eval_chebyshevS_add_two_add_inv ht0 m]; ring
      rw [hdecomp]
      have h1 : ‖t ^ (m + 2)‖ = ‖t‖ ^ (m + 2) := norm_pow t (m + 2)
      have h2 : ‖(t⁻¹) ^ (m + 2)‖ ≤ ‖t‖ ^ (m + 2) := by
        rw [norm_pow, norm_inv]
        exact (pow_le_one₀ (inv_nonneg.mpr ht_pos.le) (inv_le_one_of_one_le₀ ht)).trans
          (one_le_pow₀ ht)
      have h3 : ‖(1 - serreParamInv ℂ q) * (Chebyshev.S ℂ (m : ℕ)).eval (t + t⁻¹)‖ ≤
          (m + 1 : ℝ) * ‖t‖ ^ (m + 2) := by
        rw [norm_mul]
        have hstep1 := mul_le_mul (norm_one_sub_serreParamInv_le_one hq)
          (norm_eval_chebyshevS_add_inv_le ht m) (norm_nonneg _) zero_le_one
        have hm_nn : (0 : ℝ) ≤ m + 1 := by positivity
        have hstep2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega : m ≤ m + 2)) hm_nn
        linarith
      have htri1 := norm_add_le (t ^ (m + 2) + (t⁻¹) ^ (m + 2))
        ((1 - serreParamInv ℂ q) * (Chebyshev.S ℂ (m : ℕ)).eval (t + t⁻¹))
      have htri2 := norm_add_le (t ^ (m + 2)) ((t⁻¹) ^ (m + 2))
      have hcomb : ‖t‖ ^ (m + 2) + ‖t‖ ^ (m + 2) + (m + 1 : ℝ) * ‖t‖ ^ (m + 2) =
          ((m + 2 : ℕ) + 1 : ℝ) * ‖t‖ ^ (m + 2) := by push_cast; ring
      linarith

end Identities

/-! ### 3. Rational generating function and uniform convergence -/

section GeneratingFunction

/-- Factorization $1 - (z + z^{-1}) t + t^2 = (1 - z t)(1 - z^{-1} t)$ for nonzero
$z \in \mathbb{C}$. -/
theorem one_sub_add_inv_mul_add_sq {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    1 - (z + z⁻¹) * t + t ^ 2 = (1 - z * t) * (1 - z⁻¹ * t) := by
  linear_combination -t ^ 2 * mul_inv_cancel₀ hz

/-- For $z \neq 0$ and $\|t\| < \min(\|z\|, \|z\|^{-1})$, the generating-function denominator
$1 - (z + z^{-1}) t + t^2$ is nonzero. -/
theorem one_sub_add_inv_mul_add_sq_ne_zero {z t : ℂ} (hz : z ≠ 0)
    (ht : ‖t‖ < min ‖z‖ ‖z‖⁻¹) :
    1 - (z + z⁻¹) * t + t ^ 2 ≠ 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ht1 : ‖t‖ < ‖z‖ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : ‖t‖ < ‖z‖⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
  rw [one_sub_add_inv_mul_add_sq hz t]
  refine mul_ne_zero (fun h0 ↦ ?_) (fun h0 ↦ ?_)
  · have hnorm : ‖z‖ * ‖t‖ = 1 := by
      simpa [norm_mul] using congr_arg Norm.norm (sub_eq_zero.mp h0).symm
    linarith [mul_lt_mul_of_pos_left ht2 hz_pos, mul_inv_cancel₀ hz_pos.ne']
  · have hnorm : ‖z‖⁻¹ * ‖t‖ = 1 := by
      simpa [norm_mul] using congr_arg Norm.norm (sub_eq_zero.mp h0).symm
    linarith [mul_lt_mul_of_pos_left ht1 (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']

private lemma mul_sum_eval_serreChebyshev_pow {K : Type*} [Field K] (q : ℕ∞) (x t : K) (N : ℕ) :
    (1 - x * t + t ^ 2) *
        (∑ r ∈ Finset.range (N + 2), (serreChebyshev K q r).eval x * t ^ r) =
      (1 - serreParamInv K q * t ^ 2) -
        (serreChebyshev K q (N + 2)).eval x * t ^ (N + 2) +
        (serreChebyshev K q (N + 1)).eval x * t ^ (N + 3) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, serreChebyshev_zero, serreChebyshev_one,
      serreChebyshev_two]
    simp only [eval_one, pow_zero, mul_one, eval_X, pow_one, eval_sub, eval_pow, eval_C]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 2), mul_add, ih]
    have hrec := congr_arg (eval x) (serreChebyshev_add_three K q m)
    simp only [eval_sub, eval_mul, eval_X] at hrec
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 3 = m + 4 by omega]
    linear_combination t ^ (m + 3) * hrec

private lemma norm_eval_serreChebyshev_add_inv_le_max (q : ℕ∞) {z : ℂ} (hz : z ≠ 0) (r : ℕ) :
    ‖(serreChebyshev ℂ q r).eval (z + z⁻¹)‖ ≤ (r + 1 : ℝ) * (max ‖z‖ ‖z‖⁻¹) ^ r := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨w, hw1, hw_eq, hw_norm⟩ :
      ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w + w⁻¹ = z + z⁻¹ ∧ ‖w‖ = max ‖z‖ ‖z‖⁻¹ := by
    rcases le_or_gt 1 ‖z‖ with hz1 | hz1
    · exact ⟨z, hz1, rfl, (max_eq_left ((inv_le_one_of_one_le₀ hz1).trans hz1)).symm⟩
    · have hinv1 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hz_pos).mpr hz1.le
      exact ⟨z⁻¹, by simpa using hinv1, by rw [inv_inv, add_comm],
        by rw [norm_inv, max_eq_right (hz1.le.trans hinv1)]⟩
  rw [← hw_eq, ← hw_norm]
  by_cases hq : q = 0
  · subst hq
    have h0 : serreChebyshev ℂ 0 r = Chebyshev.S ℂ (r : ℕ) := by
      cases r with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ m => rw [serreChebyshev_add_two, serreParamInv_zero, map_zero, zero_mul, sub_zero]
    rw [h0]
    exact norm_eval_chebyshevS_add_inv_le hw1 r
  · exact norm_eval_serreChebyshev_add_inv_le hq r hw1

private lemma prod_max_lt_one_of_lt_min {z : ℂ} {s : ℝ} (hz : z ≠ 0) (hs0 : 0 ≤ s)
    (hs : s < min ‖z‖ ‖z‖⁻¹) :
    0 ≤ max ‖z‖ ‖z‖⁻¹ * s ∧ max ‖z‖ ‖z‖⁻¹ * s < 1 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hmin_pos : 0 < min ‖z‖ ‖z‖⁻¹ := lt_min hz_pos (inv_pos.mpr hz_pos)
  have hM_eq : max ‖z‖ ‖z‖⁻¹ = (min ‖z‖ ‖z‖⁻¹)⁻¹ := by
    rcases le_total ‖z‖ ‖z‖⁻¹ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
    · rw [max_eq_left hle, min_eq_right hle, inv_inv]
  exact ⟨by rw [hM_eq]; positivity, hM_eq ▸
    (mul_lt_mul_of_pos_left hs (inv_pos.mpr hmin_pos)).trans_eq (inv_mul_cancel₀ hmin_pos.ne')⟩

private lemma summable_linear_geometric {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun r : ℕ ↦ (r + 1 : ℝ) * ρ ^ r) := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
  have h1 : Summable (fun r : ℕ ↦ (r : ℝ) * ρ ^ r) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  exact (h1.add (summable_geometric_of_norm_lt_one hnorm)).congr fun r ↦ by ring

/-- Absolute summability of the Serre–Chebyshev generating series
$\sum_{r=0}^\infty X_{r,q}(z + z^{-1}) t^r$ for $z \neq 0$ and $\|t\| < \min(\|z\|, \|z\|^{-1})$. -/
theorem summable_norm_eval_serreChebyshev_add_inv_mul_pow (q : ℕ∞) {z t : ℂ} (hz : z ≠ 0)
    (ht : ‖t‖ < min ‖z‖ ‖z‖⁻¹) :
    Summable (fun r : ℕ ↦ ‖(serreChebyshev ℂ q r).eval (z + z⁻¹) * t ^ r‖) := by
  obtain ⟨hρ0, hρ1⟩ := prod_max_lt_one_of_lt_min hz (norm_nonneg t) ht
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (summable_linear_geometric hρ0 hρ1)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_eval_serreChebyshev_add_inv_le_max q hz r)
    (pow_nonneg (norm_nonneg t) r)

/-- Exact rational generating series
$\sum_{r=0}^\infty X_{r,q}(z + z^{-1}) t^r = (1 - q^{-1} t^2) / (1 - (z + z^{-1}) t + t^2)$
for $z \neq 0$ and $\|t\| < \min(\|z\|, \|z\|^{-1})$. -/
theorem hasSum_eval_serreChebyshev_add_inv_mul_pow (q : ℕ∞) {z t : ℂ} (hz : z ≠ 0)
    (ht : ‖t‖ < min ‖z‖ ‖z‖⁻¹) :
    HasSum (fun r : ℕ ↦ (serreChebyshev ℂ q r).eval (z + z⁻¹) * t ^ r)
      ((1 - serreParamInv ℂ q * t ^ 2) / (1 - (z + z⁻¹) * t + t ^ 2)) := by
  let f : ℕ → ℂ := fun r ↦ (serreChebyshev ℂ q r).eval (z + z⁻¹) * t ^ r
  have hsum : Summable f := (summable_norm_eval_serreChebyshev_add_inv_mul_pow q hz ht).of_norm
  have hf_zero : Tendsto f atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hf2 : Tendsto (fun N : ℕ ↦ f (N + 2)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).mpr hf_zero
  have hf1 : Tendsto (fun N : ℕ ↦ f (N + 1) * t ^ 2) atTop (𝓝 0) := by
    simpa [zero_mul] using ((tendsto_add_atTop_iff_nat 1).mpr hf_zero).mul_const (t ^ 2)
  have hden : 1 - (z + z⁻¹) * t + t ^ 2 ≠ 0 := one_sub_add_inv_mul_add_sq_ne_zero hz ht
  have hpart : ∀ N : ℕ, (∑ r ∈ Finset.range (N + 2), f r) =
      ((1 - serreParamInv ℂ q * t ^ 2) - f (N + 2) + f (N + 1) * t ^ 2) /
        (1 - (z + z⁻¹) * t + t ^ 2) := fun N ↦
    eq_div_of_mul_eq hden (by rw [mul_comm, mul_sum_eval_serreChebyshev_pow]; dsimp [f]; ring)
  have htend_shift :
      Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 2), f r) atTop
        (𝓝 ((1 - serreParamInv ℂ q * t ^ 2) / (1 - (z + z⁻¹) * t + t ^ 2))) := by
    simp_rw [hpart]
    have hnum :
        Tendsto (fun N : ℕ ↦ (1 - serreParamInv ℂ q * t ^ 2) - f (N + 2) + f (N + 1) * t ^ 2)
          atTop (𝓝 (1 - serreParamInv ℂ q * t ^ 2)) := by
      simpa using (tendsto_const_nhds.sub hf2).add hf1
    exact hnum.div_const _
  have htend_tsum :
      Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (N + 2), f r) atTop (𝓝 (∑' r, f r)) :=
    (tendsto_add_atTop_iff_nat 2).mpr hsum.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique htend_tsum htend_shift ▸ hsum.hasSum

/-- `tsum` form of the Serre–Chebyshev rational generating function for $z \neq 0$ and
$\|t\| < \min(\|z\|, \|z\|^{-1})$. -/
theorem tsum_eval_serreChebyshev_add_inv_mul_pow (q : ℕ∞) {z t : ℂ} (hz : z ≠ 0)
    (ht : ‖t‖ < min ‖z‖ ‖z‖⁻¹) :
    (∑' r : ℕ, (serreChebyshev ℂ q r).eval (z + z⁻¹) * t ^ r) =
      (1 - serreParamInv ℂ q * t ^ 2) / (1 - (z + z⁻¹) * t + t ^ 2) :=
  (hasSum_eval_serreChebyshev_add_inv_mul_pow q hz ht).tsum_eq

/-- Uniform convergence of the partial sums of $\sum_{r=0}^\infty X_{r,q}(z + z^{-1}) t^r$ to the
rational generating function on any compact subset
$K \subseteq B(0, \min(\|z\|, \|z\|^{-1}))$. -/
theorem tendstoUniformlyOn_eval_serreChebyshev_add_inv_mul_pow (q : ℕ∞) {z : ℂ} (hz : z ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ Metric.ball (0 : ℂ) (min ‖z‖ ‖z‖⁻¹)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ r ∈ Finset.range N, (serreChebyshev ℂ q r).eval (z + z⁻¹) * t ^ r)
      (fun t ↦ (1 - serreParamInv ℂ q * t ^ 2) / (1 - (z + z⁻¹) * t + t ^ 2))
      atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  · obtain ⟨t₀, ht₀K, ht₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have ht₀_lt : ‖t₀‖ < min ‖z‖ ‖z‖⁻¹ := by
      simpa [Metric.mem_ball, dist_zero_right] using hK_sub ht₀K
    obtain ⟨hρ0, hρ1⟩ := prod_max_lt_one_of_lt_min hz (norm_nonneg t₀) ht₀_lt
    have hM_nn : 0 ≤ max ‖z‖ ‖z‖⁻¹ := le_trans (norm_nonneg z) (le_max_left _ _)
    have htsum := tendstoUniformlyOn_tsum_nat (s := K) (summable_linear_geometric hρ0 hρ1)
      (f := fun r t ↦ (serreChebyshev ℂ q r).eval (z + z⁻¹) * t ^ r) fun r t htK ↦ by
        rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
        exact mul_le_mul (norm_eval_serreChebyshev_add_inv_le_max q hz r)
          (pow_le_pow_left₀ (norm_nonneg t) (ht₀_max htK) r) (pow_nonneg (norm_nonneg t) r)
          (mul_nonneg (by positivity) (pow_nonneg hM_nn r))
    exact htsum.congr_right fun t htK ↦ tsum_eval_serreChebyshev_add_inv_mul_pow q hz
      (by simpa [Metric.mem_ball, dist_zero_right] using hK_sub htK)

private lemma exists_add_inv_eq_ofReal_of_abs_le {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R + R⁻¹) :
    ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = (x : ℂ) ∧ min R R⁻¹ ≤ min ‖z‖ ‖z‖⁻¹ := by
  have hmin_le_one : min R R⁻¹ ≤ 1 := by
    rcases le_or_gt R 1 with hR1 | hR1
    · exact (min_le_left _ _).trans hR1
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ hR1.le)
  by_cases hx2 : |x| ≤ 2
  · have hxh : (x / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx2]
    let z : ℂ := ⟨x / 2, Real.sqrt (1 - (x / 2) ^ 2)⟩
    have hy_sq : Real.sqrt (1 - (x / 2) ^ 2) ^ 2 = 1 - (x / 2) ^ 2 := Real.sq_sqrt (by linarith)
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; dsimp [z]; nlinarith
    have hnorm : ‖z‖ = 1 := by rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have hsum : z + z⁻¹ = (x : ℂ) := by
      apply Complex.ext <;> simp [z, Complex.inv_re, Complex.inv_im, hnsq]
    exact ⟨z, norm_ne_zero_iff.mp (by linarith), hsum, by simpa [hnorm] using hmin_le_one⟩
  · push Not at hx2
    have hdisc : 0 < x ^ 2 - 4 := by
      have hsq : (2 : ℝ) ^ 2 < |x| ^ 2 := pow_lt_pow_left₀ hx2 (by positivity) two_ne_zero
      rw [sq_abs] at hsq; linarith
    let s : ℝ := Real.sqrt (x ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
    have hs_sq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt hdisc.le
    let r : ℝ := (|x| + s) / 2
    have hr1 : 1 < r := by change 1 < (|x| + s) / 2; linarith
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hrinv : r⁻¹ = (|x| - s) / 2 := inv_eq_of_mul_eq_one_right
      (by change ((|x| + s) / 2) * ((|x| - s) / 2) = 1; nlinarith [sq_abs x])
    have hr_sum : r + r⁻¹ = |x| := by
      rw [hrinv]; change (|x| + s) / 2 + (|x| - s) / 2 = |x|; ring
    let R₀ : ℝ := max R R⁻¹
    have hR₀_ge : 1 ≤ R₀ := by
      rcases le_or_gt 1 R with h1 | h1
      · exact h1.trans (le_max_left _ _)
      · exact ((one_le_inv₀ hR).mpr h1.le).trans (le_max_right _ _)
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge
    have hR₀_inv : R₀⁻¹ = min R R⁻¹ := by
      rcases le_total R R⁻¹ with hle | hle
      · dsimp [R₀]; rw [max_eq_right hle, min_eq_left hle, inv_inv]
      · dsimp [R₀]; rw [max_eq_left hle, min_eq_right hle]
    have hR₀_sum : R₀ + R₀⁻¹ = R + R⁻¹ := by
      rcases le_total R R⁻¹ with hle | hle
      · dsimp [R₀]; rw [max_eq_right hle, inv_inv, add_comm]
      · dsimp [R₀]; rw [max_eq_left hle]
    have hr_le_R₀ : r ≤ R₀ := by
      have hdiff : (R₀ - r) * (r * R₀ - 1) = r * R₀ * ((R₀ + R₀⁻¹) - (r + r⁻¹)) := by
        field_simp [hr_pos.ne', hR₀_pos.ne']; ring
      have hnn : 0 ≤ (R₀ - r) * (r * R₀ - 1) :=
        hdiff ▸ mul_nonneg (mul_pos hr_pos hR₀_pos).le (by linarith [hr_sum, hR₀_sum, hx])
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hnn
        (sub_pos.mpr (one_lt_mul_of_lt_of_le hr1 hR₀_ge)))
    have hmin_le : min R R⁻¹ ≤ min r r⁻¹ := by
      rw [← hR₀_inv, min_eq_right ((inv_le_one_of_one_le₀ hr1.le).trans hr1.le)]
      exact inv_anti₀ hr_pos hr_le_R₀
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ⟨(r : ℂ), Complex.ofReal_ne_zero.mpr hr_pos.ne',
        by rw [← Complex.ofReal_inv, ← Complex.ofReal_add, hr_sum, abs_of_nonneg hx0],
        by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hmin_le⟩
    · exact ⟨-(r : ℂ), neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        by rw [inv_neg, ← neg_add, ← Complex.ofReal_inv, ← Complex.ofReal_add, hr_sum,
          abs_of_neg hx0, Complex.ofReal_neg, neg_neg],
        by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] using hmin_le⟩

/-- For $0 < R$, $|x| \le R + R^{-1}$, and $\|t\| < \min(R, R^{-1})$, the real-parameter quadratic
denominator $1 - x t + t^2 \in \mathbb{C}$ is nonzero. -/
theorem one_sub_ofReal_mul_add_sq_ne_zero_of_abs_le_add_inv {x R : ℝ} (hR : 0 < R)
    (hx : |x| ≤ R + R⁻¹) {t : ℂ} (ht : ‖t‖ < min R R⁻¹) :
    1 - (x : ℂ) * t + t ^ 2 ≠ 0 := by
  obtain ⟨z, hz0, hzx, hmin⟩ := exists_add_inv_eq_ofReal_of_abs_le hR hx
  exact hzx ▸ one_sub_add_inv_mul_add_sq_ne_zero hz0 (ht.trans_le hmin)

/-- Absolute summability of $\sum_{r=0}^\infty X_{r,q}(x) t^r$ for $x \in \mathbb{R}$ with
$|x| \le R + R^{-1}$ ($0 < R$) and $\|t\| < \min(R, R^{-1})$. -/
theorem summable_norm_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv (q : ℕ∞) {x R : ℝ}
    (hR : 0 < R) (hx : |x| ≤ R + R⁻¹) {t : ℂ} (ht : ‖t‖ < min R R⁻¹) :
    Summable (fun r : ℕ ↦ ‖(((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r‖) := by
  obtain ⟨z, hz0, hzx, hmin⟩ := exists_add_inv_eq_ofReal_of_abs_le hR hx
  simpa [ofReal_eval_serreChebyshev, ← hzx] using
    summable_norm_eval_serreChebyshev_add_inv_mul_pow q hz0 (ht.trans_le hmin)

/-- Rational generating function $\sum_{r=0}^\infty X_{r,q}(x) t^r =
(1 - q^{-1} t^2) / (1 - x t + t^2)$ for $x \in \mathbb{R}$ with $|x| \le R + R^{-1}$ ($0 < R$) and
$\|t\| < \min(R, R^{-1})$. -/
theorem hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv (q : ℕ∞) {x R : ℝ}
    (hR : 0 < R) (hx : |x| ≤ R + R⁻¹) {t : ℂ} (ht : ‖t‖ < min R R⁻¹) :
    HasSum (fun r : ℕ ↦ (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r)
      ((1 - serreParamInv ℂ q * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2)) := by
  obtain ⟨z, hz0, hzx, hmin⟩ := exists_add_inv_eq_ofReal_of_abs_le hR hx
  simpa [ofReal_eval_serreChebyshev, ← hzx] using
    hasSum_eval_serreChebyshev_add_inv_mul_pow q hz0 (ht.trans_le hmin)

/-- `tsum` form of the Serre–Chebyshev generating function for $x \in \mathbb{R}$ with
$|x| \le R + R^{-1}$ ($0 < R$) and $\|t\| < \min(R, R^{-1})$. -/
theorem tsum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv (q : ℕ∞) {x R : ℝ}
    (hR : 0 < R) (hx : |x| ≤ R + R⁻¹) {t : ℂ} (ht : ‖t‖ < min R R⁻¹) :
    (∑' r : ℕ, (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r) =
      (1 - serreParamInv ℂ q * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2) :=
  (hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv q hR hx ht).tsum_eq

/-- Uniform convergence on compact subsets $K \subseteq B(0, \min(R, R^{-1}))$ for real $x$ with
$|x| \le R + R^{-1}$ ($0 < R$). -/
theorem tendstoUniformlyOn_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv (q : ℕ∞) {x R : ℝ}
    (hR : 0 < R) (hx : |x| ≤ R + R⁻¹) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ Metric.ball (0 : ℂ) (min R R⁻¹)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ r ∈ Finset.range N, (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r)
      (fun t ↦ (1 - serreParamInv ℂ q * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2))
      atTop K := by
  obtain ⟨z, hz0, hzx, hmin⟩ := exists_add_inv_eq_ofReal_of_abs_le hR hx
  simpa [ofReal_eval_serreChebyshev, ← hzx] using
    tendstoUniformlyOn_eval_serreChebyshev_add_inv_mul_pow q hz0 hK
      (hK_sub.trans (Metric.ball_subset_ball hmin))

/-- For $|x| \le 2$ and $\|t\| < 1$, the denominator $1 - x t + t^2 \in \mathbb{C}$ is nonzero. -/
theorem one_sub_ofReal_mul_add_sq_ne_zero_of_abs_le_two {x : ℝ} (hx : |x| ≤ 2) {t : ℂ}
    (ht : ‖t‖ < 1) : 1 - (x : ℂ) * t + t ^ 2 ≠ 0 :=
  one_sub_ofReal_mul_add_sq_ne_zero_of_abs_le_add_inv zero_lt_one (by norm_num; exact hx)
    (by simpa using ht)

/-- Absolute summability of $\sum_{r=0}^\infty X_{r,q}(x) t^r$ for $|x| \le 2$ and $\|t\| < 1$. -/
theorem summable_norm_eval_serreChebyshev_real_mul_pow_of_abs_le_two (q : ℕ∞) {x : ℝ}
    (hx : |x| ≤ 2) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun r : ℕ ↦ ‖(((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r‖) :=
  summable_norm_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv q zero_lt_one
    (by norm_num; exact hx) (by simpa using ht)

/-- Rational generating function $\sum_{r=0}^\infty X_{r,q}(x) t^r =
(1 - q^{-1} t^2) / (1 - x t + t^2)$ for $x \in [-2, 2]$ and $\|t\| < 1$. -/
theorem hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_two (q : ℕ∞) {x : ℝ} (hx : |x| ≤ 2)
    {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun r : ℕ ↦ (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r)
      ((1 - serreParamInv ℂ q * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2)) :=
  hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv q zero_lt_one
    (by norm_num; exact hx) (by simpa using ht)

/-- `tsum` form of the Serre–Chebyshev generating function for $x \in [-2, 2]$ and $\|t\| < 1$. -/
theorem tsum_eval_serreChebyshev_real_mul_pow_of_abs_le_two (q : ℕ∞) {x : ℝ} (hx : |x| ≤ 2)
    {t : ℂ} (ht : ‖t‖ < 1) :
    (∑' r : ℕ, (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r) =
      (1 - serreParamInv ℂ q * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2) :=
  (hasSum_eval_serreChebyshev_real_mul_pow_of_abs_le_two q hx ht).tsum_eq

/-- Uniform convergence on compact subsets $K \subseteq B(0, 1)$ for $x \in [-2, 2]$. -/
theorem tendstoUniformlyOn_eval_serreChebyshev_real_mul_pow_of_abs_le_two (q : ℕ∞) {x : ℝ}
    (hx : |x| ≤ 2) {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ r ∈ Finset.range N, (((serreChebyshev ℝ q r).eval x : ℝ) : ℂ) * t ^ r)
      (fun t ↦ (1 - serreParamInv ℂ q * t ^ 2) / (1 - (x : ℂ) * t + t ^ 2)) atTop K :=
  tendstoUniformlyOn_eval_serreChebyshev_real_mul_pow_of_abs_le_add_inv q zero_lt_one
    (by norm_num; exact hx) hK (by simpa using hK_sub)

end GeneratingFunction

/-! ### 4. Decomposition of monomials `X ^ n` -/

section MonomialDecomposition

/-- Ballot binomial difference $\binom{n}{k} - \binom{n}{k-1} \in \mathbb{Z}$ (with
$\binom{n}{-1} = 0$ at $k = 0$), governing the expansion of $X^n$ in Vieta–Fibonacci polynomials. -/
def ballotChooseDiff (n k : ℕ) : ℤ :=
  (n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ)

/-- Explicit formula for `PaperLib.Polynomial.ballotChooseDiff`. -/
theorem ballotChooseDiff_def (n k : ℕ) :
    ballotChooseDiff n k = (n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ) := by rfl

/-- At $k = 0$, `PaperLib.Polynomial.ballotChooseDiff` evaluates to $1$. -/
@[simp, grind =] theorem ballotChooseDiff_zero (n : ℕ) : ballotChooseDiff n 0 = 1 := by
  simp [ballotChooseDiff]

/-- At $k + 1$, `PaperLib.Polynomial.ballotChooseDiff` equals $\binom{n}{k+1} - \binom{n}{k}$. -/
@[simp, grind =] theorem ballotChooseDiff_succ (n k : ℕ) :
    ballotChooseDiff n (k + 1) = (n.choose (k + 1) : ℤ) - (n.choose k : ℤ) := by
  simp [ballotChooseDiff]

/-- For $2 k \le n$, the ballot binomial difference $\binom{n}{k} - \binom{n}{k-1}$ is
nonnegative. -/
theorem ballotChooseDiff_nonneg {n k : ℕ} (hk : 2 * k ≤ n) : 0 ≤ ballotChooseDiff n k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [ballotChooseDiff_succ, sub_nonneg, Int.ofNat_le]
    have hmul : n.choose m * (m + 1) ≤ n.choose (m + 1) * (m + 1) := by
      rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma add_inv_pow_eq_sum_eval_vietaLucas {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    (n : ℕ) :
    (z + z⁻¹) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.choose k : K) * (vietaLucas K (n - 2 * k)).eval (z + z⁻¹) := by
  let f : ℕ → K := fun k ↦ z ^ k * (z⁻¹) ^ (n - k) * (n.choose k : K)
  have hpair : ∀ k : ℕ, 2 * k < n →
      f k + f (n - k) = (n.choose k : K) * (vietaLucas K (n - 2 * k)).eval (z + z⁻¹) := by
    intro k hk
    rw [eval_vietaLucas_add_inv (by omega) hz]; dsimp [f]
    have h1 : z ^ k * (z⁻¹) ^ (n - k) = (z⁻¹) ^ (n - 2 * k) := by
      rw [show n - k = k + (n - 2 * k) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, one_mul]
    have h2 : z ^ (n - k) * (z⁻¹) ^ k = z ^ (n - 2 * k) := by
      rw [show n - k = (n - 2 * k) + k by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, mul_one]
    rw [Nat.choose_symm (by omega), show n - (n - k) = k by omega, h1, h2]; ring
  rw [add_pow z z⁻¹ n]
  change (∑ k ∈ Finset.range (n + 1), f k) = _
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hsplit :
        (∑ k ∈ Finset.range (2 * m + 1), f k) =
          (∑ k ∈ Finset.range m, (f k + f (2 * m - k))) + f m := by
      rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
      have hrefl :
          (∑ x ∈ Finset.range m, f (m + 1 + x)) = ∑ k ∈ Finset.range m, f (2 * m - k) := by
        rw [← Finset.sum_range_reflect]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; congr 1; omega
      rw [hrefl, show (∑ x ∈ Finset.range m, f x) + f m + ∑ k ∈ Finset.range m, f (2 * m - k) =
        ((∑ x ∈ Finset.range m, f x) + ∑ k ∈ Finset.range m, f (2 * m - k)) + f m by ring,
        ← Finset.sum_add_distrib]
    rw [hsplit, show (2 * m) / 2 + 1 = m + 1 by omega, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ hpair k (by rw [Finset.mem_range] at hk; omega)
    · dsimp [f]
      rw [show 2 * m - m = m by omega, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul,
        Nat.sub_self, vietaLucas_zero, eval_one, mul_one]
  · have hsplit :
        (∑ k ∈ Finset.range (2 * m + 1 + 1), f k) =
          ∑ k ∈ Finset.range (m + 1), (f k + f (2 * m + 1 - k)) := by
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
      have hrefl :
          (∑ x ∈ Finset.range (m + 1), f (m + 1 + x)) =
            ∑ k ∈ Finset.range (m + 1), f (2 * m + 1 - k) := by
        rw [← Finset.sum_range_reflect]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; congr 1; omega
      rw [hrefl, ← Finset.sum_add_distrib]
    rw [hsplit, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    exact Finset.sum_congr rfl fun k hk ↦ hpair k (by rw [Finset.mem_range] at hk; omega)

/-- Expansion of the monomial $X^n \in R[X]$ in the Vieta–Lucas basis:
$X^n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{k} Y_{n-2k}$ for all $n \in \mathbb{N}$ and any
commutative ring $R$. -/
theorem X_pow_eq_sum_vietaLucas (R : Type*) [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1), C (n.choose k : R) * vietaLucas R (n - 2 * k) := by
  have hreal :
      (X : ℝ[X]) ^ n =
        ∑ k ∈ Finset.range (n / 2 + 1), C (n.choose k : ℝ) * vietaLucas ℝ (n - 2 * k) := by
    apply eq_of_infinite_eval_eq
    let g : ℕ → ℝ := fun m ↦ (m + 2 : ℝ) + (m + 2 : ℝ)⁻¹
    have hg_inj : Function.Injective g := StrictMono.injective fun a b hab ↦ by
      dsimp [g]
      have ha1 : (1 : ℝ) < (a + 2 : ℝ) := by exact_mod_cast (by omega : 1 < a + 2)
      have hab' : (a + 2 : ℝ) < (b + 2 : ℝ) := by exact_mod_cast Nat.add_lt_add_right hab 2
      have ha_pos : (0 : ℝ) < (a + 2 : ℝ) := zero_lt_one.trans ha1
      have hb_pos : (0 : ℝ) < (b + 2 : ℝ) := ha_pos.trans hab'
      have hdiff : ((b + 2 : ℝ) + (b + 2 : ℝ)⁻¹) - ((a + 2 : ℝ) + (a + 2 : ℝ)⁻¹) =
          ((b + 2 : ℝ) - (a + 2 : ℝ)) * ((a + 2 : ℝ) * (b + 2 : ℝ) - 1) /
            ((a + 2 : ℝ) * (b + 2 : ℝ)) := by field_simp; ring
      have hprod : (0 : ℝ) < (a + 2 : ℝ) * (b + 2 : ℝ) - 1 := by nlinarith
      linarith [div_pos (mul_pos (sub_pos.mpr hab') hprod) (mul_pos ha_pos hb_pos)]
    refine (Set.infinite_range_of_injective hg_inj).mono ?_
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    exact add_inv_pow_eq_sum_eval_vietaLucas (by positivity : (m + 2 : ℝ) ≠ 0) n
  have hint :
      (X : ℤ[X]) ^ n =
        ∑ k ∈ Finset.range (n / 2 + 1), C (n.choose k : ℤ) * vietaLucas ℤ (n - 2 * k) := by
    apply _root_.Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa [_root_.Polynomial.map_sum, map_vietaLucas] using hreal
  simpa [_root_.Polynomial.map_sum, map_vietaLucas] using
    congr_arg (_root_.Polynomial.map (Int.castRingHom R)) hint

/-- Expansion of the monomial $X^n \in R[X]$ in the `Polynomial.Chebyshev.S` basis:
$X^n = \sum_{k=0}^{\lfloor n/2 \rfloor} (\binom{n}{k} - \binom{n}{k-1}) S_{n-2k}$ for all
$n \in \mathbb{N}$ and any commutative ring $R$. -/
theorem X_pow_eq_sum_chebyshevS (R : Type*) [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (ballotChooseDiff n k : R) * Chebyshev.S R ((n - 2 * k : ℕ) : ℤ) := by
  rw [X_pow_eq_sum_vietaLucas R n]
  let M : ℕ := n / 2
  change (∑ k ∈ Finset.range (M + 1), C (n.choose k : R) * vietaLucas R (n - 2 * k)) =
    ∑ k ∈ Finset.range (M + 1),
      C (ballotChooseDiff n k : R) * Chebyshev.S R ((n - 2 * k : ℕ) : ℤ)
  rw [Finset.sum_range_succ _ M]
  have hmid : (∑ k ∈ Finset.range M, C (n.choose k : R) * vietaLucas R (n - 2 * k)) =
      (∑ k ∈ Finset.range M, C (n.choose k : R) * Chebyshev.S R ((n - 2 * k : ℕ) : ℤ)) -
        ∑ k ∈ Finset.range M,
          C (n.choose k : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [show n - 2 * k = (n - 2 * (k + 1)) + 2 by omega, vietaLucas_add_two, mul_sub]
  have hlast : vietaLucas R (n - 2 * M) = Chebyshev.S R ((n - 2 * M : ℕ) : ℤ) := by
    rcases (by omega : n - 2 * M = 0 ∨ n - 2 * M = 1) with h0 | h1 <;> [simp [h0]; simp [h1]]
  have hcomb :
      (∑ k ∈ Finset.range M, C (n.choose k : R) * Chebyshev.S R ((n - 2 * k : ℕ) : ℤ)) -
        (∑ k ∈ Finset.range M,
          C (n.choose k : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ)) +
        C (n.choose M : R) * Chebyshev.S R ((n - 2 * M : ℕ) : ℤ) =
      (∑ k ∈ Finset.range (M + 1), C (n.choose k : R) * Chebyshev.S R ((n - 2 * k : ℕ) : ℤ)) -
        ∑ k ∈ Finset.range M,
          C (n.choose k : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ _ M]; ring
  rw [hmid, hlast, hcomb, Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M]
  have hrearr :
      (∑ k ∈ Finset.range M,
          C (n.choose (k + 1) : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ)) +
          C (n.choose 0 : R) * Chebyshev.S R ((n - 2 * 0 : ℕ) : ℤ) -
          ∑ k ∈ Finset.range M,
            C (n.choose k : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ) =
        ((∑ k ∈ Finset.range M,
            C (n.choose (k + 1) : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ)) -
          ∑ k ∈ Finset.range M,
            C (n.choose k : R) * Chebyshev.S R ((n - 2 * (k + 1) : ℕ) : ℤ)) +
          C (n.choose 0 : R) * Chebyshev.S R ((n - 2 * 0 : ℕ) : ℤ) := by ring
  rw [hrearr, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ballotChooseDiff_succ, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub, sub_mul]
  · simp

private lemma sum_triangle_reindex {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → ℕ → α) :
    (∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - m + 1), f m (m + j)) =
      ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (k + 1), f m k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1), ← ih]
    have hsplit : (∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - m + 1), f m (m + j)) =
        (∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - m + 1), f m (m + j)) +
          ∑ m ∈ Finset.range (M + 1), f m (M + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [show M + 1 - m + 1 = (M - m + 1) + 1 by omega, Finset.sum_range_succ,
          show m + (M - m + 1) = M + 1 by omega]
    rw [hsplit, Nat.sub_self, Finset.sum_range_one, add_zero, add_assoc,
      ← Finset.sum_range_succ _ (M + 1)]

/-- Expansion of the monomial $X^n \in K[X]$ in the parameterized Serre–Chebyshev basis
$\{X_{n-2k,q}\}_{0 \le k \le \lfloor n/2 \rfloor}$ over any field $K$ and any
$q \in \mathbb{N}^\infty$. -/
theorem X_pow_eq_sum_serreChebyshev (K : Type*) [Field K] (q : ℕ∞) (n : ℕ) :
    (X : K[X]) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C (∑ m ∈ Finset.range (k + 1), serreParamInv K q ^ (k - m) * (ballotChooseDiff n m : K)) *
          serreChebyshev K q (n - 2 * k) := by
  rw [X_pow_eq_sum_chebyshevS K n]
  let M : ℕ := n / 2
  let F : ℕ → ℕ → K[X] := fun m k ↦
    C (serreParamInv K q ^ (k - m) * (ballotChooseDiff n m : K)) * serreChebyshev K q (n - 2 * k)
  have hstep : (∑ m ∈ Finset.range (M + 1), C (ballotChooseDiff n m : K) *
        Chebyshev.S K ((n - 2 * m : ℕ) : ℤ)) =
      ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - m + 1), F m (m + j) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [chebyshevS_eq_sum_serreChebyshev K q (n - 2 * m),
      show (n - 2 * m) / 2 + 1 = M - m + 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [F]
    rw [Nat.add_sub_cancel_left, ← mul_assoc, ← map_mul, mul_comm (ballotChooseDiff n m : K),
      show n - 2 * m - 2 * j = n - 2 * (m + j) by omega]
  change (∑ m ∈ Finset.range (M + 1),
      C (ballotChooseDiff n m : K) * Chebyshev.S K ((n - 2 * m : ℕ) : ℤ)) =
    ∑ k ∈ Finset.range (M + 1),
      C (∑ m ∈ Finset.range (k + 1), serreParamInv K q ^ (k - m) * (ballotChooseDiff n m : K)) *
        serreChebyshev K q (n - 2 * k)
  rw [hstep, sum_triangle_reindex M F]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_sum, Finset.sum_mul]

/-- Scalar evaluation form of `PaperLib.Polynomial.X_pow_eq_sum_vietaLucas`. -/
theorem pow_eq_sum_eval_vietaLucas {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1), (n.choose k : R) * (vietaLucas R (n - 2 * k)).eval x := by
  simpa [eval_finsetSum] using congr_arg (eval x) (X_pow_eq_sum_vietaLucas R n)

/-- Scalar evaluation form of `PaperLib.Polynomial.X_pow_eq_sum_chebyshevS`. -/
theorem pow_eq_sum_eval_chebyshevS {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (ballotChooseDiff n k : R) * (Chebyshev.S R ((n - 2 * k : ℕ) : ℤ)).eval x := by
  simpa [eval_finsetSum] using congr_arg (eval x) (X_pow_eq_sum_chebyshevS R n)

/-- Scalar evaluation form of `PaperLib.Polynomial.X_pow_eq_sum_serreChebyshev`. -/
theorem pow_eq_sum_eval_serreChebyshev {K : Type*} [Field K] (q : ℕ∞) (n : ℕ) (x : K) :
    x ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ m ∈ Finset.range (k + 1), serreParamInv K q ^ (k - m) * (ballotChooseDiff n m : K)) *
          (serreChebyshev K q (n - 2 * k)).eval x := by
  simpa [eval_finsetSum] using congr_arg (eval x) (X_pow_eq_sum_serreChebyshev K q n)

end MonomialDecomposition

end PaperLib.Polynomial
