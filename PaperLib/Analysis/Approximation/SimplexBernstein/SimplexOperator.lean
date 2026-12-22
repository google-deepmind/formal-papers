module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Analysis.Convex.StdSimplex
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Multivariate Simplex Bernstein Representations, Operator, and Bernstein Inversion

Multivariate Bernstein basis polynomials on the standard $m$-dimensional probability simplex
$\Delta^m \subset \mathbb{R}^{m+1}$, the simplex Bernstein operator $B_n$, and a proof in Lean with
standard axioms of
quantitative Bernstein inversion on $\Delta^m$.

## Main declarations

* `MvPolynomial.simplexDomain`, `MvPolynomial.simplexIndex`,
  `MvPolynomial.simplexBernsteinBasis`, `MvPolynomial.HasBernsteinCoeffsIn`,
  `MvPolynomial.simplexBernstein_coeffs_unique`,
  `MvPolynomial.abs_le_of_hasBernsteinCoeffsIn_Icc`: simplex domain, multi-index grid, Bernstein
  basis, coefficient uniqueness, and uniform sup-norm bound.
* `MvPolynomial.simplexBernsteinOp`, `MvPolynomial.abs_eval_simplexBernsteinOp_le`,
  `MvPolynomial.exists_totalDegree_le_eval_simplexBernsteinOp`: simplex Bernstein operator,
  sup-norm contraction, and preservation of total polynomial degree $\le k$.
* `MvPolynomial.abs_eval_derivative_unitIcc_le`,
  `MvPolynomial.weighted_second_derivative_unitIcc_le`,
  `MvPolynomial.eval_simplexBernsteinOp_sub_succ`,
  `MvPolynomial.abs_eval_simplexBernsteinOp_sub_succ_le`,
  `MvPolynomial.tendsto_eval_simplexBernsteinOp`, `MvPolynomial.simplexBernsteinOp_sub_le`,
  `MvPolynomial.bernstein_inversion`,
  `MvPolynomial.hasBernsteinCoeffsIn_Icc_of_bernstein_inversion`: univariate weighted
  second-derivative bound, one-step Bernstein difference bound, convergence, telescoping rate
  $\|B_n P - P\|_{\Delta^m} \le 8(m + 1)(k^2 / n)\|P\|_{\Delta^m}$, and Neumann-series inversion.

## References

* Jessica Taylor, *Dice enterprises and polynomial approximation: uniform query tails*,
  arXiv:2610.38964 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

open Finset Filter
open scoped BigOperators Polynomial Topology

/-! ### Part 1: Standard simplex domain, multi-index grid, and Bernstein basis -/

/-- The standard $m$-dimensional probability simplex in $\mathbb{R}^{m+1}$, realized as the
image of weight vectors of `Convexity.StdSimplex ℝ (Fin (m + 1))`. -/
def simplexDomain (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ (t.weights : Fin (m + 1) → ℝ)

/-- Definitional formula for `MvPolynomial.simplexDomain`. -/
theorem simplexDomain_def (m : ℕ) : simplexDomain m =
    Set.range fun t : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ (t.weights : Fin (m + 1) → ℝ) := rfl

/-- Membership in `MvPolynomial.simplexDomain m` is coordinatewise nonnegativity and unit sum. -/
@[simp, grind =]
theorem mem_simplexDomain_iff {m : ℕ} {p : Fin (m + 1) → ℝ} :
    p ∈ simplexDomain m ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every coordinate of a point in `MvPolynomial.simplexDomain m` is at most $1$. -/
theorem simplexDomain_coord_le_one {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplexDomain m) (i : Fin (m + 1)) : p i ≤ 1 := by
  have hp' := mem_simplexDomain_iff.mp hp
  exact hp'.2 ▸ Finset.single_le_sum (fun j _ ↦ hp'.1 j) (Finset.mem_univ i)

/-- The standard simplex vertex `Pi.single i 1` belongs to `MvPolynomial.simplexDomain m`. -/
theorem single_mem_simplexDomain {m : ℕ} (i : Fin (m + 1)) :
    Pi.single i (1 : ℝ) ∈ simplexDomain m := by
  refine mem_simplexDomain_iff.mpr ⟨fun j ↦ ?_, by simp⟩
  by_cases hji : j = i <;> simp [hji]

/-- `MvPolynomial.simplexDomain m` is nonempty. -/
theorem simplexDomain_nonempty (m : ℕ) : (simplexDomain m).Nonempty :=
  ⟨Pi.single 0 1, single_mem_simplexDomain 0⟩

/-- `MvPolynomial.simplexDomain m` is convex. -/
theorem convex_simplexDomain (m : ℕ) : Convex ℝ (simplexDomain m) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin (m + 1))

/-- `MvPolynomial.simplexDomain m` is compact. -/
theorem isCompact_simplexDomain (m : ℕ) : IsCompact (simplexDomain m) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous

/-- The finite set $\Lambda_n^m = \{a : \mathrm{Fin}(m + 1) \to \mathbb{N} \mid \sum_i a_i = n\}$
of degree-$n$ simplex multi-indices. -/
def simplexIndex (m n : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (n + 1)).filter fun a ↦ ∑ i, a i = n

/-- Definitional formula for `MvPolynomial.simplexIndex`. -/
theorem simplexIndex_def (m n : ℕ) : simplexIndex m n =
    (Fintype.piFinset fun _ ↦ Finset.range (n + 1)).filter fun a ↦ ∑ i, a i = n := rfl

/-- Membership in `MvPolynomial.simplexIndex m n` is equivalent to $\sum_i a_i = n$. -/
@[simp, grind =]
theorem mem_simplexIndex_iff {m n : ℕ} {a : Fin (m + 1) → ℕ} :
    a ∈ simplexIndex m n ↔ ∑ i, a i = n := by
  simp only [simplexIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Identification of `MvPolynomial.simplexIndex m n` with `Finset.piAntidiag Finset.univ n`. -/
theorem simplexIndex_eq_piAntidiag (m n : ℕ) :
    simplexIndex m n = Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) n := by
  ext a; simp [mem_simplexIndex_iff, Finset.mem_piAntidiag]

/-- Every scaled multi-index $a / n$ ($a \in \Lambda_n^m$, $n \ge 1$) lies in `simplexDomain m`. -/
theorem gridPoint_mem_simplexDomain {m n : ℕ} (hn : 1 ≤ n) {a : Fin (m + 1) → ℕ}
    (ha : a ∈ simplexIndex m n) : (fun i ↦ (a i : ℝ) / n) ∈ simplexDomain m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mem_simplexDomain_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  rw [← Finset.sum_div, ← Nat.cast_sum, mem_simplexIndex_iff.mp ha, div_self hn0]

/-- The degree-$n$ multivariate Bernstein basis polynomial
$B_{n, a}(X) = \binom{n}{a} \prod_{i=0}^m X_i^{a_i}$ associated with multi-index $a$. -/
noncomputable def simplexBernsteinBasis (m _n : ℕ) (a : Fin (m + 1) → ℕ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  C (Nat.multinomial Finset.univ a : ℝ) * ∏ i, X i ^ a i

/-- Definitional formula for `MvPolynomial.simplexBernsteinBasis`. -/
theorem simplexBernsteinBasis_def (m n : ℕ) (a : Fin (m + 1) → ℕ) :
    simplexBernsteinBasis m n a = C (Nat.multinomial Finset.univ a : ℝ) * ∏ i, X i ^ a i := rfl

/-- Pointwise evaluation of `MvPolynomial.simplexBernsteinBasis`. -/
@[simp, grind =]
theorem eval_simplexBernsteinBasis (m n : ℕ) (a : Fin (m + 1) → ℕ) (p : Fin (m + 1) → ℝ) :
    eval p (simplexBernsteinBasis m n a) =
      (Nat.multinomial Finset.univ a : ℝ) * ∏ i, p i ^ a i := by
  simp [simplexBernsteinBasis, map_prod]

/-- Every Bernstein basis polynomial $B_{n, a}$ ($a \in \Lambda_n^m$) has total degree $\le n$. -/
theorem totalDegree_simplexBernsteinBasis_le {m n : ℕ} {a : Fin (m + 1) → ℕ}
    (ha : a ∈ simplexIndex m n) : (simplexBernsteinBasis m n a).totalDegree ≤ n := by
  rw [simplexBernsteinBasis]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (totalDegree_pow (X i : MvPolynomial (Fin (m + 1)) ℝ) (a i)).trans
      (by simp [totalDegree_X])).trans_eq (mem_simplexIndex_iff.mp ha))

/-- Every Bernstein basis polynomial is nonnegative on `MvPolynomial.simplexDomain m`. -/
theorem eval_simplexBernsteinBasis_nonneg {m n : ℕ} (a : Fin (m + 1) → ℕ)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ simplexDomain m) :
    0 ≤ eval p (simplexBernsteinBasis m n a) := by
  rw [eval_simplexBernsteinBasis]
  exact mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg ((mem_simplexDomain_iff.mp hp).1 i) _)

/-- Partition of unity: the degree-$n$ Bernstein basis polynomials sum to $1$ on $\Delta^m$. -/
theorem sum_eval_simplexBernsteinBasis {m n : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplexDomain m) :
    ∑ a ∈ simplexIndex m n, eval p (simplexBernsteinBasis m n a) = 1 := by
  simp_rw [eval_simplexBernsteinBasis]
  rw [simplexIndex_eq_piAntidiag, ← Finset.sum_pow_eq_sum_piAntidiag,
    (mem_simplexDomain_iff.mp hp).2, one_pow]

/-- A function $f : \mathbb{R}^{m+1} \to \mathbb{R}$ admits a degree-$n$ Bernstein representation
with coefficients in $I \subseteq \mathbb{R}$ on $\Delta^m$. -/
def HasBernsteinCoeffsIn (m n : ℕ) (I : Set ℝ) (f : (Fin (m + 1) → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin (m + 1) → ℕ) → ℝ, (∀ a ∈ simplexIndex m n, c a ∈ I) ∧
    ∀ p ∈ simplexDomain m, f p = ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a)

/-- Definitional formula for `MvPolynomial.HasBernsteinCoeffsIn`. -/
theorem hasBernsteinCoeffsIn_def (m n : ℕ) (I : Set ℝ) (f : (Fin (m + 1) → ℝ) → ℝ) :
    HasBernsteinCoeffsIn m n I f =
      (∃ c : (Fin (m + 1) → ℕ) → ℝ, (∀ a ∈ simplexIndex m n, c a ∈ I) ∧
        ∀ p ∈ simplexDomain m,
          f p = ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a)) := rfl

/-- Unfolding equivalence for `MvPolynomial.HasBernsteinCoeffsIn`. -/
@[grind =]
theorem hasBernsteinCoeffsIn_iff {m n : ℕ} {I : Set ℝ} {f : (Fin (m + 1) → ℝ) → ℝ} :
    HasBernsteinCoeffsIn m n I f ↔
      ∃ c : (Fin (m + 1) → ℕ) → ℝ, (∀ a ∈ simplexIndex m n, c a ∈ I) ∧
        ∀ p ∈ simplexDomain m,
          f p = ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a) := Iff.rfl

/-- Monotonicity of `MvPolynomial.HasBernsteinCoeffsIn` in the coefficient set $I$. -/
theorem HasBernsteinCoeffsIn.mono {m n : ℕ} {I J : Set ℝ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : HasBernsteinCoeffsIn m n I f) (hIJ : I ⊆ J) : HasBernsteinCoeffsIn m n J f :=
  let ⟨c, hcI, hrep⟩ := hf; ⟨c, fun a ha ↦ hIJ (hcI a ha), hrep⟩

private lemma mvPolynomial_eq_zero_of_eval_pos_eq_zero :
    ∀ {d : ℕ} (P : MvPolynomial (Fin d) ℝ),
      (∀ x : Fin d → ℝ, (∀ i, 0 < x i) → eval x P = 0) → P = 0
  | 0, P, hP => by
    have h0 : eval (Fin.elim0 : Fin 0 → ℝ) P = 0 := hP Fin.elim0 fun i ↦ i.elim0
    rw [eq_C_of_isEmpty P] at h0 ⊢; simp only [eval_C] at h0; simp [h0]
  | d + 1, P, hP => by
    apply (finSuccEquiv ℝ d).injective; rw [map_zero]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
    rw [Polynomial.coeff_zero]
    refine mvPolynomial_eq_zero_of_eval_pos_eq_zero _ fun y hy ↦ ?_
    let R : ℝ[X] := (finSuccEquiv ℝ d P).map (eval y)
    have hR0 : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R
      ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ by
        change R.eval t = 0; rw [← eval_eq_eval_mv_eval']
        exact hP (Fin.cons t y) fun i ↦
          Fin.cases (by simpa using ht) (fun j ↦ by simpa using hy j) i)
    simpa [R] using congrArg (fun q : ℝ[X] ↦ q.coeff k) hR0

private lemma coeff_sum_C_mul_prod_X_pow {R : Type*} [CommSemiring R] {m n : ℕ}
    (g : (Fin (m + 1) → ℕ) → R) {a : Fin (m + 1) → ℕ} (ha : a ∈ simplexIndex m n) :
    (∑ b ∈ simplexIndex m n,
      C (g b) * ∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) R) ^ b i).coeff
      (Finsupp.equivFunOnFinite.symm a) = g a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a
    (fun b _ hba ↦ by
      have hnot : ¬ ∀ i, b i = a i := fun hall ↦ hba (funext hall)
      simp [coeff_C_mul, coeff_prod_univ_X_pow, hnot])
    (fun hna ↦ (hna ha).elim)]
  simp [coeff_C_mul, coeff_prod_univ_X_pow]

/-- Uniqueness of degree-$n$ Bernstein coefficients on `MvPolynomial.simplexDomain m`. -/
theorem simplexBernstein_coeffs_unique {m n : ℕ} {c₁ c₂ : (Fin (m + 1) → ℕ) → ℝ}
    (h : ∀ p ∈ simplexDomain m,
      ∑ a ∈ simplexIndex m n, c₁ a * eval p (simplexBernsteinBasis m n a) =
        ∑ a ∈ simplexIndex m n, c₂ a * eval p (simplexBernsteinBasis m n a)) :
    ∀ a ∈ simplexIndex m n, c₁ a = c₂ a := by
  let g (a : Fin (m + 1) → ℕ) : ℝ := (c₁ a - c₂ a) * (Nat.multinomial Finset.univ a : ℝ)
  let P : MvPolynomial (Fin (m + 1)) ℝ := ∑ a ∈ simplexIndex m n, C (g a) * ∏ i, X i ^ a i
  have hP0 : P = 0 := mvPolynomial_eq_zero_of_eval_pos_eq_zero P fun x hx ↦ by
    set s : ℝ := ∑ i : Fin (m + 1), x i
    have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
    let p : Fin (m + 1) → ℝ := fun i ↦ x i / s
    have hp : p ∈ simplexDomain m := mem_simplexDomain_iff.mpr
      ⟨fun i ↦ div_nonneg (hx i).le hs_pos.le, by rw [← Finset.sum_div, div_self hs_pos.ne']⟩
    have hp0 : eval p P = 0 := by
      simp only [P, g, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X]
      have hdiff := sub_eq_zero.mpr (h p hp); rw [← Finset.sum_sub_distrib] at hdiff
      exact (Finset.sum_congr rfl fun a _ ↦ by rw [eval_simplexBernsteinBasis]; ring).trans hdiff
    have hscale : eval p P = s⁻¹ ^ n * eval x P := by
      simp only [P, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hprod : ∏ i : Fin (m + 1), (x i / s) ^ a i = s⁻¹ ^ n * ∏ i : Fin (m + 1), x i ^ a i := by
        simp_rw [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          mem_simplexIndex_iff.mp ha]; ring
      rw [hprod]; ring
    exact (mul_eq_zero.mp (hp0 ▸ hscale).symm).resolve_left (pow_ne_zero n (inv_ne_zero hs_pos.ne'))
  intro a ha
  have hcoeff : g a = 0 := by
    rw [← coeff_sum_C_mul_prod_X_pow g ha]; change P.coeff _ = 0; simp [hP0]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ a).ne'))

/-- Uniform sup-norm bound: if $f$ has degree-$n$ Bernstein coefficients in $[-M, M]$, then
$\lvert f(p) \rvert \le M$ for all $p \in \Delta^m$. -/
theorem abs_le_of_hasBernsteinCoeffsIn_Icc {m n : ℕ} {M : ℝ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : HasBernsteinCoeffsIn m n (Set.Icc (-M) M) f) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplexDomain m) : |f p| ≤ M := by
  rcases hf with ⟨c, hc, hrep⟩; rw [hrep p hp]
  calc |∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a)|
      ≤ ∑ a ∈ simplexIndex m n, M * eval p (simplexBernsteinBasis m n a) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ by
          have hB := eval_simplexBernsteinBasis_nonneg (n := n) a hp
          rw [abs_mul, abs_of_nonneg hB]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr (hc a ha)) hB)
    _ = M := by rw [← Finset.mul_sum, sum_eval_simplexBernsteinBasis hp, mul_one]

/-! ### Part 2: Simplex Bernstein operator, contraction, and degree preservation -/

/-- The degree-$n$ simplex Bernstein operator
$(B_n h)(X) = \sum_{a \in \Lambda_n^m} h(a / n) B_{n, a}(X)$. -/
noncomputable def simplexBernsteinOp (m n : ℕ) (h : (Fin (m + 1) → ℝ) → ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ a ∈ simplexIndex m n, C (h fun i ↦ (a i : ℝ) / n) * simplexBernsteinBasis m n a

/-- Definitional formula for `MvPolynomial.simplexBernsteinOp`. -/
theorem simplexBernsteinOp_def (m n : ℕ) (h : (Fin (m + 1) → ℝ) → ℝ) : simplexBernsteinOp m n h =
    ∑ a ∈ simplexIndex m n, C (h fun i ↦ (a i : ℝ) / n) * simplexBernsteinBasis m n a := rfl

/-- Pointwise evaluation of `MvPolynomial.simplexBernsteinOp`. -/
@[simp, grind =]
theorem eval_simplexBernsteinOp (m n : ℕ) (h : (Fin (m + 1) → ℝ) → ℝ) (p : Fin (m + 1) → ℝ) :
    eval p (simplexBernsteinOp m n h) =
      ∑ a ∈ simplexIndex m n, h (fun i ↦ (a i : ℝ) / n) * eval p (simplexBernsteinBasis m n a) := by
  simp [simplexBernsteinOp]

/-- The image of `MvPolynomial.simplexBernsteinOp m n` has total degree at most $n$. -/
theorem totalDegree_simplexBernsteinOp_le (m n : ℕ) (h : (Fin (m + 1) → ℝ) → ℝ) :
    (simplexBernsteinOp m n h).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ ha ↦ (totalDegree_mul _ _).trans
    (by rw [totalDegree_C, zero_add]; exact totalDegree_simplexBernsteinBasis_le ha))

/-- Additivity of `MvPolynomial.simplexBernsteinOp`. -/
theorem simplexBernsteinOp_add (m n : ℕ) (h₁ h₂ : (Fin (m + 1) → ℝ) → ℝ) :
    simplexBernsteinOp m n (fun q ↦ h₁ q + h₂ q) =
      simplexBernsteinOp m n h₁ + simplexBernsteinOp m n h₂ := by
  simp only [simplexBernsteinOp, map_add, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `MvPolynomial.simplexBernsteinOp`. -/
theorem simplexBernsteinOp_smul (m n : ℕ) (r : ℝ) (h : (Fin (m + 1) → ℝ) → ℝ) :
    simplexBernsteinOp m n (fun q ↦ r * h q) = C r * simplexBernsteinOp m n h := by
  simp only [simplexBernsteinOp, map_mul, mul_assoc, Finset.mul_sum]

/-- Evaluation of `MvPolynomial.simplexBernsteinOp` on a constant function on $\Delta^m$. -/
theorem eval_simplexBernsteinOp_const {m n : ℕ} (c : ℝ) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplexDomain m) : eval p (simplexBernsteinOp m n fun _ ↦ c) = c := by
  rw [eval_simplexBernsteinOp, ← Finset.mul_sum, sum_eval_simplexBernsteinBasis hp, mul_one]

/-- Sup-norm contraction of `MvPolynomial.simplexBernsteinOp m n` on $\Delta^m$ for $n \ge 1$. -/
theorem abs_eval_simplexBernsteinOp_le {m n : ℕ} (hn : 1 ≤ n) {h : (Fin (m + 1) → ℝ) → ℝ}
    {M : ℝ} (hM : ∀ q ∈ simplexDomain m, |h q| ≤ M) {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplexDomain m) : |eval p (simplexBernsteinOp m n h)| ≤ M :=
  abs_le_of_hasBernsteinCoeffsIn_Icc (n := n) (f := fun q ↦ eval q (simplexBernsteinOp m n h))
    ⟨fun a ↦ h fun i ↦ (a i : ℝ) / n,
      fun _ ha ↦ abs_le.mp (hM _ (gridPoint_mem_simplexDomain hn ha)),
      fun q _ ↦ eval_simplexBernsteinOp m n h q⟩ hp

private def faceCount {m n : ℕ} (x : Fin n → Fin (m + 1)) (i : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ x t = i).card

private lemma faceCount_mem_simplexIndex {m n : ℕ} (x : Fin n → Fin (m + 1)) :
    faceCount x ∈ simplexIndex m n := by
  rw [mem_simplexIndex_iff]
  simpa [faceCount] using (Finset.card_eq_sum_card_fiberwise
    (f := x) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma prod_eq_prod_pow_faceCount {R : Type*} [CommMonoid R] {m n : ℕ}
    (f : Fin (m + 1) → R) (x : Fin n → Fin (m + 1)) :
    ∏ t : Fin n, f (x t) = ∏ i : Fin (m + 1), f i ^ faceCount x i := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := x) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun t ht ↦ show f (x t) = f i by rw [(Finset.mem_filter.mp ht).2],
    Finset.prod_const, faceCount]

private lemma card_faceCount_eq_multinomial {m n : ℕ} {a : Fin (m + 1) → ℕ}
    (ha : a ∈ simplexIndex m n) :
    (Finset.univ.filter fun x : Fin n → Fin (m + 1) ↦ faceCount x = a).card =
      Nat.multinomial Finset.univ a := by
  have h1 : (∑ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℕ)) ^ n =
      ∑ b ∈ simplexIndex m n, C (Nat.multinomial Finset.univ b) * ∏ i, X i ^ b i := by
    rw [simplexIndex_eq_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have h2 : (∑ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℕ)) ^ n =
      ∑ b ∈ simplexIndex m n,
        C ((Finset.univ.filter fun x : Fin n → Fin (m + 1) ↦ faceCount x = b).card) *
          ∏ i, X i ^ b i := by
    calc (∑ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℕ)) ^ n
        = ∏ _t : Fin n, ∑ i : Fin (m + 1), X i := by simp
      _ = ∑ x : Fin n → Fin (m + 1), ∏ t : Fin n, X (x t) := Fintype.prod_sum _
      _ = ∑ x : Fin n → Fin (m + 1), ∏ i : Fin (m + 1), X i ^ faceCount x i :=
          Finset.sum_congr rfl fun x _ ↦ prod_eq_prod_pow_faceCount X x
      _ = ∑ b ∈ simplexIndex m n,
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin (m + 1) ↦ faceCount x = b),
              ∏ i : Fin (m + 1), X i ^ faceCount x i :=
          (Finset.sum_fiberwise_of_maps_to (fun x _ ↦ faceCount_mem_simplexIndex x) _).symm
      _ = ∑ b ∈ simplexIndex m n,
            C ((Finset.univ.filter fun x : Fin n → Fin (m + 1) ↦ faceCount x = b).card) *
              ∏ i : Fin (m + 1), X i ^ b i := Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_congr rfl fun x hx ↦ show
              ∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℕ) ^ faceCount x i =
                ∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℕ) ^ b i by
              rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast, Nat.cast_id]
  have hc := congrArg (fun P : MvPolynomial (Fin (m + 1)) ℕ ↦
    P.coeff (Finsupp.equivFunOnFinite.symm a)) (h2.symm.trans h1)
  rwa [coeff_sum_C_mul_prod_X_pow _ ha, coeff_sum_C_mul_prod_X_pow _ ha] at hc

private lemma eval_simplexBernsteinOp_eq_sum_rolls (m n : ℕ) (h : (Fin (m + 1) → ℝ) → ℝ)
    (p : Fin (m + 1) → ℝ) :
    eval p (simplexBernsteinOp m n h) =
      ∑ x : Fin n → Fin (m + 1), h (fun i ↦ (faceCount x i : ℝ) / n) * ∏ t : Fin n, p (x t) := by
  symm
  calc ∑ x : Fin n → Fin (m + 1), h (fun i ↦ (faceCount x i : ℝ) / n) * ∏ t : Fin n, p (x t)
      = ∑ x : Fin n → Fin (m + 1),
          h (fun i ↦ (faceCount x i : ℝ) / n) * ∏ i : Fin (m + 1), p i ^ faceCount x i :=
        Finset.sum_congr rfl fun x _ ↦ by rw [prod_eq_prod_pow_faceCount]
    _ = ∑ a ∈ simplexIndex m n,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin (m + 1) ↦ faceCount x = a),
            h (fun i ↦ (faceCount x i : ℝ) / n) * ∏ i : Fin (m + 1), p i ^ faceCount x i :=
        (Finset.sum_fiberwise_of_maps_to (fun x _ ↦ faceCount_mem_simplexIndex x) _).symm
    _ = ∑ a ∈ simplexIndex m n, h (fun i ↦ (a i : ℝ) / n) * eval p (simplexBernsteinBasis m n a) :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [Finset.sum_congr rfl fun x hx ↦ show
              h (fun i ↦ (faceCount x i : ℝ) / n) * ∏ i : Fin (m + 1), p i ^ faceCount x i =
                h (fun i ↦ (a i : ℝ) / n) * ∏ i : Fin (m + 1), p i ^ a i by
              rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, nsmul_eq_mul, card_faceCount_eq_multinomial ha,
            eval_simplexBernsteinBasis]; ring
    _ = eval p (simplexBernsteinOp m n h) := (eval_simplexBernsteinOp m n h p).symm

private lemma exists_idx_monomial {m : ℕ} (d : Fin (m + 1) →₀ ℕ) :
    ∃ idx : Fin d.degree → Fin (m + 1), monomial d (1 : ℝ) = ∏ s : Fin d.degree, X (idx s) := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | single_add i r d _ _ ih =>
    rcases ih with ⟨idx, hidx⟩
    let e : Fin (Finsupp.single i r + d).degree ≃ Fin r ⊕ Fin d.degree :=
      (finCongr (by rw [map_add, Finsupp.degree_single])).trans finSumFinEquiv.symm
    refine ⟨fun s ↦ (e s).elim (fun _ ↦ i) idx, ?_⟩
    have hprod : (∏ s : Fin (Finsupp.single i r + d).degree,
          (X ((e s).elim (fun _ ↦ i) idx) : MvPolynomial (Fin (m + 1)) ℝ)) =
        (∏ _a : Fin r, X i) * ∏ b : Fin d.degree, X (idx b) := by
      rw [← Equiv.prod_comp e.symm]
      simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hidx,
      show monomial (Finsupp.single i r + d) (1 : ℝ) =
        monomial (Finsupp.single i r) (1 : ℝ) * monomial d (1 : ℝ) by
        rw [monomial_mul_monomial, mul_one], X_pow_eq_monomial]

private lemma exists_totalDegree_le_eval_simplexBernsteinOp_prod_X {m n r : ℕ}
    (idx : Fin r → Fin (m + 1)) :
    ∃ Q : MvPolynomial (Fin (m + 1)) ℝ, Q.totalDegree ≤ r ∧
      ∀ p ∈ simplexDomain m,
        eval p (simplexBernsteinOp m n fun q ↦ ∏ s : Fin r, q (idx s)) = eval p Q := by
  classical
  let compat (τ : Fin r → Fin n) : Prop := ∀ s₁ s₂, τ s₁ = τ s₂ → idx s₁ = idx s₂
  let val (τ : Fin r → Fin n) (t : Fin n) : Fin (m + 1) :=
    if h : ∃ s : Fin r, τ s = t then idx (Classical.choose h) else 0
  let Q : MvPolynomial (Fin (m + 1)) ℝ := C ((n : ℝ)⁻¹ ^ r) *
    ∑ τ : Fin r → Fin n, if compat τ then ∏ t ∈ Finset.univ.image τ, X (val τ t) else 0
  refine ⟨Q, ?_, fun p hp ↦ ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ ↦ ?_)
    by_cases hτ : compat τ
    · simp only [hτ, ↓reduceIte]
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa [totalDegree_X] using (Finset.card_image_le (f := τ) (s := Finset.univ))
    · simp [hτ]
  · rw [eval_simplexBernsteinOp_eq_sum_rolls]
    have hterm : ∀ x : Fin n → Fin (m + 1), (∏ s : Fin r, (faceCount x (idx s) : ℝ) / n) =
        (n : ℝ)⁻¹ ^ r * ∑ τ : Fin r → Fin n, ∏ s : Fin r, if x (τ s) = idx s then (1 : ℝ) else 0 :=
      fun x ↦ by
        rw [show (∏ s : Fin r, (faceCount x (idx s) : ℝ) / n) =
            (n : ℝ)⁻¹ ^ r * ∏ s : Fin r, ∑ t : Fin n, if x t = idx s then (1 : ℝ) else 0 by
          simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]; congr 1; exact Finset.prod_congr rfl fun s _ ↦ by simp [faceCount],
          Fintype.prod_sum]
    simp_rw [hterm, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    simp only [Q, map_mul, eval_C, map_sum]; congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : compat τ
    · simp only [hτ, ↓reduceIte, map_prod, eval_X]
      let g (t : Fin n) (j : Fin (m + 1)) : ℝ :=
        (if t ∈ Finset.univ.image τ then (if j = val τ t then (1 : ℝ) else 0) else 1) * p j
      have hind : ∀ x : Fin n → Fin (m + 1),
          (∏ s : Fin r, if x (τ s) = idx s then (1 : ℝ) else 0) * ∏ t : Fin n, p (x t) =
            ∏ t : Fin n, g t (x t) := fun x ↦ by
        dsimp only [g]; rw [Finset.prod_mul_distrib]; congr 1
        by_cases hall : ∀ s : Fin r, x (τ s) = idx s
        · rw [Finset.prod_eq_one fun s _ ↦ by simp [hall s]]
          refine (Finset.prod_eq_one fun t _ ↦ ?_).symm
          by_cases ht : t ∈ Finset.univ.image τ
          · have hex : ∃ s : Fin r, τ s = t := by
              rcases Finset.mem_image.mp ht with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
            have hval : val τ t = idx (Classical.choose hex) := by simp only [val, hex, ↓reduceDIte]
            have hx : x t = val τ t :=
              (congrArg x (Classical.choose_spec hex)).symm.trans ((hall _).trans hval.symm)
            simp only [ht, hx, ↓reduceIte]
          · simp only [ht, ↓reduceIte]
        · push Not at hall; rcases hall with ⟨s₀, hs₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])]
          have ht : τ s₀ ∈ Finset.univ.image τ := Finset.mem_image_of_mem τ (Finset.mem_univ s₀)
          have hex : ∃ s : Fin r, τ s = τ s₀ := ⟨s₀, rfl⟩
          have hval : val τ (τ s₀) = idx s₀ :=
            (show val τ (τ s₀) = idx (Classical.choose hex) by
              simp only [val, hex, ↓reduceDIte]).trans (hτ _ _ (Classical.choose_spec hex))
          exact (Finset.prod_eq_zero (Finset.mem_univ (τ s₀))
            (by simp only [ht, hval, hs₀, ↓reduceIte])).symm
      calc ∑ x : Fin n → Fin (m + 1),
              (∏ s : Fin r, if x (τ s) = idx s then (1 : ℝ) else 0) * ∏ t : Fin n, p (x t)
          = ∏ t : Fin n, ∑ j : Fin (m + 1), g t j := by
            rw [Fintype.prod_sum g]; exact Finset.sum_congr rfl fun x _ ↦ hind x
        _ = ∏ t : Fin n, if t ∈ Finset.univ.image τ then p (val τ t) else 1 :=
            Finset.prod_congr rfl fun t _ ↦ by
              by_cases ht : t ∈ Finset.univ.image τ
              · simp only [g, ht, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                  Finset.mem_univ]
              · simp only [g, ht, ↓reduceIte, one_mul, (mem_simplexDomain_iff.mp hp).2]
        _ = ∏ t ∈ Finset.univ.image τ, p (val τ t) := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
            exact Finset.prod_congr (by ext t; simp) fun _ _ ↦ rfl
    · simp only [hτ, ↓reduceIte, map_zero]
      rcases (by simpa [compat] using hτ : ∃ s₁ s₂, τ s₁ = τ s₂ ∧ idx s₁ ≠ idx s₂) with
        ⟨s₁, s₂, hτeq, hne⟩
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hzero : (∏ s : Fin r, if x (τ s) = idx s then (1 : ℝ) else 0) = 0 := by
        by_cases hx1 : x (τ s₁) = idx s₁
        · exact Finset.prod_eq_zero (Finset.mem_univ s₂) (by rw [← hτeq, hx1]; simp [hne])
        · exact Finset.prod_eq_zero (Finset.mem_univ s₁) (by simp [hx1])
      rw [hzero, zero_mul]

/-- **Degree preservation**: for any polynomial $P$ of total degree $\le k$ and any $n$,
there exists a polynomial $Q$ of total degree $\le k$ agreeing with $B_n P$ on $\Delta^m$. -/
theorem exists_totalDegree_le_eval_simplexBernsteinOp {m n k : ℕ}
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ k) :
    ∃ Q : MvPolynomial (Fin (m + 1)) ℝ, Q.totalDegree ≤ k ∧
      ∀ p ∈ simplexDomain m, eval p (simplexBernsteinOp m n (eval · P)) = eval p Q := by
  classical
  have hmon : ∀ d ∈ P.support, ∃ Qd : MvPolynomial (Fin (m + 1)) ℝ, Qd.totalDegree ≤ k ∧
      ∀ p ∈ simplexDomain m,
        eval p (simplexBernsteinOp m n (eval · (monomial d (1 : ℝ)))) = eval p Qd := fun d hd ↦ by
    rcases exists_idx_monomial d with ⟨idx, hidx⟩
    rcases exists_totalDegree_le_eval_simplexBernsteinOp_prod_X (n := n) idx with ⟨Qd, hQd, hev⟩
    refine ⟨Qd, hQd.trans ((le_totalDegree hd).trans hP), fun p hp ↦ ?_⟩
    rw [show (fun q ↦ eval q (monomial d (1 : ℝ))) = fun q ↦ ∏ s : Fin d.degree, q (idx s) by
      ext q; rw [hidx, map_prod]; simp]
    exact hev p hp
  choose Qd hQd_deg hQd_eq using hmon
  refine ⟨∑ d ∈ P.support.attach, C (P.coeff d.val) * Qd d.val d.property,
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d _ ↦ (totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact hQd_deg d.val d.property)), fun p hp ↦ ?_⟩
  have hPsum : ∀ q : Fin (m + 1) → ℝ,
      eval q P = ∑ d ∈ P.support.attach, P.coeff d.val * eval q (monomial d.val (1 : ℝ)) :=
          fun q ↦ by
    conv_lhs => rw [P.as_sum, map_sum, ← Finset.sum_attach P.support]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [show monomial d.val (P.coeff d.val) = C (P.coeff d.val) * monomial d.val 1 by
        rw [C_mul_monomial, mul_one], map_mul, eval_C]
  simp only [map_sum, map_mul, eval_C]
  rw [eval_simplexBernsteinOp]; simp_rw [hPsum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← hQd_eq d.val d.property p hp, eval_simplexBernsteinOp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Part 3: Univariate weighted second-derivative bound on `[0, 1]` -/

/-- **A. A. Markov's inequality on $[0, 1]$**: if $\deg(H) \le k$ and $\lvert H(u) \rvert \le M$ on
$[0, 1]$, then $\lvert H'(u) \rvert \le 2 k^2 M$ on $[0, 1]$. -/
theorem abs_eval_derivative_unitIcc_le {k : ℕ} {M : ℝ} {H : ℝ[X]}
    (hH : H.natDegree ≤ k) (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, |H.eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |H.derivative.eval u| ≤ 2 * (k : ℝ) ^ 2 * M := by
  simpa using Polynomial.abs_eval_derivative_le_on_Icc zero_lt_one hH hM hu

private lemma isTrigPolyDegLE_deriv_of_real {d : ℕ} {f f' : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE d fun θ ↦ (f θ : ℂ))
    (hderiv : ∀ θ : ℝ, HasDerivAt f (f' θ) θ) :
    Complex.IsTrigPolyDegLE d fun θ ↦ (f' θ : ℂ) := by
  rcases hf with ⟨a, b, hfab⟩
  refine ⟨fun j ↦ (j : ℂ) * b j, fun j ↦ -((j : ℂ) * a j), fun θ ↦ ?_⟩
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
        (a j * Complex.cos ((j : ℂ) * t) + b j * Complex.sin ((j : ℂ) * t)))
      (∑ j ∈ Finset.range (d + 1),
        ((j : ℂ) * b j * Complex.cos ((j : ℂ) * θ) +
          -((j : ℂ) * a j) * Complex.sin ((j : ℂ) * θ))) θ :=
    HasDerivAt.fun_sum fun j _ ↦
      (((((hasDerivAt_id (θ : ℂ)).const_mul (j : ℂ)).ccos.comp_ofReal (z := θ)).const_mul
        (a j)).add ((((hasDerivAt_id (θ : ℂ)).const_mul (j : ℂ)).csin.comp_ofReal
        (z := θ)).const_mul (b j))).congr_deriv (by simp only [id_eq]; ring)
  exact (hderiv θ).ofReal_comp.unique
    (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hfab t))

/-- **Jacobi-weighted second-derivative bound on $[0, 1]$**: if $\deg(H) \le k$ and
$\lvert H(u) \rvert \le M$ on $[0, 1]$, then
$u(1 - u)\,\lvert H''(u) \rvert \le 2 k^2 M$ for all $u \in [0, 1]$. -/
theorem weighted_second_derivative_unitIcc_le {k : ℕ} {M : ℝ} {H : ℝ[X]}
    (hH : H.natDegree ≤ k) (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, |H.eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u * (1 - u) * |H.derivative.derivative.eval u| ≤ 2 * (k : ℝ) ^ 2 * M := by
  let T : ℝ → ℝ := fun θ ↦ H.eval ((1 + Real.cos θ) / 2)
  let T' : ℝ → ℝ := fun θ ↦ -(1 / 2) * Real.sin θ * H.derivative.eval ((1 + Real.cos θ) / 2)
  let T'' : ℝ → ℝ := fun θ ↦
    (1 / 4) * Real.sin θ ^ 2 * H.derivative.derivative.eval ((1 + Real.cos θ) / 2) -
      (1 / 2) * Real.cos θ * H.derivative.eval ((1 + Real.cos θ) / 2)
  have hT_trig : Complex.IsTrigPolyDegLE k fun θ ↦ (T θ : ℂ) :=
    (Polynomial.isTrigPolyDegLE_eval_cos_affine hH (1 / 2) (1 / 2)).congr fun θ ↦ by congr 2; ring
  have hT_bdd : ∀ θ : ℝ, |T θ| ≤ M := fun θ ↦
    hM _ ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
  have hd_u : ∀ θ : ℝ, HasDerivAt (fun t ↦ (1 + Real.cos t) / 2) (-(1 / 2) * Real.sin θ) θ :=
    fun θ ↦ (((Real.hasDerivAt_cos θ).const_add 1).div_const 2).congr_deriv (by ring)
  have hdT : ∀ θ : ℝ, HasDerivAt T (T' θ) θ := fun θ ↦
    ((Polynomial.hasDerivAt H _).comp θ (hd_u θ)).congr_deriv (by dsimp [T']; ring)
  have hdT' : ∀ θ : ℝ, HasDerivAt T' (T'' θ) θ := fun θ ↦
    (((Real.hasDerivAt_sin θ).const_mul (-(1 / 2))).mul
      ((Polynomial.hasDerivAt H.derivative _).comp θ (hd_u θ))).congr_deriv (by dsimp [T'']; ring)
  have hT'_bdd : ∀ θ : ℝ, |T' θ| ≤ (k : ℝ) * M := fun θ ↦ by
    rw [← (hdT θ).deriv]; exact Real.abs_deriv_le_of_isTrigPolyDegLE hT_trig hT_bdd θ
  have hT''_bdd : ∀ θ : ℝ, |T'' θ| ≤ (k : ℝ) ^ 2 * M := fun θ ↦ by
    rw [← (hdT' θ).deriv]
    calc |deriv T' θ| ≤ (k : ℝ) * ((k : ℝ) * M) :=
          Real.abs_deriv_le_of_isTrigPolyDegLE (isTrigPolyDegLE_deriv_of_real hT_trig hdT)
            hT'_bdd θ
      _ = (k : ℝ) ^ 2 * M := by ring
  let θ := Real.arccos (2 * u - 1)
  have hcos : Real.cos θ = 2 * u - 1 :=
    Real.cos_arccos (by linarith [hu.1]) (by linarith [hu.2])
  have hsplit : u * (1 - u) * H.derivative.derivative.eval u =
      T'' θ + (1 / 2) * Real.cos θ * H.derivative.eval u := by
    dsimp [T'']
    rw [show (1 + Real.cos θ) / 2 = u by rw [hcos]; ring,
      show (1 / 4 : ℝ) * Real.sin θ ^ 2 = u * (1 - u) by rw [Real.sin_sq, hcos]; ring]; ring
  have hterm2 : |(1 / 2) * Real.cos θ * H.derivative.eval u| ≤ (k : ℝ) ^ 2 * M := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.cos θ| * |H.derivative.eval u|
        ≤ (1 / 2 : ℝ) * 1 * (2 * (k : ℝ) ^ 2 * M) := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact abs_eval_derivative_unitIcc_le hH hM hu
      _ = (k : ℝ) ^ 2 * M := by ring
  calc u * (1 - u) * |H.derivative.derivative.eval u|
      = |T'' θ + (1 / 2) * Real.cos θ * H.derivative.eval u| := by
        rw [← hsplit, abs_mul, abs_of_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
    _ ≤ |T'' θ| + |(1 / 2) * Real.cos θ * H.derivative.eval u| := abs_add_le _ _
    _ ≤ (k : ℝ) ^ 2 * M + (k : ℝ) ^ 2 * M := add_le_add (hT''_bdd θ) hterm2
    _ = 2 * (k : ℝ) ^ 2 * M := by ring

/-! ### Part 4: One-step Bernstein difference identity and polynomial step bound -/

private lemma sum_update_succ {m : ℕ} (b : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    ∑ j, Function.update b i (b i + 1) j = (∑ j, b j) + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update b i (b i + 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
  have he : ∑ j ∈ Finset.univ.erase i, Function.update b i (b i + 1) j =
      ∑ j ∈ Finset.univ.erase i, b j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  simp only [Function.update_self] at h1; omega

private lemma mul_multinomial_update {m n : ℕ} {b : Fin (m + 1) → ℕ}
    (hb : b ∈ simplexIndex m n) (i : Fin (m + 1)) :
    (b i + 1) * Nat.multinomial Finset.univ (Function.update b i (b i + 1)) =
      (n + 1) * Nat.multinomial Finset.univ b := by
  set a := Function.update b i (b i + 1)
  have hprod : ∏ j : Fin (m + 1), Nat.factorial (a j) =
      (b i + 1) * ∏ j : Fin (m + 1), Nat.factorial (b j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Nat.factorial (a j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Nat.factorial (b j)) (Finset.mem_univ i),
      Finset.prod_congr rfl fun j hj ↦ by
        rw [show a j = b j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _],
      show a i = b i + 1 from Function.update_self i (b i + 1) b, Nat.factorial_succ, mul_assoc]
  have hsa := Nat.multinomial_spec Finset.univ a
  have hsb := Nat.multinomial_spec Finset.univ b
  rw [(sum_update_succ b i).trans (by rw [mem_simplexIndex_iff.mp hb])] at hsa
  rw [mem_simplexIndex_iff.mp hb] at hsb
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (b j))
  calc (∏ j, Nat.factorial (b j)) * ((b i + 1) * Nat.multinomial Finset.univ a)
      = (∏ j, Nat.factorial (a j)) * Nat.multinomial Finset.univ a := by rw [hprod]; ring
    _ = (n + 1) * Nat.factorial n := by rw [hsa, Nat.factorial_succ]
    _ = (∏ j, Nat.factorial (b j)) * ((n + 1) * Nat.multinomial Finset.univ b) := by
        rw [← hsb]; ring

/-- **One-step Bernstein difference identity**: for any $h : \mathbb{R}^{m+1} \to \mathbb{R}$,
$n$, and $p \in \Delta^m$, $B_n h(p) - B_{n+1} h(p)$ expresses as a degree-$(n + 1)$
Bernstein average of discrete differences. -/
theorem eval_simplexBernsteinOp_sub_succ {m n : ℕ} (h : (Fin (m + 1) → ℝ) → ℝ)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ simplexDomain m) :
    eval p (simplexBernsteinOp m n h) - eval p (simplexBernsteinOp m (n + 1) h) =
      ∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
        (∑ i : Fin (m + 1), ((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            h (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n) -
          h (fun j ↦ (a j : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  have hstep : eval p (simplexBernsteinOp m n h) =
      ∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
        ∑ i : Fin (m + 1), ((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          h (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n) := by
    have hmul1 : eval p (simplexBernsteinOp m n h) =
        ∑ i : Fin (m + 1), ∑ b ∈ simplexIndex m n,
          h (fun j ↦ (b j : ℝ) / n) * (p i * eval p (simplexBernsteinBasis m n b)) := by
      rw [← mul_one (eval p (simplexBernsteinOp m n h)), ← (mem_simplexDomain_iff.mp hp).2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_simplexBernsteinOp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs :
        (∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
            ∑ i : Fin (m + 1), ((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              h (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n)) =
          ∑ i : Fin (m + 1), ∑ a ∈ simplexIndex m (n + 1),
            eval p (simplexBernsteinBasis m (n + 1) a) *
              (((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                h (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hmul1, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit :
        ∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
            (((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              h (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n)) =
          ∑ a ∈ (simplexIndex m (n + 1)).filter (fun a ↦ 1 ≤ a i),
            eval p (simplexBernsteinBasis m (n + 1) a) *
              (((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                h (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n)) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ by
        have : a i = 0 := by simp only [Finset.mem_filter, ha, true_and, not_le] at hnot; omega
        simp [this]).symm
    rw [hsplit]
    refine Finset.sum_bij (fun b _ ↦ Function.update b i (b i + 1)) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, mem_simplexIndex_iff, Function.update_self]
      exact ⟨(sum_update_succ b i).trans (by rw [mem_simplexIndex_iff.mp hb]), by omega⟩
    · intro b₁ _ b₂ _ heq; ext j
      by_cases hji : j = i
      · subst hji; have := congrFun heq j; simp only [Function.update_self] at this; omega
      · simpa [Function.update_of_ne hji] using congrFun heq j
    · intro a ha
      simp only [Finset.mem_filter, mem_simplexIndex_iff] at ha
      refine ⟨fun j ↦ a j - if j = i then 1 else 0, ?_, ?_⟩
      · rw [mem_simplexIndex_iff]
        have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ a j - if j = i then 1 else 0)
          (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
        have he : ∑ j ∈ Finset.univ.erase i, (a j - if j = i then 1 else 0) =
            ∑ j ∈ Finset.univ.erase i, a j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        simp only [↓reduceIte] at h1; omega
      · ext j; by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
    · intro b hb
      have hdec :
          (fun j ↦ ((Function.update b i (b i + 1) j - if j = i then 1 else 0 : ℕ) : ℝ) / n) =
            fun j ↦ (b j : ℝ) / n := by
        ext j; by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hprod : ∏ j : Fin (m + 1), p j ^ Function.update b i (b i + 1) j =
          p i * ∏ j : Fin (m + 1), p j ^ b j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ b j) (Finset.mem_univ i),
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
          Function.update_self, pow_succ']; ring
      have hmult : ((b i + 1 : ℕ) : ℝ) *
          (Nat.multinomial Finset.univ (Function.update b i (b i + 1)) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ b : ℝ) := by
        exact_mod_cast mul_multinomial_update hb i
      have hmult_div : (Nat.multinomial Finset.univ b : ℝ) =
          (Nat.multinomial Finset.univ (Function.update b i (b i + 1)) : ℝ) *
            (((b i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc', eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]; linarith
      rw [hdec, Function.update_self, eval_simplexBernsteinBasis, eval_simplexBernsteinBasis,
        hprod, hmult_div]; ring
  rw [hstep, eval_simplexBernsteinOp m (n + 1) h p, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eval_derivative_lineRestriction {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ)
    (a v : Fin (m + 1) → ℝ) (u : ℝ) :
    (aeval (fun j ↦ Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X) P).derivative.eval u =
      ∑ j : Fin (m + 1), v j * eval (a + u • v) (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ =>
    simp only [map_add, Polynomial.eval_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P k hP =>
    have hlin : (Polynomial.C (a k) + Polynomial.C (v k) * Polynomial.X).derivative =
        Polynomial.C (v k) := by simp
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hlin, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hP, eval_aeval_C_add_C_mul_X,
      pderiv_mul, map_add, Finset.sum_mul]
    symm
    calc ∑ j : Fin (m + 1), v j * (eval (a + u • v) (pderiv j P) * eval (a + u • v) (X k) +
            eval (a + u • v) P * eval (a + u • v) (pderiv j (X k)))
        = (∑ j : Fin (m + 1), v j * (eval (a + u • v) (pderiv j P) * eval (a + u • v) (X k))) +
            ∑ j : Fin (m + 1), v j * (eval (a + u • v) P * eval (a + u • v) (pderiv j (X k))) := by
          simp_rw [mul_add]; exact Finset.sum_add_distrib
      _ = (∑ j : Fin (m + 1), v j * eval (a + u • v) (pderiv j P) * (a k + v k * u)) +
            eval (a + u • v) P * v k := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [pderiv_X_of_ne hjk.symm]; simp)
              (fun hk ↦ (hk (Finset.mem_univ k)).elim), pderiv_X_self, map_one, mul_one, mul_comm]

private lemma poly_taylor_lagrange_two (H : ℝ[X]) {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    ∃ ξ ∈ Set.Ioo u₀ u₁,
      H.eval u₁ - H.eval u₀ - (u₁ - u₀) * H.derivative.eval u₀ =
        ((u₁ - u₀) ^ 2 / 2) * H.derivative.derivative.eval ξ := by
  have hd2_ne : (u₁ - u₀) ^ 2 / 2 ≠ 0 := by have := sub_pos.mpr hu; positivity
  set A : ℝ := (H.eval u₁ - H.eval u₀ - (u₁ - u₀) * H.derivative.eval u₀) / ((u₁ - u₀) ^ 2 / 2)
  let g : ℝ → ℝ := fun t ↦
    H.eval u₁ - H.eval t - (u₁ - t) * H.derivative.eval t - A * (u₁ - t) ^ 2 / 2
  have hg_cont : ContinuousOn g (Set.Icc u₀ u₁) :=
    (((continuous_const.sub H.continuous).sub
      ((continuous_const.sub continuous_id).mul H.derivative.continuous)).sub
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).div_const
        2)).continuousOn
  have hg_deriv : ∀ t ∈ Set.Ioo u₀ u₁,
      HasDerivAt g ((u₁ - t) * (A - H.derivative.derivative.eval t)) t := fun t _ ↦ by
    have hs : HasDerivAt (fun s ↦ u₁ - s) (-1) t := (hasDerivAt_id t).const_sub u₁
    have h1 : HasDerivAt (fun s ↦ H.eval u₁ - H.eval s) (-H.derivative.eval t) t :=
      ((Polynomial.hasDerivAt H t).const_sub (H.eval u₁)).congr_deriv (by ring)
    have h2 := hs.mul (Polynomial.hasDerivAt H.derivative t)
    have h3 : HasDerivAt (fun s ↦ A * (u₁ - s) ^ 2 / 2) (-(A * (u₁ - t))) t :=
      (((hs.pow 2).const_mul A).div_const 2).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  rcases exists_hasDerivAt_eq_zero hu hg_cont (by dsimp [g, A]; field_simp [hd2_ne]; ring)
      hg_deriv with ⟨ξ, hξ, hξ0⟩
  have hA : A = H.derivative.derivative.eval ξ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hξ0).resolve_left (sub_ne_zero.mpr hξ.2.ne'))
  exact ⟨ξ, hξ, by rw [← hA]; exact (mul_div_cancel₀ _ hd2_ne).symm⟩

private lemma chordEndpoint_mem_simplexDomain {m : ℕ} {q : Fin (m + 1) → ℝ}
    (hq : q ∈ simplexDomain m) (i : Fin (m + 1)) (hqi : 0 < 1 - q i) :
    (fun j ↦ if j = i then 0 else q j / (1 - q i)) ∈ simplexDomain m := by
  refine mem_simplexDomain_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]; exact div_nonneg ((mem_simplexDomain_iff.mp hq).1 j) hqi.le
  · set r : Fin (m + 1) → ℝ := fun j ↦ if j = i then 0 else q j / (1 - q i)
    rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i),
      show ∑ j ∈ Finset.univ.erase i, r j = (∑ j ∈ Finset.univ.erase i, q j) / (1 - q i) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦ by
          simp [r, Finset.ne_of_mem_erase hj],
      show ∑ j ∈ Finset.univ.erase i, q j = 1 - q i by
        linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ i),
          (mem_simplexDomain_iff.mp hq).2]]
    simp [r, div_self hqi.ne']

private lemma abs_oneStep_grid_term_le {m n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ k)
    {M : ℝ} (hM : ∀ q ∈ simplexDomain m, |eval q P| ≤ M)
    {a : Fin (m + 1) → ℕ} (ha : a ∈ simplexIndex m (n + 1)) (i : Fin (m + 1)) :
    let q : Fin (m + 1) → ℝ := fun j ↦ (a j : ℝ) / ((n + 1 : ℕ) : ℝ)
    let qm : Fin (m + 1) → ℝ := fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n
    let ei : Fin (m + 1) → ℝ := Pi.single i 1
    let lin : ℝ := (1 / (n : ℝ)) * ∑ j : Fin (m + 1), (q j - ei j) * eval q (pderiv j P)
    |q i * (eval qm P - eval q P - lin)| ≤ 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M := by
  intro q qm ei lin
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM _ (single_mem_simplexDomain (0 : Fin (m + 1))))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hq : q ∈ simplexDomain m := gridPoint_mem_simplexDomain (Nat.succ_pos n) ha
  have hai_le : a i ≤ n + 1 := by
    have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    linarith [mem_simplexIndex_iff.mp ha]
  by_cases hai0 : a i = 0
  · rw [show q i = 0 by simp [q, hai0], zero_mul, abs_zero]; positivity
  by_cases hai_top : a i = n + 1
  · have haj0 : ∀ j ≠ i, a j = 0 := fun j hji ↦ by
      have hpair : a i + a j ≤ ∑ l, a l := by
        simpa [Finset.sum_pair hji.symm] using Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin (m + 1)))) fun _ _ _ ↦ Nat.zero_le _
      linarith [mem_simplexIndex_iff.mp ha]
    have hq_eq : q = ei := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [q, ei, hai_top, hn1_ne]
      · simp [q, ei, haj0 j hji, Pi.single_eq_of_ne hji]
    have hqm_eq : qm = q := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [qm, q, hai_top, div_self hn_pos.ne', hn1_ne]
      · simp [qm, q, haj0 j hji, hji]
    rw [hqm_eq, show lin = 0 by simp [lin, hq_eq], sub_self, sub_zero, mul_zero, abs_zero]
    positivity
  have hai_ge1 : 1 ≤ a i := Nat.pos_of_ne_zero hai0
  have hqi_pos : 0 < q i := by dsimp [q]; positivity
  have h1mqi_pos : 0 < 1 - q i := by
    dsimp [q]; rw [sub_pos, div_lt_one hn1_pos]; exact_mod_cast (by omega : a i < n + 1)
  let r : Fin (m + 1) → ℝ := fun j ↦ if j = i then 0 else q j / (1 - q i)
  have hr : r ∈ simplexDomain m := chordEndpoint_mem_simplexDomain hq i h1mqi_pos
  let H : ℝ[X] :=
    aeval (fun j ↦ Polynomial.C (ei j) + Polynomial.C ((r - ei) j) * Polynomial.X) P
  have hH_deg : H.natDegree ≤ k :=
    (natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id ℝ) ei (r - ei)).trans hP
  have hH_eval : ∀ u : ℝ, H.eval u = eval (ei + u • (r - ei)) P :=
    eval_aeval_C_add_C_mul_X P ei (r - ei)
  have hH_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |H.eval u| ≤ M := fun u hu ↦ by
    rw [hH_eval u]; refine hM _ ?_
    convert convex_simplexDomain m (single_mem_simplexDomain i) hr
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u) using 1
    ext j; simp [ei]; ring
  let u₀ : ℝ := 1 - q i
  let u₁ : ℝ := 1 - ((a i - 1 : ℕ) : ℝ) / n
  have hu_diff : u₁ - u₀ = (1 - q i) / n := by
    dsimp [u₁, u₀, q]; rw [Nat.cast_sub hai_ge1, Nat.cast_one]; push_cast
    field_simp [hn_pos.ne', hn1_ne]; ring
  have hu0_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨h1mqi_pos.le, by linarith⟩
  have hu1_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [u₁]; rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (by omega : a i - 1 ≤ n),
      by dsimp [u₁]; linarith [show (0 : ℝ) ≤ ((a i - 1 : ℕ) : ℝ) / n by positivity]⟩
  have hu_lt : u₀ < u₁ := by linarith [show 0 < u₁ - u₀ by rw [hu_diff]; positivity]
  have hγ0 : ei + u₀ • (r - ei) = q := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [ei, r, u₀]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ei, r,
        Pi.single_eq_of_ne hji, hji, ↓reduceIte, zero_add, sub_zero, u₀]
      exact mul_div_cancel₀ _ h1mqi_pos.ne'
  have hγ1 : ei + u₁ • (r - ei) = qm := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [ei, r, u₁, qm]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ei, r,
        Pi.single_eq_of_ne hji, hji, ↓reduceIte, zero_add, sub_zero, qm]
      have hu1_eq : u₁ = (1 - q i) * (((n + 1 : ℕ) : ℝ) / n) := by
        rw [show u₁ = (1 - q i) + (1 - q i) / n by linarith [hu_diff]]; push_cast
        field_simp [hn_pos.ne']
      rw [hu1_eq, mul_comm (1 - q i), mul_assoc, mul_div_cancel₀ _ h1mqi_pos.ne']
      dsimp [q]; field_simp [hn1_pos.ne', hn_pos.ne']
  have hHlin : (u₁ - u₀) * H.derivative.eval u₀ = lin := by
    have hd : H.derivative.eval u₀ = ∑ j : Fin (m + 1), (r - ei) j * eval q (pderiv j P) := by
      have h' := eval_derivative_lineRestriction P ei (r - ei) u₀; rwa [hγ0] at h'
    rw [hd, hu_diff, Finset.mul_sum]; dsimp [lin]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : ((1 - q i) / n) * (r j - ei j) = (1 / (n : ℝ)) * (q j - ei j) := by
      by_cases hji : j = i
      · subst hji; simp [r, ei]; ring
      · simp only [r, ei, hji, ↓reduceIte, Pi.single_eq_of_ne hji, sub_zero]
        field_simp [h1mqi_pos.ne', hn_pos.ne']
    rw [← mul_assoc, hcoord, mul_assoc]
  rw [← show H.eval u₀ = eval q P by rw [hH_eval, hγ0],
    ← show H.eval u₁ = eval qm P by rw [hH_eval, hγ1], ← hHlin, abs_mul, abs_of_pos hqi_pos]
  by_cases hai1 : a i = 1
  · rcases exists_hasDerivAt_eq_slope (fun t ↦ H.eval t) (fun t ↦ H.derivative.eval t) hu_lt
        H.continuous.continuousOn (fun t _ ↦ Polynomial.hasDerivAt H t) with ⟨ξ, hξ, hslope⟩
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0_mem.1.trans hξ.1.le, hξ.2.le.trans hu1_mem.2⟩
    rw [show H.eval u₁ - H.eval u₀ - (u₁ - u₀) * H.derivative.eval u₀ =
        (u₁ - u₀) * (H.derivative.eval ξ - H.derivative.eval u₀) by
      linarith [(eq_div_iff (sub_pos.mpr hu_lt).ne').mp hslope],
      abs_mul, abs_of_pos (sub_pos.mpr hu_lt)]
    have hqi_le : q i ≤ 1 / (n : ℝ) := by
      dsimp [q]; rw [hai1, Nat.cast_one]
      exact div_le_div_of_nonneg_left zero_le_one hn_pos (by exact_mod_cast Nat.le_succ n)
    have hudiff_le : u₁ - u₀ ≤ 1 / (n : ℝ) := by
      rw [hu_diff]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hd_bound : |H.derivative.eval ξ - H.derivative.eval u₀| ≤ 4 * (k : ℝ) ^ 2 * M :=
      (abs_sub _ _).trans (by linarith [abs_eval_derivative_unitIcc_le hH_deg hH_bdd hξ_mem,
        abs_eval_derivative_unitIcc_le hH_deg hH_bdd hu0_mem])
    calc q i * ((u₁ - u₀) * |H.derivative.eval ξ - H.derivative.eval u₀|)
        ≤ (1 / (n : ℝ)) * ((1 / (n : ℝ)) * (4 * (k : ℝ) ^ 2 * M)) := by gcongr
      _ = 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M := by ring
  · have hai_ge2 : 2 ≤ a i := by omega
    rcases poly_taylor_lagrange_two H hu_lt with ⟨ξ, hξ, htaylor⟩
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0_mem.1.trans hξ.1.le, hξ.2.le.trans hu1_mem.2⟩
    rw [htaylor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u₁ - u₀) ^ 2 / 2), hu_diff]
    have h1mξ : q i / 2 ≤ 1 - ξ := by
      have h2 : q i / 2 ≤ 1 - u₁ := by
        dsimp [u₁, q]; rw [sub_sub_cancel, Nat.cast_sub hai_ge1, Nat.cast_one]
        have hai_r : (2 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hai_ge2
        have hnum : (a i : ℝ) ≤ 2 * ((a i : ℝ) - 1) := by linarith
        have hnum_nn : (0 : ℝ) ≤ 2 * ((a i : ℝ) - 1) := by linarith
        have hden : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        calc (a i : ℝ) / ((n + 1 : ℕ) : ℝ) / 2 = (a i : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (2 * ((a i : ℝ) - 1)) / (2 * (n : ℝ)) := by gcongr
          _ = ((a i : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
      linarith [hξ.2]
    have hξ_prod : (1 - q i) * (q i / 2) ≤ ξ * (1 - ξ) :=
      mul_le_mul hξ.1.le h1mξ (by positivity) (by linarith [hξ.1, h1mqi_pos])
    have hw := weighted_second_derivative_unitIcc_le hH_deg hH_bdd hξ_mem
    have h1mqi_le : 1 - q i ≤ 1 := by linarith
    calc q i * (((1 - q i) / n) ^ 2 / 2 * |H.derivative.derivative.eval ξ|)
        = ((1 - q i) / (n : ℝ) ^ 2) *
            (((1 - q i) * (q i / 2)) * |H.derivative.derivative.eval ξ|) := by ring
      _ ≤ (1 / (n : ℝ) ^ 2) * (ξ * (1 - ξ) * |H.derivative.derivative.eval ξ|) := by gcongr
      _ ≤ (1 / (n : ℝ) ^ 2) * (2 * (k : ℝ) ^ 2 * M) := by gcongr
      _ ≤ 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M := by
          have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * M / (n : ℝ) ^ 2 := by positivity
          linarith [show (1 / (n : ℝ) ^ 2) * (2 * (k : ℝ) ^ 2 * M) =
              2 * ((k : ℝ) ^ 2 * M / (n : ℝ) ^ 2) by ring,
            show 4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M =
              4 * ((k : ℝ) ^ 2 * M / (n : ℝ) ^ 2) by ring]

/-- **One-step polynomial Bernstein bound**: for $P$ of total degree $\le k$ bounded by $M$ on
$\Delta^m$ and $n \ge 1$,
$\lvert (B_n P)(p) - (B_{n+1} P)(p) \rvert \le 4(m + 1)\frac{k^2}{n^2} M$ on $\Delta^m$. -/
theorem abs_eval_simplexBernsteinOp_sub_succ_le {m n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ k)
    {M : ℝ} (hM : ∀ q ∈ simplexDomain m, |eval q P| ≤ M)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ simplexDomain m) :
    |eval p (simplexBernsteinOp m n (eval · P)) -
        eval p (simplexBernsteinOp m (n + 1) (eval · P))| ≤
      4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M := by
  rw [eval_simplexBernsteinOp_sub_succ (eval · P) hp]
  calc |∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
          (∑ i : Fin (m + 1), ((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              eval (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n) P -
            eval (fun j ↦ (a j : ℝ) / ((n + 1 : ℕ) : ℝ)) P)|
      ≤ ∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
          |∑ i : Fin (m + 1), ((a i : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              eval (fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n) P -
            eval (fun j ↦ (a j : ℝ) / ((n + 1 : ℕ) : ℝ)) P| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (eval_simplexBernsteinBasis_nonneg (n := n + 1) a hp)]
    _ ≤ ∑ a ∈ simplexIndex m (n + 1), eval p (simplexBernsteinBasis m (n + 1) a) *
          (4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M) := by
        refine Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left ?_ (eval_simplexBernsteinBasis_nonneg (n := n + 1) a hp)
        let q : Fin (m + 1) → ℝ := fun j ↦ (a j : ℝ) / ((n + 1 : ℕ) : ℝ)
        have hq_sum : ∑ i : Fin (m + 1), q i = 1 :=
          (mem_simplexDomain_iff.mp (gridPoint_mem_simplexDomain (Nat.succ_pos n) ha)).2
        let qm (i : Fin (m + 1)) : Fin (m + 1) → ℝ :=
          fun j ↦ ((a j - if j = i then 1 else 0 : ℕ) : ℝ) / n
        let lin (i : Fin (m + 1)) : ℝ :=
          (1 / (n : ℝ)) * ∑ j : Fin (m + 1),
            (q j - (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) j) * eval q (pderiv j P)
        have hlin_sum : ∑ i : Fin (m + 1), q i * lin i = 0 := by
          have hpull : ∑ i : Fin (m + 1), q i * lin i = (1 / (n : ℝ)) * ∑ j : Fin (m + 1),
              (∑ i : Fin (m + 1),
                (q i * q j - q i * (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) j)) *
                eval q (pderiv j P) := by
            simp_rw [lin, mul_left_comm (q _) (1 / (n : ℝ))]
            rw [← Finset.mul_sum]; congr 1
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull]
          have hzero : ∀ j : Fin (m + 1),
              ∑ i : Fin (m + 1),
                (q i * q j - q i * (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) j) = 0 := fun j ↦ by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul,
              Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
                (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
            simp
          simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero]
        have hrew : (∑ i : Fin (m + 1), q i * eval (qm i) P) - eval q P =
            ∑ i : Fin (m + 1), q i * (eval (qm i) P - eval q P - lin i) := by
          calc (∑ i : Fin (m + 1), q i * eval (qm i) P) - eval q P
              = (∑ i : Fin (m + 1), q i * (eval (qm i) P - eval q P)) -
                  ∑ i : Fin (m + 1), q i * lin i := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul,
                  hlin_sum, sub_zero]
            _ = ∑ i : Fin (m + 1), q i * (eval (qm i) P - eval q P - lin i) := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew]
        calc |∑ i : Fin (m + 1), q i * (eval (qm i) P - eval q P - lin i)|
            ≤ ∑ i : Fin (m + 1), |q i * (eval (qm i) P - eval q P - lin i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (m + 1), (4 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M) :=
              Finset.sum_le_sum fun i _ ↦ abs_oneStep_grid_term_le hn hP hM ha i
          _ = 4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    _ = 4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * M := by
        rw [← Finset.sum_mul, sum_eval_simplexBernsteinBasis hp, one_mul]

/-! ### Part 5: Convergence, telescoping bound, and Bernstein inversion -/

private lemma sum_sq_sub_eval_simplexBernsteinBasis {m N : ℕ} (hN : 1 ≤ N)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ simplexDomain m) (i : Fin (m + 1)) :
    ∑ a ∈ simplexIndex m N, ((a i : ℝ) / N - p i) ^ 2 * eval p (simplexBernsteinBasis m N a) =
      p i * (1 - p i) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp_sum : ∑ j : Fin (m + 1), p j = 1 := (mem_simplexDomain_iff.mp hp).2
  let Z (x : Fin N → Fin (m + 1)) (t : Fin N) : ℝ := (if x t = i then (1 : ℝ) else 0) - p i
  have hmean : ∑ j : Fin (m + 1), ((if j = i then (1 : ℝ) else 0) - p i) * p j = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]; simp
  have hvar : ∑ j : Fin (m + 1), ((if j = i then (1 : ℝ) else 0) - p i) ^ 2 * p j =
      p i * (1 - p i) := by
    have hsplit : ∀ j : Fin (m + 1), ((if j = i then (1 : ℝ) else 0) - p i) ^ 2 * p j =
        (if j = i then (1 - 2 * p i) * p j else 0) + p i ^ 2 * p j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]; simp; ring
  have hdiff_eq : ∀ x : Fin N → Fin (m + 1), ((faceCount x i : ℝ) / N - p i) ^ 2 =
      (1 / (N : ℝ) ^ 2) * ∑ t₁ : Fin N, ∑ t₂ : Fin N, Z x t₁ * Z x t₂ := fun x ↦ by
    have hfc : (faceCount x i : ℝ) / N - p i = (1 / (N : ℝ)) * ∑ t : Fin N, Z x t := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, faceCount, Finset.sum_boole]
      field_simp [hN_pos.ne']
    rw [hfc, mul_pow, sq (∑ t : Fin N, Z x t), Finset.sum_mul_sum]; ring
  have hpair : ∀ t₁ t₂ : Fin N,
      (∑ x : Fin N → Fin (m + 1), (Z x t₁ * Z x t₂) * ∏ s : Fin N, p (x s)) =
        if t₁ = t₂ then p i * (1 - p i) else 0 := fun t₁ t₂ ↦ by
    by_cases ht : t₁ = t₂
    · subst ht; simp only [↓reduceIte]
      let g (s : Fin N) (j : Fin (m + 1)) : ℝ :=
        (if s = t₁ then ((if j = i then (1 : ℝ) else 0) - p i) ^ 2 else 1) * p j
      calc ∑ x : Fin N → Fin (m + 1), (Z x t₁ * Z x t₁) * ∏ s : Fin N, p (x s)
          = ∏ s : Fin N, ∑ j : Fin (m + 1), g s j := by
            rw [Fintype.prod_sum g]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp [Z, sq]
        _ = ∏ s : Fin N, if s = t₁ then p i * (1 - p i) else 1 :=
            Finset.prod_congr rfl fun s _ ↦ by
              by_cases hs : s = t₁
              · subst hs; simpa [g] using hvar
              · simp [g, hs, hp_sum]
        _ = p i * (1 - p i) := by simp
    · simp only [ht, ↓reduceIte]
      let g (s : Fin N) (j : Fin (m + 1)) : ℝ :=
        (if s = t₁ then ((if j = i then (1 : ℝ) else 0) - p i)
          else if s = t₂ then ((if j = i then (1 : ℝ) else 0) - p i) else 1) * p j
      calc ∑ x : Fin N → Fin (m + 1), (Z x t₁ * Z x t₂) * ∏ s : Fin N, p (x s)
          = ∏ s : Fin N, ∑ j : Fin (m + 1), g s j := by
            rw [Fintype.prod_sum g]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [g]; rw [Finset.prod_mul_distrib]; congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁),
              ← Finset.mul_prod_erase (Finset.univ.erase t₁) _
                (Finset.mem_erase.mpr ⟨Ne.symm ht, Finset.mem_univ t₂⟩),
              Finset.prod_eq_one fun s hs ↦ by
                simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs),
                  Finset.ne_of_mem_erase hs], mul_one]
            simp [Z, Ne.symm ht]
        _ = 0 := Finset.prod_eq_zero (Finset.mem_univ t₁) (by simpa [g] using hmean)
  calc ∑ a ∈ simplexIndex m N, ((a i : ℝ) / N - p i) ^ 2 * eval p (simplexBernsteinBasis m N a)
      = ∑ x : Fin N → Fin (m + 1), ((faceCount x i : ℝ) / N - p i) ^ 2 * ∏ s : Fin N, p (x s) := by
        simpa [eval_simplexBernsteinOp] using
          eval_simplexBernsteinOp_eq_sum_rolls m N (fun q ↦ (q i - p i) ^ 2) p
    _ = (1 / (N : ℝ) ^ 2) * ∑ x : Fin N → Fin (m + 1),
          (∑ t₁ : Fin N, ∑ t₂ : Fin N, (Z x t₁ * Z x t₂) * ∏ s : Fin N, p (x s)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hdiff_eq, mul_assoc]; congr 1; simp_rw [Finset.sum_mul]
    _ = (1 / (N : ℝ) ^ 2) * ∑ t₁ : Fin N, ∑ t₂ : Fin N,
          ∑ x : Fin N → Fin (m + 1), (Z x t₁ * Z x t₂) * ∏ s : Fin N, p (x s) := by
        congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = p i * (1 - p i) / N := by
        simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- **Pointwise Bernstein convergence on $\Delta^m$**: if $h$ is continuous on $\Delta^m$, then
$(B_N h)(p) \to h(p)$ as $N \to \infty$ for every $p \in \Delta^m$. -/
theorem tendsto_eval_simplexBernsteinOp {m : ℕ} {h : (Fin (m + 1) → ℝ) → ℝ}
    (hh : ContinuousOn h (simplexDomain m)) {p : Fin (m + 1) → ℝ} (hp : p ∈ simplexDomain m) :
    Tendsto (fun N : ℕ ↦ eval p (simplexBernsteinOp m N h)) atTop (𝓝 (h p)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ q ∈ simplexDomain m, |h q| ≤ M := by
    rcases (isCompact_simplexDomain m).exists_bound_of_continuousOn
      (continuous_abs.comp_continuousOn hh) with ⟨C, hC⟩
    exact ⟨C, fun q hq ↦ by simpa [Real.norm_eq_abs] using hC q hq⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM p hp)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hh p hp)) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M / δ ^ 2) * ((m : ℝ) + 1) / (ε / 2))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_gt : (2 * M / δ ^ 2) * ((m : ℝ) + 1) / (ε / 2) < N :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 1 N₀) hN)
  have hpt : ∀ q ∈ simplexDomain m,
      |h q - h p| ≤ ε / 2 + (2 * M / δ ^ 2) * ∑ i : Fin (m + 1), (q i - p i) ^ 2 := fun q hq ↦ by
    by_cases hdist : dist q p < δ
    · have hlt : |h q - h p| < ε / 2 := by simpa [Real.dist_eq] using hδ hq hdist
      have hnn : 0 ≤ (2 * M / δ ^ 2) * ∑ i : Fin (m + 1), (q i - p i) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    · rw [not_lt] at hdist
      have hex : ∃ i : Fin (m + 1), δ ≤ |q i - p i| := by
        by_contra! hlt
        exact (not_lt_of_ge hdist) ((dist_pi_lt_iff hδ_pos).mpr fun i ↦ by
          simpa [Real.dist_eq] using hlt i)
      rcases hex with ⟨i₀, hi₀⟩
      have hsq : δ ^ 2 ≤ ∑ i : Fin (m + 1), (q i - p i) ^ 2 :=
        calc δ ^ 2 ≤ |q i₀ - p i₀| ^ 2 := sq_le_sq' (by linarith) hi₀
          _ = (q i₀ - p i₀) ^ 2 := sq_abs _
          _ ≤ ∑ i : Fin (m + 1), (q i - p i) ^ 2 :=
              Finset.single_le_sum (f := fun i ↦ (q i - p i) ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ i₀)
      have h2M : |h q - h p| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM q hq, hM p hp])
      have hmul : 2 * M ≤ (2 * M / δ ^ 2) * ∑ i : Fin (m + 1), (q i - p i) ^ 2 :=
        calc 2 * M = (2 * M / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
          _ ≤ (2 * M / δ ^ 2) * ∑ i : Fin (m + 1), (q i - p i) ^ 2 := by gcongr
      linarith
  have hsub : eval p (simplexBernsteinOp m N h) - h p =
      ∑ a ∈ simplexIndex m N,
        (h (fun i ↦ (a i : ℝ) / N) - h p) * eval p (simplexBernsteinBasis m N a) := by
    rw [eval_simplexBernsteinOp]
    conv_lhs => rw [show h p = ∑ a ∈ simplexIndex m N, h p * eval p (simplexBernsteinBasis m N a) by
      rw [← Finset.mul_sum, sum_eval_simplexBernsteinBasis hp, mul_one]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Real.dist_eq, hsub]
  calc |∑ a ∈ simplexIndex m N,
          (h (fun i ↦ (a i : ℝ) / N) - h p) * eval p (simplexBernsteinBasis m N a)|
      ≤ ∑ a ∈ simplexIndex m N,
          |h (fun i ↦ (a i : ℝ) / N) - h p| * eval p (simplexBernsteinBasis m N a) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (eval_simplexBernsteinBasis_nonneg (n := N) a hp)]
    _ ≤ ∑ a ∈ simplexIndex m N,
          (ε / 2 + (2 * M / δ ^ 2) * ∑ i : Fin (m + 1), ((a i : ℝ) / N - p i) ^ 2) *
            eval p (simplexBernsteinBasis m N a) :=
        Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right
          (hpt _ (gridPoint_mem_simplexDomain hN1 ha))
          (eval_simplexBernsteinBasis_nonneg (n := N) a hp)
    _ = ε / 2 + (2 * M / δ ^ 2) * ∑ i : Fin (m + 1), (p i * (1 - p i) / N) := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_eval_simplexBernsteinBasis hp, mul_one, mul_assoc, ← Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]; congr 2
        exact Finset.sum_congr rfl fun i _ ↦ sum_sq_sub_eval_simplexBernsteinBasis hN1 hp i
    _ ≤ ε / 2 + (2 * M / δ ^ 2) * (((m : ℝ) + 1) / N) := by
        gcongr
        calc ∑ i : Fin (m + 1), (p i * (1 - p i) / N)
            ≤ ∑ _i : Fin (m + 1), (1 / (N : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
              have := (mem_simplexDomain_iff.mp hp).1 i
              have := simplexDomain_coord_le_one hp i
              exact div_le_div_of_nonneg_right (by nlinarith) hN_pos.le
          _ = ((m : ℝ) + 1) / N := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    _ < ε := by
        have hlt : (2 * M / δ ^ 2) * ((m : ℝ) + 1) / N < ε / 2 :=
          (div_lt_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ (half_pos hε)).mp hN_gt])
        linarith [show (2 * M / δ ^ 2) * (((m : ℝ) + 1) / N) =
          (2 * M / δ ^ 2) * ((m : ℝ) + 1) / N by ring]

private lemma continuous_eval_mvPoly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ) :
    Continuous (fun p : Fin (m + 1) → ℝ ↦ eval p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add P Q hP hQ =>
    rw [show (fun p ↦ eval p (P + Q)) = fun p ↦ eval p P + eval p Q from
      funext fun p ↦ map_add _ _ _]
    exact hP.add hQ
  | mul_X P k hP =>
    rw [show (fun p ↦ eval p (P * X k)) = fun p ↦ eval p P * p k from funext fun p ↦ by simp]
    exact hP.mul (continuous_apply k)

private lemma sum_inv_sq_Ico_le {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    ∑ j ∈ Finset.Ico n N, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 / (n : ℝ) := by
  calc ∑ j ∈ Finset.Ico n N, (1 : ℝ) / (j : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.Ico n N, (2 : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := le_trans hn (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
        have hsub : (2 : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
            2 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hj_pos.ne', (by positivity : (j : ℝ) + 1 ≠ 0)]; ring
        rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * j)
        nlinarith
    _ = 2 * (1 / (n : ℝ) - 1 / (N : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        have h := Finset.sum_range_sub' (fun x ↦ (1 : ℝ) / ((n + x : ℕ) : ℝ)) (N - n)
        simp only [Nat.add_zero, Nat.add_sub_of_le hN] at h
        rw [show ∑ x ∈ Finset.range (N - n),
            (1 / ((n + x : ℕ) : ℝ) - 1 / (((n + x) + 1 : ℕ) : ℝ)) =
            1 / (n : ℝ) - 1 / (N : ℝ) by simpa [Nat.add_assoc] using h]
    _ ≤ 2 / (n : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith [show 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) by ring]

/-- **Quantitative Bernstein approximation bound on $\Delta^m$**: with constant
$C_m = 8(m + 1) \ge 2$, every polynomial $P$ of total degree $\le k$ with $\lvert P \rvert \le M$
on $\Delta^m$ satisfies $\lvert (B_n P)(p) - P(p) \rvert \le 8(m + 1)\frac{k^2}{n} M$ for all
$n \ge 1$ and $p \in \Delta^m$. -/
theorem simplexBernsteinOp_sub_le {m n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ k)
    {M : ℝ} (hM : ∀ q ∈ simplexDomain m, |eval q P| ≤ M)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ simplexDomain m) :
    |eval p (simplexBernsteinOp m n (eval · P)) - eval p P| ≤
      (8 * ((m : ℝ) + 1)) * ((k : ℝ) ^ 2 / n) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM _ (single_mem_simplexDomain (0 : Fin (m + 1))))
  refine le_of_tendsto
    ((tendsto_const_nhds.sub (tendsto_eval_simplexBernsteinOp
      (continuous_eval_mvPoly P).continuousOn hp)).abs)
    (Filter.eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩)
  have htele : eval p (simplexBernsteinOp m n (eval · P)) -
        eval p (simplexBernsteinOp m N (eval · P)) =
      ∑ j ∈ Finset.Ico n N, (eval p (simplexBernsteinOp m j (eval · P)) -
        eval p (simplexBernsteinOp m (j + 1) (eval · P))) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub'
      (fun x ↦ eval p (simplexBernsteinOp m (n + x) (eval · P))) (N - n)
    simp only [Nat.add_zero, Nat.add_sub_of_le hN] at h
    simpa [Nat.add_assoc] using h.symm
  rw [htele]
  calc |∑ j ∈ Finset.Ico n N, (eval p (simplexBernsteinOp m j (eval · P)) -
          eval p (simplexBernsteinOp m (j + 1) (eval · P)))|
      ≤ ∑ j ∈ Finset.Ico n N, |eval p (simplexBernsteinOp m j (eval · P)) -
          eval p (simplexBernsteinOp m (j + 1) (eval · P))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico n N, (4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / (j : ℝ) ^ 2 * M) :=
        Finset.sum_le_sum fun j hj ↦
          abs_eval_simplexBernsteinOp_sub_succ_le (le_trans hn (Finset.mem_Ico.mp hj).1) hP hM hp
    _ = (4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 * M) * ∑ j ∈ Finset.Ico n N, (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (4 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 * M) * (2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le hn hN) (by positivity)
    _ = (8 * ((m : ℝ) + 1)) * ((k : ℝ) ^ 2 / n) * M := by ring

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, f a N) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Bernstein inversion on $\Delta^m$**: let $C_m = 8(m + 1) \ge 2$ and
$\eta = C_m k^2 / n < 1$ with $n \ge 1$. Then every polynomial $P$ of total degree $\le k$ with
$\lvert P \rvert \le M$ on $\Delta^m$ has degree-$n$ Bernstein coefficients $c$ satisfying
$\lvert c(a) - P(a / n) \rvert \le \frac{\eta}{1 - \eta} M$ for all $a \in \Lambda_n^m$, and if
$\eta \le 1 / 2$ then $\lvert c(a) \rvert \le 2 M$. -/
theorem bernstein_inversion {m n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ k)
    {M : ℝ} (hM : ∀ q ∈ simplexDomain m, |eval q P| ≤ M)
    (hη : 8 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / n < 1) :
    ∃ c : (Fin (m + 1) → ℕ) → ℝ,
      (∀ p ∈ simplexDomain m,
        eval p P = ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a)) ∧
      (∀ a ∈ simplexIndex m n,
        |c a - eval (fun i ↦ (a i : ℝ) / n) P| ≤
          ((8 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / n) /
            (1 - 8 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / n)) * M) ∧
      (8 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / n ≤ 1 / 2 →
        ∀ a ∈ simplexIndex m n, |c a| ≤ 2 * M) := by
  classical
  set η : ℝ := 8 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / n
  have hη_nn : 0 ≤ η := by positivity
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM _ (single_mem_simplexDomain (0 : Fin (m + 1))))
  let step : {Q : MvPolynomial (Fin (m + 1)) ℝ // Q.totalDegree ≤ k} →
      {Q : MvPolynomial (Fin (m + 1)) ℝ // Q.totalDegree ≤ k} := fun Q ↦
    let hspec := Classical.choose_spec (exists_totalDegree_le_eval_simplexBernsteinOp (n :=
        n) Q.property)
    ⟨Q.val - Classical.choose (exists_totalDegree_le_eval_simplexBernsteinOp (n :=
        n) Q.property), by
      rw [sub_eq_add_neg]; exact (totalDegree_add _ _).trans
        (max_le Q.property (by simpa [totalDegree] using hspec.1))⟩
  have hstep_eval : ∀ (Q : {Q : MvPolynomial (Fin (m + 1)) ℝ // Q.totalDegree ≤ k})
      (p : Fin (m + 1) → ℝ), p ∈ simplexDomain m →
      eval p (step Q).val = eval p Q.val - eval p (simplexBernsteinOp m n (eval · Q.val)) :=
    fun Q p hp ↦ by
      dsimp [step]
      rw [map_sub, ← (Classical.choose_spec
        (exists_totalDegree_le_eval_simplexBernsteinOp (n := n) Q.property)).2 p hp]
  let R : ℕ → {Q : MvPolynomial (Fin (m + 1)) ℝ // Q.totalDegree ≤ k} :=
    fun j ↦ step^[j] ⟨P, hP⟩
  have hR_bound : ∀ j : ℕ, ∀ p ∈ simplexDomain m, |eval p (R j).val| ≤ η ^ j * M := fun j ↦ by
    induction j with
    | zero => intro p hp; simpa [R] using hM p hp
    | succ j ih =>
      intro p hp
      rw [show R (j + 1) = step (R j) from Function.iterate_succ_apply' step j ⟨P, hP⟩,
        hstep_eval (R j) p hp, abs_sub_comm]
      calc |eval p (simplexBernsteinOp m n (eval · (R j).val)) - eval p (R j).val|
          ≤ (8 * ((m : ℝ) + 1)) * ((k : ℝ) ^ 2 / n) * (η ^ j * M) :=
            simplexBernsteinOp_sub_le hn (R j).property ih hp
        _ = η ^ (j + 1) * M := by dsimp [η]; rw [pow_succ']; ring
  have hsumm : ∀ q ∈ simplexDomain m, Summable (fun j : ℕ ↦ eval q (R j).val) := fun q hq ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hη_nn hη).mul_right M)
      fun j ↦ by simpa [Real.norm_eq_abs] using hR_bound j q hq
  let c : (Fin (m + 1) → ℕ) → ℝ := fun a ↦ ∑' j : ℕ, eval (fun i ↦ (a i : ℝ) / n) (R j).val
  have hrep : ∀ p ∈ simplexDomain m,
      eval p P = ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a) := fun p hp ↦ by
    have hpart : ∀ N : ℕ, eval p P - eval p (R N).val = ∑ a ∈ simplexIndex m n,
        (∑ j ∈ Finset.range N, eval (fun i ↦ (a i : ℝ) / n) (R j).val) *
          eval p (simplexBernsteinBasis m n a) := fun N ↦ by
      rw [show eval p P - eval p (R N).val =
          ∑ j ∈ Finset.range N, (eval p (R j).val - eval p (R (j + 1)).val) by
        simpa [R] using (Finset.sum_range_sub' (fun j ↦ eval p (R j).val) N).symm]
      have hterm : ∀ j : ℕ, eval p (R j).val - eval p (R (j + 1)).val =
          eval p (simplexBernsteinOp m n (eval · (R j).val)) := fun j ↦ by
        rw [show R (j + 1) = step (R j) from Function.iterate_succ_apply' step j ⟨P, hP⟩,
          hstep_eval (R j) p hp]; ring
      simp_rw [hterm, eval_simplexBernsteinOp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    have hRN0 : Tendsto (fun N : ℕ ↦ eval p (R N).val) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hR_bound N p hp)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη_nn hη).mul_const M)
    have hrhs := tendsto_finset_sum_real (simplexIndex m n) fun a ha ↦
      ((hsumm _ (gridPoint_mem_simplexDomain hn ha)).hasSum.tendsto_sum_nat).mul_const
        (eval p (simplexBernsteinBasis m n a))
    exact tendsto_nhds_unique (by simpa using tendsto_const_nhds.sub hRN0)
      (hrhs.congr fun N ↦ (hpart N).symm)
  have hdiff : ∀ a ∈ simplexIndex m n,
      |c a - eval (fun i ↦ (a i : ℝ) / n) P| ≤ (η / (1 - η)) * M := fun a ha ↦ by
    have hqa : (fun i ↦ (a i : ℝ) / n) ∈ simplexDomain m := gridPoint_mem_simplexDomain hn ha
    rw [show c a - eval (fun i ↦ (a i : ℝ) / n) P =
        ∑' j : ℕ, eval (fun i ↦ (a i : ℝ) / n) (R (j + 1)).val by
      dsimp [c]; rw [(hsumm _ hqa).tsum_eq_zero_add]; simp [R]]
    have hsh : Summable (fun j : ℕ ↦ η ^ (j + 1) * M) := by
      simpa [pow_succ'] using ((summable_geometric_of_lt_one hη_nn hη).mul_left η).mul_right M
    have hsn : Summable (fun j : ℕ ↦ ‖eval (fun i ↦ (a i : ℝ) / n) (R (j + 1)).val‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ by simpa [Real.norm_eq_abs] using hR_bound (j + 1) _ hqa) hsh
    calc |∑' j : ℕ, eval (fun i ↦ (a i : ℝ) / n) (R (j + 1)).val|
        = ‖∑' j : ℕ, eval (fun i ↦ (a i : ℝ) / n) (R (j + 1)).val‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖eval (fun i ↦ (a i : ℝ) / n) (R (j + 1)).val‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j : ℕ, (η ^ (j + 1) * M) :=
          hsn.tsum_le_tsum (fun j ↦ by simpa [Real.norm_eq_abs] using hR_bound (j + 1) _ hqa) hsh
      _ = (η / (1 - η)) * M := by
          rw [show (fun j : ℕ ↦ η ^ (j + 1) * M) = fun j : ℕ ↦ (η * M) * η ^ j from
              funext fun j ↦ by rw [pow_succ']; ring,
            tsum_mul_left, tsum_geometric_of_lt_one hη_nn hη]; ring
  refine ⟨c, hrep, hdiff, fun hη_half a ha ↦ ?_⟩
  have hratio : η / (1 - η) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  calc |c a| = |(c a - eval (fun i ↦ (a i : ℝ) / n) P) + eval (fun i ↦ (a i : ℝ) / n) P| := by
        congr 1; ring
    _ ≤ |c a - eval (fun i ↦ (a i : ℝ) / n) P| + |eval (fun i ↦ (a i : ℝ) / n) P| :=
        abs_add_le _ _
    _ ≤ (η / (1 - η)) * M + M :=
        add_le_add (hdiff a ha) (hM _ (gridPoint_mem_simplexDomain hn ha))
    _ ≤ 1 * M + M := by gcongr
    _ = 2 * M := by ring

/-- When $8(m + 1) k^2 / n \le 1 / 2$, every polynomial $P$ of total degree $\le k$ with
$\lvert P \rvert \le M$ on $\Delta^m$ has degree-$n$ Bernstein coefficients in $[-2M, 2M]$. -/
theorem hasBernsteinCoeffsIn_Icc_of_bernstein_inversion {m n k : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP : P.totalDegree ≤ k)
    {M : ℝ} (hM : ∀ q ∈ simplexDomain m, |eval q P| ≤ M)
    (hη : 8 * ((m : ℝ) + 1) * (k : ℝ) ^ 2 / n ≤ 1 / 2) :
    HasBernsteinCoeffsIn m n (Set.Icc (-(2 * M)) (2 * M)) (eval · P) := by
  rcases bernstein_inversion hn hP hM (lt_of_le_of_lt hη (by norm_num)) with ⟨c, hrep, _, hhalf⟩
  exact ⟨c, fun a ha ↦ abs_le.mp (hhalf hη a ha), hrep⟩

/-! ### Part 6: Concrete nontrivial witnesses -/

/-- Concrete evaluation witness: for $m = 1$, $n = 2$, $a = (1, 1)$, and $p = (1/2, 1/2)$,
$B_{2, (1, 1)}(p) = \binom{2}{1, 1} (1/2)(1/2) = 1/2$. -/
theorem eval_simplexBernsteinBasis_fin_two_witness :
    eval (![(1 / 2 : ℝ), 1 / 2]) (simplexBernsteinBasis 1 2 ![1, 1]) = 1 / 2 := by
  rw [eval_simplexBernsteinBasis, Nat.multinomial_univ_two, Fin.prod_univ_two]; norm_num

/-- Concrete linear reproduction witness: for $n \ge 1$, the simplex Bernstein operator $B_n$
reproduces the coordinate polynomial $X_0$ on $\Delta^1$. -/
theorem eval_simplexBernsteinOp_X_zero_fin_two {n : ℕ} (hn : 1 ≤ n)
    {p : Fin 2 → ℝ} (hp : p ∈ simplexDomain 1) :
    eval p (simplexBernsteinOp 1 n (eval · (X (0 : Fin 2)))) = p 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp_sum : ∑ j : Fin 2, p j = 1 := (mem_simplexDomain_iff.mp hp).2
  rw [eval_simplexBernsteinOp_eq_sum_rolls]
  have hfc : ∀ x : Fin n → Fin 2, eval (fun i ↦ (faceCount x i : ℝ) / n) (X (0 : Fin 2)) =
      (1 / (n : ℝ)) * ∑ t : Fin n, if x t = 0 then (1 : ℝ) else 0 := fun x ↦ by
    simp [faceCount, div_eq_inv_mul]
  simp_rw [hfc, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm : ∀ t : Fin n,
      (∑ x : Fin n → Fin 2, (if x t = 0 then (1 : ℝ) else 0) * ∏ s : Fin n, p (x s)) = p 0 :=
    fun t ↦ by
      let g (s : Fin n) (j : Fin 2) : ℝ :=
        (if s = t then (if j = 0 then (1 : ℝ) else 0) else 1) * p j
      calc ∑ x : Fin n → Fin 2, (if x t = 0 then (1 : ℝ) else 0) * ∏ s : Fin n, p (x s)
          = ∏ s : Fin n, ∑ j : Fin 2, g s j := by
            rw [Fintype.prod_sum g]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
        _ = ∏ s : Fin n, if s = t then p 0 else 1 := Finset.prod_congr rfl fun s _ ↦ by
            by_cases hs : s = t
            · subst hs; simp [g]
            · simp [g, hs, hp_sum]
        _ = p 0 := by simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Non-vacuity witness for `MvPolynomial.HasBernsteinCoeffsIn`: the first coordinate $p \mapsto
p_0$ on $\Delta^1$ has degree-$2$ Bernstein coefficients in $[0, 1]$. -/
theorem hasBernsteinCoeffsIn_coord_zero_fin_two :
    HasBernsteinCoeffsIn 1 2 (Set.Icc 0 1) (fun p : Fin 2 → ℝ ↦ p 0) := by
  refine ⟨fun a ↦ (a 0 : ℝ) / 2, fun a ha ↦ ?_, fun p hp ↦ ?_⟩
  · have hle : a 0 ≤ 2 := by
      have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 2))
      linarith [mem_simplexIndex_iff.mp ha]
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hle)⟩
  · simpa [eval_simplexBernsteinOp] using
      (eval_simplexBernsteinOp_X_zero_fin_two (n := 2) (by omega) hp).symm

/-- Non-tautology witness for `MvPolynomial.HasBernsteinCoeffsIn`: the constant function $2$ on
$\Delta^1$ does not have degree-$2$ Bernstein coefficients in $[0, 1]$. -/
theorem not_hasBernsteinCoeffsIn_const_two_fin_two :
    ¬ HasBernsteinCoeffsIn 1 2 (Set.Icc 0 1) (fun _ : Fin 2 → ℝ ↦ (2 : ℝ)) := fun h ↦ by
  have hle : |(2 : ℝ)| ≤ 1 :=
    abs_le_of_hasBernsteinCoeffsIn_Icc (h.mono (Set.Icc_subset_Icc_left (by norm_num)))
      (single_mem_simplexDomain (0 : Fin 2))
  norm_num at hle

end MvPolynomial
